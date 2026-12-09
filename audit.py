"""Collect auditable SEO evidence from a bounded sample of public HTML pages."""

import argparse
import heapq
import json
import math
import re
import sys
import tempfile
import time
from collections import Counter, defaultdict
from dataclasses import asdict, dataclass, field
from datetime import datetime, timezone
from html import escape
from html.parser import HTMLParser
from http.client import HTTPException
from pathlib import Path
from urllib.error import HTTPError, URLError
from urllib.parse import quote, unquote, urljoin, urlsplit, urlunsplit
from urllib.request import HTTPRedirectHandler, Request, build_opener


USER_AGENT = "SiteEvidenceAudit/1.0"
LIMITS = (20, 50, 100, 200)
CONFIDENCE = ("high", "medium", "low")
MAX_BYTES = 2_000_000
REDIRECTS = {301, 302, 303, 307, 308}
PRIORITY = re.compile(r"\b(admissions?|contact|get[-_ ]?(help|started)|intake|treatment|programs?|locations?|insurance|inpatient|residential|outpatient|iop)\b", re.I)
CONTACT = re.compile(r"\b(admissions?|contact|get[-_ ]?(help|started)|intake)\b", re.I)
ASSET = re.compile(r"\.(pdf|zip|jpe?g|png|gif|svg|webp|ico|css|js|xml|json|rss|txt|mp[34]|webm|woff2?|docx?|xlsx?)$", re.I)
ACTION = re.compile(r"(?:^|/)(?:logout|log-out|logoff|sign-out|signout|unsubscribe|delete|wp-admin|wp-login\.php)(?:/|$)", re.I)


def normalize_url(value):
    """Normalize HTTP(S) page URLs while preserving server-visible paths."""
    parsed = urlsplit(value)
    if parsed.scheme not in {"http", "https"} or not parsed.hostname or parsed.username is not None:
        raise ValueError("Use a valid HTTP or HTTPS URL without credentials.")
    host = parsed.hostname.encode("idna").decode("ascii").lower()
    if not re.fullmatch(r"[a-z0-9._:%-]+", host):
        raise ValueError("Use a valid hostname or IP address.")
    authority = f"[{host}]" if ":" in host else host
    default_port = 443 if parsed.scheme == "https" else 80
    if parsed.port is not None and parsed.port != default_port:
        authority = f"{authority}:{parsed.port}"
    path = quote(parsed.path or "/", safe="/%:@!$&'()*+,;=-._~")
    query = quote(parsed.query, safe="/%?:@!$&'()*+,;=-._~")
    return urlunsplit((parsed.scheme, authority, path, query, ""))


def origin(url):
    parsed = urlsplit(url)
    return f"{parsed.scheme}://{parsed.netloc}"


def origin_key(url):
    parsed = urlsplit(url)
    return parsed.hostname.removeprefix("www."), parsed.port


def resolve(base, value):
    try:
        return normalize_url(urljoin(base, value.strip()))
    except (UnicodeError, ValueError):
        return None


def page_candidate(url):
    parsed = urlsplit(url)
    path = unquote(parsed.path)
    return not (parsed.query or ASSET.search(path) or ACTION.search(path))


class SiteHTML(HTMLParser):
    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.title_parts = []
        self.in_title = False
        self.hrefs = []
        self.canonicals = []
        self.robots_meta = []
        self.base_href = None
        self.call_links = 0

    def handle_starttag(self, tag, attrs):
        attrs = {name: value or "" for name, value in attrs}
        href = attrs.get("href", "").strip()
        if tag == "title":
            self.in_title = True
        elif tag == "a" and href:
            if href.lower().startswith("tel:"):
                self.call_links += 1
            elif not href.startswith("#"):
                self.hrefs.append(href)
        elif tag == "base" and href and self.base_href is None:
            self.base_href = href
        elif tag == "link" and href and "canonical" in attrs.get("rel", "").lower().split():
            self.canonicals.append(href)
        elif tag == "meta" and attrs.get("name", "").strip().lower() in {"robots", "googlebot"}:
            self.robots_meta.append(f"{attrs['name'].strip().lower()}: {attrs.get('content', '').strip()}")

    def handle_endtag(self, tag):
        if tag == "title":
            self.in_title = False

    def handle_data(self, data):
        if self.in_title:
            self.title_parts.append(data)


def noindex_directives(headers, meta):
    def blocks(value):
        return bool(re.search(r"(?:^|[\s,])(?:noindex|none)(?=$|[\s,])", value, re.I))

    matches = [f"meta {value}" for value in meta if blocks(value.split(":", 1)[1])]
    for value in headers:
        agent = "robots"
        for part in value.split(","):
            directive = part.strip()
            qualifier = re.match(r"^([\w-]+)\s*:\s*(noindex|none|index|follow|nofollow)\b", directive, re.I)
            if qualifier:
                agent = qualifier[1].lower()
                directive = directive.split(":", 1)[1].strip()
            if agent in {"robots", "googlebot"} and blocks(directive):
                matches.append(f"X-Robots-Tag: {value}")
                break
    return matches


@dataclass
class RobotsPolicy:
    rules: list = field(default_factory=list)
    delay: float = 0.25
    problem: str = ""

    def permits(self, url):
        parsed = urlsplit(url)
        target = robots_path(parsed.path + (f"?{parsed.query}" if parsed.query else ""))
        return not self.problem and max(
            ((length, allowed) for length, allowed, pattern, anchor in self.rules
             if matches_robot_pattern(target, pattern, anchor)),
            default=(0, True),
        )[1]


def robots_path(path):
    escaped = quote(path, safe="/%*?:@!$&'()+,;=-._~")

    def normalize_escape(match):
        character = chr(int(match[0][1:], 16))
        return character if re.fullmatch(r"[A-Za-z0-9._~-]", character) else match[0].upper()

    return re.sub(r"%[\da-fA-F]{2}", normalize_escape, escaped)


def matches_robot_pattern(target, parts, anchor):
    if len(parts) == 1:
        return target == parts[0] if anchor else target.startswith(parts[0])
    if not target.startswith(parts[0]):
        return False
    cursor = len(parts[0])
    end = len(target)
    if anchor:
        if not target.endswith(parts[-1]):
            return False
        end -= len(parts[-1])
    for part in parts[1:-1] if anchor else parts[1:]:
        match_at = target.find(part, cursor, end)
        if match_at < 0:
            return False
        cursor = match_at + len(part)
    return cursor <= end


def parse_robots(text):
    """Apply crawler-specific groups or wildcard rules, with longest-match precedence."""
    groups = []
    agents, rules, delay = [], [], 0.25
    had_directive = False
    for line in text.lstrip("\ufeff").splitlines():
        key, separator, value = line.split("#", 1)[0].partition(":")
        key, value = key.strip().lower(), value.strip()
        if not separator:
            continue
        if key == "user-agent" and value:
            if had_directive:
                groups.append((agents, rules, delay))
                agents, rules, delay, had_directive = [], [], 0.25, False
            agents.append(value.lower())
        elif agents and key in {"allow", "disallow", "crawl-delay"}:
            had_directive = True
            if key == "crawl-delay":
                try:
                    seconds = float(value)
                    if math.isfinite(seconds):
                        delay = max(delay, seconds)
                except ValueError:
                    pass
            elif value.startswith("/"):
                anchor = value.endswith("$")
                path = robots_path(value[:-1] if anchor else value)
                rules.append((len(path.replace("*", "")), key == "allow", path.split("*"), anchor))
    if agents:
        groups.append((agents, rules, delay))
    product = USER_AGENT.split("/", 1)[0].lower()
    selected = [group for group in groups if product in group[0]]
    if not selected:
        selected = [group for group in groups if "*" in group[0]]
    return RobotsPolicy(
        [rule for _, group_rules, _ in selected for rule in group_rules],
        max((delay for _, _, delay in selected), default=0.25),
    )


class NoRedirect(HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


@dataclass
class Page:
    url: str
    final_url: str
    status: int | None = None
    state: str = ""
    detail: str = ""
    redirects: list = field(default_factory=list)
    title: str = ""
    canonicals: list = field(default_factory=list)
    robots_directives: list = field(default_factory=list)
    noindex: list = field(default_factory=list)
    call_links: int = 0
    links: list = field(default_factory=list)


class Crawler:
    def __init__(self, start):
        self.scope = origin_key(start)
        self.opener = build_opener(NoRedirect())
        self.policies = {}
        self.last_request = None
        self.rate_limited = False

    def in_scope(self, url):
        return origin_key(url) == self.scope

    def request(self, url, delay=0.25, accept="text/html,application/xhtml+xml"):
        if self.last_request is not None:
            time.sleep(max(0, delay - (time.monotonic() - self.last_request)))
        self.last_request = time.monotonic()
        request = Request(url, headers={"User-Agent": USER_AGENT, "Accept": accept})
        try:
            return self.opener.open(request, timeout=8)
        except HTTPError as error:
            return error

    def robots(self, url):
        site = origin(url)
        if site not in self.policies:
            self.policies[site] = self.load_robots(f"{site}/robots.txt")
        return self.policies[site]

    def load_robots(self, robots_url):
        current = robots_url
        try:
            for _ in range(6):
                with self.request(current, accept="text/plain, */*") as response:
                    if response.code in {404, 410}:
                        return RobotsPolicy()
                    if response.code in REDIRECTS and response.headers.get("Location"):
                        target = resolve(current, response.headers["Location"])
                        if target and self.in_scope(target):
                            current = target
                            continue
                        return RobotsPolicy(problem="robots.txt redirects outside crawl scope")
                    if response.code == 429:
                        self.rate_limited = True
                    if response.code != 200:
                        return RobotsPolicy(problem=f"robots.txt returned HTTP {response.code}")
                    body = response.read(MAX_BYTES + 1)
                    if len(body) > MAX_BYTES or body.lstrip(b"\xef\xbb\xbf\t\r\n ").startswith(b"<"):
                        return RobotsPolicy(problem="robots.txt was oversized or returned markup")
                    return parse_robots(body.decode("utf-8-sig", errors="replace"))
        except (HTTPException, URLError, OSError, ValueError) as error:
            return RobotsPolicy(problem=f"robots.txt request failed ({error})")
        return RobotsPolicy(problem="robots.txt exceeded redirect limit")

    def fetch(self, url):
        page = Page(url, url)
        try:
            for _ in range(6):
                current = page.final_url
                policy = self.robots(current)
                if not policy.permits(current):
                    page.state = "robots"
                    page.detail = policy.problem or "Path disallowed for this crawler by robots.txt"
                    return page
                with self.request(current, delay=policy.delay) as response:
                    page.status = response.code
                    if response.code in REDIRECTS and response.headers.get("Location"):
                        target = resolve(current, response.headers["Location"])
                        if not target or not self.in_scope(target) or not page_candidate(target):
                            page.state, page.detail = "redirect_unchecked", "Redirect destination is outside crawl scope or is excluded"
                            return page
                        page.redirects.append({"from": current, "status": response.code, "to": target})
                        if target in {hop["from"] for hop in page.redirects}:
                            page.state, page.detail = "redirect_loop", "Redirect returns to a URL already visited in this chain"
                            return page
                        page.final_url, page.status = target, None
                        continue
                    if response.code != 200:
                        page.state = "http_error"
                        self.rate_limited = response.code == 429
                        return page
                    if response.headers.get_content_type() not in {"text/html", "application/xhtml+xml"}:
                        page.state, page.detail = "non_html", response.headers.get_content_type()
                        return page
                    body = response.read(MAX_BYTES + 1)
                    if len(body) > MAX_BYTES:
                        page.state, page.detail = "oversized", f"HTML exceeds {MAX_BYTES:,} bytes"
                        return page
                    charset = response.headers.get_content_charset() or "utf-8"
                    try:
                        html = body.decode(charset, errors="replace")
                    except LookupError:
                        html = body.decode("utf-8", errors="replace")
                    self.parse(page, html, response.headers.get_all("X-Robots-Tag", []))
                    page.state = "html"
                    return page
        except (HTTPException, URLError, OSError, ValueError) as error:
            page.state, page.detail = "request_failed", str(error)
            return page
        page.state, page.detail = "redirect_unchecked", "Redirect limit reached"
        return page

    def parse(self, page, html, headers):
        document = SiteHTML()
        document.feed(html)
        document.close()
        base = resolve(page.final_url, document.base_href) if document.base_href else page.final_url
        base = base or page.final_url
        page.title = " ".join(" ".join(document.title_parts).split())
        page.robots_directives = document.robots_meta + [f"X-Robots-Tag: {value}" for value in headers]
        page.noindex = noindex_directives(headers, document.robots_meta)
        page.canonicals = list(dict.fromkeys(url for href in document.canonicals if (url := resolve(base, href))))
        page.call_links = document.call_links
        page.links = list(dict.fromkeys(
            target for href in document.hrefs
            if (target := resolve(base, href)) and self.in_scope(target) and page_candidate(target)
        ))

    def crawl(self, start, seeds, limit, progress):
        queue, discovered, pages = [], set(), []

        def add(url, order):
            if url not in discovered:
                heapq.heappush(queue, (order, len(discovered), url))
                discovered.add(url)

        for url in (start, *seeds):
            add(url, 0)
        while queue and len(pages) < limit and not self.rate_limited:
            _, _, url = heapq.heappop(queue)
            page = self.fetch(url)
            pages.append(page)
            for target in page.links:
                add(target, 1 if PRIORITY.search(unquote(urlsplit(target).path)) else 2)
            if len(pages) == 1 or len(pages) % 5 == 0 or not queue or len(pages) == limit:
                progress(f"      Considered {len(pages)}/{limit} URLs ({len(discovered)} discovered)")

        reason = "Server rate limit (HTTP 429)" if self.rate_limited else "URL limit reached" if queue else "Discovered queue exhausted"
        return pages, len(discovered), reason


REVIEW_GUIDE = {
    "broken_destination": dict(
        title="A page address returns a not-found error",
        observation="The requested page was unavailable during the crawl. An HTTP 404 means the page was not found. An HTTP 410 means it was removed.",
        why_it_matters="Visitors who follow a link to that address can get stuck before reaching the information or next step they expected.",
        verify="Open the affected address. If source pages are listed, open one and follow its link to see the problem from a visitor's perspective.",
        next_step="If the page should exist, restore it. If its content moved, update the links to point to the equivalent working page.",
    ),
    "redirected_link": dict(
        title="An internal link sends visitors to a different page address",
        observation="The crawler followed an internal link to a different address, and the final page loaded successfully.",
        why_it_matters="A redirect can keep an old link useful. A destination that answers a different question can interrupt a visitor's next step.",
        verify="Open a source page, read the link text in context, and check whether the final page gives visitors what the link promises.",
        next_step="If the destination fits, link to it directly where practical. If it misses the link's intent, point the link to the right page or restore the expected page.",
    ),
    "redirect_loop": dict(
        title="A page keeps redirecting without opening",
        observation="The redirects returned to an address already visited in the same chain.",
        why_it_matters="Visitors and search engines can get caught in the loop before reaching the content.",
        verify="Open the starting address and check whether the browser reports too many redirects or fails to reach the intended page.",
        next_step="Update the redirects so the starting address reaches the intended working page.",
    ),
    "server_error": dict(
        title="The server failed to load a page",
        observation="The server reported an error while trying to return this page during the crawl.",
        why_it_matters="If the error keeps happening, visitors and search engines may be unable to access the page.",
        verify="Open the page in a browser and try again later to see whether the error persists.",
        next_step="If it recurs, ask the site maintainer to check the server error logs for that address and time.",
    ),
    "noindex": dict(
        title="A page asks Google to keep it out of search results",
        observation="The downloaded page or its response headers contained a noindex instruction or its equivalent.",
        why_it_matters="When Google can read the instruction, it can keep the page out of results even if the page opens normally in a browser.",
        verify="Decide whether this page should be discoverable in Google. With access, check its actual Google status in Search Console.",
        next_step="Remove the instruction only if the page is intended to appear in search. Keep intentional exclusions such as thank-you pages.",
    ),
    "alternate_canonical": dict(
        title="The page points search engines to a different preferred address or lists several",
        observation="The page uses canonical tags to declare a preferred address for search. The addresses declared on this page are listed below.",
        why_it_matters="When several pages are similar, Google may choose a different address to show in results. Pointing to the right version can be intentional.",
        verify="Open the checked page and the declared addresses. Confirm which version should represent this content in search.",
        next_step="If the tags conflict or point to the wrong version, designate one correct preferred address.",
    ),
    "missing_title": dict(
        title="A page has no title in the HTML checked",
        observation="The crawler found no nonempty page title in the HTML it downloaded.",
        why_it_matters="A descriptive title helps people recognize the page in a browser tab and gives search engines a title they can use in results.",
        verify="Open the page and read the browser tab title after it finishes loading. Some sites set it after the initial page loads.",
        next_step="If the title is missing, add a short, specific title that describes the page.",
    ),
    "duplicate_title": dict(
        title="Different pages use the same title",
        observation="The listed pages share a page title in the HTML checked.",
        why_it_matters="If the pages serve different purposes, the same title makes it harder for visitors to tell them apart.",
        verify="Open the pages and check whether each answers a different question or whether they are versions of the same content.",
        next_step="Give distinct pages descriptive titles. If they are duplicates, decide which version should represent the content before editing titles.",
    ),
    "call_link_review": dict(
        title="A contact page may lack a tap-to-call link",
        observation="The crawler found no link that opens the phone dialer in the downloaded HTML for this contact or admissions page.",
        why_it_matters="If calling is an intended next step, mobile visitors may have to copy the number or find another route to contact the business.",
        verify="Open the rendered page on mobile and check whether the call button or number has a phone link. Inspect it without placing a call.",
        next_step="If calling is an intended next step and a usable link is absent, add a visible tap-to-call option.",
    ),
}


def findings_for(pages):
    findings, incoming, titles = [], defaultdict(set), defaultdict(list)
    preferred = {}
    for page in pages:
        for link in page.links:
            incoming[link].add(page.final_url)
        if page.state == "html":
            preferred.setdefault(page.final_url, page)

    def add(rule, confidence, summary, urls, evidence, action, **details):
        findings.append(dict(rule=rule, confidence=confidence, summary=summary,
                             urls=urls, evidence=evidence, suggested_action=action,
                             review=REVIEW_GUIDE[rule].copy(), **details))

    broken = defaultdict(set)
    for page in pages:
        if page.state == "http_error" and page.status in {404, 410}:
            broken[page.final_url, page.status].update(incoming[page.url])
        elif (page.state == "html" and page.redirects and incoming[page.url]
              and urlsplit(page.url).path.rstrip("/") != urlsplit(page.final_url).path.rstrip("/")):
            sources = sorted(incoming[page.url])
            evidence = [f"HTTP {hop['status']}: {hop['from']} → {hop['to']}" for hop in page.redirects]
            evidence.extend(f"Internal link observed on {source}" for source in sources)
            add("redirected_link", "medium", "Internal link redirects to a different page path",
                list(dict.fromkeys([page.url, page.final_url, *sources])), evidence,
                "Check the link text and surrounding content on the source pages. If the final page fulfills the same purpose, link to it directly where practical. Otherwise, send visitors to the page they expect.",
                redirect={"linked_url": page.url, "final_url": page.final_url, "final_status": page.status,
                          "source_pages": sources, "hops": page.redirects})
        elif page.state == "redirect_loop":
            add("redirect_loop", "high", "Redirect loop observed", [page.url], page.redirects,
                "Fix the redirects so the link resolves to a working page.")
        elif page.state == "http_error" and page.status is not None and page.status >= 500:
            add("server_error", "medium", f"Server returned HTTP {page.status}", [page.final_url],
                [f"GET {page.final_url} returned HTTP {page.status}"],
                "Retry in a browser and investigate server logs if the error persists.")

    for (target, status), sources in broken.items():
        urls = sorted(sources)
        summary = f"Internal link resolves to HTTP {status}" if urls else f"Checked URL returns HTTP {status}"
        evidence = [f"GET {target} returned HTTP {status}"]
        evidence.extend(f"Internal link observed on {source}" for source in urls)
        add("broken_destination", "high", summary, [target, *urls], evidence,
            "Restore the page or update the links to the correct working destination.",
            broken_destination={"url": target, "status": status, "source_pages": urls})

    for url, page in preferred.items():
        if page.noindex:
            add("noindex", "high", "Noindex directive observed", [url], page.noindex,
                "Confirm whether this page should appear in search before removing the directive.")
        if page.canonicals and page.canonicals != [url]:
            add("alternate_canonical", "medium", "Canonical points elsewhere or has multiple targets", [url],
                page.canonicals, "Confirm the intended ranking URL and inspect its status and indexability.")
        if not page.noindex and (not page.canonicals or page.canonicals == [url]):
            if page.title:
                titles[page.title.casefold()].append(page)
            else:
                add("missing_title", "medium", "Title absent or empty in returned HTML", [url],
                    ["No nonempty HTML title found"], "Verify the rendered title and add a descriptive title if absent.")
        if not page.call_links and CONTACT.search(unquote(urlsplit(url).path)):
            add("call_link_review", "low", "No call link found in returned HTML on a contact-path page", [url],
                ["No anchor with a tel: destination in returned HTML"],
                "Verify the rendered mobile page and decide whether a click-to-call link fits its purpose.")

    for group in titles.values():
        if len(group) > 1:
            add("duplicate_title", "medium", "Same title on multiple eligible pages", [page.final_url for page in group],
                [group[0].title], "Check whether the pages serve different intents and clarify the titles if needed.")

    findings.sort(key=lambda item: (CONFIDENCE.index(item["confidence"]), item["rule"], item["urls"][0]))
    for index, finding in enumerate(findings, 1):
        finding["id"] = f"F-{index:03d}"
    return findings


def inline(value):
    return escape(str(value).replace("\n", " ").replace("\r", " ")).replace("|", "&#124;").replace("`", "&#96;")


def summary_line(report):
    counts = report["summary"]["confidence"]
    total = len(report["findings"])
    label = "finding" if total == 1 else "findings"
    return f"{total} {label} ({counts['high']} high, {counts['medium']} medium, {counts['low']} low confidence)"


def finding_evidence_lines(finding):
    if redirect := finding.get("redirect"):
        hops = redirect["hops"]
        statuses = [str(hop["status"]) for hop in hops] + [str(redirect["final_status"])]
        lines = [f"- **Linked URL** {inline(redirect['linked_url'])}",
                 f"- **Final destination** {inline(redirect['final_url'])}",
                 f"- **HTTP status sequence** {' → '.join(statuses)}"]
        if len(hops) > 1:
            lines.extend(["- **Intermediate destinations**", *(f"  - {inline(hop['to'])}" for hop in hops[:-1])])
        return [*lines, "- **Pages containing the link in this crawl**",
                *(f"  - {inline(url)}" for url in redirect["source_pages"])]
    if broken := finding.get("broken_destination"):
        lines = [f"- **Unavailable address** {inline(broken['url'])}", f"- **HTTP status** {broken['status']}"]
        if broken["source_pages"]:
            lines.extend(["- **Pages containing the link in this crawl**",
                          *(f"  - {inline(url)}" for url in broken["source_pages"])])
        return lines

    rule = finding["rule"]
    urls = finding["urls"]
    if rule == "redirect_loop":
        return [f"- **Starting address** {inline(urls[0])}", "- **Redirect steps observed**",
                *(f"  - HTTP {hop['status']} · {inline(hop['from'])} → {inline(hop['to'])}"
                  for hop in finding["evidence"])]

    lines = [f"- **Page checked** {inline(urls[0])}"]
    if len(urls) > 1:
        lines = ["- **Pages affected**", *(f"  - {inline(url)}" for url in urls)]
    label = {"alternate_canonical": "Preferred addresses declared in the HTML",
             "duplicate_title": "Title shared by these pages"}.get(rule, "Evidence from the crawl")
    return [*lines, f"- **{label}**", *(f"  - {inline(item)}" for item in finding["evidence"])]


CRAWL_RESULTS = {
    "html": "Page read successfully",
    "robots": "Skipped because of crawler access rules",
    "redirect_unchecked": "Redirect destination could not be checked",
    "redirect_loop": "Redirected back to an address already visited",
    "http_error": "The server returned this status instead of a page",
    "non_html": "The address did not serve a web page",
    "oversized": "The page was too large for the crawler to read",
    "request_failed": "The crawler could not open this address",
}


def markdown_report(report):
    summary = report["summary"]
    lines = ["# SEO audit evidence", "", f"- Site: {inline(report['site'])}",
             f"- Run started (UTC): {report['started_utc']}", f"- {summary_line(report)}",
             f"- {summary['discovered']} discovered, {summary['considered']}/{summary['limit']} considered, {summary['html_analyzed']} unique HTML pages analyzed.",
             f"- Extra URLs resolving to an already counted HTML page: {summary['duplicate_destinations']}",
             f"- Crawl ended: {inline(summary['stop_reason'])}", "",
             "Use the confidence rating to guide your review. A server response or page instruction can be clear enough to verify while still needing context before you decide on a fix. Assess the likely effect on calls and admissions after the manual check.",
             "", "## Findings to review", ""]
    if not report["findings"]:
        lines.extend(["No findings from the checks that completed. See coverage below.", ""])
    for finding in report["findings"]:
        review = finding.get("review") or REVIEW_GUIDE[finding["rule"]]
        lines.extend([
            f"### {finding['id']} · {inline(review['title'])}", "",
            f"- **What happened** {inline(review['observation'])}",
            *finding_evidence_lines(finding),
            f"- **Why it might matter** {inline(review['why_it_matters'])}",
            f"- **What to verify** {inline(review['verify'])}",
            f"- **What to do next** {inline(review['next_step'])}",
            f"- **Review confidence** {finding['confidence']}", "",
        ])
    lines.extend(["## Crawl coverage", "", "| Address checked | Address reached | HTTP status | Result |", "| --- | --- | --- | --- |"])
    for page in report["pages"]:
        result = CRAWL_RESULTS.get(page["state"], page["state"])
        if page["detail"]:
            result = f"{result} ({page['detail']})"
        lines.append(f"| {inline(page['url'])} | {inline(page['final_url'])} | {page['status'] or ''} | {inline(result)} |")
    return "\n".join(lines) + "\n"


def page_limit(value):
    try:
        count = int(value)
    except ValueError as error:
        raise argparse.ArgumentTypeError("use a whole number from 1 to 200") from error
    if not 1 <= count <= max(LIMITS):
        raise argparse.ArgumentTypeError("use a whole number from 1 to 200")
    return count


def choose_limit():
    print("\nHow many URLs should the audit check?")
    for number, (name, limit) in enumerate(zip(("Quick", "Standard", "Extended", "Deep"), LIMITS), 1):
        print(f"  {number}. {name:<8} up to {limit} URLs")
    while True:
        choice = input("Select an option [1]: ").strip() or "1"
        if choice in {"1", "2", "3", "4"}:
            return LIMITS[int(choice) - 1]
        print("Choose 1, 2, 3, or 4.")


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("url", nargs="?", help="starting URL (prompted if omitted)")
    parser.add_argument("--max-pages", type=page_limit, help="skip the menu and set the URL limit (1–200)")
    parser.add_argument("--priority", action="append", default=[], metavar="URL_OR_PATH", help="queue a priority page ahead of discovered links (repeatable)")
    parser.add_argument("--output-dir", type=Path, default=Path("output"), help="parent folder for the run (default: output)")
    args = parser.parse_args(argv)

    try:
        raw = (args.url or input("Website URL: ")).strip()
        start = normalize_url(raw if "://" in raw else f"https://{raw}")
        if not page_candidate(start):
            raise ValueError("Start from a public HTML URL without query parameters.")
        seeds = [resolve(start, value) for value in args.priority]
        crawler = Crawler(start)
        if any(not url or not crawler.in_scope(url) or not page_candidate(url) for url in seeds):
            raise ValueError("Priority URLs must be public page paths or URLs on the same site, without query parameters.")
        limit = args.max_pages or (choose_limit() if sys.stdin.isatty() else LIMITS[0])
    except (ValueError, EOFError) as error:
        parser.error(str(error) or "An input URL is required.")

    def progress(message):
        print(message, flush=True)

    started = datetime.now(timezone.utc)
    progress(f"\n[1/4] Planning the crawl for {start} (up to {limit} URLs)")
    progress("[2/4] Checking robots.txt and reading public HTML pages and internal links")
    pages, discovered, reason = crawler.crawl(start, seeds, limit, progress)
    progress("[3/4] Evaluating SEO signals and grouping related evidence")
    findings = findings_for(pages)
    counts = Counter(finding["confidence"] for finding in findings)
    html_count = len({page.final_url for page in pages if page.state == "html"})
    duplicates = sum(page.state == "html" for page in pages) - html_count
    report = {
        "schema_version": 1, "site": start, "started_utc": started.isoformat(timespec="seconds"),
        "priority_urls": seeds, "summary": {
            "limit": limit, "discovered": discovered, "considered": len(pages), "html_analyzed": html_count,
            "duplicate_destinations": duplicates, "stop_reason": reason, "states": dict(Counter(page.state for page in pages)),
            "confidence": {level: counts[level] for level in CONFIDENCE},
        },
        "findings": findings, "pages": [asdict(page) for page in pages],
    }

    progress("[4/4] Writing report.md and audit.json")
    try:
        args.output_dir.mkdir(parents=True, exist_ok=True)
        prefix = re.sub(r"[^a-z0-9.-]", "-", urlsplit(start).hostname)[:72]
        folder = Path(tempfile.mkdtemp(prefix=f"{prefix}-{started:%Y%m%d-%H%M%S}-", dir=args.output_dir))
        (folder / "report.md").write_text(markdown_report(report), encoding="utf-8")
        (folder / "audit.json").write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    except OSError as error:
        parser.exit(1, f"Could not write audit output: {error}\n")

    incomplete = sum(page.state not in {"html", "redirect_loop"} and page.status not in {404, 410} for page in pages)
    progress(f"\n{html_count} unique HTML pages analyzed; {incomplete} URLs skipped or unverified.")
    if duplicates:
        progress(f"{duplicates} URLs resolved to HTML pages already counted.")
    progress(f"{len(pages)}/{limit} URLs considered; {discovered} discovered. {reason}.")
    progress(summary_line(report) + ".")
    if findings:
        first = findings[0]
        progress(f"First evidence to review: {first['id']} {first['review']['title']} ({first['urls'][0]})")
    if not html_count:
        progress("No HTML pages were analyzed. See crawl coverage for the reason.")
    progress(f"Results: {folder.resolve()}")
    return 0 if html_count else 1


if __name__ == "__main__":
    raise SystemExit(main())
