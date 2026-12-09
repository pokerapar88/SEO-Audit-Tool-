import contextlib
import gzip
import io
import json
import subprocess
import sys
import tempfile
import threading
import unittest
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from unittest.mock import patch

import audit


SCRIPT = Path(__file__).with_name("audit.py")


def html(body="", title="Test page", extra=None):
    head = f"<title>{title}</title>" if title is not None else ""
    return 200, {"Content-Type": "text/html; charset=utf-8", **(extra or {})}, f"{head}{body}"


@contextlib.contextmanager
def site(pages):
    requests = []

    class Handler(BaseHTTPRequestHandler):
        def do_GET(self):
            requests.append(self.path)
            code, headers, body = pages.get(self.path, (404, {}, "Not found"))
            self.send_response(code)
            for name, value in headers.items():
                self.send_header(name, value)
            self.end_headers()
            self.wfile.write(body.encode("utf-8") if isinstance(body, str) else body)

        def log_message(self, *_):
            pass

    with ThreadingHTTPServer(("127.0.0.1", 0), Handler) as server:
        worker = threading.Thread(target=server.serve_forever, kwargs={"poll_interval": 0.01}, daemon=True)
        worker.start()
        try:
            yield f"http://127.0.0.1:{server.server_port}/", requests
        finally:
            server.shutdown()
            worker.join()


class AuditTests(unittest.TestCase):
    def test_crawl_groups_shared_broken_destination_and_reports_signals(self):
        fixtures = {
            "/": html('<a href="/bad">Apply</a><a href="/contact">Contact</a><a href="/hidden">Hidden</a>'
                      '<a href="/canonical">Canonical</a><a href="/untitled">Untitled</a>', "Home"),
            "/contact": html('<a href="/broken-alias">Admissions</a>', "Contact"),
            "/hidden": html('<meta name="robots" content="noindex,follow">', "Hidden"),
            "/canonical": html('<link rel="canonical" href="/contact">', "Contact"),
            "/untitled": html(title=None),
            "/broken-alias": (301, {"Location": "/bad"}, ""),
        }
        with site(fixtures) as (url, _):
            pages, count, reason = audit.Crawler(url).crawl(url, [], 20, lambda _: None)
        self.assertEqual(count, 7)
        self.assertEqual(reason, "Discovered queue exhausted")
        findings = audit.findings_for(pages)
        self.assertEqual(len(findings), 5)
        broken = findings[0]
        self.assertEqual(broken["rule"], "broken_destination")
        self.assertEqual(set(broken["urls"]), {url + "bad", url, url + "contact"})
        self.assertEqual({item["rule"] for item in findings}, {
            "broken_destination", "noindex", "alternate_canonical", "missing_title", "call_link_review",
        })

    def test_robots_rules_support_precedence_wildcards_and_agent_groups(self):
        policy = audit.parse_robots("""User-agent: Other
Disallow:
User-agent: *
Disallow: /blocked
Allow: /blocked/help
Disallow: /*.pdf$
Disallow: /caf%C3%A9
Disallow: /private
""")
        origin = "https://example.test"
        for path in ("/blocked", "/a/b.pdf", "/café", "/%70rivate"):
            self.assertFalse(policy.permits(origin + path), path)
        for path in ("/blocked/help", "/guide.pdf/more", "/public"):
            self.assertTrue(policy.permits(origin + path), path)
        specific = audit.parse_robots("User-agent: *\nDisallow: /all\nUser-agent: SiteEvidenceAudit\nAllow: /all\n")
        self.assertTrue(specific.permits(origin + "/all"))

    def test_crawl_never_requests_disallowed_links_or_external_redirect(self):
        with site({}) as (external, external_requests):
            with site({
                "/robots.txt": (200, {"Content-Type": "text/plain"}, "User-agent: *\nDisallow: /locked\n"),
                "/": html(f'<a href="/locked">Locked</a><a href="/jump">Jump</a>'
                          f'<a href="{external}">External</a><a href="/url?x=y">Query</a>'
                          '<a href="/unsubscribe">Action</a><a href="tel:12345">Call</a>'),
                "/jump": (302, {"Location": external}, ""),
            }) as (url, requests):
                pages, _, _ = audit.Crawler(url).crawl(url, [], 20, lambda _: None)
        self.assertEqual(requests, ["/robots.txt", "/", "/jump"])
        self.assertEqual(external_requests, [])
        self.assertEqual(pages[0].call_links, 1)
        self.assertEqual({page.state for page in pages}, {"html", "robots", "redirect_unchecked"})

    def test_explicit_priority_and_url_limit(self):
        with site({
            "/": html('<a href="/news">News</a><a href="/contact">Contact</a>'),
            "/chosen": html(title="Chosen"),
        }) as (url, requests):
            _, discovered, reason = audit.Crawler(url).crawl(url, [url + "chosen"], 2, lambda _: None)
        self.assertEqual(requests, ["/robots.txt", "/", "/chosen"])
        self.assertEqual(discovered, 4)
        self.assertEqual(reason, "URL limit reached")

    def test_priority_link_uses_its_text_and_records_its_html_section(self):
        with site({
            "/": html('<main><a href="/first">News</a></main><nav>'
                      '<a href="/z"><span>Book</span> <strong>Admissions</strong></a>'
                      '<a href="/x" aria-label="Insurance details"><svg></svg></a></nav>'
                      '<footer><a href="/z"><img alt="Visit us"></a></footer>', "Home"),
            "/z": html(title="Priority"),
        }) as (url, requests):
            pages, _, _ = audit.Crawler(url).crawl(url, [], 2, lambda _: None)
        self.assertEqual(requests, ["/robots.txt", "/", "/z"])
        self.assertEqual(pages[0].link_context, [
            {"url": url + "first", "text": "News", "section": "main"},
            {"url": url + "z", "text": "Book Admissions", "section": "nav"},
            {"url": url + "x", "text": "Insurance details", "section": "nav"},
            {"url": url + "z", "text": "Visit us", "section": "footer"},
        ])

    def test_sitemap_discovery_respects_page_budget_and_explicit_priority(self):
        with site({
            "/": html('<a href="/news">News</a>', "Home"),
            "/chosen": html(title="Chosen"),
            "/treatment-archive": html(title="Treatment archive"),
        }) as (url, requests):
            sitemap = audit.SitemapSample(sources={url + "unrelated": {url + "map.xml"},
                                                   url + "treatment-archive": {url + "map.xml"}})
            pages, _, reason = audit.Crawler(url).crawl(url, [url + "chosen"], 3, lambda _: None, sitemap)
        self.assertEqual(requests, ["/robots.txt", "/", "/chosen", "/treatment-archive"])
        self.assertEqual(len(pages), 3)
        self.assertEqual(reason, "URL limit reached")

    def test_sitemap_retries_unreachable_http_address_over_https(self):
        home = "https://example.test/"
        advertised, secure = "http://example.test/sitemap.xml", home + "sitemap.xml"
        crawler = audit.Crawler(home)
        with patch.object(crawler, "robots", return_value=audit.RobotsPolicy(sitemaps=[advertised])), patch.object(
            crawler, "read_sitemap", side_effect=[
                ({"requested_url": advertised, "final_url": advertised, "status": None,
                  "result": "Sitemap could not be read (timed out)"}, []),
                ({"requested_url": secure, "final_url": secure, "status": 200,
                  "result": "Sitemap read"}, [home + "contact"]),
            ],
        ) as read:
            sample = crawler.discover_sitemap(home)
        self.assertEqual([call.args[0] for call in read.call_args_list], [advertised, secure])
        self.assertEqual(sample.sources, {home + "contact": {secure}})
        self.assertEqual(sample.documents[0]["requested_url"], advertised)
        self.assertTrue(sample.documents[0]["retried_over_https"])

    def test_rate_limit_retains_partial_audit(self):
        with site({
            "/": html('<a href="/admissions">First</a><a href="/news">Second</a>'),
            "/admissions": (429, {}, "Slow down"),
        }) as (url, requests):
            pages, _, reason = audit.Crawler(url).crawl(url, [], 20, lambda _: None)
        self.assertEqual(requests, ["/robots.txt", "/", "/admissions"])
        self.assertEqual(len(pages), 2)
        self.assertEqual(reason, "Server rate limit (HTTP 429)")
        self.assertEqual(audit.findings_for(pages), [])

    def test_redirect_loop_is_flagged_and_linked_duplicate_title_is_grouped(self):
        with site({
            "/": html('<a href="/loop">Loop</a><a href="/duplicate">Duplicate</a>', "Repeated"),
            "/duplicate": html(title="repeated"),
            "/loop": (302, {"Location": "/loop"}, ""),
        }) as (url, _):
            pages, _, _ = audit.Crawler(url).crawl(url, [], 20, lambda _: None)
        self.assertEqual([item["rule"] for item in audit.findings_for(pages)], ["redirect_loop", "duplicate_title"])

    def test_redirected_internal_link_changes_path_and_ignores_trailing_slash(self):
        with site({
            "/": html('<a href="/location/city">City</a><a href="/admissions">Admissions</a>', "Home"),
            "/location/city": (301, {"Location": "/locations/"}, ""),
            "/locations/": html(title="Locations"),
            "/admissions": (301, {"Location": "/admissions/"}, ""),
            "/admissions/": html('<a href="tel:12345">Call</a>', "Admissions"),
        }) as (url, _):
            pages, _, _ = audit.Crawler(url).crawl(url, [], 20, lambda _: None)
        finding, = audit.findings_for(pages)
        self.assertEqual(finding["rule"], "redirected_link")
        self.assertEqual(finding["urls"], [url + "location/city", url + "locations/", url])

    def test_cli_redirect_report_separates_link_destination_and_source_pages(self):
        with tempfile.TemporaryDirectory() as directory:
            with site({
                "/": html('<a href="/location/city">City</a><a href="/program">Program</a>', "Home"),
                "/program": html('<a href="/location/city">City</a>', "Program"),
                "/location/city": (301, {"Location": "/regional/"}, ""),
                "/regional/": (302, {"Location": "/locations/"}, ""),
                "/locations/": html(title="Locations"),
            }) as (url, _):
                process = subprocess.run([sys.executable, str(SCRIPT), url, "--max-pages", "20",
                                          "--output-dir", directory], capture_output=True, text=True, timeout=10,
                                         )
            self.assertEqual(process.returncode, 0, process.stderr)
            report_path, = Path(directory).glob("*/audit.json")
            finding, = json.loads(report_path.read_text(encoding="utf-8"))["findings"]
            redirect = finding["redirect"]
            self.assertEqual(redirect["linked_url"], url + "location/city")
            self.assertEqual(redirect["final_url"], url + "locations/")
            self.assertEqual(redirect["source_pages"], [url, url + "program"])
            self.assertEqual(redirect["final_status"], 200)
            report = report_path.with_name("report.md").read_text(encoding="utf-8")
            self.assertIn(f"**Linked URL** {url}location/city", report)
            self.assertIn(f"**Final destination** {url}locations/", report)
            self.assertIn("**HTTP status sequence** 301 → 302 → 200", report)
            self.assertIn(f"**Pages containing the link in this crawl**\n  - {url}\n  - {url}program", report)
            self.assertIn("**What to verify**", report)

    def test_header_noindex_has_correct_crawler_scope(self):
        self.assertFalse(audit.noindex_directives(["otherbot: noindex, nofollow"], []))
        self.assertTrue(audit.noindex_directives(["otherbot: noindex, googlebot: noindex"], []))
        self.assertTrue(audit.noindex_directives(["noindex"], []))

    def test_every_finding_has_an_explanation_evidence_and_manual_check(self):
        origin = "https://example.test/"

        def page(path, **details):
            return audit.Page(origin + path, origin + details.pop("destination", path), **details)

        def hop(status, start, destination):
            return {"status": status, "from": origin + start, "to": origin + destination}

        pages = [
            page("", state="html", status=200, title="Same title", links=[origin + "missing", origin + "old"]),
            page("missing", state="http_error", status=404),
            page("old", destination="new", state="html", status=200, title="New",
                 redirects=[hop(301, "old", "new")]),
            page("old-program", destination="program", state="html", status=200, title="Program",
                 redirects=[hop(301, "old-program", "program")]),
            page("loop", state="redirect_loop", status=302, redirects=[hop(302, "loop", "loop")]),
            page("outage", state="http_error", status=503),
            page("hidden", state="html", status=200, title="Hidden", noindex=["meta robots: noindex"]),
            page("alternative", state="html", status=200, canonicals=[origin + "new"]),
            page("untitled", state="html", status=200),
            page("similar", state="html", status=200, title="Same title"),
            page("contact", state="html", status=200, title="Contact"),
        ]
        findings = audit.findings_for(pages, {origin + "old-program": {origin + "sitemap.xml"}})
        self.assertEqual({finding["rule"] for finding in findings}, set(audit.REVIEW_GUIDE))
        report = audit.markdown_report({
            "site": origin, "started_utc": "example run", "findings": findings,
            "pages": [audit.asdict(p) for p in pages], "summary": {
                "confidence": {level: 0 for level in audit.CONFIDENCE},
                "discovered": len(pages), "considered": len(pages), "limit": 20, "html_analyzed": 6,
                "duplicate_destinations": 0, "stop_reason": "Discovered queue exhausted",
            },
        })
        for finding in findings:
            with self.subTest(rule=finding["rule"]):
                review = finding["review"]
                section = report.split(f"### {finding['id']} · ", 1)[1].split("\n##", 1)[0]
                self.assertTrue(section.startswith(review["title"]))
                for label in ("What happened", "Why it might matter", "What to verify", "What to do next"):
                    self.assertIn(f"**{label}**", section)
                self.assertIn(finding["urls"][0], section)
        self.assertIn(f"**Unavailable address** {origin}missing", report)
        self.assertIn(f"**Preferred addresses declared in the HTML**\n  - {origin}new", report)
        self.assertIn("**Title shared by these pages**\n  - Same title", report)
        self.assertIn(f"HTTP 302 · {origin}loop → {origin}loop", report)
        self.assertIn("Page read successfully", report)

    def test_cli_cross_checks_declared_sitemap_and_groups_shared_evidence(self):
        with tempfile.TemporaryDirectory() as directory, site({}) as (external, external_requests):
            fixtures = {
                "/": html('<main><a href="/old">Austin Outpatient</a><a href="/lost">Get Help</a></main>', "Home"),
                "/old": (301, {"Location": "/locations/"}, ""),
                "/locations/": html(title="Locations"),
                "/archive/": (301, {"Location": "/locations/"}, ""),
                "/alternative": html('<link rel="canonical" href="/locations/">', "Alternative"),
                "/hidden": html('<meta name="robots" content="noindex">', "Hidden"),
            }
            with site(fixtures) as (url, requests):
                fixtures["/robots.txt"] = (200, {}, f"User-agent: *\nSitemap: {url}index.xml\n")
                fixtures["/index.xml"] = (200, {}, '<sitemapindex xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">'
                                           f'<sitemap><loc>{url}pages.xml.gz</loc></sitemap>'
                                           f'<sitemap><loc>{external}sitemap.xml</loc></sitemap></sitemapindex>')
                entries = "".join(f"<url><loc>{url}{path}</loc></url>"
                                  for path in ("old", "lost", "archive/", "alternative", "hidden"))
                xml = f'<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">{entries}</urlset>'
                fixtures["/pages.xml.gz"] = (200, {}, gzip.compress(xml.encode()))
                process = subprocess.run([sys.executable, str(SCRIPT), url, "--max-pages", "20",
                                          "--output-dir", directory], capture_output=True, text=True, timeout=12)
            self.assertEqual(process.returncode, 0, process.stderr)
            self.assertEqual(external_requests, [])
            self.assertNotIn("/sitemap.xml", requests)
            report_path, = Path(directory).glob("*/audit.json")
            report = json.loads(report_path.read_text())
            self.assertEqual(report["sitemap"]["urls_considered"], 5)
            self.assertEqual([doc["result"] for doc in report["sitemap"]["documents"]],
                             ["Sitemap index read", "Sitemap read"])
            findings = {finding["rule"]: finding for finding in report["findings"]}
            self.assertEqual(len(findings), len(report["findings"]))
            self.assertEqual(set(findings), {"redirected_link", "sitemap_redirect", "broken_destination",
                                             "alternate_canonical", "noindex"})
            redirect = findings["redirected_link"]
            self.assertEqual(redirect["link_examples"], [{"linked_url": url + "old", "source_page": url,
                                                           "text": "Austin Outpatient", "section": "main"}])
            self.assertEqual(redirect["redirect"]["final_url"], url + "locations/")
            for rule, path in {"redirected_link": "old", "sitemap_redirect": "archive/", "broken_destination": "lost",
                               "alternate_canonical": "alternative", "noindex": "hidden"}.items():
                self.assertEqual(findings[rule]["sitemap_entries"], [{"url": url + path, "sitemaps": [url + "pages.xml.gz"]}])
            markdown = report_path.with_name("report.md").read_text(encoding="utf-8")
            self.assertIn(f"“Austin Outpatient” on {url} (main) → {url}old", markdown)
            self.assertIn(f"{url}old listed in {url}pages.xml.gz", markdown)
            self.assertIn("## Sitemap coverage", markdown)

    def test_menu_retries_and_accepts_all_presets(self):
        for answer, expected in [("", 20), ("2", 50), ("3", 100), ("4", 200)]:
            with patch("builtins.input", side_effect=["9", answer]), contextlib.redirect_stdout(io.StringIO()) as output:
                self.assertEqual(audit.choose_limit(), expected)
                self.assertIn("Choose 1, 2, 3, or 4.", output.getvalue())

    def test_cli_success_writes_two_reports_and_summarizes_counts(self):
        with tempfile.TemporaryDirectory() as directory:
            with site({"/": html('<a href="/bad">Apply</a>', "Home")}) as (url, _):
                process = subprocess.run([sys.executable, str(SCRIPT), url, "--max-pages", "20",
                                          "--output-dir", directory], capture_output=True, text=True, timeout=10)
            self.assertEqual(process.returncode, 0, process.stderr)
            self.assertIn("1 finding (1 high, 0 medium, 0 low confidence)", process.stdout)
            report_path, = Path(directory).glob("*/audit.json")
            report = json.loads(report_path.read_text(encoding="utf-8"))
            self.assertEqual(report["summary"]["html_analyzed"], 1)
            self.assertEqual(report["summary"]["considered"], 2)
            self.assertEqual(report["findings"][0]["summary"], "Internal link resolves to HTTP 404")
            markdown = report_path.with_name("report.md").read_text(encoding="utf-8")
            self.assertIn("**HTTP status** 404", markdown)
            self.assertIn("**Pages containing the link in this crawl**", markdown)

    def test_cli_unavailable_robots_outputs_partial_report_and_fails(self):
        with tempfile.TemporaryDirectory() as directory:
            with site({"/robots.txt": (503, {}, "Unavailable")}) as (url, requests):
                process = subprocess.run([sys.executable, str(SCRIPT), url, "--max-pages", "20",
                                          "--output-dir", directory], capture_output=True, text=True, timeout=10)
            self.assertEqual(process.returncode, 1)
            self.assertEqual(requests, ["/robots.txt"])
            self.assertIn("No HTML pages were analyzed", process.stdout)
            report_path, = Path(directory).glob("*/audit.json")
            report = json.loads(report_path.read_text(encoding="utf-8"))
            self.assertEqual(report["pages"][0]["detail"], "robots.txt returned HTTP 503")


if __name__ == "__main__":
    unittest.main()
