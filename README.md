# SEO-Audit-Tool-

A reusable Python CLI for auditing public websites, with configurable crawl limits and Markdown and JSON reports that document SEO findings by URL.

This command-line tool collects SEO evidence from a bounded sample of public pages. Built with OpenAI Codex. Use the report to verify findings and prioritize the barriers most likely to affect calls and admissions.

## Run on Windows

1. Install Python 3.10 or later and extract the ZIP. In File Explorer, open the folder that directly contains `audit.py`. In the assessment ZIP, that folder is named `elev8-seo-audit`.
2. Click File Explorer’s address bar, type `powershell`, and press Enter. PowerShell opens in that folder.

If PowerShell is already open, copy the folder path from File Explorer and use it in place of this example. Keep the quotes around the path.

```powershell
Set-Location -LiteralPath 'C:\Users\YourName\Downloads\Elev8_SEO_Audit_Workflow\elev8-seo-audit'
```

Check that `audit.py` is in the current folder, then start the script.

```powershell
Get-Item .\audit.py
py --version
py .\audit.py
```

If `py` is unavailable, try `python --version` and `python .\audit.py`. When the script starts, enter the public website URL and select a crawl limit. Press Enter for the default of 20.

Use `--max-pages` to repeat a run without the menu. Each `--priority` value places a known page in the queue before links the crawler discovers.

```powershell
py .\audit.py 'https://www.lastresortrecovery.com/' --max-pages 20 --priority /levels-of-care/iop/ --priority /levels-of-care/inpatient/ --priority /locations/ --priority /admissions/insurance-options/ --priority /admissions/
```

To demonstrate the interactive menu with the same priority pages, remove `--max-pages 20`. To check that the workflow runs on a second site, change the URL and choose priority paths for that site.

```powershell
py .\audit.py 'https://forahealth.org/' --max-pages 20 --priority /adults-get-started/ --priority /outpatient/
```

Each run shows four progress stages followed by coverage and finding counts by confidence. Open the path printed after `Results` for `report.md` and `audit.json`. Under `output`, each run gets its own directory. A crawl with no analyzed HTML still writes those files and returns exit code 1. Check coverage for the reason.

## What the script checks

- HTTP responses and redirects, including grouped links to the same broken destination. Reports show the link text, source page, destination, and HTML section when available.
- A sitemap cross-check for sampled addresses that fail, redirect, contain `noindex`, or declare a different preferred address.
- Robots meta tags, `X-Robots-Tag`, declared canonicals, and missing or shared titles in the returned HTML.
- The presence of `tel:` links in returned HTML on contact and admissions paths. Treat an absent link as a candidate for mobile review.

The limit applies to URLs considered from the queue, including failed or disallowed pages. Redirects may add HTTP requests. The crawler uses sequential reads and respects crawl exclusions, the site's `robots.txt`, and in-scope redirects. The crawl starts with the initial URL and any `--priority` pages. It uses link text and URL paths to recognize destinations such as treatments, locations, and admissions. The script reads up to eight same-site sitemap documents, including sitemap indexes and compressed XML, and adds a small selection of listed addresses within the same page budget. The report shows how many listed addresses were checked. JavaScript-rendered content, off-site links, query URLs, and actual Google indexing require separate checks. Verify GEO by observing the public answer surfaces. Use Semrush as optional context for search demand. Runtime requires Python and network access to the target site.

## Review the output

1. **Shortlist.** Read the coverage table and pick candidates on treatment, location, insurance, and admissions pages. Use each finding's ID, original URL, and reported evidence.
2. **Reproduce.** Open the page in a browser and record what you observe. Verify enough candidates to support all five findings in the memo.

| Finding | Manual check |
| --- | --- |
| Broken link | Open the source page, locate the link, and follow it if it is a normal page link. In Chrome DevTools **Network → Headers**, check the final URL and HTTP status of the document request. |
| Sitemap entry | Check the listed address, its HTTP result, and any declared preferred address. If a page permanently moved, confirm the replacement is the preferred page before changing the sitemap. |
| Indexability signal | Inspect the document response for `X-Robots-Tag`, a robots meta tag, or the declared canonical. Record the actual directive and determine whether the page is intended to appear in search. Actual index status can be checked with Search Console access. |
| Content or call link | Check the rendered mobile view. Inspect a call link in **Elements** without activating it. If the button appears after rendering, correct the raw-HTML finding. |
| AI answers | Record the exact service-and-location query, platform, date, location if known, and relevant citations or answer text. Record whether an answer appeared at all. Verify its claims against the site's public pages. |

Use public information only. Leave forms, call links, chats, and contact actions untouched. See [Chrome DevTools Network](https://developer.chrome.com/docs/devtools/network/) and [Google Search Central on `noindex`](https://developers.google.com/search/docs/crawling-indexing/block-indexing).

3. **Save your review.** Create `manual-review.md` beside the run's reports. Keep one row per finding, including the date and time zone. Use **Confirmed**, **Corrected**, **Dismissed**, or **Inconclusive**. Give a manual GEO observation an ID such as `GEO-01`. Add screenshots under `evidence/` as needed.

| ID | URL or exact query | Method | Observed evidence | Status | Likely effect and first validation | Evidence file |
| --- | --- | --- | --- | --- | --- | --- |
| F-004 *(illustrative)* | `https://center.example/treatment` | Chrome mobile viewport and Network | The Admissions link opened `/start`, which returned HTTP 404 | Confirmed | Interrupts the path to admissions. Check organic clicks and attributable call outcomes for the affected page. | `evidence/F-004.png` |

If using Semrush, capture the database, retrieval date, query, ranking URL, and metric. Label estimated volume and traffic as such. Rank the findings by likely effect on inquiries and admissions. Actual call counts, qualified inquiries, and admissions require the facility's measurement data.

4. **Draft the memo.** Give the AI reviewer `audit.json`, `manual-review.md`, and the instructions in [review_prompt.md](review_prompt.md). Check its proposed ranking and evidence. In the recording, show one finding moving from the terminal to the browser and into the review log. Explain your first measurement check and any real correction you made to the AI's work.

## Verify the workflow

```powershell
py -m unittest -v
```

The tests run a local HTTP fixture, including successful runs and incomplete crawls. No third-party Python packages or service credentials are required.
