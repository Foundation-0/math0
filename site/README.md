# math0 website

A static GitHub Pages site that shows off what is in this repository. The mathematics is read and
re-checked on GitHub; this page is for fun.

- `index.html`, `style.css`, `js/`: the page. No build step and no framework; KaTeX comes from a CDN.
- `data.json`: generated, not committed. `scripts/build_site.py` writes it from `catalog.json`,
  `packages/`, `certs/`, `studies/`, `projects/`, `dec12_engines/` and `statements_only/`, plus
  the folders that **open pull requests** add, which are tagged "in review".
- `.github/workflows/pages.yml` rebuilds and deploys on every push to `main`, every two hours (to
  pick up new or updated PRs), and on demand. A merged PR's work loses its tag at the next build,
  so the page never needs editing when PRs merge.

New entries need no page changes when they land in one of those folders. Unproved statements
(`statements_only/`, each ending in `:= sorry`) are shown as open targets and never counted as theorems.

## Preview locally

```sh
python scripts/build_site.py            # reads open PRs through the GitHub API (GITHUB_TOKEN optional)
python scripts/build_site.py --no-prs   # offline: the checked-out tree only
python -m http.server -d site 8000      # then open http://localhost:8000
```

## Link previews

`index.html` carries Open Graph and Twitter card tags pointing at `og.jpg` (1200 × 630) and
`apple-touch-icon.png` (180 × 180). Both are rendered from `og/card.html`, which reuses the
page's own shader and 600-cell code, and show no counts, so they do not go stale. To re-render:

```sh
python -m http.server -d site 8765 &
node scripts/render_previews.js      # needs Playwright with Chromium
```

The preview tags use absolute URLs on `https://foundation-0.github.io/math0/`; update them if the
site moves to a custom domain.
