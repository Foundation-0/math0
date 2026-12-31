# math0 website

A static GitHub Pages site for Math0. The homepage shows the headline results on one screen. The
full interactive catalogue, with every theorem and settled problem, lives at `catalog.html`. The
mathematics can be read and re-checked on GitHub. Every page links to the same four places:
Headliners (the homepage), Catalogue, Blog and Repo.

- `index.html`, `style.css`, `js/`: the page. No build step and no framework; KaTeX comes from a CDN.
- `js/plain.js` and `plain.css`: the menu button that turns the moving background off and makes the page plain
  black. The choice is saved in the reader's browser and applies on every page.
- `js/background.js`: the five shader worlds behind the pages. The canvas is drawn at the screen's own
  pixel density, up to 2 per CSS pixel. Each world starts at 1 and steps up while frames stay fast;
  the first slow stretch steps it back down and it keeps that size.
- `blog/`: built from the Markdown files in [`content/blog/`](../content/blog/) by
  `scripts/build_blog.py` (packages in `scripts/requirements-site.txt`, page layout in
  `scripts/blog_templates/`, styles in `blog/blog.css`). To publish a writeup, add a file with the
  same frontmatter as the others. `status: draft` shows a "draft" tag, `status: published` removes
  it. `INDEX.md` is an editorial note and is not published. To link another post, write its file
  name: `[text](01-name.md#heading)`. The homepage lists the first four posts.
- `js/heroes.js`, `js/heroes/`: the figures inside the posts. A post places one with a block on its own
  lines, and links it at least once in the text as `[Figure 2](#figure-2)`:

  ```
  :::figure 2 split-class where=opposite s=3
  alt: >-
    What the drawing shows, in words, for a reader who cannot see it.
  caption: >-
    One line of Markdown, with $maths$ and links.
  :::
  ```

  The number counts up from 1, the name is a file `js/heroes/NAME.js`, and each `key=value` starts one
  of its controls at that value. The build stops on a wrong number, an unknown figure or a figure the
  text never links. `node scripts/test_heroes.js` runs every figure and every control, checks the
  settings the posts use, and recomputes what the figures claim, such as edge counts and smallest
  cuts; add a check there for a new one.
- `data.json` (public page) and `repo.json` (Repo page): generated, not committed. `scripts/build_site.py` writes it from `catalog.json`,
  `packages/`, `certs/`, `studies/`, `projects/`, `dec12_engines/` and `statements_only/`, plus
  the folders that **open pull requests** add, which are tagged "in review".
- `.github/workflows/pages.yml` rebuilds and deploys on every push to `main`, every two hours (to
  pick up new or updated PRs), and on demand. A merged PR's work loses its tag at the next build,
  so the page never needs editing when PRs merge.
- Each open PR on the Blackboard shows three checkboxes and nothing more: **Math checked**,
  **Computations reproduce** and, when the PR has Lean files, **Lean proof checked**, plus a short
  status. A math PR reads "checked · held for final fixes and polish" only when someone other than
  its author has added the `held:polish` label after the latest standing change request, Math
  checked is ticked, and no current review or comment reports an open problem: a proof gap, a
  reproducibility problem, a verifier defect or a Lean problem. "Current" means each reviewer's
  latest verdict review and everything they posted after it (inline and conversation comments
  included), plus anything posted after the latest change request. The parser can stop that status but
  cannot set it; on the Repo page it suggests the label when every change request reads as polish
  only. A reported problem also clears the box it concerns. Approved PRs read "approved". Verdicts
  are counted as GitHub counts them, and the PR author's own reviews never tick a box. The boxes come from the PR's code reviews (see `repo/` below);
  review text never reaches the public page. `scripts/test_build_site_reviews.py` tests these rules
  against real review sentences from this repository and many invented ones.
- `repo/` is the **Repo** page, a working view for contributors and maintainers. It reads
  `repo.json`, which is also generated and not committed. It shows the review queue with each PR's
  next step, verdicts per reviewer and whether each saw the current head, two sentences quoted from
  one review, which the card names and links (the most recent standing review, preferring the
  current head), blocker kinds gathered from every standing change request, CI at the head commit,
  size and merge state. It also shows PRs merged in the last 14 days, people, and which folders on
  `main` have no CI job or checksum file. Its views (Queue, Merged, People, Coverage, Guide) sit
  behind hash routes, so a filtered queue can be linked (`repo/#queue?lane=author&q=lean`); the
  Guide view gives the rules. To
  override a box, add the label `verified:math`, `verified:repro` or `verified:lean` to the PR, or
  `unverified:<same>` to clear it. To show "final fixes" publicly, add `held:polish` (see above).
- `records.json` is the hand-written data file. Its `featured` list fills the homepage's §0, a
  wheel built to fit one desktop screen. It holds at most twelve results, and the builder stops on
  more. Keep it to results that settle something well known, such as an Erdős problem, a named
  conjecture or a record in a public table. Each entry has a short `name`, a `kind` (`solved`,
  `refuted`, `progress`, `record` or `theorem`), a `figure` that `js/figures.js` draws, and the text
  of its panel: `headline`, `claim` (TeX), `breakthrough`, `before`, `method`, `proof`, `links`
  and `prs`. A blank line inside a field starts a new paragraph. A new figure needs a drawing function in `js/figures.js` and its name in the
  builder's `FEATURED_FIGURES`. A pick from an open PR shows "in review" until the PR merges, and
  a pick whose PRs were all closed unmerged drops off at the next build. Each result opens at its
  own link, such as `#hl-erdos-212`.
  The `headliners` object holds two uncapped shelves, shown in the catalogue: `theorems` for
  results developed here, and `solves` for stated problems. Use a proof,
  a counterexample, or an exactly settled case (name its scope and what remains open), not a
  tighter bound, an open PR or a conjectural claim. New reviewed cards can opt in through
  [`headliners/`](../headliners/README.md); this adds them to the catalogue, not the homepage wheel.
  Each card links its research record or
  original question, and its proof or certificate. The same file
  supplies the catalogue’s **Hall of Records** (§0). It lists the
  records (previous best, new result, how it is checked, where the proof is, and a "since improved"
  note when a later result beats it), the results the tracking issue picks to show first, and the
  smaller Erdős results. Prose fields are plain text with `$...$` for inline TeX. The builder checks
  the file and stops on a missing field, a duplicate id, a link that is not https or a bad PR
  reference. `scripts/test_build_site_records.py` runs the same checks in CI. At each build it also
  looks up every PR not recorded as merged, so tags change from "in review" to "merged" on their
  own. New results and "since improved" notes are added by hand.
- `results/<slug>/` folders that an open PR adds without a `catalog.json` entry appear under Frontier
  as kind "result"; files a PR adds outside the known folders (for example a note under `docs/`) are
  listed on its Blackboard entry.

New entries need no page changes when they land in one of those folders. Unproved statements
(`statements_only/`, each ending in `:= sorry`) are shown as open targets and never counted as theorems.

## Preview locally

```sh
python scripts/build_site.py            # reads open PRs through the GitHub API (GITHUB_TOKEN optional)
python scripts/build_site.py --no-prs   # offline: the checked-out tree only
pip install -r scripts/requirements-site.txt && python scripts/build_blog.py   # the blog pages
python -m http.server -d site 8000      # then open http://localhost:8000 and /repo/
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
