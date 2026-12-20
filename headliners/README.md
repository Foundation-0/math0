# Opting a result into the Math0 showcase

Only deliberately selected results appear here. Include the proof and one card
in the same PR, or add a card for a proof already on main:

- `headliners/theorems/<result-id>.json` → **Theorems from Math0**.
- `headliners/solves/<result-id>.json` → **Problems settled**.
  An exact family or case qualifies if the card makes clear what remains open.
  A tighter bound alone belongs in the catalogue.

Use a short, unique, lowercase hyphenated ID and this shape:

```json
{
  "title": "Exact threshold for the stated family",
  "tex": "N(k)=2k+1",
  "text": "Say exactly what is proved, with the scope and any open remainder.",
  "evidence": "Written proof and independently replayed exact checks",
  "proof": "studies/result-name/README.md",
  "problem": "https://example.org/original-problem"
}
```

Replace the sample fields with the actual result. The optional `writeup` field
names a deployed subpage such as `curvature-rigidity/`. Link to a public source,
and credit prior work and label the evidence accurately. The reviewer checks
both the mathematical claim and the wording; the build only checks the card
structure and proof link, not the mathematics or novelty.

Run `python scripts/build_site.py --no-prs` locally. The Pages PR check validates
the card without deploying it. The existing main-branch Pages build then picks
it up automatically after merge; no token, GitHub label or edit to
`site/records.json` is needed. Open PRs and study-local headliner drafts are
never ingested by the live build. Existing curated cards stay first; new cards
follow in filename order within each shelf. To remove a card, delete its JSON
file. To move it between shelves, move the file rather than copying it.
