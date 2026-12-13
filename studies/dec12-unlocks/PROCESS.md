# How this exploration was done

Written so the next session can repeat or extend it without paying again.

## Method

1. **Read the sources first.** PR #97 metadata and five statement files by
   hand; the OpenAI history page through a web fetch. The fetch tool
   paraphrases, so exact theorem text was taken from quotations already in
   `dec12_engines/*/README.md`, which link to line ranges in the preprints.
2. **Fan out five readers in parallel**, one prompt each, all read-only:
   the 41 statement files; math0 `main`; math0 open PRs; continuum with
   aletheia; the five history, physics and astronomy repositories. Each was
   given the full list of claims, a keyword list, a required rating scale
   (direct, plausible, tenuous) and an instruction to list what it searched
   and found empty. Their reports are in `surveys/`.
3. **Build small tools while the readers ran**, chosen so that each answers
   one question the map needs: do the ERH bounds bite (`erh/`), does abc say
   anything about commas (`commas/`), how big are the constants (`sizes/`).
4. **Check every reader claim that the report relies on.** Two were wrong or
   overstated and are corrected in the README (the weight-13 multiple-zeta
   test; one reader also misquoted which constant belongs to which abc file).

## Cost

About 200,000 tokens per reader, five readers, three to twelve minutes each.
The statement catalogue was the slowest (7,400 lines of Lean). The three
tools run in under a minute in total.

## What worked

- **Asking readers for negative results.** The "no connection found" lists
  are the larger part of the value: about 90 pull requests need not be
  searched again for these topics.
- **Open PRs can be read without checking anything out:**
  `gh api repos/OWNER/REPO/pulls/N/files?per_page=100` for the file list,
  then `git fetch origin <head-ref>` and `git show FETCH_HEAD:<path>`.
  `gh pr` subcommands are refused in cloud sessions; `gh api` works.
- **Reducing a group-generation bound to power-residue tests.** The integers
  up to k generate (ℤ/pℤ)* exactly when, for each prime q dividing p − 1, one
  of them is not a q-th power residue. That needs a few modular powers per
  prime in place of a discrete-logarithm table, and takes Bach's bound to
  3·10^6 in seconds of pure Python.
- **Sizing constants by exact storey counts** (`sizes/sizes.py`) instead of
  floating-point logarithms, which overflow at the first exponential.

## Pitfalls

- A strong pseudoprime to prime bases 2 and 7 need not be one to base 14.
  ψ₁₂ has least witness 14 and ψ₁₃ has least witness 22, both composite.
  Tests that assume the least witness is prime fail.
- Python refuses to print integers above 4,300 digits by default. Use
  `bit_length()` for sizes.
- The ERH bounds are **worse** than the unconditional ones on small inputs.
  Compare before adopting: crossovers are in the README.
- A shared keyword is not a link. "Roth", "torsion", "Mordell", "Apéry",
  "retraction" and "elliptic" all produced homonyms in the surveys.
- Lean was not available here with Mathlib, so no statement was compiled.
  Everything said about the 41 files is a reading of the source.

## Not done

- No statement compiled; no proof seen.
- The OpenAI manuscripts were not read beyond their abstracts and the
  passages already quoted in `dec12_engines`.
- The Baker-type exponent for |2^p − 3^q| was not looked up.
- integer-mult Open Question 1 was not worked.
- Nothing was changed in any other repository or pull request.
