# Reading the rational abc proof

An independent reading of the rational abc proof in the
[Alpöge–Anonymous–Claude Lean proofs](https://math.mit.edu/~drew/alpoge-anon-claude/),
as presented in the reading edition
[`1337isnot1337/alpoge-lean-deobfuscated`](https://github.com/1337isnot1337/alpoge-lean-deobfuscated).

- **Source read:** the standalone `RationalAbc` library, 828 Lean modules
  (about 7.4 MB of source), plus `README.md`, `RATIONAL_ABC.md`,
  `RATIONAL_ABC_NOTES.md`, `RationalAbc/Elimination.md` and `Edition/README.md`,
  in a single full pass.
- **Status:** reading only. No Lean is compiled or replayed here, and no
  statement in the upstream repository is changed. It is written to be
  shared back upstream as a draft pull request.
- **Files:** [`COMMENTARY.md`](COMMENTARY.md), the reading itself;
  [`CONVERGENCES.md`](CONVERGENCES.md), a draft list of what math0 could
  borrow from the proof; [`PROPOSAL_SNF.md`](PROPOSAL_SNF.md), a draft
  theorem candidate; and [`snf_probe.py`](snf_probe.py), the numerical
  probe that proposal quotes. The last three are proposals, not readings.
  [`counts.sh`](counts.sh) re-derives the math0-side counts quoted in
  `CONVERGENCES.md`, at the commit they are quoted for.

## Summary

The rational abc proof in this edition is a single cutoff family serving
two theorems. For every `j ≥ 2` the proof produces one number `B_j` with
`B_j ≤ T₂(12j + 65)`, and above it both `(1 − 1/j) log c < log rad` and a
triple-log gap bound hold. The commentary follows that architecture in
order: the arithmetic skeleton, the Witt-coordinate p-typical derivative
and its Frobenius shift, the elimination chain, the weighted dimension
argument behind the auxiliary polynomial, the two membership stages,
prime selection with the uniform local estimate, the CAT(0) lift geometry,
where each large constant comes from, exactly what is proved versus what
remains a named hypothesis, ideas worth reusing, and what to read first.

The counts quoted there (2,511 modules in the rational abc import tree;
44,128 reading modules, matching the 44,128 files under `Edition/`; 297
recorded name equalities; 4,032 name-evidence comparisons; 56 entry points
for 41 statements) were checked against the upstream repository's own data
files and can be re-derived with `wc -l` on its TSVs.

## Provenance

The proofs are by Levent Alpöge, Anonymous and Claude; the reading edition
is prepared by GPT Astra and Cinna Davis with the community. This
commentary is an independent reading, not the authors' account of their
own proof. For mathematical claims, cite the original release and the
verification records at
[math.mit.edu/~drew/alpoge-anon-claude/](https://math.mit.edu/~drew/alpoge-anon-claude/).
