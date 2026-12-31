# Disjoint Golomb rulers: H(9,13) <= 134 and H(2,24) = 427

This study certifies two results about disjoint Golomb rulers. A Golomb
ruler is a set of integer marks whose pairwise positive differences are
all distinct. H(I, J) is the smallest N such that the interval [1, N]
holds I pairwise disjoint J-mark Golomb rulers.

The first result is an upper bound: nine explicit disjoint 13-mark
rulers fit in [1, 134], so H(9,13) <= 134, improving the
135 upper bound in [Baoxin Xiu, Changjun Fan and Meilian Liang, *On Disjoint Golomb Rulers*, arXiv:1405.4535v1 (2014), Table II](https://arxiv.org/pdf/1405.4535v1#page=6). No global priority claim is made. The second is an exact
threshold: two explicit disjoint 24-mark rulers fit in [1, 427], and an
endpoint argument built on the established optimal 24-mark ruler span
of 425 gives H(2,24) = 427 (conditional in Lean on the published
optimality input, [distributed.net, OGR-24 completion announcement, 1 November 2004](https://blogs.distributed.net/2004/11/)). The pair is a translated optimal ruler
and its reflection, not a new search result.

The witness claims can be re-checked from the files in this directory;
the published optimality input is not re-derived. Two
independent Python oracles re-verify the raw mark lists, and a Lean
4.37.1 development proves five theorems from `Init` alone.

## Files

| File | Role |
| --- | --- |
| `witnesses.json` | Raw mark lists for both scopes, JSON form |
| `witnesses.txt` | The same raw mark lists, plain-text form |
| `oracle_a.py` | First independent oracle, reads the JSON file |
| `oracle_b.py` | Second independent oracle, reads the text file |
| `DisjointGolomb.lean` | Lean proofs, `import Init` only |
| `lakefile.lean` | Lake build configuration |
| `lean-toolchain` | Pins `leanprover/lean4:v4.37.1` |
| `FINDINGS.md` | The mathematical claims and their scope |
| `REPORT.md` | The verification evidence |
| `SHA256SUMS` | Checksums of every file in this directory |

## Reproduce the oracle checks

Run both oracles from this directory. Each prints a deterministic
report and exits 0 only if every check passes, including a built-in
tamper test that perturbs one mark and confirms rejection.

```bash
python3 -I -B oracle_a.py
python3 -I -B oracle_b.py
```

## Reproduce the Lean proofs

Copy `DisjointGolomb.lean`, `lakefile.lean`, and `lean-toolchain` into
an empty directory and build there, so that no build artifacts land in
this directory.

```bash
lake build --wfail
```

The five named results are `cert`, `bound`, `step`, `cert24`, and `exact24`.
`step` is a redundant conditional corollary of `bound`; its unused
8-ruler hypothesis is not asserted or needed by the study.
Ad hoc checks such as `#print axioms cert` can be run from any file
that imports the module. See `FINDINGS.md` for the claims and
`REPORT.md` for the evidence.
