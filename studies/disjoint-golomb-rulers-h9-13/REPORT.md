# Verification report

## Oracle checks

Two independent oracles, `oracle_a.py` and `oracle_b.py`, share no
code. The first reads `witnesses.json`, the second reads
`witnesses.txt`. Both use only the Python standard library, integer
arithmetic, no float literals, and no assert statements.

Each oracle was run under three flag sets: `-I -B`, `-I -O -B`, and
`-I -B -W error`. All six runs exited 0 with empty stderr, and the
three runs of each oracle produced byte-identical stdout.

Both oracles re-verify from the raw marks: strict increase, range,
78 or 276 distinct positive differences, 91 or 300 distinct pair sums
including doubles, pairwise disjointness, union sizes 117 and 48, and
17 unused positions in [1, 134]. Both also check the endpoint
implication chain for the 24-mark scope.

## Tamper rejection

Each oracle carries a built-in self-test that perturbs one mark in R1
(15 to 18) and one mark in B (11 to 23). Both perturbed copies are
rejected. External runs on tampered witness files also exited 1 with a
clean rejection list and no traceback.

## Lean checks

`DisjointGolomb.lean` imports `Init` only. It defines `IsGolomb`,
`Packing`, and `LeastScope` and proves five theorems: `cert`, `bound`,
`step`, `cert24`, and `exact24`. The certificates `cert` and `cert24`
are proved by kernel reduction. `exact24` takes the established
span-425 exclusion as an explicit hypothesis and proves the endpoint
lemma inside Lean.

`lake build --wfail` exited 0 with no warnings. `#print axioms` on all
five theorems reports only `propext`, `Classical.choice`, and
`Quot.sound`. A separate kernel re-check of the built module also
exited 0.

## Scope of the claims

H(9,13) <= 134 and H(2,24) <= 427 rest only on the witnessed mark
lists. The lower bound 131 for H(9,13) and the value H(8,13) = 128 are
previously reported results, not re-derived here. H(2,24) = 427 rests
on the established optimal 24-mark span of 425, taken as an explicit
input. Exact optimality at 134 remains open.
