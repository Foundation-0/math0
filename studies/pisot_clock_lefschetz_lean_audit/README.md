# Pisot clock Lefschetz rigidity: a complementary Lean audit

This study accompanies [pull request 622](https://github.com/Foundation-0/math0/pull/622)
by zero-aska, which classifies exact greedy Pisot clocks through the Lefschetz defect.
It adds a standalone Lean 4.37.1 formalisation and an independent exact-arithmetic
verifier, and it records a concrete negative answer to Section 9 Question 3 of that
study.

The classification of zero-aska survives review. The proposed plastic equality does
not. For the plastic constant b^3 = b + 1 the least saturated level at age 11 is 23,
where the signed discrepancy is 0, yet the same level at age 22 has discrepancy minus 44.

Theorem 4 then gives Delta(23) >= 44 > 0 = |E(11)|. A second collision at level 35
gives Delta(35) >= 20 > 4 = |E(12)|. So the unsigned surplus at the least saturated
modulus need not equal the absolute age defect.

## Files

- `PisotClockLefschetzRigidity.lean` proves 58 declarations using only `Init`. It covers
  split algebra, the rigidity theorem, the five-way classification under explicit
  realization hypotheses, integer matrix and gap results, and the two plastic modulus
  collisions. It has no custom axioms and no `sorry`.

- `verify_pisot_lefschetz_audit.py` is an independent exact-integer audit. It rebuilds
  the spectral rows through a prefix graph and Newton identities, enumerates the finite
  census, and checks the two plastic collisions. It uses no floating point and no bare
  assertions.

- `CERTIFICATES.json` is the pinned upstream certificate from pull request 622, copied
  byte for byte so this folder is self-contained. Its SHA-256 is
  `7026f998daba7b4a4ac2b859d2e46543f1f616df90aa6078d24466ef6a690eec`.

- `AUDIT_AND_SECTION9_COUNTEREXAMPLE.md` is the full audit: the verdict table, the
  counterexample, the direct quadratic proof, the return-grid bridge, and the
  tightenings.

- `SHA256SUMS.txt` seals every file in this folder except itself.

## Run the checks

From this directory:

```sh
lean -o PisotClockLefschetzRigidity.olean PisotClockLefschetzRigidity.lean
LEAN_PATH=. leanchecker --fresh PisotClockLefschetzRigidity
rm -f PisotClockLefschetzRigidity.olean
python3 -I -B verify_pisot_lefschetz_audit.py
python3 -I -O -B verify_pisot_lefschetz_audit.py
python3 -I -B -W error verify_pisot_lefschetz_audit.py
sha256sum -c SHA256SUMS.txt
```

The Lean build elaborates and kernel-checks the file. The fresh replay re-checks every
proof term in a new kernel environment. The verifier reads `CERTIFICATES.json` beside
itself by default; pass `--upstream-dir DIR` to read it from another checkout. The three
Python runs print byte-identical output and exit 0.

## Novelty accounting

The classification (Theorems 1 to 5), the defect formula, the growth claim and the
original seven witnesses belong to zero-aska and are credited in full.

This study contributes the two plastic collisions at levels 23 and 35, the extra census
levels, the general lower bound Delta(q) >= max |E(n)| over saturated ages, a direct
proof of the quadratic inputs, the metallic-clock return-grid invariant
g_n = gcd(U_n, U_{n-1} - 1), and the standalone Lean formalisation. No literature
priority is claimed.
