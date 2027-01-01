# Certified folded-seam record for three-term progression-free sets

This bundle certifies a new record lower bound for r_3(N), the largest size of a
subset of {1, ..., N} containing no three-term arithmetic progression. The
certified constant is C < 2.50326998790 in r_3(N) >= N 2^-(C+o(1)) sqrt(log_2 N).

It is achieved with restricted intercept H = 17/60 and per-coordinate rate rho in
[0.5810382, 0.5810384]. A companion recursion with H = 0.2821 certifies rho in
[0.5810360, 0.5810363]. Everything is verified with exact integer and fraction
arithmetic; no floating point is used anywhere.

## What is proven

| Restricted intercept H | Lower witness | Upper witness |
|---|---|---|
| 0.2821 | 0.5810360 | 0.5810363 |
| 17/60 | 0.5810382 | 0.5810384 |

The bound C = sqrt(8 log_2(10^7/5810382)) < 2.50326998790 follows from the
H = 17/60 row. A universal ceiling of 0.5810363 is refuted, because H = 17/60
admits the lower witness 0.5810382 while C(0.5810363) lies in
(2.50327752623, 2.50327752624). Full proofs and tables are in MANUSCRIPT.md.

## Files

| File | Role |
|---|---|
| README.md | this file |
| MANUSCRIPT.md | complete proofs and tables |
| CERTIFICATES.json | exact rational and integer certificates |
| verify_folded_seam_250327.py | exact verifier, integers and Fractions only |
| independent_oracle.py | independent re-verification, no shared code |
| mutate_folded_seam_250327.py | paired semantic mutation suite |
| verify_bundle.py | bundle checker for all gates |
| BUNDLE_RECEIPT.json | recorded gate results |
| SHA256SUMS.txt | manifest covering the other eight files |

## How to verify

```sh
python3 -I -B verify_folded_seam_250327.py
python3 -I -B independent_oracle.py
python3 -I -B mutate_folded_seam_250327.py
python3 -I -B verify_bundle.py --root . --check
sha256sum -c SHA256SUMS.txt
```

The bundle checker verifies the manifest, the file count, leak hygiene, the
verifier, the oracle and the mutation suite, and prints byte-identical output
under -I -B, -I -O -B and warning-as-error modes.

## Benchmark context

Behrend (1946) gave the classical constant C = 2 sqrt 2. Elkin (2010) improved
the lower-order term and Green-Wolf (2010) gave a shorter proof. Hunter (2024)
gave the first improvement of the constant itself by a computer-assisted
construction (https://arxiv.org/abs/2401.16106), extended by Elsholtz, Hunter,
Proske and Sauermann (2024) (https://arxiv.org/abs/2406.12290).

The prior folded-seam benchmark rate 3629/6250 = 0.58064 gives C in
(2.50484990840, 2.50484990841), matching the released bound 2.5049. Our earlier
certified bound C <= 2.504481 from rate 0.580733 is recorded in
Foundation-0/math0 issue #566.

## Guarantees

Every check uses integers and Fractions and raises through an explicit check
function, so optimisation flags change nothing. The oracle shares no code with
the verifier and recomputes the core inequalities, slack bounds, carry checks
and coefficient enclosures from raw rational formulas. The mutation suite kills
10 of 10 paired semantic mutants with crash_as_kill = 0 and wrong_scorer = 0.

## Scope

The certificate bounds the two stated recursions only. World priority, global
optimality over the parameter family and identity with earlier lost charts are
not claimed. The parameter search was numerical; every accepted value is
verified exactly.
