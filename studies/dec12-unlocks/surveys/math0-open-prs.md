# Survey: math0 open pull requests against the December 2026 claims

Made 13 December 2026 by an AI reader over PRs 3, 4, 42, 43, 48, 49, 60,
62–64, 67, 77, 87–89, 92–96. All 20 bodies and file lists and the 33 suite
READMEs in #92 were read; nothing was run. No PR names GRH, ERH, Schanuel,
Skolem or Roth as a hypothesis. Almost every connection sits in PR #92.
Paths are under `certs/` in PR #92 unless noted.

1. **DIRECT. `number-theory/diophantine/` (`docs/abc.md`, `WHY_ANALYSIS.md` §3, `certs/abc-*.cert`).** 19 exact abc/Szpiro certificates (Reyssat, Nitaj, de Weger, two families) with Pratt-proved radicals, Frey-curve minimal discriminants, conductors and rational intervals for quality and Szpiro ratio. The text says the families "leave the positive ε question open". `SzpiroConjecture`'s rational clause is stated in c4, c6, Δ and conductor, which the suite already computes: the reader is a ready checker.
2. **DIRECT. `number-theory/diophantine/docs/torsion.md`, README l. 103.** Realises all 15 Mazur torsion groups over ℚ. `TorsionConjecture`, `SerreUniformityQuestion` and the height conjectures would justify extending the reduction-at-two-primes certificates to number fields. Over ℚ nothing changes.
3. **PLAUSIBLE, strong. Primality suites:** `number-theory/number-theoretic-sieve/README.md` l. 56, `number-theory/primality-lucas-lehmer-pocklington/PROOFS.md`, `number-theory/quadratic-reciprocity-jacobi/PROOFS.md`, `number-theory/p-adic/docs/results.md` entry 6. Deterministic Miller–Rabin base sets; the sieve suite's 64-bit guarantee "relies on the published bounds". ERH for cyclotomic fields gives Bach's bound, lifting the 64/128-bit cap.
4. **PLAUSIBLE. `number-theory/algebraic-number-rings/README.md`, `number-theory/modular/`, `number-theory/elliptic/docs/cm.md`.** 17 imaginary quadratic class groups, h(−23), h(−31), the 13 rational singular moduli; global classification is "outside this check". ERH gives explicit lower bounds for h(D), so complete lists for a given class number become a finite computation.
5. **PLAUSIBLE. `number-theory/elliptic/docs/mordell.md`.** Mordell–Weil bases for 37a1, 389a1, 5077a1 by cubic-field descent with the Minkowski bound. Bach's 12 log²|d| bound would scale the descent to larger discriminants; the certified height intervals are ready data for a Lang–Silverman lower bound. Nothing is conditional today.
6. **PLAUSIBLE. `number-theory/analytic-number-theory-chebyshev-mertens/`.** Mertens witness from 341 zeta ordinates, 78,498 primes with 18 record gaps, prime races. Schoenfeld-type bounds on π(x) and RH gap bounds become checkable assertions against the tables.
7. **PLAUSIBLE to TENUOUS. `number-theory/galois/README.md`.** Galois groups of 19 polynomials from Frobenius cycle types. Effective Chebotarev gives an explicit prime bound, making the search a bounded procedure.
8. **TENUOUS. `number-theory/diophantine/WHY_ANALYSIS.md` ll. 59–66, `continued-fractions-pell-lagrange/`, `number-theory-continued-frac/`.** Roth is discussed as exposition only; thresholds are beyond any certificate.
9. **TENUOUS. `algebra/stepanov/`.** Y² = X⁷ + X over F₄₉ is finite-field only.
10. **TENUOUS. OpenAI set.** `number-theory/bernoulli-euler-maclaurin-zeta/` certifies only even zeta values. PR #95 `projects/ramanujan/docs/RAMANUJAN_PORTALS_R4.md` and `projects/covering-min-modulus/notes/reports/mathematics.md` cite `openai/math`; the latter asks whether the Lean statement says what the headline claims, a methodological link.

## No connection found

PRs 96, 94, 93 (keyword hits were homonyms), 95 (apart from the citation),
89, 88, 87, 77, 67, 49, 48, 43, 42, 64, 63, 62, 60, 4, 3. No open PR touches
Skolem, Zilber–Pink, Vojta, Fueter–Pólya, Erdős–Szemerédi, four-term
equations, Schanuel, Leopoldt, Mumford–Tate or Artin holomorphy.
