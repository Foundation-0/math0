# Verification notes

The public claims are finite certificates and derivations of known results. They do not establish priority, solve the general two-sided signing problem or construct a strongly regular graph on 99 vertices.

## Replay

Run `make check` from the repository root. The compiler flags and process isolation are in [Makefile](../Makefile) and [replay.py](../tests/replay.py). This release was tested on Linux with Python 3.14 and GCC 16. The reference run covers 30 unit tests, 30 graph records and seven explicit covers. The concatenated certificate bytes in [construction order](../ramcert/examples.py) have SHA-256 `6eafb7bbed0ba84cf83d0ce098a2a816d3ea57cb3233b28bbb1f36f984e946c7`.

The runner compares three isolated executions byte for byte, then requires an identical result with the C verifier rebuilt under ASan and UBSan. A native crash, diagnostic, timeout or wrong exit status fails the suite, including on deliberately corrupt input. The Linux peak is the maximum resident set of any individual replay or compiler process, measured by `getrusage`. It is reported on stderr so it cannot change the transcript.

## Independent evidence

| Claim | Additional check |
|---|---|
| Characteristic polynomial | C verifies matrix annihilation and power sums. Bareiss determinants at five points check all 64 signed polynomials on $K_4$. |
| Bass determinant | Direct directed-edge determinants at $2m+1$ integer points recover the entire polynomial on $K_3,K_4,K_{3,3}$. |
| Signings | Raw enumeration on $K_4,K_5,K_{3,3}$ checks 1,600 signings without the switching quotient. All seven bases are then enumerated by exact orbit weights. |
| Incidence rank | Independent rectangular elimination on all 64 labelled simple graphs on four vertices checks rank, kernel independence and both Gram energies. |
| Graph identities | Witt triples, common-neighbour counts, Cayley orders and generators, distance intersection arrays, relabelling and switching are tested separately. |

## Corruptions and guard deletion

[The mutation suite](../tests/mutants.py) sends **874 distinct invalid byte strings** to both production checkers. It changes and omits numeric fields on two complete lift records, drops rows, flips boundary and gap evidence, exercises noncanonical input and overflow, and includes a degree-preserving edge switch. Duplicate byte strings count once. Both checkers must reject every one.

For **209** of the single-field corruptions, test-only variants suppress precisely one field comparison. Python compares the canonical bytes with that field removed from both sides. A separately compiled C variant suppresses the corresponding ordinal comparison in `expect`. Each variant must now accept its targeted corruption. This establishes that the selected evidence comparisons are individually necessary in these cases. This count measures field comparisons, not coverage of every source branch. No bypass is compiled into either production verifier.

Two controls test the characteristic-polynomial proof itself. Replacing the residual factor of $K_7$ and adjusting its Bass polynomial leaves the local inequalities plausible but breaks matrix annihilation. Changing Petersen multiplicities from $4,5$ to $3,6$ preserves the degree and annihilator but breaks the moments.

## Failed assumptions and repairs

- **Negative endpoint.** An early Horner step applied the minus sign to only one coordinate of the quadratic extension. This rejected the matching polynomial of $K_4$. At $s\sqrt k$, both terms in the update must carry $s$, giving $(a,b)\mapsto(c+skb,sa)$. Repeated endpoints and every signing census exercise the repaired calculation.
- **Fixed-width Euclidean remainders.** Intermediate products exceeded signed 128-bit capacity on the two outside examples. Squarefree real-rooted blocks admit a derivative Sturm chain, with both hypotheses discharged by the independent characteristic proof. The arithmetic still rejects overflow.
- **One-sided inference.** Mask 32766 on $K_6$ disproves the implication from upper control to a two-sided bound. Bipartition symmetry repairs the implication. All other witnesses are checked on both sides.
- **Component scope.** $K_4\sqcup K_{3,3}$ refutes positive definiteness under global nonbipartiteness. The correct hypothesis excludes every bipartite component.
- **Rounding.** The endpoint and both outside examples rule out a squared binary64 comparison and the stated absolute tolerance. The sign tests use exact integer arithmetic throughout.
