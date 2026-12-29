# Four exact cyclic CSS codes

The search found four parameter improvements over the [QEC Challenge snapshot](https://github.com/unitaryfoundation/qldpc-challenge/tree/0ca43ef02667d2c2b3642d8f4990c5445e5c8a29)
at fixed data budget, distance floor and row-weight cap. They use new shift
assignments on known pair-partition templates. Worldwide priority remains
unverified; the improvement claim holds only inside that audited slice.

| Code | Exact [[n,k,d]] | w | kd²/n | Previous max k | Protected CX depth | Protected qubits |
|---|---|---:|---:|---:|---:|---:|
| P14 | [[168,28,9]] | 6 | 13.50 | 24 | 8 | 448 |
| P17 | [[204,34,10]] | 6 | 16.67 | 28 | 8 | 1394 |
| P24 | [[288,48,11]] | 6 | 20.17 | 40 | 8 | 1968 |
| Q20 | [[160,44,10]] | 8 | 27.50 | 32 | 10 | 1600 |

Gross scores 12.00 and the 288-qubit bicycle reference scores 13.50. No
candidate reaches the Gross data distance 12. All four exclusions ran again
without symmetry, with reversed qubit and check order. The fast verifier
reproduced all five bicycle distances and six rotated-patch distances.

The compact schedules lose distance, with circuit bounds [6,8], [6,8], [8,9]
and [6,8]. Separate protected circuits recover the exact data distances under
the stated undetected Pauli fault model, and all four protected interaction
graphs admit two layers. Q20's compact Tanner minimum is unresolved.

The 29,883,000-shot matched-seed sweep used normalized min-sum and OSD-0. At
2% independent X and Z noise with perfect checks, P24 failed 223 times in
100,000 trials versus 695 for Gross.

At 0.2% per component over three noisy compact rounds, P24 failed 231 times
in 5,000 versus 47 for Gross. With
protected extraction P24 failed 1,244 times in 3,000 at that same point. The
extra ancillas and noisy gates matter, and the simulations establish no
asymptotic threshold. The P24 and Gross sample failure rates per data qubit
coincide at 3.6%; the population crossing is unknown.

See the [README](README.md) for construction, proofs and reproduction
commands, the [certificates](certificates/) for matrices and witnesses, and
[benchmark.csv](benchmark.csv) with [curves.svg](curves.svg) for measurements.
