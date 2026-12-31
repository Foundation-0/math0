# Simple and double zeros of the Riemann zeta function

This Lean 4 proof uses 24 detectors to show that at least **97.678944493980%** of zero occurrences are simple or double asymptotically, a gain of 0.00023323 percentage points over NovaraX. The bound holds on both `(T, 2T]` and `(0, T]`, counting each double zero twice.

The proof uses the board’s [RH foundation](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207). The exact fraction is in [candidate.json](candidate.json).

## Why the marked moments help

The seven powers have degrees 1 through 6 and 10. With this hat and step window, the three powers of degrees 1, 2 and 4 already reproduce the ordinary detector response. The seventeen marks add new directions. The best single addition has degrees (1,3). Pairing it with (4,3) gives a larger gain than pairing it with (1,2).

| Family | Lower bound (%) |
|---|---:|
| Three ordinary powers | 97.6775151181 |
| Add (1,2) | 97.6787112601 |
| Add (1,3) instead | 97.6788954230 |
| Add both | 97.6789004652 |
| Add (1,3) and (4,3) | 97.6789116483 |
| All 24 detectors | 97.6789444940 |

For tap degree $j$ and mark degree $c$, the cut convolution at $x\ge0$ equals
$$B(c+1,j+1)\max(1/2-x,0)^{c+j+1}.$$
Multiplication by the hat $1-x$ leaves a difference of two beta integrals. [Moments.lean](Moments.lean) and [Hat.lean](Hat.lean) implement this calculation for arbitrary positive degrees.

Write the response as $a+tb$. The exact search maximises
$$2w^T(a+tb)-w^TGw+5t/3-3t^2/4.$$
It solves the augmented normal equations over the rationals and checks each Schur pivot is positive.

[Certificate.lean](Certificate.lean) uses the existing proof of positive definiteness and checks $Gw=a+tb$ at the chosen parameter. This determines the trace without computing the inverse. The Lean theorem certifies the value at this point. Optimality within the finite family follows from the separate rational calculation.

## Reproduction

All five local stages exited with code 0. The stages were `single`, `reference`, `fresh` (`leanchecker --fresh`), `export` and `check` (`matchrunner`, `nanoda_bin 0.4.32` and `leanchecker --from-export`). The final stage checked 219,835 declarations with zero errors and allowed only `propext`, `Classical.choice` and `Quot.sound`.

The proof was submitted to [riemannzeta.fun](https://riemannzeta.fun/challenges/simple-or-double) as `ahrazzle-simple-or-double-full-basis` on 26 December 2026. [verification.json](verification.json) records the local results and export hashes.

Run `./run_checks.sh` for all three Python modes. It fetches the pinned source for the shared theory and regenerates `Solution.lean`. The search reads the original Gram table from section 9. The independent validator substitutes the weights for all 42 families and compares the target statements byte for byte.

For the full replay use Linux x86-64, Lean 4.35.0 via Elan, Python 3.11 or later, Bubblewrap, curl, tar and zstd. Run `./prepare.sh` to generate the proof and fetch the pinned runtime and checker. Then run `./run spec single reference fresh export check` and `python3 -I -B validate.py`. The build uses two Lean threads and runs one stage at a time. The export links the RH proof before the target and axiom checks.

## Sources

The construction extends [ajp88’s two-power proof](https://github.com/josusanmartin/riemann/blob/c3d190257c51cb16e7b659b94cea0a9706a1e967/submissions/ajp88-rh-simple-or-double-second-order/proof/Solution.lean).

The cut integral adapts [NovaraX’s calculation](https://github.com/josusanmartin/riemann/blob/2bb258b19a549e5a237283b739d907098e7c24b7/submissions/novarax-z4265-simple-or-double-v2/proof/Solution.lean). Both proofs carry Apache-2.0 notices.

The [challenge infrastructure](https://github.com/josusanmartin/riemann/tree/060074a2ee10f9dfb315ebae05a6f9e5f8233fbc) uses MIT.
