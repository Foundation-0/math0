# A rational quarter width for ring loading (conditional on an unrefereed proof)

Ahraz Arifuddin · 18 December 2026 · Working proof for review

**Status: conditional.** The bound below is **not** a machine-checked result. It follows from the all-length argument in parts 1–8, which is unrefereed, has not been independently checked and is not formalised. The scripts in this directory check only finite arithmetic used by that argument. Treat the statement as a claim conditional on parts 1–8 until they have been refereed.

Claim (conditional on parts 1–8): for every $m\ge1$ and every list of real pairs $u_i,v_i\ge0$ with $u_i+v_i\le1$, there is a single choice $z_i\in\{-u_i,v_i\}$ for which

$$
 \max_{0\le k\le m}\left|2\sum_{i\le k}z_i-\sum_{i=1}^m z_i\right|
 \le\frac{24895}{19996}=\frac{249}{200}-\frac1{999800}.
$$

The hypotheses are those of the sequence constant in [the Schrijver–Seymour–Winkler problem](https://github.com/teorth/optimizationproblems/blob/965c866653906f1a4bf5373ff30e21528bca0b3c/constants/95a.md). Each pair consists of arbitrary nonnegative reals with its sum at most one. The normalization is by the maximum pair sum, as in [Xu's sequence theorem](https://github.com/kryptonite309/ring-loading-249-200/blob/1afd7f6fb730e2bd20ca6e2954052c04d800def7/paper/introduction.tex), where $d_{\max}=\max_i(u_i+v_i)$ multiplies the coefficient. In the catalogue convention $d_{\max}\le1$. At cut zero the discrepancy is the negative of the total. The two end cuts therefore agree in modulus.

The small change in the number comes from separating two choices of scale. In [Jiarui Xu’s proof of 249/200](https://github.com/kryptonite309/ring-loading-249-200/tree/1afd7f6fb730e2bd20ca6e2954052c04d800def7/paper), a quarter of the strip has width 50, and the grid travels from 2 to 48 in 23 ordinary steps. Keep the 23 steps and the radius 42 at which rows are marked. Take the quarter width down to $Q=4999/100$. An odd cycle can distribute the difference evenly among its steps. The grid used for the final comparison puts the entire difference in the middle step.

There is an obstruction to just substituting this number. Four comparisons at diameter 23 can now cost more than a period. Moving the anchors resolves the comparisons at shorter distances, but a full increment can still appear to run past one period by $1/100$. The direction of a displaced landing tells us which way this can happen. A negative overrun retains an actual descent, and changing the threshold for that one cycle counts it correctly. At the junctions the two reference deficits now have to be used together. Spending nearly all of the available error on one side constrains the opposite side.

### Proof

The argument starts by assuming that every word exceeds the proposed bound. A pair of reference paths permits simultaneous tracking of a family of strip paths indexed by a real label. A change of orientation selects an arbitrary length block. Conservation of order through this block ultimately contradicts the change in winding.

1. [Strip paths, references and the short side](01-setup.md) constructs both cycles and strengthens the inward comparison using the smaller label.
2. [Moving the anchors](02-lifts.md) constructs two real lifts of the projected paths.
3. [Orientation and the two junctions](03-orientation.md) treats small increments and increments near a full period. This section uses the displaced output lemma and (T2) at the start of part 6. Those statements require only the setup and tracking.
4. [Counting descents](04-descent.md) proves the exit bound. Keeping the two different lower bounds for the intermediate heights is useful here.
5. [Entrance levels](05-entrance.md) locates half a circle at one level. Only the interior points needed for divided tests have to be retained.
6. [Tests at a row exit](06-tests.md) replaces an exterior formal input by one or two legal comparisons.
7. [The corrected count](07-count.md) rules out a row exit.
8. [The terminal case](08-terminal.md) rules out the remaining exit and restores the original units.

All terminating decimals are exact. The labels used in the proof are auxiliary. Neither the input pairs nor their number are discretised.

### Verification

Run the following commands in this directory with Python 3.11 or later (CI runs 3.11, 3.12 and 3.13, see [the workflow](../../.github/workflows/teorth-c95a-ci.yml)).

~~~sh
export PYTHONDONTWRITEBYTECODE=1
python3 -I -B verify.py
python3 -I -O -B verify.py
python3 -I -B -W error verify.py
sha256sum -c SHA256SUMS
~~~

[The checker](verify.py) reads [the parameters](certificate.json), reconstructs the cycles and winding grid and records 1,656 checks, including one schema check. These include 12 anchor conditions, with three exact interval bounds covering all real pairs of coordinates at distance at most 22.90. The largest bound on the diameter after clamping and rounding is 22.905. The count also includes 99 infeasibility checks for the descent classification and all 36 systems for the antipodal count, by rational Fourier–Motzkin elimination. Each elimination combines inequalities with nonnegative multipliers. A strict summand remains strict under positive scaling. The final contradiction is a constant inequality. The checker also rejects 22 mutations of the parameters and the claimed result. These controls show that the checker is sensitive to those parameter changes, not that the constants are derived: 21 of the 22 are rejected by direct comparisons of the parameters with fixed values or by short arithmetic checks (for example `odd=22` fails `2*n+1 == 47` and an anchor of 2491 fails `left <= 2490`), and only `long=5` reaches the Fourier–Motzkin elimination. Constants such as 24.09, 37.5 and 12.1 are entered as literals taken from the proofs in parts 1–8, so the checker confirms the stated inequalities among them but does not rederive them. The retained-descent test uses the advance margins proved in part 4 independently of the proposed long-edge threshold. For example, with threshold $W+5$, the advance $a=4.5$ and signed edge $z-p=W+4.5$ satisfy the ordinary advance bounds at $W=H+T$ but invalidate (D3). The negation of (D3) under those bounds is feasible, so the checker rejects the mutation during elimination.

A separate [linear real arithmetic file](margins.smt2) tests 45 negated implications, including the paired prices, trial intervals and the change of representative. Running `z3 margins.smt2` gives 45 lines of `unsat` (checked with z3 4.13.0.0, the version pinned in CI by `pip install z3-solver==4.13.0.0`). The numerals in this file denote exact rationals. The CI workflow runs the three `verify.py` commands, compares their outputs, checks `SHA256SUMS` and replays `margins.smt2` with that pinned z3.

The all-length proof is the mathematical argument in parts 1–8. The automated checks cover finite arithmetic and do not formalise the path arguments, so the bound above rests on parts 1–8 and is conditional on them. This work is unrefereed. AI assistance was used in the mathematics, writing and verification code.

### Sources

The two adjacent cuts, common rule and odd cycles come from [Jing Qian’s proof of 19999/16000](https://github.com/Civitasmass/ring-loading-19999-16000/tree/0e56915bec39fc3b897e75741e1ed1579b70dfee). The joint deficit, translated continuation, lift comparisons, displaced outputs, two tests and winding argument follow [Xu’s 16 December manuscript](https://github.com/kryptonite309/ring-loading-249-200/blob/1afd7f6fb730e2bd20ca6e2954052c04d800def7/paper/paper.pdf). The exposition rederives the estimates at the new parameters so the dependencies can be checked in one place. The Lean proofs supplied with those papers concern their respective bounds.
