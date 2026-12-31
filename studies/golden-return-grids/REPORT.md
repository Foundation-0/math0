# Verification report

The two independent calculations agree on 3,844 rows. The formal proofs apply to arbitrary integer traces and unbounded return times. The tables in [Findings](FINDINGS.md) give the formulas that the calculations test.

## What the proof checks

Lean 4.37.1 built `Golden.lean` with `lake build --wfail` and replayed the module with `leanchecker --fresh`. Both commands returned zero. The file imports only `Init`. All 93 theorem declarations have `#print axioms` output. Six use no axioms, 15 use only `propext` and 72 use `propext`, `Classical.choice` and `Quot.sound`. There are no proof holes or project axioms.

The final clean build peaked at 357,784 KiB of resident memory and the fresh replay at 402,420 KiB. Both used a byte-verified local copy of the installed `Init` library so the memory limit also covered its file pages. The clean build produced the same compiled module, byte for byte, as the one replayed.

| Result | Proof entry points |
|:---|:---|
| Integer powers, determinant and Smith reduction | `power`, `count_det`, `smith_alg`, `smith`, `factors` |
| First factor for each parity and sign | `half_scalar`, `half_disc`, `odd_pos`, `odd_neg` |
| Diagonal coordinates and enumeration | `smith_chart`, `torsion`, `kernel_enum`, `torus_count` |
| Zero readings and number of hidden points | `Probe.silent_ray`, `Probe.loss_count`, `Probe.loss_lucas` |
| Divisibility bounds | `Probe.interlace`, `Probe.loss_upper` |
| Repeating loss and shortest vectors | `bronze_cycle`, `Probe.barrier`, `bronze_shortest` |
| Cyclic integer carries | `Carry.rigidity`, `Carry.digit_law`, `Carry.minimum`, `Carry.attain` |
| Signed time, phase and finite grids | `signed_fixed`, `phase`, `elliptic`, `parabolic`, `grid_iff`, `pisano` |
| Integer approximation bounds | `rational_gap`, `pell`, `denominators`, `metallic_order` |

The trust boundary is explicit. `Linear` supplies integer linear combinations. `Cover` describes a quotient in which two lifts represent the same point exactly when they differ by an integer translate. It includes exact division on the covering space. The enumeration proof derives a bijection with a pair of finite index sets when the determinant is nonzero.

For the ordinary circle, take real lifts, the projection modulo one, translation by integers and the lift $i/d$ for each fraction. This interpretation is by hand. The project does not construct the real numbers. Likewise, translating the zero subgroup gives every other fibre by additivity. The carry proof starts from the integer recurrence. The polynomial interpretation is in the findings.

## Exact calculations

[Matrix calculation](oracles/matrix.py) iterates columns and performs Euclidean column operations. It computes the gcd of the two-row minors after adjoining the observation rows. That gcd gives the index of the row lattice. It also enumerates all 1,024 points on the denominator 32 grid.

[Quadratic calculation](oracles/quadratic.py) raises $(m+r)/2$ to a power by squaring with $r^2=m^2-4\varepsilon$. It uses rational coefficients. At discriminant zero, keeping the formal term $r$ preserves the shear. The program computes the norm, the two factors by parity, and the loss by scalar powers and by the recurrence.

| Rows | Range | Quantities compared |
|:---|:---|:---|
| M, 3,000 | $-12\le m\le12$, both signs, $1\le n\le60$ | Trace, $U_n$, signed determinant, both factors, loss and two grid counts |
| G, 456 | Golden map, times 1 through 456 | Direct iteration on the 1,145 candidate points against the divisibility law and a disk search |
| W, 16 | Cyclic lengths 1 through 16 | Enumerated residues, unordered colliding pairs and minimum Hamming distance against the carry formula |
| A, 372 | $1\le m\le12$, $2\le q\le32$ | Greedy return times for all reduced positive numerators against modular recurrence times |

The matrix cases include 2,805 finite kernels, 120 with one free circle and 75 with two. Rows G and W use zero for a missing minimum when no distinct pair collides. The programs share no code or input files. They compare the same mathematical quantities using different methods.

Each program passed `-I -B`, `-I -O -B` and `-I -B -W error`. All six runs wrote 337,870 bytes with empty standard error. The common SHA-256 digest is `8da16d9c5bbd994e262ed70d5bab9e17650192b24ae53476fc0a4462ab490a91`.

## Continuous and finite dynamics

For $\varepsilon=1$ the discriminant is $m^2-4$. The integer elliptic traces $-1,0,1$ have orders $3,4,6$. For $m=2s$ with $s=\pm1$, the repeated eigenvalue gives the exact shear

$$
M^n=s^n\begin{pmatrix}1+n&-sn\\sn&1-n\end{pmatrix}.
$$

For $|m|>2$ one eigenvalue has modulus above one and the other below one. For $\varepsilon=-1$ the same split occurs at every $m\ne0$, including the golden case. Trace zero with this sign gives an involution.

For the mixing argument, use uniform measure. The expanding and contracting directions of the transpose have irrational slopes. A rational eigenline would give a rational eigenvalue, necessarily $1$ or $-1$ by the monic polynomial and unit constant term. Neither occurs in the split regime.

Every nonzero integer frequency therefore has an expanding component. Its iterates eventually leave each finite set of frequencies. Orthogonality gives mixing for trigonometric polynomials, and density in the space of square-integrable functions gives the general statement. This analytic argument lies outside the formal proof.

On a finite denominator $q$ the recurrence pair has only $q^2$ states. Its update is reversible, so a repeated pair gives a return from the start. The first positive time with $q\mid g_n$ is the exact matrix period. Lean proves existence within $q^2$ for every $q>0$. This includes every prime, even when the discriminant vanishes modulo that prime.

## Rational rotations and the golden constant

Let $\beta=(m+\sqrt{m^2+4})/2$ for positive integral $m$, and let $\|x\|$ mean distance to the nearest integer. Raw return gaps have infimum zero for every irrational rotation. A meaningful comparison weights the gap by the denominator.

For $p$ nearest to $q\beta$ put $e_q=|q\beta-p|$. The nonzero integer $p^2-mpq-q^2$ is a product of conjugate errors. With $D=m^2+4$ this gives

$$
1\le e_q(\sqrt D\,q+e_q).
$$

On any subsequence where $qe_q$ is bounded, $e_q$ tends to zero. Thus the lower limit of $qe_q$ is at least $1/\sqrt D$. The choices $q=U_j$, $p=U_{j+1}$ have unit norm and $|p-\beta q|=\beta^{-j}$ by the recurrence. They attain the bound in the limit.

The value $1/\sqrt5$ is strictly largest in this positive integer family because $D\ge8$ for $m\ge2$. This uniqueness does not extend to arbitrary irrational rotations. For instance $\varphi$ and $\varphi+1$ have identical gaps.

For an all-denominator comparison, put $z=qe_q$. At the golden trace, $1\le\sqrt5 z+z^2$ gives $z\ge(3-\sqrt5)/2$, with equality at $q=1$. This number exceeds $3/8$ since $5<81/16$. For $m=2$, $q=2$ gives $6-4\sqrt2<3/8$. For $m\ge3$, $q=1$ gives $1/\beta<1/3$.

The rotation by $\pi$ in turns already has $\|\pi\|<1/7$ from $3<\pi<22/7$. This last comparison concerns the infimum over all denominators. It makes no estimate of the exact lower limit for $\pi$. The real limits and the comparison with $\pi$ are prose deductions. Lean checks the cleared integer inequality and the Pell witnesses.

## Greedy digits and the modular test

A greedy digit step sends $y$ to $\beta y-d$, where $d=\lfloor\beta y\rfloor$. Start at a reduced $x=p/q\in[0,1)$. For norm $-1$ its conjugate state stays in $(-\beta,1)$, since the conjugate update is $y'\mapsto-y'/\beta-d$ with $0\le d\le m$.

A return requires $\beta^n\equiv1\bmod q$ in the order with basis $1,\beta$. Conversely, at a modular return write $y-x=A+B\beta$ with integers $A,B$. The two windows give $B=(y-y')/(\beta+1/\beta)\in\{0,1\}$. If $B=1$, only $A=-m-1$ or $-m$ can fit the real window.

The first choice gives $y'=x-\beta-1<-\beta$. The second gives $y'=x-\beta<1-\beta$, forcing the preceding digit to be $m$. Such a digit leaves $y<1/\beta$, contradicting $y=x+1/\beta$. Hence $B=0$ and $y=x$. The last digit cannot be $m$ because then $y'<1-m\le0$.

This proves the greedy interpretation for the negative norm family in prose. For a positive norm unit with positive conjugate below one, a positive rational cannot return under nonnegative greedy digits. The conjugate after $n$ steps would be at most $\beta^{-n}x<x$. The torus calculations still apply to both signs.
