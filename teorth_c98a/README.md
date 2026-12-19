# A finer enclosure for the last squares in the no-three-in-line problem

Ahraz Arifuddin, 18 December 2026

Let $F(n)$ be the maximum number of points of $[n]^2$ with no three collinear. The proposed bound is

$$
\liminf_{n\to\infty}\frac{F(n)}n
\ \ge\ \frac{160575086273911499361104291091}{102400000000000000000000000000}
\ >\ 1.56811607689366.
$$

The tightest box in [Devin Wright's reweighting](https://github.com/teorth/optimizationproblems/pull/1119) is a useful example of what changes. In group 61, the receiver ranges over $[1/4,1/2]\times[0,1/4]$ in local coordinates. With the new heights the old enclosure gives $1.000103009590661\ldots$. Bisect both coordinates. The largest of the four new bounds is below $0.999995678$. The receivers on the left now have a larger strip of future points, and the other receivers have a tighter convex bound. The four boxes still describe one piece of constant density.

[Thomas Prellberg's sweep](https://github.com/ThomasPrellberg/no-three-in-line-wavefront-certificate/tree/f5f2d29f87bae765af7a29034f4604774667ece4/directional) supplies the order and clocks. [Nakul Tiruviluamala](https://github.com/theslyprofessor/no-three-in-line-c98a/tree/48557d072e1b41fdf676e5b7a3856cfcd0dcb4df) supplied the support, groups, scales and signed rectangle calculation. All 107 excess heights change. Counting the 87 distinct mirrors, the integer sum goes from $8\,716\,661$ to $9\,126\,780$. Its increase of $410\,119$ accounts for the entire gain.

## Replay

From this directory with Python 3.10 or later, run

```sh
python3 -I -B inputs.py
python3 -I -B -W error check.py 6
python3 -I -B -W error oracle.py 4
python3 -I -B -W error mutations.py
```

The last argument to each full replay is its worker count. The two replays take several minutes. [inputs.py](inputs.py) fetches and authenticates `v96_c98a_record.dat` and `verify_c98a.py` from Tiruviluamala's pinned revision. For offline use put these two files beside the scripts. [oracle.py](oracle.py) only needs the data file and [certificate.json](certificate.json), whose SHA-256 is `ba50a5bc3d51fed33601afe316f8df31f4c95ca90c167b5b94d9376153f38a01`.

[check.py](check.py) uses the pinned angular kernel with spatial denominator $96\cdot1024$. [oracle.py](oracle.py) independently builds a nonnegative tiling, computes the full line profiles and integrates over two unbounded slope intervals. The two implementations share no verification code. [mutations.py](mutations.py) includes a mass-preserving transfer from group 4 to group 105 which fails in group 106.

Two additional checks use online sources.

```sh
python3 -I -B refine.py
python3 -I -B exterior.py
```

[refine.py](refine.py) compares the [starting heights](https://github.com/d3lefts/d3lefts/blob/7573062e87a1ffc93d0eda4b496ea5ffb09b6691/research/optimization-constants/2026-12-17/replays-j/98a.zip), repeats the group 61 test, checks the common scale and repeats the last coordinate adjustments. It also accepts a local copy of the archive. [exterior.py](exterior.py) authenticates the exterior sources, checks the change of table, compares the original transcript with Gu's replay and bounds each of the eleven scaled coefficients. Use `--cache DIRECTORY` to save the inputs or supply them offline. With a C++20 compiler, `--regenerate tail` reruns the five levels on the new table and `--regenerate all` also reruns the much larger six-level sweep. Set `--cxx` and `--threads` as needed. Both full Python replays use the published exterior maxima as inputs.

## Density and order

Use [Reid Ryo Kawane's table and clock](https://doi.org/10.5281/zenodo.25248575), with base density $\rho=h/10^5$ on the $96\times96$ mesh. Set

$$
\lambda=\frac{100000073}{10^8},\qquad s=\frac{100000000942659}{10^{14}}.
$$

Each row `[i,j,a,b,e]` specifies the square of side $1/3072$ with lower left corner $(32i+a,32j+b)/3072$ and its transpose when distinct. Give a grid site at $((i'+1/2)/n,(j'+1/2)/n)$ mass equal to its density divided by $n$. Omit the base and terminal square boundaries and all zero masses. Visit the exterior first at density $s\lambda\rho$, in increasing order of the nodal clock interpolated affinely on the triangles cut by each cell's rising diagonal.

Visit the groups in file order, starting at index zero. In group $k$ use density $s(\lambda\rho+e_k/10^5)$. The orientation codes $0,1,2,3$ prescribe increasing order of $-x,x,-y,y$ respectively. Visit both squares of a pair on the same clock, exchanging $x,y$ on the mirror. A diagonal square has a single clock. Break all ties lexicographically.

With $w_k$ the number of squares in the group, the total mass is $nM+O(1)$ where

$$
M=s\left(\lambda\frac{1445165795}{921600000}
+\frac{\sum_k w_k e_k}{10^5\cdot3072^2}\right).
$$

## Accounting for future points

The triple `[i,j,d]` denotes the closed box $[i,i+1]\times[j,j+1]$ divided by $d$ in local square coordinates. One replay collapses complete sibling families to the root. The other tiles a $32\times32$ grid in every square and rejects a repeated or missing cell. Shared edges are covered on both sides.

| Local denominator | Representative boxes | Including mirrors |
| ---: | ---: | ---: |
| 2 | 150 | 287 |
| 4 | 668 | 1,215 |
| 8 | 1,313 | 2,180 |
| 16 | 1,610 | 2,701 |
| 32 | 968 | 1,740 |
| Total | 4,709 | 8,123 |

For a receiving box $B$ put $b=\max_B t_k$. Bound earlier density by counting the entire exterior and all earlier groups. Retain the part $t_k\le b$ of the current group, including ties, and nothing of subsequent groups. In the signed construction this subtracts the base on every later square and the full current height on the strip $t_k>b$. The squares are disjoint and every strip lies in its own square, so the resulting density is nonnegative. The independent construction fills the exterior of the patch within the four affected cells tile by tile, then adds the retained current rectangles. It compares every tile with the signed formula before adding those rectangles.

For a pair, transposition takes the receiver and both retained pieces to their counterparts. The base table and all earlier complete groups are symmetric. Transposition preserves the chord lengths and angular measure, so the same bound holds for the mirror. The check includes all four vertices even on a diagonal square, whose partial sweep can break symmetry.

## Uniform angular and line bounds

Write $H_p$ for the arclength integral of earlier density on the line through $p$ and set

$$
R_p=\frac{3}{\pi^2}\int_0^\pi H_p(\theta)^2\,d\theta.
$$

For a terminal receiver use the fixed upper density just described. In [Alex Gu's convex enclosure](https://github.com/FireflySentinel/optimization-constants-llm-experiment/blob/c9a9682a9bdf9cbc73a839953d35ef35eee84a81/no-three-in-line/PROOF.md) (Section 5), each rectangle contributes four signed positive parts to the principal-coordinate chord. For positive slope $m$ the terms are $c(x-X+(Y-y)/m)_+$, with $c$ positive at the lower right and upper left corners and negative at the other two. Keep the positive coefficients. For each negative coefficient use the affine branch selected at the centre of the box. This bounds the chord from above by a nonnegative convex function of the receiver $(X,Y)$, so its square is convex as well. After integration its maximum is bounded by the largest vertex value.

The angular Jacobian cancels the squared arclength factor. Split at every rational slope where a branch changes. On $[l,r]$ the integral is

$$
\int_l^r (A+B/m)^2\,dm
=A^2(r-l)+B^2(1/l-1/r)+2AB\log(r/l).
$$

At zero the pole coefficient $B$ vanishes. The independent calculation reflects the negative slopes and integrates both half-lines out to infinity, where $A$ vanishes. It reduces each integer logarithm to $k\log 2+\log u$ with $1\le u\le2$. For $z=(u-1)/(u+1)$ use 36 terms of $2\operatorname{atanh}z$. The omitted tail is at most $3^{-72}<2^{-112}$. Rounding down at 112 bits and retaining 96 bits costs less than two retained units per logarithm since $k\le17$. The difference of two logarithms of rational slopes therefore has error at most four units in either direction. Both verifiers enclose $\pi$ by alternating sums in Machin's identity.

For the exterior use the six levels of [Alswek123](https://github.com/Alswek123/no-three-in-line-ordered-sweeps/tree/6f3ba42d80ff699ed89c235f805bc44698fad0d1) and Kawane's five tail levels. The clock is unchanged and the minimum vertex time in any of the 299 changed cells is $1901028>1900000$. Below the cutoff, the old earlier densities therefore agree with the new ones. At and above it, Kawane's tail calculation applies. Moving the terminal squares to the end can only remove earlier density for an exterior receiver. The largest inherited bound on the unscaled integral is $K=8422049967282687/(2560\cdot10^{12})$.

| Quantity | Upper bound |
| --- | ---: |
| Exterior $3(s\lambda)^2 K/\pi^2$ | 0.999999999999983919 |
| Terminal $R_p$ | 0.999999987034 |
| Limiting line load | 1.999801270371821063 |

For primitive directions $(q,r)$, $q\ge |r|$, the limiting line load is the horizontal chord integral divided by $q$. Transposition handles the other directions. Through height four the base maxima globally and on lines meeting the affected block are $9599039/4800000$ and $7781257/4800000$. The block has horizontal width $2/96$, so its extra load before scaling is at most $(2/96)(209828/10^5)$. The independent replay projects every square directly onto $qy-rx$, summing the piecewise affine profiles at every breakpoint and using strip sums on axes. For $q\ge5$ the peak density divided by five suffices. The discrete line bound differs by $O(1/n)$ uniformly.

Gu's Section 3 applies with the same density on all parity classes. There are only finitely many polygonal pieces and the clock sublevel sets cut each triangle or square by a half-plane. Counting all ties gives the uniform earlier-pair bound $R_p\log n+O(1)$. Since site masses are $O(1/n)$, the two strict margins give the hypotheses of [Prellberg's Theorem 2](https://arxiv.org/pdf/2612.12629v1#page=2), for example with $\varepsilon=10^{-15}$ for all sufficiently large $n$. The expected size is $nM-o(n)$, giving the stated liminf.

## How the heights were found

Starting with Wright's 1,604 accepted boxes, refine the boxes nearest the angular threshold, at most twice per original leaf. A numerical linearisation of the four vertex bounds suggested simultaneous height changes. Restricting the step size and recomputing the active constraints removed violations. After rounding down to positive integers, collapse unnecessary subdivisions. The final partition retains 903 old boxes and uses 2,470 children and 1,336 grandchildren of the others.

The last coordinate search used integer bisection on selected active boxes with a working ceiling of $1-10^{-8}$. Group 105 rose from 133504 to 133708 and group 106 stayed at 29191. The limiting box was in group 106. The next scale increment of $10^{-14}$ would fail the inherited exterior test. Only the final heights and cover enter the global proof. No optimality claim is made.

There is also an exact way to pass from the starting vector $e$ to the final vector $f$. The decreases on 54 groups release 1,165,444 units counting mirrors. The increases on the other 53 absorb 1,575,563. At step $t$ take

$$
e_k+\left\lfloor \frac{t(f_k-e_k)}{2048}\right\rfloor,\qquad 0\le t\le 2048.
$$

For any fixed receiving point the order is the same at both endpoints. Earlier chords are affine in the excess heights because the base density is fixed, and the squared chord functional is convex. Rounding down only decreases nonnegative chords and line loads. The two endpoint certificates thus cover the intermediate vectors, even though they use different boxes. `refine.py` checks that every step increases the integer sum, by at least 93 and at most 287.

AI assisted with the search, proof, code and exposition. The replays are automated checks on the submitter's side.
