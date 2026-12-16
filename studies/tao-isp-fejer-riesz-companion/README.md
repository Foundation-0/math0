# Rational companions for Tao’s cyclic chain

The obstruction to real scalar shielding occurs in the second moment. The construction needs $\sum_j u_j^2=-2$, whereas any sum of real squares is nonnegative. This rules out real scalars for every $d\ge3$. How much of the construction actually requires scalars?

In §15 of [Terence Tao, *A motivated explanation of the negative solution to the invariant subspace problem* (arXiv:2612.21477v1)](https://arxiv.org/abs/2612.21477v1), the finite extension has two distinguished endpoints. Write $n$ for the number of middle coordinates, $D=n+2$, $M=\lfloor(d-1)/2\rfloor$, $q=1/\varepsilon$ and $r=q^2$. The polynomial identity we need is

$$(1-z^2)Q(z)\equiv 1\pmod{z^d}.$$

## From four-orbits to rational matrices

For $d=6$ and integral $q$, take $q^2$ pairs $\pm i/q$ and $2(q^4+q^2)$ copies of the four rotations of $(1+i)/(2q)$. Each orbit contributes zero to the second moment and $-1/q^4$ to the fourth. The pairs supply the missing second moment. This gives $D=170$ over $\mathbb Q[i]$ at $q=2$ without factoring a polynomial.

We can also realise each degree-$k$ rational factor $g$ directly as a scaled companion $C_\varepsilon(g;T)\in\mathrm{Mat}_k(\mathbb Q[T]/(T^d))$ for rational $\varepsilon>0$. Its subdiagonal is the coupling already required by the chain. The determinant identity gives $Y^D=0$, the cyclic family has rank $dD$, and the first row and last column of $Y^d$ vanish, giving (d) and (e). This finite construction uses neither the fundamental theorem of algebra nor `Classical.choice`. The same matrices work over both fields, so $D_{\mathbb R}=D_{\mathbb C}$ without complexification.

| At $d=6$ | $D$ | Comparison |
|---|---:|---|
| $q=2$, nine rational quartics | **38** | Integer optimum in the root disk, $50.9\times$ below 1,933 |
| $q=2$, ten unfactored quartics | **42** | $\Vert Y_{\rm mid}\Vert_{\rm op}<2\varepsilon=1$, $46.0\times$ below 1,933 |
| $q=10$, scalar disk | **20,006** | $2+W^*=20{,}005.9992003\ldots$, hence optimal. Ratios of $1{,}499.6\times$ and $3.79\times$ |

The [report, §2](FEJER_RIESZ_ISP_REPORT.md) specifies both sufficient cutoffs. The paper’s original baseline construction gives `30,000,013` / `1,933` at $q=10,2$ with the stated padding. Tao’s Taylor construction gives the tightened bound `75,902` at $q=10$ with our certified truncation. These are evaluations of the comparison rules. The choice of padding accounts for much of the first ratio.

## What the Fejér–Riesz bound measures

Allow the scalar atoms in the disk to carry positive real weights. Their minimum total mass $W^*$ is twice the excess of the Perron root of the Kac–Murdock–Szegő matrix $(r^{|i-j|})_{0\le i,j\le M}$ over one. For $t=1/r<1$, a single quadrinomial determines both sides of the optimisation.

$$P_{M,t}(z)=tz^{M+2}-z^{M+1}-z+t.$$

Its root $u\in(0,t)$ gives $x=(u+u^{-1})/2$ and $W^*=2(U_M(x)-1)$. Its unit roots give the optimal squared atoms. The [Blaschke residue formula](COMPANION_AND_KMS_ANALYSIS.md) recovers their weights. In particular,

$$W_2=r^2+\sqrt{r^4+8r^2},\qquad W_3=r^3+r+\sqrt{(r^3-r)^2+4(r+r^2)^2}.$$

For every fixed $M\ge1$, $C_M=\lim_{\varepsilon\to0}\varepsilon^{2M}W^*=2$. The coefficient $b_1$ of $r^{M-2}$ is $0,4,2$ for $M=1,2,\ge3$ respectively.

### Holding the radius fixed

Let $M$ grow instead. Multiplying the off-diagonal matrix by $t^M$ leaves two geometric vectors, one from each end, and a remainder bounded in norm by $2t^M/(1-t)$. The [fixed-radius proof](DISK_LIMIT.md) gives

$$\lim_{M\to\infty}\varepsilon^{2M}W^*(M,\varepsilon)=\frac2{1-\varepsilon^4},\qquad 0<\varepsilon<1.$$

At $1/2$ the ratio rises from 2 at $M=1$, then decreases strictly from $M=2$ to $32/15$. At $2/3$ it peaks one order later. The [rational brackets](DISK_LIMIT_CERT.json) cover all orders through 20 at $1/3,1/2,2/3$. A second quartic keeps the $d=9$ bracket $554$ through $558$ valid down to radius $100/\sqrt{40001}$.

## Where the bound ceases to apply

The disk constraint suffices for $\Vert Y_{\rm mid}\Vert_{\rm op}\le2\varepsilon$. A non-normal companion can meet that same budget with some roots outside the disk. For $M\ge3$ the sufficient column test gives

$$W_{\rm comp}^{\rm strict}=2r^M+\left(\frac{M}{M-1}\right)^2r^{M-2}+O(r^{M-3}),\qquad W^*=2r^M+2r^{M-2}+O(r^{M-3}).$$

The coefficient drops below two precisely for $M\ge4$. For each such $M$ the separation follows for sufficiently large $r$. At $M=q=4$, $131{,}552<131{,}591.99185\ldots$ with norm bounded above by $0.4997<0.5$. At $M=6,q=10$ the difference $W_{\rm comp}^{\rm strict}-W^*$ rounds to **−56,002,656** middle coordinates.

## Integrality and scope

For every $\varepsilon>0$, the vertex bound gives $D^*_{\rm int}(3,\varepsilon)=D^*_{\rm int}(4,\varepsilon)=2+2\lceil\varepsilon^{-2}\rceil$. One Schur–Cohn step gives $D^*_{\rm int}(2M+1,\varepsilon)\ge2M+4$ for $M\ge1$ and $0<\varepsilon<1$.

| Question | Scope |
|---|---|
| Which counts are optimal? | Disk counts include both endpoints. The strict norm counts are feasible upper bounds. The full chain can require additional padding. |
| What happens at six and seven atoms? | $r_{\max}=2/\sqrt3$ for $n=6,d=6$ in the real-coefficient cubic calculation. The $n=7$ parity split is **OPEN**. |
| What is verified? | The general arguments are on paper. Exact arithmetic tests finite witnesses, KMS identities through $M=6$ and the reported grid. No Lean formalisation or priority claim. |
| What survives in the tower? | The report proves cut rank $2d$ for the specified filtration. Arbitrary changes of basis and the tridiagonal invariant subspace problem remain open. |

## Beyond companion blocks

The [beyond-companion study](beyond-companion/BEYOND_COMPANION_REPORT.md) asks which constraint an optimal finite extension actually spends dimension on. With arbitrary nonzero links the sharp leading constant is $2/4^M$, not 2, and fixing every link still beats 2 for any $c>2/(3M)$. At $d=6,\ \varepsilon=1/2$ with exact anchors, the core needs 8 slots, Tao's strong pair 11 and the whole-row test of §15 needs 13, while the scalar disk still costs 38. For odd $d=3,5,7$ the disk optima are $10,38,146$ at $\varepsilon=1/2$ and $12,38,146$ just below it.

An [independent cross-check](beyond-companion/CROSSCHECK_AND_D9.md) corrects one sentence in that study, since Definition 14.3 needs a chain gap of two, not three. No number moves, because the gap is $-1 \bmod d$. It also proves $554\le D^*\le558$ at $d=9$, where the lower end is the Fejér–Riesz mass $W^*(4,1/2)=551.797866\ldots$ above.

## Replay

From this directory with Python 3 and its standard library, run

```sh
python3 -I -B verify_fejer_riesz_isp.py && python3 -I -B verify_isp_companion_unlocks.py
(cd beyond-companion && python3 -I -B verify_tao_beyond_companion.py && python3 -I -B verify_tao_autopeel_crossfamily.py)
python3 -I -B verify_disk_limit.py
python3 -I -O -B verify_disk_limit.py
python3 -I -B -W error verify_disk_limit.py
sha256sum -c SHA256SUMS
```

The first command regenerates the original local certificates in dependency order. The second regenerates both beyond-companion certificates. The three isolated runs rebuild the fixed-radius certificate. The atom reconstruction is attempted only for `m <= 3`; certificate rows for `m = 4, 5, 6` therefore record `"atoms": null`, while their lower-bound and count data are present and checked. See [formalisation and open questions](FUTURE_BACK_UNLOCKS.md) for the next tests.
