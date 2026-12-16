# The rational abc cutoff at 12j + 62

The standalone `RationalAbc` library in the reading edition
[`1337isnot1337/alpoge-lean-deobfuscated`](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/tree/047631f8f9d7279aa479579e60ac30e918137ed5)
proves, for every $j\ge2$, a cutoff $B_j\le T_2(12j+65)$ above which
$(1-1/j)\log c<\log\operatorname{rad}(abc)$, and its own
[`Cutoff.lean`](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/047631f8f9d7279aa479579e60ac30e918137ed5/RationalAbc/Cutoff.lean)
records that the calculation actually reaches $12j+64$. Keeping the two heavy
inputs exactly as they are (`height_bound` and `instanceSize_bound`), the same
cutoff satisfies

$$
B_j\le T_2(12j+62)\qquad\text{for every } j\ge2,
$$

so wherever this one cutoff family is used, the two results it serves become

$$
c\le T_3(12n+87)\,\operatorname{rad}(abc)^{1+1/(n+1)}
\qquad\text{and}\qquad \texttt{LogGap 12 75},
$$

against $T_3(12n+90)$ and `LogGap 12 78` in the library. Through the height
bound as stated, $12j+61$ is out of reach. The three units are bookkeeping,
not new mathematics about abc; they seemed worth having because the bound is
explicit, and the library already invites the question by recording its one
unit of slack.

This came out of reading shah 'dib's commentary in
[#147](https://github.com/Foundation-0/math0/pull/147), which fixes the single
cutoff family in mind first and points straight at the `12j + 64`.

## Where the three units are

Write $q=\lfloor j/11\rfloor$, $h=4j-q-2$ and $n=2^h+1$. The
[height bound](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/047631f8f9d7279aa479579e60ac30e918137ed5/RationalAbc/Height.lean#L39-L41)
puts the cutoff below $2^E$ with

$$
E=2^{28}\,j^2(j+300)\,n^2K
$$

for any $K$ with $\texttt{explicitGrowth}\;n\;m\le m^K$ whenever $m\ge2^{n^2}$.
The library takes $K=2^{26}n$, bounds $j^2(j+300)\le2^{15+3q}$ and
$(2^h+1)^3\le2\cdot2^{3h}$ separately, and the floor terms cancel to $12j+64$.

**One unit from the cube.** Since $2^h\ge64$, $(2^h+1)^3\le(65/64)^3\,2^{3h}$,
and the block bound still has room for that factor:
$65^3\,j^2(j+300)\le2^{33+3q}$. At the worst point of the first block, $j=10$,
this reads $8{,}513{,}375{,}000\le8{,}589{,}934{,}592$, and successive block
maxima grow by less than a factor of 8, because with
$f(q)=(11q+10)^2(11q+310)$ the cubic $8f(q)-f(q+1)$ has coefficients
$106439, 401247, 275517, 9317$. With the library's own $K$ this gives
$12j+63$; $12j+62$ fails at $j=10$.

**Two units from the growth exponent.** The library shows
$(100m^3)^{200}\,3^{100n^2}\le m^{801}$. For $m\ge2^{n^2}$ and $n\ge65$ it is
already at most $m^{759}$, because $100^{200}\,3^{100n^2}\le2^{159n^2}$ once
$n^2\ge4225$, and $3^{100}<2^{159}$ keeps it true as $n$ grows. Taking
$K=530\cdot759\cdot g(n)$, with $g$ the library's `growthParameter`, puts $E$
under $2^{12j+62}$ for every $j\ge2$: directly for $j=2,3$, and for $j\ge4$
because there $n\ge16385$, $K\le34{,}195{,}258\,n$ and
$34{,}195{,}258\cdot16385^3\cdot31000\le2^{40}\cdot16384^3$. The exponent 758
is not admissible at $n=65$.

**Why not 61.** Testing $m=2^{n^2}$ shows that every admissible $K$ satisfies
$n^2K\ge530\,g(n)\log_2\!\big(100^{200}\,2^{600n^2}\,3^{100n^2}\big)$. With
$\log_23>1.58496$ (that is, $3^{100000}>2^{158496}$), at $j=10$ this puts $E$
above $1.9\cdot2^{181}$. So $12j+62$ is the floor of this route, and going
lower means reopening `height_bound` itself.

## What it changes downstream

[`logGap_of_bounded_cutoffs`](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/047631f8f9d7279aa479579e60ac30e918137ed5/RationalAbc/LogGap.lean)
turns a cutoff below $T_2(Aj+C)$ into `LogGap A (A + C + 1)`, here
$12+62+1=75$, and
[`abc_of_log_radical_bound`](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/047631f8f9d7279aa479579e60ac30e918137ed5/RationalAbc/Reduction.lean)
at $j=n+2$ adds one storey and one unit, $12(n+2)+62+1=12n+87$. Nothing else
in the chain moves, and nothing else is assumed: the standalone library reaches
`AbcInequality ∧ LogGap 12 78` from named hypotheses (section 8 of the
commentary in #147), so the sharper pair holds under exactly the same
hypotheses, and in any derivation that supplies `LogRadicalAbove` for this
cutoff. In Lean the change would sit in `Cutoff.lean` (the choice
of $K$ and the last `calc`) and in the two specialisations. I have not built
it, so everything above is checked in exact integer arithmetic, not by the
kernel.

## Two smaller checks

**The binary-form condition is one unit conservative.**
[`decompose_with_Y`](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/047631f8f9d7279aa479579e60ac30e918137ed5/RationalAbc/Membership/BinaryForms.lean#L125-L128)
asks $\delta+G\le2G'$ for $(Y(X+Y))^{G'}=h\,q_1+Y^G q_2$ with $h$ homogeneous
of degree $\delta\le G'$. The condition $\delta+G\le2G'+1$ suffices, and it is
sharp: for $h=X^\delta$ the monomial $X^{\delta-1}Y^{2G'-\delta+1}$ cannot be
reached at $\delta+G=2G'+2$. In the second membership stage
($G'=2\kappa+1$, $\delta\le\kappa$) the exponent $3\kappa+2$ could be
$3\kappa+3$. No constant downstream depends on it; it is recorded because the
commentary singles out exactly this bookkeeping. Checked by exact linear
algebra over $\mathbb Q$ on 560 instances.

**The Frobenius shift, independently.**
[`witt_derivative_prime_shift`](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/047631f8f9d7279aa479579e60ac30e918137ed5/RationalAbc/Elimination/WittRepresentationPrimeShift.lean)
says that in characteristic $p$ the $p$-th power of the derivative at Witt
level $i$ is the derivative at level $i+1$. Building the Witt addition
polynomials here from ghost components and reading off coefficients of
$Q(x+_W\eta)$ directly, the identity holds modulo $p$ in all 200 cases tried
($p=2,3,5$, up to three levels, $s=1,2$). It fails over $\mathbb Z$, where a
defect of $p$-adic valuation exactly 1 occurs, and with ordinary addition in
place of Witt addition the $p$-th power is zero modulo $p$. So it is the
carries that turn the nilpotent $p$-th power of a divided-power derivative
into a shift of level.

## Reproduce

```sh
cd studies/rational-abc-cutoff-constant
for mode in "-I -B" "-I -O -B" "-I -B -W error"; do
  PYTHONDONTWRITEBYTECODE=1 python3 $mode verify_study.py
  sha256sum -c SHA256SUMS
done
```

The verifier uses only the standard library and rewrites `CERT.json` byte for
byte on every run: 53 named checks, and 7 deliberately broken claims, each
rejected (the cutoff at $12j+61$ with the sharper $K$, at $12j+62$ with the
library's $K$, growth exponent 758, the binary-form condition at $+2$, a
skipped Witt level, a power below $p$, and the block bound at $2^{14}$).
