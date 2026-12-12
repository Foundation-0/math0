# Exponential systems on closed boxes

Use Python 3.11+ with the standard library. The independent C11 certificate
checker requires GMP. From this directory, run

```sh
export CUDA_VISIBLE_DEVICES='' WEIGHTS=0 PYTHONDONTWRITEBYTECODE=1
python3 -I -B solve.py '{"box":[[-4,0]],"eq":["x0*e0+1/4"],"gt":["-x0-1"]}'
python3 -I -B solve.py '{"box":[[0,2],[0,4]],"eq":["e1-e0**2","x0*e0-1"]}'
python3 -I -B solve.py '{"box":[[0,4],[0,4]],"eq":["12*x0-2*x1-e0","13*x1-3*x0-2*e1"]}'
python3 -I -B theory.py '["all","x",["some","y",["=",["exp","x"],"y"]]]'
```

## Input and certificates

Use integer endpoints or rational strings such as `"1/4"`. The lists `eq`,
`gt` and `ge` mean equal to, strictly greater than and greater than or equal
to zero. All conditions hold simultaneously. Use `x0,x1,...` for coordinates,
`e0,e1,...` for their exponentials, `+ - *`, natural powers `**` and division
by nonzero rational constants. The parser walks expression trees without
executing input.

`solve(problem, max_nodes=2048, depth=40)` returns rational enclosures.
A `sat` result needs one certified solution. An `unsat` result requires
exhaustive exclusion. A positive `unresolved` count means root enumeration
is incomplete. With no witness this gives `unknown`. A `witness` is a point
without an isolation claim. A `linear` result has no free coordinates.
`simple` denotes a nonsingular root **in the reduced coordinates**.
`tangent` includes a certified order for a univariate equation at zero.

1. Extract homogeneous linear equations and positive exponential binomials
   $\exp(vx)=c$. Split the rational targets by gcd into pairwise coprime
   bases. The kernel of the valuation matrix gives exact log relations.
   For $e_0=2,e_1=4$ the resulting row is $(2,-1)$, whereas $2,3$ certify
   two independent logarithms. An inconsistent left-kernel equation excludes
   the whole box. Every integral row $u$ in `relations` certifies $ux=0$
   and $\prod e_j^{u_j}=1$.
2. Use a rational nullspace basis $B$ and substitute $x=Bt$ into both
   polynomials and exponents. Check the eliminated box faces as inequalities.
   This removes graph equations whose ordinary Jacobian rows coincide.
3. For each box $X$ with centre $c$, enclose exponentials by positive Taylor
   sums with geometric remainder, range reduction and outward dyadic rounding.
   Exclude by signs. For a square system with preconditioner $C$ invertible,
   form the interval Newton operator in Krawczyk form
   $K=c-CF(c)+(I-CJ(X))(X-c)$.
   Intersect with $K$ or bisect. Inclusion $K\subseteq X$ and
   $\|I-CJ(X)\|_\infty<1$ certify a unique root and nonsingular exponential
   Jacobian. The reported `contraction` is the rational norm bound on the
   certifying parent box. For origin contact through order eight, exact
   vanishing of lower derivatives and a sign-definite first nonzero derivative
   on the interval certify isolation by Taylor's theorem.
4. `differential_rank` gives lower and upper bounds, equal when determined.
   The upper bound comes from the rational chart. Independent log targets
   and nonzero coordinates give lower bounds. For a two-variable graph whose
   exponentials are homogeneous polynomials of the same positive degree,
   unequal coordinates also certify rank two. On a rational line $x=ut$,
   each exponential would be $a_jt^d$. A nontrivial integer relation with
   nonzero coefficient sum then makes $t$ algebraic, contradicting Schanuel
   at this nonzero point. A zero sum would force equal coordinates. This
   test resolves all four coupled equilibria below. The ordinary analytic
   Jacobian alone does not determine field-differential rank.

## General first-order path

`theory.decide(f, limit=None)` accepts closed tuples, with JSON arrays as
the CLI spelling. Terms use variables, 0, 1, binary `+`, `*` and unary `exp`.
Formulas use `=`, `<`, `not`, `and`, `or`, and `all` or `some` with a variable
and body. A finite limit bounds deferred instantiations per branch and
allows a result of `None`. Pass `--complete` to `solve.py` to translate an
unresolved existential box directly to a sentence and run without a limit.
This decides existence only. It need not produce root enclosures.

The unbounded algorithm uses the complete axiom scheme in Corollary 1.4.
It searches for contradictions with each polarity of the sentence by
iterative deepening. A FIFO interleaves universal instantiations and a
surjective enumeration of supremum axioms with parameters. Existentials
receive fresh names. Each function value receives a name as well, so
universal instances cover nested terms. Ground congruence closure handles
equality. Every finite refutation is eventually covered. This is an
executable use of the corollary's axiomatization, with no claim of
reproducing the 1996 implementation details. Tableau search can take
impractical time and memory. The measured suite uses the interval path,
plus separate small quantified regression tests.

## Independent native check

```sh
export ENGINE_BIN="$(mktemp -d)"
cc -std=c11 -O3 -Wall -Wextra -Werror realbox.c -lgmp -o "$ENGINE_BIN/realbox"
printf '1 1/2 3/5 2 1 1 1 -1 0 0\n' | "$ENGINE_BIN/realbox"
python3 -I -B test.py
```

This checks $xe^x-1=0$ on $[1/2,3/5]$ and prints `unique`. Input is $n$,
then $n$ endpoint pairs, then $n$ equations. Each equation starts with the
term count. Each term is its rational coefficient followed by $n$ coordinate
powers and $n$ exponential powers. Limits are 1–8 variables, endpoints in
$[-16,16]$, up to 4,096 terms per equation, powers 0–32 and at most 126
characters per token. The checker uses 96 Taylor terms after the constant,
a tail bound, and a rational inverse of the midpoint **interval Jacobian**.
It reports `unique`, `excluded` or `unknown` on the supplied box.

The 21 cases in `test.py` visited 209 boxes and isolated 21 roots. C certified
13 unreduced simple-root boxes independently after expansion by $10^{-8}$.
The negative Lambert case $xe^x=-1/4$ has two roots on $[-4,0]$, versus
none at $-1/2$. The dimensionless coupled heat balances
$12x-2y=e^x$, $13y-3x=2e^y$ give $(0.13224,0.22275)$,
$(0.63680,2.87561)$, $(3.71900,1.70240)$ and $(3.69393,2.06231)$ on
$[0,4]^2$. A cold-side constraint $y\le1$ keeps just the first.
The orders of $e^x-1-x$ and $e^x-1-x-x^2/2$ at zero are two and three.

## Source operators

[OpenAI, *Schanuel's conjecture*, December 11 edition](https://github.com/openai/math/blob/main/preprints/Schanuels-conjecture-December-11-2026/build/main.tex#L344-L406)
cites Macintyre and Wilkie (1996, pp. 441–467) for the reduction.
Theorem 1.1 (`sc`), Corollary 1.4 (`real`) and Theorem 1.5 (`diff`) give
the following operators.

```tex
\begin{theorem}[Schanuel's conjecture]\label{sc}
For any $z=(z_1,\dots,z_m)\in\C^m$,
\[
    \td_{\Q}\Q(z_1,\dots,z_m,e^{z_1},\dots,e^{z_m})
       \ \ge\ \operatorname{rk}_{\Q} z .
\]
\end{theorem}
\begin{corollary}[The real exponential field]\label{real}
The first-order theory of $(\R,<,+,\cdot,\exp)$ is decidable.
It is axiomatized by the ordered field axioms, definable completeness
and $\exp'=\exp$, $\exp(0)=1$. Here definable completeness means that
every nonempty definable set of field elements bounded above has
a supremum, allowing parameters. We use the definable symbols
$0,1,\le$ freely.
\end{corollary}

To test this chain rule, consider the field differential
\[
               w(z)=dz-\frac{d(e^z)}{e^z}\in\Omega^1_{\C/\Q}.
\]
Here $d$ is the universal derivation into the space of K\"ahler
differentials.

\begin{theorem}[Differential independence]\label{diff}
For any finite complex tuple $z$, the complex span of the $w(z_j)$
has dimension $\operatorname{rk}_{\Q}z$. Equivalently, for each
additive $f:\C\to\C$ there is a field derivation $\delta$ on $\C$
with $\delta z-\delta(e^z)/e^z=f(z)$ for every $z$.
\end{theorem}
```
