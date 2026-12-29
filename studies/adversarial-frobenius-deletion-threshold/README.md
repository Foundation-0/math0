# Sharp Frobenius theorem under adversarial generator deletions

Let $1\le t<D$, $m>D+t$, and $h\ge 1$. Start with the generators
$$
\{m\}\cup\{hm+1,\ldots,hm+D+t\}.
$$
Keep $m$ and delete any $t$ of the other generators. Write
$$
m-2=(K-1)D+s,\qquad 0\le s<D,
$$
and set
$$
q=\begin{cases}
t,&K\le 3,\\
\min\bigl(t,\lfloor s/(K-3)\rfloor\bigr),&K>3.
\end{cases}
$$
Then the exact maximum Frobenius number over all deletion patterns is
$$
F_{\max}=Khm+2q-1.
$$
An explicit maximiser retains precisely the positive offsets
$$
W=[\max(1,q),D+q]\setminus\{2q-1\}.
$$

For example, $D=9$, $t=3$, $m=31$, $h=1$ gives $K=4$ and $q=2$. Deleting offsets $1,3,12$ attains $F=127$, whereas deleting the three largest offsets gives only $123$.

## Formalisation

`AdversarialFrobenius.lean` is a standalone Lean 4.36.0 development using only `Init`, with no Mathlib imports, no `sorry`, no custom axioms, no `native_decide` and no `partial` definitions. Its public theorems are `pack`, `pair`, `small`, `triple`, `pad`, `cover`, `upper`, `sharp` and `threshold`.

The central covering lemma `cover` bounds a multiple sumset conditional on a missing small sum. Two reflection arguments, formalised through `pair` and `triple`, force enough distinct missing offsets to contradict the density hypothesis. Induction then extends coverage, giving the universal representability statement `upper`. For sharpness, `worst` constructs the maximising offset set; it forbids offset sum $2q-1$, while any representation wrapping around modulo $m$ would require a sum exceeding $(K-1)(D+q)$. The theorem `threshold` packages both universal coverage above the threshold and the matching obstruction one below it.

The density boundary is sharp for universal finiteness: at $D=t$, retaining only even offsets and taking even $m$ produces an unbounded Frobenius number.

## Exact Python verification

`verify_adversarial_frobenius.py` computes the actual Apéry minima modulo $m$ with Dijkstra's algorithm and evaluates the exact Frobenius number. It checks the formula against every deletion pattern over 1,240 parameter cases (519,182 patterns in total), certifying both the explicit maximiser and the maximum over all patterns. Negative controls reject endpoint-only formulas and verify failure of finiteness at the density boundary. The script uses exact integer arithmetic only, with no floating-point operations and no `assert` statements, and prints `1240 cases, 519182 patterns passed`. Its output is byte-identical across standard, optimised and warnings-as-errors interpreter modes.

## Verification status

The Lean development compiles under Lean 4.36.0 with `-DwarningAsError=true` and exit status 0. Every public theorem depends only on a subset of `[propext, Classical.choice, Quot.sound]`, and both `leanchecker -v` and `leanchecker --fresh` exit 0. The Python script passes its three-run exact-arithmetic cross-check.

Ritter (1997) and Elizeche–Tripathi (2026) study related deletion problems preserving Frobenius numbers. Literature searches found no matching maximum formula. Publication priority remains unverified, and the work has not been peer reviewed.
