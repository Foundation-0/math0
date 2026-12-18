# Structural lemmas with the formal-conjectures definitions

`Erdos461Lemmas.lean` uses the definitions `smoothComponent` and `f` exactly as in [formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/461.lean), with the strict convention $p<t$. It imports Mathlib and was compiled with Lean 4.36.0 against Mathlib v4.36.0 (the shared `../../lean-env`), using

```sh
LEAN_PATH=<LEAN_PATH of a Mathlib v4.36.0 build> lean -DwarningAsError=true Erdos461Lemmas.lean
```

`../replay.sh --lean` writes the transcript `build.txt` here; it is not committed in this PR and no CI job builds this file. The source has no proof holes or custom axioms; every theorem is expected to depend only on `propext`, `Classical.choice` and `Quot.sound`, which `replay.sh --lean` checks when run.

* `smooth_mul_rough`: $n=s_t(n)\cdot r_t(n)$ for $n\ne0$, where $r_t$ is the product of the prime factors $\ge t$.
* `rough_prime_ge`, `rough_odd`: every prime factor of $r_t(n)$ is at least $t$, so $r_t(n)$ is odd for $t\ge3$.
* `fibre_spacing`: if $t\ge3$, $0<a<b$ and $s_t(a)=s_t(b)$, then $b-a\ge2s_t(a)$.
* `large_label_unique`: in a window $[n+1,n+t]$ with $t\ge3$, a value $s$ with $2s\ge t$ occurs at most once.
* `f_pos`: $f(n,t)\ge1$ for $t\ge1$.

These are the facts behind the threshold criterion in [PROOFS.md](../PROOFS.md#1-the-threshold-criterion). They say nothing about the size of $f$.
