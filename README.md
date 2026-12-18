# Erdős #311: the rate bound $c_*<0.81272134509199892$ and where the method stops

This branch of `Foundation-0/math0` (`palomar/erdos-311-record`) holds one Lean 4.33.1 and Mathlib package, [`studies/erdos-311-record/`](studies/erdos-311-record/), prepared for registry submission. For $\delta(N)$ the least nonzero $|1-\sum_{n\in A}1/n|$ over $A\subseteq\{1,\ldots,N\}$, it formalises the core of a paper proof that $\liminf_{N\to\infty}(-\log\delta(N))/N<0.81272134509199892$, a dual witness showing the same method cannot pass $0.8127213450919989$, and the density bound behind the statement that $\delta(n)>e^{-9n/10}$ on a set of lower density at least $3/5$. The problem stays open. The paper proof, the certificates and the original four Lean projects are in [Foundation-0/math0#185](https://github.com/Foundation-0/math0/pull/185).

The rest of the repository is left out of this branch so that whole-repository Lean checks see only this package. Its [README](studies/erdos-311-record/README.md) gives the theorem statements, exactly what is and is not formalised, the AI disclosure and the reproduction steps.

## Quick check

```bash
studies/erdos-311-record/scripts/check.sh            # includes leanchecker --fresh, which replays Mathlib
studies/erdos-311-record/scripts/check.sh --quick    # everything else
```

## Licence

Apache-2.0, see [`LICENSE`](LICENSE).
