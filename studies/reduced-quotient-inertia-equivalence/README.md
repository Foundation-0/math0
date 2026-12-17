# Reduced quotient and inertia for Riesz charges on dependent sites

When the sites are affinely dependent, the quotient $F=-\log Q$ of Moran and Cordella ([arXiv:2612.22234](https://arxiv.org/abs/2612.22234)) is strictly concave along every barycentric fiber. Its critical points are therefore never local minima as soon as there are more sites than the affine span needs. They are saddles, or local maxima when $m\ge3$ and $\alpha<(m-2)/2$. The verifier's five-site space configuration with uniform weights at $\alpha=1/4$ is a local maximum. Maximising out the fiber removes exactly those directions. The reduced quotient $\widetilde F(x)=\max_{\lambda\in K_x}F(\lambda)$ has, at every equilibrium, the paper's own Hessian form and the inertia of the potential:

```math
\operatorname{Hess}\widetilde F=\frac1J\Bigl(2I-\frac1dS^{-1}\Bigr),\qquad \operatorname{In}\bigl(d^2F|_{T_\Delta}\bigr)=\operatorname{In}\bigl(\operatorname{Hess}V_\alpha|_\Pi\bigr)+(0,\ N-1-m,\ 0).
```

This holds for every $N$, every span dimension $m$ and every $\alpha>0$, degenerate equilibria included. The local-minimum equivalence of the paper's Proposition 7.2 then survives in corrected form: $p$ is a local minimum of $V_\alpha|_\Pi$ exactly when it is a local minimum of $\widetilde F$, with no nondegeneracy assumed.

## What the paper says

The paper is not in error. Section 2 begins "Throughout, $a_1,\dots,a_N$ are affinely independent", and Proposition 7.2 sits under that hypothesis; its converse half inverts $\Lambda$ by the inverse function theorem, which needs $\dim\Pi=N-1$. Section 10 itself notes that without independence "minima of the potential no longer correspond to maxima of a function on a simplex". The version that drops the hypothesis, together with a reduction by the infimum over the fiber, was a mistake in our own notes. Our earlier [Riesz simplex study](../riesz-simplex-open-questions/README.md) did not rely on it. It already took the supremum and observed the saddle at the square's centre, and its fiber-deficit inequality is the same Pythagorean split proved here.

The square shows the failure directly. With equal charges at the vertices of the unit square and the Coulomb exponent, the centre is a strict minimum of the potential in the plane, $\operatorname{Hess}V=2I$ when $q_i=R_i^{3/2}$, while along $v=(1,-1,1,-1)$ the quotient has curvature $-32/3$.

## Results

Full statements and proofs are in [THEOREMS_AND_PEEL.md](THEOREMS_AND_PEEL.md).

* **Fiber concavity.** For $x$ in the open hull, $F$ on the fiber $K_x$ is $\tfrac1r\log G$ composed with a projective change of variables, so it has one critical point, a nondegenerate maximum, and $\widetilde F$ is real-analytic. At a critical point $d^2F[v,v]=-\frac1{dJ}\sum_i\frac{R_i}{\lambda_i}(v_i-\lambda_i\tau)^2$ on $K$, with $\tau=\sum_iv_iR_i/J$.
* **Inertia law.** $d^2F$ splits as the reduced Hessian in $w=\sum_iv_ia_i$ minus a nonnegative fiber residual, by the Gauss–Markov identity with weights $R_i/\lambda_i$. Haynsworth additivity and Sylvester's law then give the displayed formula.
* **An ordered pair of envelopes.** $\widetilde F$ and $\alpha^{-1}\log V_\alpha$ are the maxima of the same Hölder pairing over the fiber and over the whole simplex. They touch only at equilibria, where $\alpha^{-1}\operatorname{Hess}\log V_\alpha-\operatorname{Hess}\widetilde F=\frac1{dJ}S^{-1}(2dS-I)^2\succeq0$. This sharpens Lemma 3.2 on a simplex as well.
* **Corrected Proposition 7.2.** The converse half goes through $\Theta(y)=\sum_i\Lambda_i(y)a_i$, whose differential at an equilibrium is $2dS$, invertible whatever the rank of the sites. The unqualified statement holds for a configuration exactly when the sites are independent or $V_\alpha|_\Pi$ has no local minimum. For every $N\ge m+2$ and $\alpha>(m-2)/2$, some positive charges make it fail.

## Reproduce

```sh
cd studies/reduced-quotient-inertia-equivalence
for mode in "-I -B" "-I -O -B" "-I -B -W error"; do
  PYTHONDONTWRITEBYTECODE=1 python3 $mode verify_reduced_quotient.py
  sha256sum -c SHA256SUMS
done
```

The verifier uses only the standard library, about ten seconds per run. It makes 116,821 exact rational checks over 2,164 equilibria: triangles as the independent control, quadrilaterals, pentagons, hexagons and octagons in the plane, sites on a line and in space, a degenerate Coulomb equilibrium, a vanishing fourth charge, and six rejected wrong claims. A small floating-point section maximises $F$ along the fiber directly and confirms the Hessian of $\widetilde F$ by finite differences. It reports booleans only, so the certificate is byte-identical across the three modes.

## Open

Whether four sites in convex position can give three local minima (two are known), and whether minima stay nondegenerate when the sites are dependent, are not settled here. The paper's Proposition 7.3 argues along chords in $\lambda$, and the reduction does not carry that argument over.

## Files

| File | Content |
|---|---|
| [THEOREMS_AND_PEEL.md](THEOREMS_AND_PEEL.md) | Diagnosis, Theorems 1–3 with proofs, verifier map, why-peel, neighbouring directions |
| [FUTURE_BACK_UNLOCKS.md](FUTURE_BACK_UNLOCKS.md) | Follow-up questions with their kill tests |
| [verify_reduced_quotient.py](verify_reduced_quotient.py) | Exact verifier, standard library only |
| [REDUCED_QUOTIENT_CERT.json](REDUCED_QUOTIENT_CERT.json) | Certificate written by the verifier |
| [SHA256SUMS](SHA256SUMS) | Checksums of the files above |
