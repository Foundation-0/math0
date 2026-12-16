# Formalisation and open questions

Start with the finite ring. Each proof has a small example on which an incorrect hypothesis changes the answer.

* **`PureQCompanionShielding`**. Prove the scaled determinant identity over $\mathbb Q[T]/(T^d)$, then the triangular cyclic basis and both endpoint identities. Recover ranks 228 and 252 from the second certificate. The naive skew block must fail $Y^{10}=0$. Check dependencies for any use of choice.
* **`BauerVertexM1`**. Maximise $\sum y_j^2$ on the zero-sum slice of the unit cube $[-1,1]^n$. An odd vertex has a zero coordinate. Lift the bound $2\lfloor n/2\rfloor$ to the exact count using imaginary pairs.
* **`SchurCohnOddWall`**. Formalise the reflected polynomial step for arbitrary $M$, including a vanishing top coefficient. Test the strict radius hypothesis against the roots-of-unity construction at $\varepsilon=1$.
* **KMS duality**. Prove the quadrinomial factorisation, simplicity of the unit roots and positive residue identity uniformly in $M$. Extend the rational congruence checks through $M=12$ and vary the target moments to $-\alpha r^k$.
* **Non-normal companions**. For each fixed multiplicity, impose the column norm constraint as a second-order cone constraint. Track the nonlinear factorisation conditions separately. Compare the sufficient bound with the periodic symbol for $M\ge4$. The scalar disk restriction must restore the Fejér–Riesz lower bound.
* **Nine degrees**. The [fixed-radius calculation](DISK_LIMIT.md) proves the continuous limit and extends the 558-slot witness strictly inside the half disk. Can a count below 558 satisfy the same moments? An exclusion must include arbitrary complex lists with repetitions and zero padding.
* **Seven atoms**. Compare $d=5$ and $d=6$ by eliminating the real and imaginary parts of $c_5,c_6,c_7$ under the disk inequalities. For $d=6$ impose $c_5=0$. A feasible radius separating the two cases disproves parity equality. Numerical convergence to $c_5=c_7=0,c_6=3/8$ leaves this open.
