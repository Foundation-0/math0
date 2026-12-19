# Finite-field proofs of the two exclusions

The Lean files [Exclusions.lean](../lean/Exclusions.lean) and [Quarters.lean](../lean/Quarters.lean) give an elementary argument for both lines, including the stronger exclusion of a fourth power for \(q=4n+1>5\). All sums below run over \(t\in\mathbf F_q\), with \(q\) prime.

## Coefficient extraction

For \(0\le j<2(q-1)\), the sum of \(t^j\) is zero except at \(j=q-1\), where it is \(-1\). Indeed the zero exponent sums to \(q=0\) in the field, and exponents above \(q-1\) reduce by \(q-1\) even at zero. By the binomial theorem, for \(0\le a,b<q-1\),

\[
\sum_t t^a(1-t)^b=-(-1)^{q-1-a}\binom b{q-1-a},
\]

where the binomial coefficient is zero above its support. This is the theorem **mixedPowerSum**.

## Thirds

Suppose \(q=3n+1\) with \(n>0\), hence \(n\) even. If \((n!)^3=-1\), reflection gives \((2n)!\,n!=-1\), so \(\binom{2n}n=1\). Set \(S(t)=1+t^n+t^{2n}\). The coefficient formula gives

\[
\sum_t S(t)S(1-t)=-1-1-\binom{2n}n=-3.
\]

Away from zero, \(t^n\) is a cube root of unity, so \(S(t)=3\) when \(t^n=1\) and zero otherwise. Also \(S(0)=1\). Therefore the same sum is \(6+9K\), where \(K\) counts the \(t\) with \(t^n=(1-t)^n=1\). Neither zero nor one qualifies. Thus \(q\mid K+1\) while \(0<K+1<q\), a contradiction. This proves **thirds_cube_excluded** and in particular **thirds_excluded**.

## Quarters

Suppose \(q=4n+1\) with \(n>1\). Set \(C=(-1)^n\binom{2n}n\) and consider the polynomial

\[
F(t)=C(t^{4n}-t^{2n})+(t^n-t^{3n})(1-t)^{2n}.
\]

The coefficient formula gives two different moments,

\[
\sum_t F(t)=-C+C=0,\qquad
\sum_t tF(t)=(-1)^{n-1}\binom{2n}{n-1}\ne0.
\]

The latter binomial coefficient divides \((2n)!\), and \(2n<q\).

If \(C^2=-1\), then \(F\) takes only the values \(0,4C\). In fact \(F(0)=F(1)=0\). At all other \(t\), write \(a=t^n\) and \(b=(1-t)^{2n}\), so \(a^4=b^2=1\) and \(F(t)=(1-a^2)(C+ab)\). If \(a^2=1\) this is zero. If \(a^2=-1\), then \((ab)^2=C^2\) and \(ab=\pm C\).

Since \(4C\ne0\), the vanishing sum forces the support size to be a multiple of \(q\). The support omits zero, forcing it to be empty, contrary to the nonzero first moment. Thus \(\binom{2n}n^2\ne-1\), the assertion **quarters_choose_excluded**.

Reflection gives \(((2n)!)^2=-1\). The relation \((2n)!=\binom{2n}n(n!)^2\) now rules out \((n!)^4=1\) by **quarters_fourth_excluded**. In particular \(n!\ne-1\) in the field. For \(n=1\), \(5\nmid 2\), completing **quarters_excluded**.
