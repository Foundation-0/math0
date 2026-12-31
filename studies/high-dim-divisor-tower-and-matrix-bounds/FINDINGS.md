# The sharp factor at fixed field size

For every fixed prime power $q$, the largest limiting ratio $N(F)/\deg G$ as $\dim L(G)$ grows is $q-1$. It remains attainable when $\deg G/g(F)\to0$ and the sections generate the field. Thus the sharp asymptotic denominator in Ben-Aroya and Ta-Shma's Remark 4.3 is $(q+1)/(q-1)$, or $17/15$ over $\mathbb F_{16}$.

## Why the small degree condition still allows equality in the limit

Take $y_0=x$ and $y_i^q-y_i=(x^q-x)y_{i-1}$. The multiplier vanishes over every finite rational value of $x$, so all these places split at every step. At the unique point over infinity take the divisor of degree $D=(q^{k+1}-1)/(q-1)$.

At level $k$ the dimension is $k+2$, the rational point count is $q^{k+1}+1$, and $2g+D=1+kq^{k+1}$. This gives $D/g<2/(k-1)$ for $k>1$. Counting vanishing orders gives the matching upper limit. Castelnuovo's genus bound allows these parameters.

The [divisor proof](divisor_tower.md) also gives a construction above the second Garcia–Stichtenoth tower. The rational family supplies the missing lower inequality for Homma's projective constant $D(q)=q-1$ when combined with the upper bound of Beelen, Montanucci and Vicino.

## Two matrix bounds

The [triage](open_conjectures_triage.md) covers all 26 statements. For the two Eisenstein lift questions, the [minor count](matrix_bounds.md) applies to every lift. The nuclear norm bound holds through $k=15$, extending the source's range through 9. The Schatten power bound holds through $k=6$ for every depth at least 3, extending the uniform range through 4.

| Depth | Largest consecutive $k$ proved here |
| --- | --- |
| 3 | 10 |
| 4 | 8 |
| 5 to 8 | 7 |
| 9 and above | 6 |

The unbounded matrix conjectures remain unresolved. The literature check establishes no priority claim. Lean checks the divisor arithmetic from the geometric inputs. The function field and matrix arguments are written proofs with exact computational checks. Neither has had independent peer review.
