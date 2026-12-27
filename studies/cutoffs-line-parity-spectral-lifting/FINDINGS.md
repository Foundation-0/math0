# Cutoffs, line parity and spectral lifting

## Classifications

* For factorial zero-padded binary languages containing the singleton, $P(N)=C(N)$ for every $N\ge4$ iff the language is free binary or forbids exactly adjacent ones.
* Infinite Ostrowski charts pass at every cutoff iff all effective caps equal one. The first larger cap at zero-based $i$ fails at $\max(4,F_{i+2}+1)$.
* For $k$-bonacci, $k\ge3$, precisely $4\le N\le2^{k-1}$ pass. The first failure has $(C,P)=(2^k,2^k-2)$.
* Zeckendorf and binary pass throughout. Lucas, ternary, decimal and Pell never pass. Tribonacci passes only at four and plastic only at 7 through 11.
* $2F_n-F_{a+1}F_{b+1}=F_{a-2}F_{b-2}$ for $a+b=n+1$ and $a,b\ge2$ is a two-dimensional Gram identity. $2=\beta+\beta^{-2}$ alone cannot force equality.
* At every width $m$ the reflected Laver endomorphism masks are exactly $2^i-1$ for $0\le i\le m$.

## Line-all-even sets

* Every nonidentity affine involution occurs on a spanning example iff its fixed space has positive dimension. Unpaired vectors span at every center.
* The 34-point control has affine group $C_2\times C_2$. Copying its caps yields $16d-14$ points for every $d\ge3$, hence minimum size $\Theta(d)$.
* In three-space octahedral rotations require at least 48 points and icosahedral rotations at least 60. The unrestricted minimum stays open.
* The full grid replays give zero spanning cube solutions and two reflected box solutions. After the specified filters the minimum remaining direction counts are 22 and 3 for cube spans 3 and 4, and 5 for the box.

## Cycles and signs

* $T=\sum_\xi\operatorname{Re}\operatorname{tr}(C_\xi^*B_\xi A_\xi^*)$ is vertex-gauge invariant. Independent edge phases can change it. The compact twist range $(-4\lambda abc,0)$ uses the supplied analytic hypotheses and $\lambda abc>0$.
* $\mathbb F_2^{2^k}/\mathrm{RM}(1,k)\simeq B^2_{\rm norm}$ has $2^k-k-1$ independent bits. Exactly $2N$ sign words lift for $N=2^k$. Each check is a signed triangle.
* For $\rho=\|Hy/N\|_\infty$ and signs $y$, $\min_{a\in\mathbb Z^N}\|y-Ha\|_2^2=N\min(1,2-2\rho)$. The arithmetic series congruence remains open.

[Report and scope](NEW_MATH_BEDROCK_REPORT.md) · [Reproduction](README.md)
42 Lean theorems passed fresh replay. Three Python modes agreed on 1,046,902 checks including 22 rejected controls.
