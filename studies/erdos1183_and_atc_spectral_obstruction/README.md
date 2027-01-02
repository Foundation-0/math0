# Erdős 1183(i) Exact Rank Findings and ATC Cyclic-Intersection Spectral Obstructions

Exact, pure-stdlib (`int`/`Fraction`, zero floats) machine verification of new sharpenings on top of two prior works:

- **Jacob Budnitz**, *Erdős 1183(i): Linear Bound for Monochromatic Sublattices* (Jan 1 2027) — resolves Erdős–Ulam Problem 1183(i), $f(n)=\Theta(n)$, via a single infinite rank colouring $\chi(A)=w(|A|)$.
- **`blakestone-x/math`**, *Arithmetic Tensor Curve (ATC): Finite Noisy Cyclic Intersections* (Blake Stone, Dec 31 2026) — finite-noise stability certificate via the regularized Fredholm polynomial $P_M(z)$.

All results below are original exact computations extending that prior work; every claim is checked by `verify_erdos1183_and_atc_collision.py`. Full derivations: `DISCOVERY_MAP_ERDOS1183_AND_ATC_COLLISION.md`.

## Verified results

### Part A — Erdős 1183(i) (Budnitz)

- **A1 — Exact $\mathrm{prk}(n)$ for $n=0..19$ and complete chain-tight classification.** Since Budnitz Prop 7 gives $d_i = P_v(i+1)-P_v(i)\ge 1$, the excess $e_v(n)=P_v(n)-(n+1)$ is hereditary (non-decreasing), so an exhaustive excess-tree search with $e_{\max}=2$ certifies $\mathrm{prk}(0..19)=[1,2,3,4,5,6,7,8,9,10,11,13,14,15,16,17,18,19,20,22]$. First break of $\mathrm{prk}(n)=n+1$ at $n=11$ ($\mathrm{prk}(11)=13$); second excess jump at $n=19$ ($\mathrm{prk}(19)=22$, witness `00011001011100101100`), giving $\Gamma\ge 22/20 = 11/10$. Chain-tight word counts for $n=0..11$: $[1,2,3,5,7,10,12,13,12,6,2,0]$. Complete classification: $f_{\mathrm{rank}}(n)=\lceil(n+1)/2\rceil$ **iff** $n\in\{0..10,12,14,16,18\}$; for every $n\ge 19$, $f_{\mathrm{rank}}(n)\ge\lceil(n+1)/2\rceil+1$ permanently.
- **A2 — Sharp linear Lyapunov constant for Lemma 10.** For $B_v=(c-\beta\rho_v)F_v$ with contraction ratio $\alpha$ and cap $\rho_v\le\rho_{\max}$, the terminal and expanding conditions hold **iff** $\alpha>1+\rho_{\max}$ and $c\ge c_{\min}=\frac{\alpha-1+\rho_{\max}}{\alpha-1-\rho_{\max}}$. At Budnitz's $(\alpha=4,\rho_{\max}=1/2)$: $c_{\min}=7/5$ (vs the original $2$), with $\beta=4/5$; also $\alpha=3\Rightarrow c=5/3$ and $\alpha=2\Rightarrow c=3$. Propagating $7/5$ through Prop 11 and the optimal Lemma 5 prefix cut on Budnitz's p. 19 bound $31(N+1)$ cuts the Theorem 1 $K$-coefficient from $261$ to $243/5=48.6$ (at $\theta=32$) and $236/5=47.2$ in the limit — an exact $1305/236\approx 5.53\times$ constant sharpening.
- **A3 — Lemma 12 monotone ideal-coupling involution.** Exhaustively verified over all $400$ monotone interval pairs of $P_2\sqcup P_2$ ($9$ ideals): exact involution, exact uniform marginal, exact $X\subseteq Y'$.

### Part B — ATC cyclic intersections (blakestone-x/math)

- **B1 — Double-exponential sharpening of the Eq. (3) error bound.** Saddle-point optimal Cauchy radius $r^*=\sqrt{(M+1)/B}$ upgrades truncation decay from $e^{2BR^2}2^{-M}$ to super-exponential $\frac{1}{1-R\sqrt{B/(M+1)}}\left(\frac{eBR^2}{M+1}\right)^{(M+1)/2}$ — beats Eq. (3) by $>10^7\times$ at $(B{=}1,R{=}2,M{=}59)$ and $>10^{18}\times$ at $(B{=}2,R{=}4,M{=}299)$. Optimal noise circle $\rho^*=\frac{M}{M+B+1}$ eliminates the $2^{M+1}$ penalty into the polynomial $((M+B+1)/(B+1))^{B+1}$ — beats Eq. (3) by $>5\cdot10^7\times$ at $(B{=}2,R{=}2,M{=}40)$ and $>10^{18}\times$ at $M{=}80$.
- **B2 — Multiplicity-$m$ Puiseux/Hankel phase transition and exact RNS Prony recovery.** For a cyclotomic $m$-cluster $\lambda_k=\lambda_0+\Delta\zeta_m^k$ ($m=2..5$): centered moments vanish through $m-1$ with $b_m^{(c)}=m\Delta^m$, and $\det H_m(b)=(-1)^{(m-1)(m-2)/2}\,m^m\,(\lambda_0^m-(-\Delta)^m)^2\,\Delta^{m(m-1)}$ exactly. Sharp noise phase transition $\Delta_{\mathrm{crit}}(\epsilon,m)=(\epsilon/m)^{1/m}$. On exact integer traces ($r=3$, eigenvalues $\{2,5,11\}$), RNS Hankel/Prony modulo $p_1=1009$, $p_2=1013$ recovers the exact characteristic polynomial $(110,-87,18)$ with zero error in just $2r=6$ moments.
- **B3 — Non-cyclic and non-abelian group generalization.** On $(\mathbb{Z}/2\mathbb{Z})^3$ ($|G|=8$, $\exp(G)=2$), single-element cyclic powers separate at most $2$ character classes (vs $8/8$ for the full orthogonal Gram matrix). $D_4$ and $Q_8$ share identical $5\times5$ character tables (blind at $n=1$), yet the exact $b_2$ Frobenius–Schur indicator $\nu_2(\chi)=\frac{1}{|G|}\sum_g\chi(g^2)$ separates their 2D irreps cleanly ($+1$ for $D_4$ vs $-1$ for $Q_8$, gap $2$); $\nu_2=[1,1,1]$ on $S_3$.

## Adversarial traps (6/6 caught)

| Trap | Content |
|---|---|
| T1 | Erdős-1183 chain-tight breaks at $n=11$ ($\mathrm{prk}=13$) and $n=19$ ($\mathrm{prk}=22$) |
| T2 | Lemma 10 Lyapunov barrier at $\alpha=3/2\le 1+\rho_{\max}$ — no valid $c$ exists |
| T3 | Non-monotone Lemma 12 interval ($U\not\subseteq U'$) escapes $[C',U']$ |
| T4 | Subcritical $m=4$ cluster indistinguishable below $\Delta_{\mathrm{crit}}$ ($1/2500<1/2000$) |
| T5 | $D_4$ vs $Q_8$ $n=1$ character-table blindness |
| T6 | Small-prime $p=7$ RNS Prony wrap (recovery fails) |

## Replay

Pure Python 3 standard library, CPU-only, no network, no floats, no bare asserts:

```sh
python3 -I -B verify_erdos1183_and_atc_collision.py
python3 -I -O -B verify_erdos1183_and_atc_collision.py
python3 -I -B -W error verify_erdos1183_and_atc_collision.py
```

All three modes exit `0` with byte-identical stdout: `checks: 6/6`, `traps: 6/6`.
