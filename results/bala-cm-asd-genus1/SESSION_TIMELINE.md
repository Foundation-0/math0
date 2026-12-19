# Session Timeline: All-$r$ Genus-1 CM Modular ASD, $s=6$ Split Jacobian, and the Exact $p=5$ Locus

Faithful phase-by-phase reconstruction of the derivation session (wall-clock window 17m 35s). Log-line references and internal labels are intentionally omitted; the phases, pivots and artifacts below are the substance.

## Phase 0 — Environment grounding
Read the prior handoff documents to lock the summand conventions
($v_{m,s}(N;c)=\sum_{k=0}^N \binom{N}{k}c^{N-k}\binom{2k}{k}\binom{mN+sk}{sk}$, $\Delta_r=v_{m,s}(np^r;c)-v_{m,s}(np^{r-1};c)$, $\Delta_0=0$) and inspected the toolchain (C++ compiler, Lean 4.36.0, fresh axiom checker). Strategic lock: run a fast exact depth-5 C++ grid *first* to expose sharpness walls and false extrapolations before attempting a proof.

## Phase 1 — Deep exact grid and immediate $s=6$ falsification
A C++ depth-5 grid (`__int128` intermediates mod $p^{14}$, common-denominator ratio accumulation with one final unit inversion) covered $s\in\{3,4,6\}$, $p\in\{5,7,11,13,17,19\}$, nine signed shifts, $n\in\{1,2,3\}$, $r\le 5$ — 486 rows, 1,296 genus-1 checks, all passing at $2r-1$ for $s\in\{3,4\}$. Crucial falsification: at $s=6$ and distinct-trace primes ($p\equiv 7\pmod{12}$), the product Euler factor dropped one full power from $2r-1$ to $2r-2$ (orders 6 and 8 at $r=4,5$, witnessed at $p=7, m=-1, n=1$), killing the naive extrapolation within the first two minutes. An independent exact-integer scan with zero shared modular code cross-checked small depths.

## Phase 2 — Algebraic derivation window
Two clean mathematical breakthroughs:
1. **Constant-term extraction and Poisson kernel.** For $m<0$ (extended to all $m$ by $p$-adic polynomial continuity), $v_{m,s}(N;-4)=\operatorname{CT}(G X^N)$ with $G=-t/(1-t)$, $F=t^s(2+z+z^{-1})-4$, $X=G^mF$. Since the Cartier operator fixes $G$, the lower scale is $\operatorname{CT}(G\,\sigma(X^{N/p}))$, giving $d_r=\Delta_r/N\equiv T_r(G(H_F+mH_G))\pmod{p^r}$. Pairing $j$ with $k-j$ mod $p^{\nu_p(k)}$ shows $GH_G$ is an integral Euler derivative. Factoring $F=-(1+y)^2(1-\alpha z)(1-\alpha/z)$ with $y^2=1-t^s$, $\alpha=(1-y)/(1+y)$, the Poisson kernel $P=1+\sum_{j\ge1}\alpha^j(z^j+z^{-j})$ satisfies $PF=-4y$, and the exact single-variable weight $\theta=-GH_\alpha$ survives: $d_r\equiv T_r(P\theta)\pmod{p^r}$.
2. **Integral pole reduction, formal-group logarithm, high-index continuity.** Strict $\mathbb{Z}_p$-integrality of the reduction $\theta\in\sum_{1\le i<s,\,2i\ne s}\mathbb{Z}_p\,\omega_i+D\mathbb{Z}_p[[t]]$ via $Y=\sigma y$, $A,B=(1\pm y)^p$, $R=(1+Y)/(A+B)$, $U=(1-A)/(Y+B)$, the odd expansion $H_\alpha=\frac4p\sum U^{2j+1}/(2j+1)$, the pole bound $l\le p-2+2k(p-1)$ at order $k$, and the differentiated reduction $f_{l+2}=\frac{2}{sl}Df_l+\frac{sl-2i}{sl}f_l$ with total denominator loss $\le\lfloor\log_p l\rfloor$. Low indices $i<s/2$ map to the good-reduction CM models and use the formal-group Frobenius equation; high indices $j=s-i$ split by $p\equiv\pm1\pmod s$, with the unit ratio $U(h)=W(ph+b)/W(h)$ proved continuous via $U(h+p^d)\equiv U(h)\pmod{p^{d+1}}$ in the inert case — no ordinarity hypothesis anywhere.

## Phase 3 — Sharpness probes and refutation of the $p\mid m$ upgrade
On the initial grid ($n\le3$) every $p\mid m$ shift appeared to gain an extra digit. A wider sweep ($n=4..24$, 1,764 rows) produced 128 counterexamples; at $p=m=13$, $n=5$ both genus-1 steps attain the exact sharp floor $[3,5,7,9]$. Three witness triples were added to the canonical replay dataset: 495 rows / 2,090 recurrence evaluations (1,320 genus-1 + 440 equal-trace $s=6$ + 330 product $s=6$). A Horner-direction bug in the first verifier run was caught immediately by exact-oracle parity and fixed in one line.

## Phase 4 — Prior-art audit, $p=5$ locus verifier, Lean axiom minimization
Thirteen targeted literature searches anchored citations (Atkin–Swinnerton-Dyer/Honda, Li–Long, Li–Long–Tu, Sun–Tauraso, Osburn–Sahu–Straub, the OEIS families, LMFDB 36.2.a.a and 32.2.a.a). A decoupled $p=5$ locus verifier certified the five Hensel lifts mod 125, the signed filters at $m=-1$, 40 one-digit lifts through depth $R=5$ against an independent Laurent constant-term oracle, 1,620 ball samples, 936 fixed-$M$ shifted bounds, and 3 negative controls. The Lean core was iterated eight times from a `grind`-based draft down to pure `import Init` with zero warnings and axiom lists `7 [] + 5 [propext]`, confirmed by `leanchecker --fresh` RC=0.

## Phase 5 — Stronger $s=6$ obstruction, interior bridge verifier, symbolic self-audit
At $s=6, p=7, n=1, r=3$, the two choices $m=1,2$ force any putative single integer trace to be $10$ and $38$ mod 49 respectively — no single quadratic recurrence unifies the two eigenspaces. An interior-mechanism verifier reconstructed $H_\alpha$ independently and checked 202 Cartier coefficients and 40 $PF=-4y$ transfers; dropping the measure $G$ failed 38 of 40, proving it load-bearing. A final line-by-line symbolic self-audit closed two exposition gaps in the pole-reduction section that no numerical replay could detect.

## Dependency and verification boundary map

| Claim node | Status | Artifact |
|---|---|---|
| Tate-twist scaling, split degree-4 expansion, pole-reduction identity, Poisson constant mode, $p=5$ roots/filters, depth arithmetic (12 algebraic identities) | Kernel-checked Lean 4.36.0 (`7 [] + 5 [propext]`) | `CmAsdCore.lean` |
| Theorem 1 ($s\in\{3,4\}$, all $m,n,p\ge5,r\ge2$: $(Q_a\Delta)_r\in p^{2r-1}\mathbb{Z}_p$) | Written proof + exact replay | `FINDINGS.md` §§1–4; 1,320 grid checks; 1,848 table + 1,041 integer checks; 202 Cartier + 40 transfer checks |
| Theorem 2 ($s=6$: equal-trace $2r-1$; product $2r-2$ for $r\ge4$, sharp at $p=7$) | Written proof + exact replay | `FINDINGS.md` §4; 440 + 330 grid checks; forced traces $10\not\equiv38\pmod{49}$; exact orders 6, 8 |
| Theorem 3 (exact $p=5$ locus $\bigcup_{b\in B_s^*}(b+5^{R+2}\mathbb{Z}_5)$) | Written proof + exact replay | `FINDINGS.md` §5; 40 lifts, 1,620 ball samples, 936 bounds, 3 negative controls |
| Inert-prime staircase $\lfloor5r/2\rfloor-2$ and higher Tate-twist tower $Q_a^{(2)}Q_a^{(1)}\Delta_r\in p^{3r-4}\mathbb{Z}_p$ | Empirical conjecture + exact probe | `probe_inert_digit.py` (409/409 and 268/268 checks, sharp minima); all-$r$ proof open |
| Universal Lean formalization of Theorems 1–3 | Open | Requires formal series, $p$-adic continuity, $U(h)$ continuity, elliptic formal-group Frobenius |
