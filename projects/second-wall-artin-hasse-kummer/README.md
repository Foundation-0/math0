# The second wall, the Artin–Hasse cure and Kummer irregularity

At the second wall a product of two lower coefficients supplies precisely the term we need. In the central binomial ratio a product of three lower coefficients can obscure the very divisibility we are looking for. Both effects become visible if we keep the logarithm and its exponential side by side.

## The quasimodular second wall

Put $a=(p-1)/2$, $M_j=ja$ and define

$$
L_m(q)=\frac{1}{(2m)!}\left(\frac{B_{2m}}{2m}-2\sum_{n\ge1}\sigma_{2m-1}(n)q^n\right),
\qquad \sum_{m\ge0}\Psi_{p,m}w^m=\exp\left(-p\sum_{m\ge1}L_m w^m\right).
$$

At $M_2=p-1$ we find

$$
\Psi_{p,p-1}(q)\equiv -pL_{p-1}(q)+\frac{p^2}{2}L_{(p-1)/2}(q)^2\pmod p.
$$

The congruence measures the valuation of the difference. For $p=5,7,11,13,17,19$ in that order, exact arithmetic over $\mathbb Q$ through $q^{20}$ gives $v_p(\Psi_{p,M_2})=-1$ in the constant term and minimum valuation $0$ in positive degrees. 

The linear error has valuation $0$ at the constant term and $1$ in positive degrees. Adding the square brings both to at least $1$ (the constant term has valuation $2$ at $p=17$ and $1$ at the other five primes). The full quadratic reaches $2$.

The dimensions of $S_{2p-2}$ are $(0,1,1,2,2,3)$. With normalised Eisenstein series, $E_{p-1}^2-E_{2p-2}$ vanishes at $5$ and gives a nonzero cusp form of valuation $2$ at each of the other five primes.

The first occurrences of valuations $0,-1,-2,-3$ are $M_1,M_2,M_3,M_4$. At $M_3=6,9,15,18,24,27$ the tempting cubic
$-pL_{3a}+p^2L_aL_{2a}-p^3L_a^3/6$ still leaves a unit error. Restricting to multiples of $a$ loses information. Across all six primes, truncating the exponential at order $j-1$ first fails at $M_j$ for $j=2,3,4$, and retaining **all** terms through order $j$ raises the error valuation from $0$ to $2$ there.

[The exact verifier](verify_paper3_m2.py) cross-checks the exponential recurrence against repeated multiplication of $\exp(-L)$ in [the six-prime certificate](PAPER3_M2_CERT.json). [The pure Init development](Paper3SecondWallM2.lean) in Lean v4.36.0 proves eight algebraic lemmas and eight checks on integer-scaled data through $q^{12}$ for $p=5,7,11,13$.

The eight algebraic lemmas are `Nat` binomial identities, associativity and `newton_second_order` over `Nat`. None is used by the eight `decide +kernel` checks (`Paper3SecondWallM2.lean:185-210`), and none proves the congruence displayed above. Lean therefore certifies the finite error valuations for $p=5,7,11,13$ through $q^{12}$ only: the congruence is a finite check for those primes, not a theorem for all $p$.

The axiom lists of the 16 theorems have not been audited. A theorem can inherit axioms from the core lemmas it cites (for example `Nat.left_distrib` in `massoc` and `Nat.eq_of_mul_eq_mul_left` in `vp_shift`), so the lists cannot be read off this file. This PR commits no `#print axioms` output or `leanchecker` log, and no CI job builds this lakefile, so no kernel replay is reproduced here.

## A single Fermat quotient across depths

For $x=np^r$ and signed upper indices take

$$
S_r=\sum_{k=0}^x\binom{x}{k}(-4)^{x-k}\binom{2k}{k}\binom{mx+sk}{sk}.
$$

At each step $u=np^{r-1}$ multiply cumulatively by the Artin–Hasse factor
$\exp(\sum_{i\ge1}(-u\log_p C)^{p^i}/p^i)$. Write $E$ for forward shift, $D_3=\prod_{j=3}^K(E-p^j)$ and $Q=\prod_{t\in\mathcal T}\prod_{j=1}^K(E^2-tp^jE+p^{2j+1})$ for the Frobenius traces $\mathcal T$.

At $K=p-1$ put $B=(K+1)r-\binom{K-1}{2}-|\mathcal T|K^2$. Let $R_r$ be the residue of $QD_3(E-1)S/p^{B-1}$ indexed by its last level. Restoring the floor $B$ requires the same $h$ at every depth,

$$
R_r+hA\equiv0\pmod p,\qquad h=\frac{C^{p-1}-1}{p}\bmod p,\qquad A=nS_0\prod_{t\in\mathcal T}(1-t).
$$

We checked every residue in 42 cases at three consecutive depths starting at $K-1+2K|\mathcal T|$. The genus-zero cases ($s=1,2$) admit a unique common $h$ in 30/30 tests. Even at $p=5,s=1,n=1$, changing $m$ from $0$ to $-26$ changes $h$ from $1$ to $4$, ruling out a universal $C_s$. In the CM cases only 2/12 admit a common root. At $(p,s,m,n)=(7,6,-1,1)$ the Frobenius filter gives $A=4$ while $R_r$ drifts through $(4,0,5)$. At $(5,6,1,1)$ even $A=0$ leaves $(4,0,0)$.

For the central sum ($m=0,n=1$) and its successive ratio $T$, $C=4$ cures both the $p$ and $p^2$ walls in the tests. At $p=5,K=4$ the filtered sum goes from $(11,16,21)$ to $(12,17,22)$. At the square wall, degree $25$ gains eight orders, $19\to27$. For $(K,r)=(23,22),(23,23),(24,23)$ the $D_3$ orders move from $(292,317,316)$ to $(299,323,323)$ against floors $(293,317,317)$.

## Where the irregular prime disappears

For odd $3\le d<p$ the central ratio satisfies the following coefficient test for the sampled primes from $5$ through $71$.

$$
\frac{[x^d]\log T}{p^d}\equiv-\frac{(2^d-2)B_{p-d}}{d^2}\pmod p.
$$

An irregular pair $(p,2k)$ therefore selects $d=K+1=p-2k$, or $K=p-2k-1$. Each logarithm gains one order at all three depths $K-1,K,K+1$.

| Pair | $K$ | $d$ | Filtered $\log T$ | Filtered $T$ and $S$ |
|---|---:|---:|---|---|
| $(37,32)$ | 4 | 5 | 13, 18, 23 | 13, 18, 23 |
| $(67,58)$ | 8 | 9 | 43, 52, 61 | 42, 51, 60 |
| $(59,44)$ | 14 | 15 | 118, 133, 148 | 117, 132, 147 |

The logarithm starts in degree three and has only odd degrees. The first nonlinear contribution to an odd degree is therefore cubic at $9=3+3+3$. The gain at $5<9$ survives exponentiation. At $9$ and $15$ products of lower odd terms mask it, restoring scaled residues $26\bmod67$ and $24\bmod59$. Conversely the regular prime $11$ already gives signed orders $(13,18)$ at $(m,n,s,K)=(-1,1,1,4)$. A signed gain alone cannot diagnose irregularity.

[The verifier](verify_artin_hasse_kummer_w4.py) records [the finite checks](artin_hasse_kummer_cert.json), including all odd degrees from $3$ through $\min(19,p-2)$ for the coefficient test. The computations leave the unrestricted congruences open.

## Reproduce

From this directory, with Lean v4.36.0 and Python 3 (standard library only, exact `int`/`Fraction`):

```bash
lake build
lake env leanchecker --fresh Paper3SecondWallM2   # not run in CI; see the audit note above
python3 -I -B verify_paper3_m2.py
python3 -I -B verify_artin_hasse_kummer_w4.py
sha256sum -c SHA256SUMS
```

Both Python verifiers rewrite their certificates (`PAPER3_M2_CERT.json`, `artin_hasse_kummer_cert.json`). `sha256sum -c SHA256SUMS` checks the committed files. On a two-core machine the two verifiers took about 233 s and 545 s respectively. The Lean file has not been built in this PR, so no Lean runtime is recorded.
