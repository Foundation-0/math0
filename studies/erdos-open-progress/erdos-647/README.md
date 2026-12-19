# Erdős #647

Open. Is there an integer $n>24$ with $\max_{1\le m<n}(m+\tau(m))\le n+2$, equivalently $\tau(n-k)\le k+2$ for every $1\le k<n$? Call such an $n$ a barrier; equality is allowed, and $n=24$ is one. No barrier above 24 is found here and none is excluded in general. What follows are Lean-checked exclusions of infinite families, a finite search of 4,096 congruence families past $10^{22}$, two excluded windows of length $10^{15}$, and written analytic bounds that locate how far a growing divisor sieve can go before false positives stop shrinking.

The statement follows the [problem page](https://www.erdosproblems.com/647) and the [formal-conjectures entry](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/647.lean). Prior finite work: Idén's direct sieve to $10^{12}$ and residue searches to about $9.17\cdot10^{18}$ ([forum](https://www.erdosproblems.com/forum/thread/647), [frontier extension](https://github.com/bentrd/erdos647-frontier-extension)); a kernel-checked exclusion to $10^9$ ([Mian and Siddique](https://arxiv.org/abs/2608.17880)) and a reported kernel-checked extension to $10^{13}$ ([post 9284](https://www.erdosproblems.com/forum/thread/647#post-9284)); and Veljjanoski's contiguous GPU exclusion to $10^{22}$ ([post 9012](https://www.erdosproblems.com/forum/thread/647#post-9012), [code](https://github.com/veljjanoski/erdos647)), which is the frontier the searches below start from and do not re-enter. Analytically, [Kenny Choi's proof notes](https://github.com/debussie/erdos647-small-values/blob/main/Proof.pdf) already bound barriers in $(X,2X]$ by $X\exp(-c\sqrt{\log X})$, and the [Yi Yu preprint](https://aixiv.online/abs/2612.01337) gives stretched-exponential bounds at higher heights. The proof-claims tab showed zero claims on 18 December 2026.

## Infinite families excluded in Lean

[lean/Obstruction647.lean](lean/Obstruction647.lean) (Lean 4.37.1, core only, no Mathlib) proves for every barrier $n>24$ that $360360\mid n$ and that $n/k-1$ is prime for each $k\in\{1,2,3,4,6,12\}$, recovering the known necessary conditions; residues 2 and 8 modulo 12 are therefore impossible. For these $k$ it excludes $n=ka^t$ with $t\ge2$, and $n=k(a^t-b^t+1)$ with $a>b\ge0$, $t\ge3$ (for $t=2$ with $a\ge b+2$). With an unbounded shift: for $0<k<a-b$ and $D_r=a^{3^r}-b^{3^r}$, $kD_i\mid kD_{i+1}$ and $(kD_i)^2<kD_{i+1}$ double the divisor count at each stage, so $\tau(kD_r)\ge2^{r+1}\tau(k)$ and $n=k(D_r+1)$ is impossible once $2^{r+1}\tau(k)>k+2$. The [theorem guide](lean/README.md) states each of the nine audited declarations; nothing supplies such a chain for an arbitrary large $n$.

## A targeted search above $10^{22}$

All **2,910,205,825** integers with
$$
10^{22}+10^{15}<n\le10^{30},\qquad 360360\mid n,\qquad \prod_{17\le p\le61}p\ \Big|\ n(n+2)
$$
are excluded. The second condition picks $n\equiv0$ or $-2$ independently at 12 primes, giving 4,096 classes modulo $1407460576312883651799240$; these choices avoid every one of the 13 shifts $k\in\{1,2,3,4,5,6,8,9,10,12,18,20,24\}$ (the divisors $k\mid360360$, $k\le24$, with $4\tau(k)>k+2$) at those primes. For primes $67\le p\le2003$, $n\equiv k\bmod p$ forces $kp\mid n-k$ with $n-k>(kp)^2$, so $\tau(n-k)\ge4\tau(k)>k+2$. By the Lean reduction the 360360 condition can be dropped from the statement. This is **not** a contiguous exclusion up to $10^{30}$.

[oracle_lanes.py](oracle_lanes.py) lifts classes prime by prime, strikes progressions in byte arrays, strips the 13-smooth part and certifies composites by base-2 Fermat failures; [oracle_bits.py](oracle_bits.py) splits the prime product into complementary divisors, intersects periodic bit masks, strips only primes in the shift and uses a base-3 strong probable-prime test as a composite witness. They share no code, never read a probable-prime pass as primality, and exit nonzero on any unresolved candidate. Both leave the same 1,199,744 integers after strikes (SHA-256 of the sorted decimal list `0329896ab0c47f8669b0fcf4795b477800e155bf041062d3d465811d76d0603a`), with first refutations on the shift list distributed as

| Shift | 1 | 2 | 3 | 4 | 5 | 6 | 8 | 9 | 12 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Count | 960,036 | 191,848 | 38,155 | 7,771 | 1,568 | 298 | 59 | 8 | 1 |

The single survivor to shift 12 on the list, $n=176131537700074724313493267320$, has $(\tau(n-k))_{k=1}^{12}=(2,4,4,6,4,8,8,10,8,8,16,48)$; its true first failure is at $k=11$, off the list, where $n-11=11\cdot103\cdot8836269601\cdot17592933406005473$ has 16 divisors. [prime_proofs.json](prime_proofs.json) carries the 12 factorizations and 98 recursive primality certificates; [verify_orders.py](verify_orders.py) checks full order bottom-up and [verify_lucas.py](verify_lucas.py) recurses top-down with separate powering and gcd code and builds the actual divisor sets. [make_certificate.py](make_certificate.py) used GNU `factor` for discovery only. No depth record is claimed, since a strike can remove a number by a later shift.

The earlier exact windows $(10^{22},10^{22}+10^{15}]$ and $(10^{30},10^{30}+10^{15}]$, each with 2,775,002,775 grid points and zero unresolved, together with a family defeating every fixed paired-divisor cutoff and a fixed-depth result conditional on Dickson's conjecture, are in [intervals/](intervals/README.md). Taking the GPU computation as reported, the first window gives $n>10^{22}+10^{15}$ for any barrier.

## How far a growing sieve can go

Put $L=\log X$, $B=e^Y$, and let $\tau_B(m)$ count the divisors of the full $B$-smooth part of $m$. For absolute $c,C,\eta>0$ and sufficiently large $Y\le c\sqrt L$, in $(X,2X]$:

| Bound | Statement | Proof |
|---|---|---|
| Upper | $O(Xe^{-\eta Y})$ integers pass $\tau(d)\le k+2$ for every $k<n$ and every squarefree $d\mid n-k$, $d\le B$ | [sieve/AP.md](sieve/AP.md), adapting Choi's method with a contour estimate for the truncated polynomials |
| Lower | $\ge Xe^{-CY}$ integers pass $2\tau_B(n-k)\le k+2$ at every shift and the true $2\tau(n-k)\le k$ for $k>L^3$, yet have $\tau(n-1)\ge4$ | [sieve/Endpoint.md](sieve/Endpoint.md); a simpler proof below the endpoint in [sieve/Growing.md](sieve/Growing.md) |
| Prime first shift | with $Y=c_1L^{1/4}$, $\ge Xe^{-C_1Y}/L$ such integers have $n-1$ prime but fail at $k=2$ | [sieve/Prime.md](sieve/Prime.md) |

So the paired test with divisors up to $B$ admits $X\exp(-\Theta(Y))$ false positives throughout this range, and at $Y=c\sqrt L$ the lower bound is still $X^{1-o(1)}$. The lower bound concerns truncated tests and implies nothing about genuine barriers. The difficult step in Endpoint.md is moving a very small probability from independent prime residues to actual integers: a block sieve gives relative error for a fixed factor record, and inclusion–exclusion over failed shifts stops on each branch at the first crossing of the hit-product budget, charged only to the preceding failures, with a tilt by the hit product to the power $1/Y$ and conditional divisor moments controlling the omitted primes and the true tail. The prime variant uses the prime number theorem in progressions with the possible exceptional character retained, a Selberg upper sieve, and a prime $q>B$ dividing $n-2$ to force the failure. Requiring both of the first two true shifts on the forced grid would already need $n/2-1$ and $n-1$ prime together, a Sophie Germain–type condition; since the problem asks for one example, this is a limitation of the method, not an impossibility.

AP.md also gives a bound uniform over CRT progressions: for $N$ terms with step at most $\exp((\log N)^D)$, $l=\log N$ and $T=l^{\log2}\exp(A\sqrt{\log l})$, all but $O_{A,D}(N\exp(-\eta\sqrt l))$ terms have at least $\eta\sqrt l$ shifts $k\ge T$ with a squarefree $d\mid n-k$, $d\le\exp(C\sqrt l)$, $\tau(d)>k+T$. This bounds genuine barriers on many chosen progressions; the exceptional count still grows without bound.

## Where it stops

There is no witness and no uniform disproof. The Lean file covers the structural exclusions only; the finite search covers chosen classes, not an interval; the analytic bounds are written proofs that have not had external review, and confidence in them is medium. Neither the finite exclusion nor the exceptional-set estimates remove all possible barriers.

## Reproduction

```sh
timeout -k 5 15 python3 -I -B audit.py
(cd lean && timeout -k 5 420 bash verify.sh)
timeout -k 5 4200 bash replay.sh
```

[audit.py](audit.py) statically checks every Python file here for floats, true division and bare `assert`, rejects bytecode caches, compares the saved search and certificate logs across the three modes (`-I -B`, `-I -O -B`, `-I -B -W error`) and across implementations, and inspects the Lean log. The two certificate verifiers and the audit were rerun for packaging in all three modes from outside this folder with identical output and exit status 0 ([verification.log](verification.log)). The searches reject 97 and 60 invalid local objections and each certificate verifier rejects 110 mutations, 377 negative checks per mode. [replay.sh](replay.sh) reruns the full CRT-class search (each of the six oracle runs is bounded by a 600 s timeout; the whole replay by 4200 s) and overwrites the logs; it was not rerun for packaging. Python uses only the standard library.

The Lean file builds with Lean 4.37.1 and no dependencies; `verify.sh` runs `lake build` and `lake env leanchecker --fresh -v Obstruction647`, both returning 0 in the fresh run recorded in [lean/build.log](lean/build.log). The nine audited theorems depend only on `propext`, `Classical.choice` and `Quot.sound`, with no proof placeholders and no `native_decide`. No claim of priority is made.
