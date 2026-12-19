# Erdős #1160 through $2^{12}$, odd orders and prime powers

Independently of the conclusion of [Heugh v5](https://doi.org/10.5281/zenodo.24912759), the comparison $g(n)\le b(k)=g(2^k)$ at the least endpoint $k=\lceil\log_2n\rceil$ holds for every odd $n$, for every $n\le2^{12}$ and for every power of two. These are subcases of Heugh's theorem; no priority is claimed. The proofs use published group counts and standard group theory, and they do not cover the even mixed orders above 4096, which the [hardening notes](../README.md) treat.

**Endpoint supply.** Krull–Remak–Schmidt makes $P\mapsto P\times C_2$ injective on 2-group classes, so $b$ is nondecreasing; $n=1$ and $n=2^k$ follow. Higman's construction (central elementary abelian kernel equal to the Frattini subgroup over an elementary abelian quotient of rank $d$) gives
$b(k)\ge E(k)=\sum_{d=1}^k\lceil [D(d);k-d]_2/|\mathrm{GL}_d(2)|\rceil$ with $D(d)=d(d+1)/2$, and $b(k)\ge2^{Q(k)}$, $Q(k)=2k^3/27-4k^2/9$.

**Through 4096.** The OEIS b-file and Horn's catalogue agree through 2047; below 4096 Horn's table is missing exactly 2048 and 3072. The strict-interior maxima for $k=2,\ldots,11$ are $1,2,5,15,52,231,1543,20169,1090235,408641062$, and the largest known count in $(2048,4096)$ is $g(2560)=409978059$. At 3072 the count splits by Sylow structure: a normal Sylow 3-subgroup gives at most $2^{10}b(10)$ groups, a normal Sylow 2-subgroup at most $729\,b(10)$, and otherwise $S_3$ acts on a kernel of order 512 with per-kernel cost at most $2087354105856$ (at $d=8$), so
$g(3072)\le 49487367289\cdot1753+10494213\cdot2087354105856=21905225344632268945<1057757010876089922270=E(12)\le b(12)$.
No count of the groups of order 2048 is needed, and $g(3072)$ is not computed.

**Odd prime powers.** Peeling central Frattini lines gives $g(p^b)\le\sum_d p^{bd(b-d)/2}$, with an alternating-plus-linear first step at odd $p$. This closes $k\ge27$ analytically; the oracles cover all 1,165 pairs with $p^b<2^{26}$, $b\ge2$.

**Other odd orders.** By Feit–Thompson every odd-order group is soluble; an ordered chief-series word with cut marks, a Sylow-coset bound on module types and restriction to the Sylow subgroup give
$g(n)\le W\prod_ip_i^{(a_i^3-a_i)/6}\prod_{i<j}\min(p_i,p_j)^{a_ia_j}$. This beats $2^{Q(k)}$ for $k\ge61$ (the inequality $74k^2\ge4332k+6498$ is in [Finite.lean](../lean/Finite.lean)). For $13\le k\le60$ the two odd-band traversals cover 77,574 shape/endpoint pairs by rearrangement against the least primes $3,5,7,\ldots$; the smallest slack is 15 bits, at $k=14$, shape $(7,1)$.

## Replay

`../replay.sh` always replays [odd_a.py](odd_a.py) and [odd_b.py](odd_b.py) against [odd-bands.json](odd-bands.json); they read only [certificate.json](certificate.json). `../replay.sh --catalogue` runs [fetch.sh](fetch.sh), which downloads the [OEIS A000001 b-file](https://oeis.org/A000001/b000001.txt) and [Horn's raw JSON](https://groups.quendi.de/gap/grps.json) and checks them against [sources.sha256](sources.sha256); the tables are not redistributed. It then reproduces `certificate.json` byte for byte with [oracle_a.py](oracle_a.py) (product formulas, OEIS below 2048 and Horn above) and [oracle_b.py](oracle_b.py) (Gaussian Pascal recurrence, factored Sylow valuation, Horn's fields throughout) in all three interpreter modes, and [controls.py](controls.py) detects 32/32 algorithm mutations and rejects bare assertions, true division and floats in all five files.

The two oracles import no code from each other or from the v5 supplement. They share the mathematical specification and the external catalogue data, so they are not independent classifications of the groups.
