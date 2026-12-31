# Divisor sharpness, scaled circuit counting, and rational abstract interpretation

**Main finding.** For the divisor question in Remark 4.3 of Ben-Aroya and Ta-Shma (2013), the best factor uniform over prime powers is exactly 1, even for arbitrarily high dimension, a single rational pole, full field generation, and degree divided by genus tending to zero. At fixed $q=16$, any universally valid field-specific factor is below $17/15$, improving the repository obstruction of 12. A separate finite bound has equality under a specified principal-divisor hypothesis.

N0 denotes a source finding or reproduction. N1 denotes an independently derived result or implemented certificate, with no literature-priority claim. OBSTRUCTION marks a failed hypothesis or transfer.

## A · Function fields and Boolean circuits

### Sharp factor and finite equality

Write $N$ for the rational point count and $K=\dim L(G)$. The paper asks whether $K>\ell$ can force $N\le(q+1)\deg(G)/f(\ell)$ with $f\to\infty$.

**N1.** Start with $z_0=x$ over $\mathbb F_q(x)$ and adjoin $z_i^q-z_i=(x^q-x)z_{i-1}$. All finite rational fibers split and infinity is totally ramified. At level $i$ use the unique pole $P$ and $G=dP$. Distinct pole residues give
$$d=1+q+\cdots+q^i,\qquad K=i+2,\qquad N=q^{i+1}+1=(q-1)d+2,\qquad 2g=iq^{i+1}-d+1.$$
The basis $1,x,z_1,\ldots,z_i$ generates the field. Thus $d/g\to0$ at fixed $q$, while $(q+1)d/N<(q+1)/(q-1)$. Taking $q$ arbitrarily large proves uniform sharpness using Lemma 4.2. Even $\varepsilon\sqrt q\to0$ is possible with $\varepsilon=d/(N-1)$ and $q=4^i$. Open Problem 4.7 remains unresolved.

**N1.** When the other $y=N-1$ rational places are precisely the simple zeros of $h$ with only pole $yP$, the linear map $f\mapsto(f^q-f)/h$ loses at most one dimension per step. Iteration gives $y(1+\cdots+q^{K-2})\le q^{K-1}d$. This tower attains it. For $q=16,i=2$ the witness has $(d,K,g)=(273,4,3960)$.

| Bound for that witness | Maximum permitted $N$ |
|---|---:|
| N0 · Lemma 4.2 | 4641 |
| N0 · Inverted Griesmer inequality | 4369 |
| N1 · Principal divisor of the affine points | **4097**, attained |

See `DIVISOR_PROOFS.md` and `verify_divisor_kannan_exact.py`. There were 346 parameter checks, with independent residue enumeration in 77 cases. Shifting the final equation by 1 preserves its pole order and changes each tested affine fiber from 16 points to zero.

**N0 / N1.** The repository arithmetic was replayed independently, including both genus parities, two presentations of the field of order 16, the split-fiber tests and small-bias examples. Using every guaranteed split place lowers 12 to $34/3$ within its construction. Its second theorem's closure-preserving multiplier drops from 3 to 2. `TOC_BOUNDS.md` covers the published construction, comparison bounds and the shifted Castelnuovo estimate, deriving a $1/64$ constant multiplying Theorem 4.1's minimum for $K\ge2$, binary extension fields and $0<\varepsilon\le1/2$. **OBSTRUCTION.** With $K=1$ the literal designed-parameter statement fails on a Hermitian family. The census of 4,095 nonzero linear forms certifies Griesmer equality for $[65,3,60]_{16}$.

### The scaled Kannan sketch

**N0.** A three-page sketch counts circuits, finds the first missing truth table by extendible prefixes, and evaluates its bit. Put $a=\lceil\log_2 n\rceil$, $s=2^{a^2}$. Under **P = NP** it gives a language in deterministic $n^{O(\log n)}$ time with slice complexity exceeding $s$ for every $n\ge256$. **OBSTRUCTION.** The sketch contains no lattice basis, packing, covering-radius or shortest-vector operator.

**N1.** Counting minimal circuits modulo internal gate labels gives $\log_2 F(m,s)<s(\log_2 s+3/2)$ for $s\ge2049$, $1\le m\le s/128$. The shorter table fits continuously from **42**, with failure at 41 for this count. This changes the construction's starting slices. It neither establishes P = NP nor computes the large missing tables. Two independent two-input enumerations find the first missing table 0110 at three gates and none at four. See `SCALED_AUDIT.md` and `verify_divisor_kannan_exact.py`.

## B · The rational verifier

**N1.** The independent straight-line Python IR maps instructions to shared rational affine forms, linear maps, effects and input origins, then checks output contracts. It enforces permissions, live loans, single-use mutable versions and one-shot Reader resumptions. Interval Newton checks zero exclusion and root retention. Finite rational semantics exclude NaN and infinity.

| Certificate or limit | Evidence in `tensor_continuum_absint.py` |
|---|---|
| N0 · Box adjunction, order, widening, narrowing and correlated products | Includes 6,561 explicit product witnesses |
| N1 · Reflection preserves mass and energy. Periodic upwind preserves positivity and mass, with squared gain $1/3$ on centered data | A row rearrangement breaks mass |
| N1 · Damped Cayley spin step preserves $S^2$ and has gain at most $2/3$ for $z\ge999/1000$. Quaternion Cayley on $S^3$ has gain 1 | OBSTRUCTION · fixed poles forbid global strict contraction |
| N1 · Harmonic BAOAB with shared noise has weighted gains 1 and at most $943/1000$ over one and two steps | The two-step test fails at $942/1000$ |
| N1 · Two isolated metric roots. On $[15/8,4]$, $f\in[1/225,33/64]$ and curvature $K\ge1351/131072$ | A shifted interval crosses the outer root |

`ABSINT_PROOFS.md` distinguishes proofs from finite controls. `RationalAbsIntSoundness.lean` gives pure `Init` statements and proofs for the lattice, rational arithmetic, conditional Newton retention and affine transfer. The 53 theorems are compiled and kernel-checked.

## C · Metadata only

**N0.** The bioRxiv API returned 200 for *Explainable universal approximation through networks of manifolds*, v2 dated 2026-12-24. The full-text PDF request timed out with zero bytes. The JATS link returned front matter only with a matching abstract. See `receipts/biorxiv.json` and `verify_biorxiv_audit.py`.

**N1 · Synthetic test only.** For finite histories mapped to projected keys and then to a scalar lookup, the optimal uniform error is half the largest within-key target range. Holding key and target frequencies fixed, swapping one lag changes this error from 0 to $1/3$. This tests a necessary information condition. It verifies no paper-level theorem, state-count comparison or biological mechanism.

## Reproduction

Run `CUDA_VISIBLE_DEVICES="" python3 -I -B run_r4_all.py`, then `sha256sum -c SHA256SUMS`. The runner writes `R4.txt`. All nine child runs pass with byte-identical outputs across the three requested modes for each verifier. There are zero bare assertions and 102 rejected mutations per complete suite including seven harness controls.
