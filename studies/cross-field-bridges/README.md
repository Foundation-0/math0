# Which math0 results carry over to other fields?

This study reads the 58 open result pull requests and the merged studies of this repository and asks one question of each: is there an object in another field that the theorem describes exactly? It lists 15 such bridges. Five were tested here with exact arithmetic. Ten are stated with their map and a first test, and were not run. Seven tempting links are rejected because they rest on shared words only.

A bridge counts only if both sides are written down as explicit objects and the map between them runs as a computation. No entry below is a claim that a result is new. Every entry stays at "treat as known" until someone reads the outside literature in full.

A second pass, in [PEELING.md](PEELING.md), asks what kind of thing each tested bridge is. Its answer is that all five are translations between two names for one object, and that such a translation is worth only what moves across it. That pass also explains the odd peak found in R1 and turns it into a family with a tested prediction. Read the status column below with that in mind.

A third pass, in [WHY_PEEL_AND_UNLOCKS.md](WHY_PEEL_AND_UNLOCKS.md), asks why of each finding until the answer is a textbook fact. It proves that the value drops right after the tiling point in every rank from two up, which completes the peak. The questions it leaves are in [FUTURE_BACK_UNLOCKS.md](FUTURE_BACK_UNLOCKS.md), each with a kill test.

The theorems of that pass are packaged as a study of their own, `studies/davenport-cube-tiling-peak` (pull request 274), with a Lean file, an exact verifier and a workflow. This folder keeps the record of how they were found.

Snapshot: main at `b56aa33`, open pull requests as of 19 December 2026.

## The bridges at a glance

| Id | math0 result | Outside object | Status | What is already known |
|---|---|---|---|---|
| R1 | Interval-weighted Davenport constants (#251, #242) | Shortest vectors of modular lattices, as in lattice cryptography | Ran here | The restatement is elementary. With labels removed the object is a cube packing on a torus, studied as perfect codes in the maximum metric. |
| R2 | Three-support Davenport constant of a rectangle (#208) | Largest circuit of an integer program with two rows | Ran here | The link is published (Kuhlmann, Oertel, Wengiel 2026). The exact value is the new part. |
| R3 | Exact 2-adic orbit laws (#216, #231) | Full-period nonlinear random number generators | Ran here | The period follows from known 2-adic ergodic theory. |
| R4 | Maximum frustration of clique books (#219, #244, #256) | Highest ground-state energy of a small spin glass | Ran here | The link is textbook. Part of the family overlaps Gadouleau and Zeng 2026. |
| R5 | Trace law for a sheared two-arc loop (#258) | Stability of periodic lens and magnet cells | Ran here | The special case is the textbook alternating-gradient condition. |
| S1 | Schatten-4 spectrum of sign matrices (#229, #245) | Total squared correlation of binary spreading codes | Stated | The minimum is likely the Karystinos and Pados bound. |
| S2 | Signed Schur networks, Laurent-jet realization (#217, #248) | Circuit synthesis from response data | Stated | Not searched. |
| S3 | Causal-interval reconstruction (#204) | Error correction for a computed function | Stated | Not searched. |
| S4 | Wells of Riesz energy (#225) | Trap sites in crystals of repelling particles | Stated | Not searched. |
| S5 | Synchronizing interval-rotation automata (#233) | Orienting parts without sensors | Stated | Not searched. |
| S6 | Krein hierarchy, four-point witness (#209, #201) | Tests for tree-like distance data | Stated | Not searched. |
| S7 | Variance and influence in degree 2 (#209) | Classical simulation of one-query quantum algorithms | Stated | The general conjecture now has a claimed proof (Turturean 2026). |
| S8 | Zero index of power sums (#201) | Termination of linear loops | Stated | Covered in part by the atlas in #211. |
| S9 | Parametric unsatisfiability certificates (#213, #222, #230, #255) | Cutoff proofs in verification | Stated | Not searched. |
| S10 | Pick-matrix inertia equals winding (#203) | Counting unstable poles from data | Stated | Classical (Krein and Langer). |

Pull request #211 already maps the number theory that follows from the upstream abc formalisation. This study covers the other direction, out of mathematics, and does not repeat that atlas.

## Bridges tested here

Each probe is a standalone Python file in [probes](probes) that uses integers and exact fractions only and shares no code with the study it tests. [verify.sh](verify.sh) runs every probe in three interpreter modes. A second checker, written without sight of the probes, is in [verification](verification), and [AUDIT_LOG.md](AUDIT_LOG.md) records every run.

### R1. Weighted zero-sums are shortest vectors of a lattice

**Source.** `interval_weighted_davenport_peak` (#251) and the rank-two spectrum (#242). $D_q(G)$ is the least length at which every sequence in $G$ has a nonempty zero sum with weights in $\{\pm1,\dots,\pm(q-1)\}$.

**Map.** Write a sequence of $k$ elements of $(\mathbb Z/n)^R$ as the columns of an $R\times k$ matrix $A$. Its kernel lattice is $L(A)=\{a\in\mathbb Z^k : Aa\equiv 0 \bmod n\}$. The sequence has no weighted zero sum exactly when the shortest nonzero vector of $L(A)$ has largest entry at least $q$. So

$$D_q(C_n^R)\le k \iff \mu(n,R,k)<q,\qquad \mu(n,R,k)=\max_A \lambda_\infty(L(A)).$$

$L(A)$ is the lattice of the Short Integer Solution problem, on which much lattice cryptography rests. The number $\mu$ is the exact worst case of that problem: the largest shortest vector any matrix can force. Minkowski's theorem gives only the upper bound $\mu\le\lfloor n^{R/k}\rfloor$.

**What ran.** [probe_lattice_sis.py](probes/probe_lattice_sis.py) computes $\mu(n,2,3)$ for $2\le n\le 20$ by exhaustive search. The values match the source theorem for $m=2$ and $m=3$. The exact value sits below Minkowski's bound at ten of the nineteen moduli. The rank-three peak of #251 at $n=7,8,9$ is reproduced by this independent route.

| $n$ | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| exact $\mu(n,2,3)$ | 1 | 1 | 2 | 2 | 2 | 3 | 4 | 3 | 4 | 4 | 4 | 4 | 5 | 5 | 5 | 5 | 6 | 6 | 6 |
| Minkowski bound | 1 | 2 | 2 | 2 | 3 | 3 | 4 | 4 | 4 | 4 | 5 | 5 | 5 | 6 | 6 | 6 | 6 | 7 | 7 |

**A lead for the source study.** The table is not monotone: $\mu(8,2,3)=4$ but $\mu(9,2,3)=3$. In the source's language, $D_4(C_7^2)=3$, $D_4(C_8^2)=4$ and $D_4(C_9^2)=3$. This is an isolated peak in rank two at $q=4$, which is outside the family $q=(m-1)m^{R-1}$ that #251 treats. The witness at $n=8$ is the sequence $(1,0),(0,1),(2,4)$. It is exact for this range only.

The second pass explains it. At $n=8$ the eight cubes of side 4 around the kernel points tile the torus exactly. The same happens at every $n=m^{R+1}$ with $q=m^R$, with a short proof, and the value dropped again just after that point in all eight cases tried. The third pass proves that drop for every rank from two up. See [PEELING.md](PEELING.md) and [WHY_PEEL_AND_UNLOCKS.md](WHY_PEEL_AND_UNLOCKS.md).

**What it could open.** Security estimates for lattice schemes use Minkowski's bound or a Gaussian estimate for the shortest vector. The source theorems give the exact worst case for whole ranges of the modulus, and they show the worst case can drop when the modulus grows. The moduli here are tiny next to cryptographic ones, so the use is as a test bed for those estimates, not as an attack or a parameter choice.

**Next test.** Compute $\mu$ for rank three and four at small moduli and compare its gap to Minkowski's bound against the gap the Gaussian heuristic predicts. **Kill test.** If the exact values track $\lfloor n^{R/k}\rfloor$ with a bounded number of exceptions as $n$ grows, the bridge adds nothing to existing estimates.

The second pass ran this in rank two up to $n=64$. The bound is missed at 48 of 63 moduli, so the kill test did not fire.

### R2. A Davenport constant is the largest circuit of a two-row integer program

**Source.** `studies/rectangular-davenport-spectrum` (#208). For the box $B=[-m,m]\times[-n,n]$ with $2\le m\le n$, the longest minimal zero-sum sequence on three distinct vectors has length $4mn-\delta(m,n)$, where $\delta(m,n)=\min\{ij : \gcd(i,m)=\gcd(j,n)=\gcd(2m-i,2n-j)=1\}$.

**Map.** Take an integer matrix with two rows and columns in $B$. A circuit is a kernel vector with coprime entries and minimal support. For three pairwise non-parallel columns $u,v,w$ it is $(\det(v,w),-\det(u,w),\det(u,v))/g$, and its 1-norm is the length of a minimal zero-sum sequence on $\pm u,\pm v,\pm w$. So the source theorem is the exact maximum 1-norm of a circuit over all such matrices.

**What ran.** [probe_ip_circuits.py](probes/probe_ip_circuits.py) recomputes the maximum over all triples of columns for $2\le m\le5$, $m\le n\le6$. All 14 values equal $4mn-\delta(m,n)$, from 13 at $(2,2)$ to 119 at $(5,6)$. The bound from the size of the minors alone is $6mn$.

**Already known.** Kuhlmann, Oertel and Wengiel (2026) state that the Davenport constant of a symmetric set equals the largest 1-norm of a Graver basis element, and they treat cubes in high dimension. Kuhlmann and Xu (2026) prove a sharp bound for Graver elements of two-row matrices in the largest-entry norm. The link is theirs. What #208 adds is an exact value in the 1-norm for unequal row bounds, on three columns.

**What it could open.** Circuit norms bound the step length of circuit-augmentation methods and the distance between a linear-programming optimum and an integer optimum. An exact constant in place of $6mn$ tightens both for programs with two constraints.

**Next test.** Extend the probe to four columns to see where Graver elements that are not circuits first exceed $4mn-\delta$.

**Kill test.** If they exceed it already at small $m,n$, the three-column value is not the binding one for proximity.

### R3. An orbit law is a full-period random number generator

**Source.** `studies/nested-nonlinear-2adic-determinants` (#216) and the thresholds in #231. With $B(x)=1+x+x^2$, any integer polynomial $P$ and $F(x)=x+4(B(x)+2P(x))$, every orbit satisfies $v_2(x_{j+m}-x_j)=2+v_2(m)$.

**Map.** Reduce the orbit modulo $2^k$. The law says $x_{j+m}\equiv x_j$ exactly when $2^{k-2}$ divides $m$. So $x\mapsto F(x)\bmod 2^k$ has period exactly $2^{k-2}$ from every seed and visits each residue in the seed's class modulo 4 once per period. On that class the map reduces modulo 8 to $y\mapsto5y+c$ with $c$ odd, which is the Hull and Dobell condition for a full-period linear generator.

**What ran.** [probe_padic_generators.py](probes/probe_padic_generators.py) checks the period by direct cycle detection for $k=3,\dots,14$, seven polynomials and eight seeds. With step 2 in place of 4, all 252 tested orbits fall short of the full period, which is the boundary the source finds. For the primes 3, 5 and 7 the full period holds at step $p$, matching the source threshold $r_0(p)=1$.

**Already known.** Anashin's theory of ergodic maps on the 2-adic integers covers this: a polynomial map has a single cycle modulo every power of two once it has one modulo 8. That criterion is recalled from memory as Larin's and was not re-read here. The source studies cite Poonen (2014) but not this literature, which is worth a look before any priority statement.

**What it could open.** In the other direction the transfer is real. The source proves exact valuations of determinants built from such orbits, and those are statements about every lagged difference of a generator at once. That is a route to exact lattice-structure results for nonlinear generators, where the standard tests are numerical.

**Next test.** State the #216 determinant law as a bound on the serial correlation of the generator at lag $m$ and check it against a spectral test for $k\le16$.

**Kill test.** If the determinant law says nothing beyond the period, the bridge is a restatement only.

### R4. Maximum frustration is the worst ground state of a spin glass

**Source.** #219, #244, #256. $F(G)$ is the largest, over all sign patterns on the edges of $G$, of the least number of negative edges reachable by switching vertices. The studies give exact formulas for cliques $K_3$, $K_4$, $K_5$ joined to many single vertices and disjoint edges.

**Map.** Put a spin $s_v=\pm1$ on each vertex and a coupling $J_e=\pm1$ on each edge. The energy is $H(s)=-\sum_e J_e s_u s_v$. Switching a vertex is the gauge change $s_v\to-s_v$, so the ground-state energy is $E_0(J)=-|E|+2\,l(J)$ and

$$\max_J E_0(J) = -|E| + 2F(G).$$

The graphs are a small cluster of central spins coupled to many separate bath groups.

**What ran.** [probe_ising_frustration.py](probes/probe_ising_frustration.py) recomputes $F$ by full enumeration of couplings and spin states on 16 small cases, and by conditioning on the central spins for more pages: triangle spines up to 8 single and 4 paired pages, four-vertex spines up to 8 single pages and up to 6 with two paired pages, five-vertex spines up to 5 pages.

All 95 checks agree with the source formulas, including the exceptional cases.

**Already known.** The energy identity is textbook. Gadouleau and Zeng (2026) study the same maximum for a clique joined to independent vertices, which is the slice of this family with no paired pages. Their value 6 for $K_4$ with three extra vertices agrees with #256. Only #219 cites them. They give no general formula when the clique is the smaller side, and they do not treat paired pages.

**What it could open.** Exact worst-case energies give benchmark instances with certified optima for annealers and Max-Cut solvers. The instances have small treewidth, so they are easy for exact solvers and test heuristics only. The more useful output is the list of exceptional sizes, where the worst case drops by one bond: those are finite-size effects that an averaging argument misses.

**Kill test.** If a transfer-matrix code reproduces every exception without the studies' certificates, the transfer to physics is bookkeeping.

### R5. A trace law is a stability test for periodic focusing

**Source.** `studies/spectral-online-conservation` (#258). For $2\times2$ matrices $A,B$ of determinant one and $H_s=\left(\begin{smallmatrix}1&0\\s&1\end{smallmatrix}\right)$, the loop $H_{-s}AH_sB$ has trace $T(s)=T_0+Ls-A_{12}B_{12}s^2$. The study gives a finite test, in three numbers per sign, for $|T(s)|\le2$ over a whole range of $s$.

**Map.** In ray optics and in beam dynamics a thin lens of focal length $f$ is $H_{-1/f}$ and a free stretch of length $d$ is $\left(\begin{smallmatrix}1&d\\0&1\end{smallmatrix}\right)$. A periodic cell keeps rays bounded exactly when the trace of its matrix lies in $[-2,2]$.

So the loop is a cell with one focusing and one defocusing lens of equal strength between two arbitrary lossless sections, and the source test decides stability over a whole range of lens strength at once.

**What ran.** [probe_floquet_lens_cell.py](probes/probe_floquet_lens_cell.py) checks the trace law on 400 random rational pairs. With two equal free stretches it gives $T=2-d^2s^2$, the textbook alternating-gradient condition $f\ge d/2$. The range test agrees with a direct evaluation at endpoints and vertex on 3000 random cases, of which 25 are stable.

**Already known.** The trace condition and the alternating-gradient case are textbook. The independent checker reads the three-number test as the Bernstein-form criterion for a quadratic on an interval, which is standard. The trace law is a direct matrix computation, so nothing on this bridge is new mathematics.

**What it could open.** The source example has a stable cell at both ends of a strength range and an unstable band between, which endpoint checks miss. The test is exact over the rationals, so it can certify a tuning range for a resonator or a storage-ring cell with no sampling. It covers one transverse plane and thin lenses only.

**Next test.** Apply it to a published cell with thick elements split into thin slices.

**Kill test.** If the three-number test fails to extend beyond two lenses, it covers too few real designs to matter.

## Bridges stated, not run

Each entry gives the objects on both sides, the map, and the first test. None was executed here.

**S1. Sign-matrix spectra and spreading codes.** For an $L\times K$ matrix $S$ of signs whose columns are code sequences, the total squared correlation $\sum_{i,j}\langle s_i,s_j\rangle^2$ equals $\operatorname{tr}((S^TS)^2)$, the fourth power of the Schatten-4 norm.

#229 and #245 determine which values occur. The minimum is likely the bound of Karystinos and Pados (2003). The search here did not reach their formula for lengths that are 2 modulo 4. First test: compare the source minimum with their table.

**S2. Signed networks and circuit synthesis.** #217 counts the vertices needed to realize a prescribed response at several contrasts, and #248 realizes a truncated Laurent series by a Hankel matrix.

The outside objects are the conductance function of a two-phase network and the Loewner matrix of sampled frequency data. The source allows negative elements, so a physical network needs a passivity check that is not done. First test: find which source realizations stay passive.

**S3. Causal intervals and codes for functions.** #204 gives the least redundancy $k_{\min}=\max\{0,\,2e+z+1-A\}$ to recover an interval under $e$ errors and $z$ erasures. The outside object is a code that protects only the value of a function of the message. First test: write the source bound in the function-distance form used in that field and compare.

**S4. Energy wells and trap sites.** #225 bounds the number of wells of the Riesz potential of $N$ points in the plane from below by $2N-5$ for $N\le7$ and by $2N-O(\sqrt N)$ in general. The outside object is the set of sites where a probe particle rests among fixed repelling particles. First test: compare the count with interstitial sites of the triangular lattice.

**S5. Synchronizing words and part feeders.** #233 gives the exact reset threshold $1+\lfloor(n-2)/k\rfloor(1+\lceil(n-k)/d\rceil)$ for automata built from an interval map and a rotation. The outside object is a sequence of pushes that orients a part from any start, with rotation as the conveyor step. First test: model one polygonal part and compare the shortest plan.

**S6. Indefinite signatures and tree-like data.** #209 separates levels of an obstruction hierarchy for embedding finite metrics in spaces of indefinite signature, and #201 gives a four-point witness. The outside objects are distance matrices of evolutionary trees and the tests that decide whether data fits a tree. First test: compute the hierarchy level of the four-point condition itself.

**S7. Degree-2 influence and one-query quantum algorithms.** #209 proves $\operatorname{Var}(f)^2\le86.92\,B^2M$ for degree at most 2 on any finite product space. The acceptance probability of a one-query quantum algorithm is such a polynomial.

Turturean (2026) claims the general conjecture on the uniform cube with constant about $8\times10^{-5}$ and exponent $5/2$ on the variance. At degree 2 the source bound is stronger by about four orders of magnitude and holds for any alphabet. The two normalisations of influence were not matched here.

**S8. Power sums and loop termination.** #201 bounds the index at which a power sum with no vanishing proper subsum can be zero. Whether a linear loop halts on one input is the question of where a linear recurrence vanishes. The upstream library already has a decision statement, and #211 covers this reading. The bound is conditional on the upstream abc code and is far too large for practical use.

**S9. Certificates with a parameter.** #213, #222, #230 and #255 prove thresholds by a finite family of unsatisfiability certificates that extends by induction on a period. Cutoff arguments in the verification of parameterized systems have the same form. This is a transfer of method, not of a theorem. First test: recast one certificate family as a cutoff proof and check it in a model checker.

**S10. Pick matrices and unstable poles.** #203 proves that the number of negative eigenvalues of a Pick matrix equals a winding number. Counting unstable poles of a system from samples of its response is the same count. The identity is classical. The contribution would be an exact rational certifier.

## Merged work that already states an outside link

`packages/unified-schur-cayley-lean`, the three `studies/qldpc-*` studies, `packages/gauge-sterbenz-frobenius-lean`, `studies/physics-positivity-lumpability` and `studies/s82-vpvnp-cross-field-propagation` each carry a runnable computation on the outside object. They are not repeated here. Several other merged studies name an outside field in a title or a theorem name only, and their own READMEs say so.

## Links rejected as shared words

| Suggested link | Why it fails |
|---|---|
| "Jordan-Wigner sign split" (#206) and fermion systems | No operator map to fermions is written down. |
| "Lorentzian signature" in the Hilbert book studies and spacetime | The Gram matrix $2I-J$ has one negative direction. No metric, causal order or dynamics follows. |
| Cayley scattering cells (#197) and the Riemann hypothesis | The study itself lists the steps that would carry it as open. |
| Bessel polynomial valuations (#234, #236) and Bessel filters | The filter question is about root location, the theorems are about 2-adic valuation. |
| "Curvature rigidity" (#209, merged abc studies) and general relativity | The curvature is a quadratic defect on a finite set. |
| Belyi-map ambiguity and isospectral drums | Both involve non-conjugate subgroups, but no common group data was exhibited. |
| Strassen spectrum package and quantum decoherence | The package README disclaims any quantum statement. |

## Limits

- Results built on the upstream `lsernau/abc-lean` library are as strong as that code, which was not audited here. Their bounds, such as $\exp(2^{2^{415}})$, are too large for any applied use, and sharpening the constant from 12 to $12233/1600$ does not change that.
- Prior-art checks were one web search per bridge plus four papers read in part through a fetch tool. Absence of a hit is not evidence of novelty.
- The source theorems were taken from the pull requests as stated. This study re-derives small cases by independent computation and does not re-check the Lean proofs.
- The open pull requests may change before they merge. Entries name the pull request so a reader can check the current statement.

## Reproduce

```
./verify.sh
```

Python 3 standard library only. The probes take about six minutes of processor time, most of it the lattice and spin-glass searches in three interpreter modes. The independent checks then run the same way. `./verify.sh probes` replays the probes alone.

## Sources

- V. Anashin, *Non-Archimedean ergodic theory and pseudorandom generators*, arXiv:0710.1418.
- A. Campello, G. C. Jorge, J. E. Strapasson, S. I. R. Costa, *Perfect codes in the $\ell_p$ metric*, arXiv:1506.02517.
- M. Gadouleau, H. Zeng, *On the maximum frustration index of a graph*, arXiv:2606.11108.
- B. Girard, A. Plagne, *The Davenport constant of balls and boxes*, arXiv:2510.20412.
- T. E. Hull, A. R. Dobell, *Random number generators*, SIAM Review 4 (1962).
- G. N. Karystinos, D. A. Pados, *New bounds on the total squared correlation and optimum design of DS-CDMA binary signature sets*, IEEE Trans. Commun. 51 (2003).
- S. Kuhlmann, T. Oertel, N. Wengiel, *Davenport constants of high-dimensional integer sets*, arXiv:2611.14140.
- S. Kuhlmann, L. Xu, *Sharp proximity bounds for integer programs with few rows*, arXiv:2611.14052.
- L. E. Marchan, O. Ordaz, I. Santos, W. A. Schmid, *Multi-wise and constrained fully weighted Davenport constants and interactions with coding theory*, arXiv:1407.1966.
- C. Qureshi, S. I. R. Costa, *On cube tilings of tori and classification of perfect codes in the maximum metric*, arXiv:1512.05908.
- D. Turturean, *A proof of the Aaronson-Ambainis conjecture*, arXiv:2611.09773.
