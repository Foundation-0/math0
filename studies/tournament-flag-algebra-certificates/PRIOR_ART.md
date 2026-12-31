# Prior-art ledger

Search cutoff: 30 December 2026. The comparisons concern limiting unlabelled subset densities; in a tournament an occurrence preserves all orientations.

A full-text check means checking the mathematical statement, normalisation, scope and relevant arguments in the paper. Exact claims in preprints are distinguished from numerical reports and from checks carried out here. This ledger cannot exclude private computations, missing indexing, later revisions or results in different terminology.

## Tournament sources

### Sikora and Kuc

[First version](https://arxiv.org/pdf/2612.14000v1), [extended version](https://arxiv.org/pdf/2612.14000v3) and [short version](https://arxiv.org/pdf/2612.14000v4) of *A parity identity for tournaments and the inducibility of carousels*.

Their generating-function estimate for odd $m$ gives the rigorous ceilings $A_m = m!(e/2m)^m$, so $A_5 = 120(e/10)^5$ and $A_7 = 5040(e/14)^7$.

The equal-halves construction gives $71/4096$ at seven, and their Question 4.3 asks for an absolute constant over all odd orders; one fixed-order result cannot settle it.

In v3 Appendix A.2 the two components of $E_5$ are $R_5$ and a source over a cyclic triangle over a sink. Appendix B gives $16\,d(E_5) = 717435971/458066416$ for random parts of weights $(1,6,48,6,1)/62$.

It also reports a seven-vertex SDP upper estimate of $1.5668$ expressly as floating point without an exact certificate. The remark that normalised observations stayed below $1.7$ for odd $m$ supplies no certified $E_7$ bound. This study certifies $16\,d(E_5) \le 493500608922449/315000000000000 < 1.5668$.

In v3 §5.5 and Corollary 1.8(b) the pivot family $G_k$ has bounds $(2k+1)4^{-k}$ and $(2k+1)(2k)!(e/4k)^{2k}$; at $k = 3$ these are $7/64$ and $5040(e/12)^6$, and equality is not claimed. This study proves $I(G_3) = 7/64$.

### Schubr

[Edition 8](https://doi.org/10.5281/zenodo.25640335), December 2026. Theorems 3.1 and 3.3 give $I(R_7) = 1/64$ and the two-colour alternating six-set bound $1/32$ by exact SOS; the latter controls both initial colours combined.

Rooting a $G_3$ copy at its unique pivot gives one such six-set, so $I(G_3) \le 7/32$. Halving $1/32$ for one initial colour requires a new argument, which the certificate supplies. The [companion edition 5](https://doi.org/10.5281/zenodo.25606363) treats individual carousels of orders 5 and 6, and the [golden-ratio paper](https://doi.org/10.5281/zenodo.25610172) leaves the fixed-order seven parity optimum open.

### Wall

[Alternating pecking orders](https://github.com/nekoashide/carousel-tournament-results), December 2026, claims $1/8, 1/16, 1/32$ for alternating transitive sets of sizes 4 to 6 with rational checks. The bound needed here is obtained independently from Schubr.

### AFTD

[OP-3412](https://rainwangphy.github.io/aftd-platform/blog/2026-12-27-op-3412-2/) gives $2^{1-m}$ for all two-colour alternating transitive $m$-sets. [OP-3410](https://rainwangphy.github.io/aftd-platform/blog/2026-12-29-op-3410/) gives, for odd $m = 2k+1$, the exact upper count $\binom{\lfloor(n+m)/2\rfloor}{m} + \binom{\lfloor(n+m-1)/2\rfloor}{m}$ for all regular types together, attained by a carousel.

[OP-4571](https://rainwangphy.github.io/aftd-platform/blog/2026-12-29-op-4571/) proves carousel uniqueness for target orders at least five. These supersede the regular-set question at seven, so Reg7 is N0. The two noncarousel regular types inherit the $1/64$ ceiling; no sharper individual value was located.

Equal parity need not mean regularity: 9 of the 12 members of $E_7$ are irregular.

### Besevic

[Five-vertex Paley paper](https://hexagonmath.org/pdf/2612.00910v1) and [six-vertex Paley paper](https://hexagonmath.org/pdf/2612.01058v1), December 2026. Theorem 1.1 in each claims $3/20$ and $120/2801$ for induced deletions of the Paley seven-tournament, with exact stability certificates and formal checks reported.

The six-vertex value implies $I(P_7) \le 120/19607$ by the deletion argument in the report, and the new certificate beats it. The citation for the supposed earlier five-vertex paper is defective: [arXiv:2602.18625](https://arxiv.org/pdf/2602.18625) is a solar-cycle study, and the attributed estimate near $0.15001$ could not be validated.

Both advertised bounds are retained as comparators despite that defect. The comparator relies on an AI-assisted formal preprint; the new certificates do not.

### Coregliano and coauthors

[Coregliano-Razborov](https://arxiv.org/pdf/1501.04074), Theorem 2.1, proves the transitive minimum $k!\,2^{-\binom{k}{2}}$, giving the cyclic triangle maximum $1/4$. [Coregliano](https://arxiv.org/pdf/1503.04124v2#page=13), Lemmas 3.2 and 3.3, identifies the unique balanced locally transitive limit as the carousel and gives the four-vertex strong maximum $1/2$.

[Coregliano, Parente and Sato](https://arxiv.org/pdf/1505.05200) resolve five strongly connected five-vertex targets with values $5/16, 15/128, 3/8, 1/16, 1/16$; the exception in that paper is $T_5^{10}$.

### BLPP

[Burke, Lidicky, Pfender and Phillips](https://arxiv.org/pdf/2103.07047v2), Theorems 2 and 4, settle four vertices with values $1, 1/2, B, B$ where $B = (8 - 9\sqrt[3]{3} + 3\sqrt[3]{9})/8$; Claim 4.1 gives the interval $(0.157500667, 0.157500672)$. Used here for the $5B/2$ deletion comparisons.

### Controls

[Mantel 1907](https://www.its.caltech.edu/~dconlon/EGT1.pdf#page=1) gives the triangle-free edge maximum $\lfloor n^2/4 \rfloor$, hence density $1/2$. [Falgas-Ravry-Vaughan](https://arxiv.org/pdf/1201.4326), Theorem 18, gives unrestricted inducibility $3/4$ for exactly two triples on four vertices.

## Exact comparison inequalities

All were re-verified in exact rational arithmetic by both checkers.

| Comparison | Exact statement |
|---|---|
| G3 | $7/32 - U = 7/64$ |
| E7 | $C_7 - U > 0.02232008$ |
| E5 | $C_5 - U > 0.06817091$; $1.5668/16 - U = 41391077551/5040000000000000 > 8.21\cdot10^{-6}$; $16U = 493500608922449/315000000000000 < 1.5668$ |
| sandwich | $C_5 - U > 0.07400412$ |
| P7 | $120/19607 - U = 4376007362773/14117040000000000000 > 3.099\cdot10^{-7}$; $U - 5/817 = 8854689259/4117680000000000000 < 2.151\cdot10^{-9}$; $64U < 1$ |
| other7 | $1/64 - U = 5039022572021/560000000000000$; $64U < 1$ |
| twotop, cone | $5B/2 - U > 0.26437451$ and $> 0.18796375$, with $\sqrt[3]{3}$ bracketed at $10^{-13}$ |
| P7, other7 witnesses | $L = 5/817 = 7!/(7^7 - 7)$ |

Here $C_m = \frac{m!}{(2m)^m}(e^m - e^{-m} - 2m)$ with $C_5 \approx 0.166087705387$ and $C_7 \approx 0.051762500207$, enclosed exactly via the Taylor sum of $e$ through $1/20!$ plus $2/21!$.

## Disclosure for E7

The certified $E_7$ upper bound is $64\,U \approx 1.8843$ in the normalisation of Sikora-Kuc, whereas their v3 Appendix B remarks, without certificates, that the normalised $E_m$-density stayed below $1.7$ in all their computations with odd $m$.

The $E_7$ N2 tag rests only on the rigorous comparator $C_7$, a specialisation of their inequality (12) of v3, numbered (11) in v4. The certificate is not an improvement on their numerical evidence.

## Tag verdicts

| Target | Tag | Strongest located rigorous comparator | Gain |
|---|---|---|---|
| G3 | N2 | $7/32$ (Schubr Thm 3.3 with Sikora-Kuc Lemma 5.9) | exact value $7/64$ closed |
| E7 | N2 | $C_7 \approx 0.0518$ | $> 0.02232008$, with the disclosure above |
| P7 | N2 | $120/19607$ via Besevic Thm 1.1 | $4376007362773/14117040000000000000$ |
| other7 | N2 | $1/64$ (all regular types) | $5039022572021/560000000000000$ |
| E5 | N1 | $1.5668/16$ numerical; $C_5$ rigorous | first exact certificate below the floating value |
| sandwich, twotop, cone | N0 | $C_5$; $5B/2$ | conservative, as stated |
| Reg7, C3, Mantel, two_triples | N0 | $1/64$; $1/4$; $1/2$; $3/4$ | sharp controls, gain 0 |

## Other families and search scope

Undirected graphs, uniform triple systems and Ramsey multiplicity constants were screened before concentrating on tournaments; no claim in those families is made here. The method goes back to [Razborov, Flag algebras, 2007](https://doi.org/10.2178/jsl/1203350785).

Searches covered arXiv, indexed Zenodo records, the Hexagon catalogue, AIRR, the Luminary archive, AFTD, the optimization-constants register and GitHub, using title, author, pattern, numerical and citation terms. Results are bounded by indexing and repository coverage; the classification is limited to located comparable claims.
