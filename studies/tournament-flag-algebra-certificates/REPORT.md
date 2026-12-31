# Report: exact certificates for tournament inducibility

## 1. Main theorem

Let $G_3$ be the seven-vertex pivot tournament of Sikora and Kuc ([extended version, §5.5](https://arxiv.org/pdf/2612.14000v3)). Start from a distinguished vertex $v$ and six ordered vertices coloured red, blue, red, blue, red, blue.

Orient every same-colour pair forward and every opposite-colour pair backward; $v$ beats the red vertices and loses to the blue ones. $G_3$ has score sequence $(2,2,2,3,4,4,4)$, is self-converse and has a unique pivot.

**Theorem 1.** $I(G_3) = 7/64$. Moreover, for every tournament $T$ on $n$ vertices,

$$ d_{G_3}(T) + \frac{d_\diamond(T)}{125} + \frac{144}{1000\,n}\sum_{v \in V(T)}\left(p_v - \tfrac12\right)^4 \;\le\; \frac{7}{64} + O(n^{-1}), $$

where $d_\diamond$ counts diamonds (a cyclic triangle with a source or a sink) and $p_v = d^+(v)/(n-1)$. Every asymptotically extremal sequence therefore converges in induced densities to the carousel limit.

**Proof architecture.** The [G3 certificate](certificates/G3.json) carries 15 positive semidefinite blocks over root orders 1, 3 and 5, checked against all 456 unlabelled (2,097,152 labelled) 7-tournaments. Exactly ten model inequalities are equalities, and they are precisely the locally transitive 7-tournaments.

Every other model has slack at least $66534694309/7257600000000 \approx 0.0091676 > 1/125$, which dominates $d_\diamond(M)/125$ pointwise on each model $M$.

On the one-root block the matrix $1000\,Z - D\,w w^\top$ is PSD for $w_F = 3$ when the root wins all three games or none, and $w_F = -1$ otherwise. Sampling three other vertices at the root gives expected contrast $4(p^3 + (1-p)^3) - 1 = 12(p - 1/2)^2$; independent batches square this into the $144/(1000n)$ fourth-moment term.

Vanishing diamond density plus a vanishing fourth moment make every convergent subsequence balanced and locally transitive, and [Coregliano, Lemma 3.2](https://arxiv.org/pdf/1503.04124v2#page=13) identifies that limit as the carousel. Compactness over all finite densities gives convergence of the whole sequence. This does not assert finite-order uniqueness.

## 2. What a certificate proves

A graph or tournament is encoded by bits on pairs in increasing order of the larger endpoint, ties broken by the smaller endpoint, starting at bit zero; a tournament bit one means the smaller endpoint wins. Triples use reversed lexicographic order. Canonical masks are minima under relabelling.

The JSON supplies edge lists for each target and root type; model receipts give the canonical word, automorphism count and an integer slack numerator.

For root order $t$ put $\ell = (N+t)/2$. A type $\sigma$ is a fully labelled structure on the first $t$ vertices; an $\ell$-vertex flag extends it with unlabelled vertices. The checker enumerates extensions and minimises only over permutations fixing the root pointwise.

Uniformly order all $N$ vertices of a model $M$. Test the first $t$ against the type, then append the first and second disjoint batches of $\ell - t$ vertices. Let $C^\sigma_{ij}(M)$ count orders giving flags $i, j$, zero on root mismatch. The exact product matrix is $C^\sigma / N!$; there is no conditional division by type density.

With $b(M) = N!\, d_H(M)$, common denominator $D$, $Q^\sigma = Z^\sigma/D$ and $U = p/q$ in lowest terms, the integers

$$ s_M = D\,b(M) + \sum_{\sigma,i,j} Z^\sigma_{ij} C^\sigma_{ij}(M), \qquad r_M = p\,D\,N! - q\,s_M $$

satisfy $r_M \ge 0$ on every model, checked independently. The actual slack is $r_M / (q\,D\,N!)$. For the seven strict certificates the minimum slack is $1/(5040 \cdot 10^{12})$; the upper bound adds one unit to the maximum score before division, while sharp certificates use the maximum unchanged.

**Why this suffices.** In a large admissible host, average the verified inequalities over a uniform $N$-set. Conditional on a root embedding, sampling two independent batches gives expected quadratic form $v^\top Q^\sigma v \ge 0$.

Their chance of intersection is at most $(\ell-t)^2/(n-t)$; conditioning on disjointness changes the expectation by at most twice that probability times the largest entry. Summing the fixed number of blocks and taking limits proves every upper bound, with explicit finite-order error terms.

**Exact PSD test.** After a symmetry check, fraction-free symmetric elimination replaces each remaining entry $x_{ij}$ by $(a\,x_{ij} - x_{ki}x_{kj})/d$ with checked integer quotient and remainder, where $a$ is the current diagonal and $d$ the previous nonzero pivot.

Each positive diagonal gives an LDL pivot $a/d$; a negative diagonal fails; a zero diagonal is allowed precisely when the rest of the row vanishes. This proves semidefiniteness including singular blocks.

## 3. Independent recheck

`independent_flag_algebras_recheck.py` shares no code with the verifier and re-derives every number. It enumerates 7-tournaments by one-vertex augmentation of the six-vertex classes with an invariant-refined canonical form, certifying completeness by the orbit-stabilizer sums: 456 classes and $\sum 7!/|\mathrm{Aut}| = 2{,}097{,}152$.

Flag products are counted over ordered root tuples and unordered extension subsets, then converted by $((\ell-t)!)^2$, instead of over the $N!$ relabellings. PSD testing is an exact `Fraction` LDL$^\top$ elimination, not Bareiss. Every lower bound is re-evaluated by generic exact engines (substitution blow-ups, recursive splits, carousel sign-word sampling), not by the verifier's closed forms.

All twelve certificates match on $U$, $L$, tight count, minimum slack, rank/dim and every slack receipt. A 3000-matrix differential fuzz between the two PSD routines produced zero disagreements.

## 4. The twelve certificates and their comparisons

| Certificate | Exact lower $L$ | Exact upper $U$ | Tight | Tag |
|---|---|---|---:|---|
| G3 | $7/64$ | $7/64$ | 10 | N2 |
| E7 | $L_7$ | $29677956948497/1008000000000000$ | 0 | N2 |
| P7 | $5/817$ | $30844564081627/5040000000000000$ | 0 | N2 |
| other7 | $5/817$ | $3710977427979/560000000000000$ | 0 | N2 |
| E5 | $L_5$ | $493500608922449/5040000000000000$ | 0 | N1 |
| sandwich | $L_S$ | $92820251231759/1008000000000000$ | 0 | N0 |
| twotop | $L_T$ | $652060840317319/5040000000000000$ | 0 | N0 |
| cone | $L_D$ | $1037171102205593/5040000000000000$ | 0 | N0 |
| Reg7 | $1/64$ | $1/64$ | 26 | N0 |
| C3 | $1/4$ | $1/4$ | 2 | N0 |
| Mantel | $1/2$ | $1/2$ | 2 | N0 |
| two_triples | $3/4$ | $3/4$ | 3 | N0 |

The long witnesses are $L_5 = 12529952703340036510511/128000000000000000000000$, $L_7 = 56108202426326324953064665589091669/3200000000000000000000000000000000000$, $L_S = 11781140603512632422150921/128000000000000000000000000$, $L_T = 369040361812831384245/2852440135683721049728$ and $L_D = 32010290058005404885595/156250067313584594045762$.

**Comparisons.** Rooting a $G_3$ copy at its unique pivot yields an alternating transitive six-set; [Schubr, Thm 3.3](https://doi.org/10.5281/zenodo.25640335) bounds the two initial colours combined by $1/32$, giving $I(G_3) \le 7/32$, which the certificate halves exactly: $7/32 - U = 7/64$.

For the parity targets, specialising equation (11) of [Sikora-Kuc v4](https://arxiv.org/pdf/2612.14000v4) at $t = 2m/n$ gives $C_m = \frac{m!}{(2m)^m}(e^m - e^{-m} - 2m)$, with $C_5 \approx 0.166087705387$ and $C_7 \approx 0.051762500207$.

Enclosing $e$ between its Taylor sum through $1/20!$ and that sum plus $2/21!$ makes every gain exact. Then $C_7 - U_{E7} > 0.02232008$, $C_5 - U_{E5} > 0.06817091$ and $C_5 - U_{S} > 0.07400412$.

For $E_5$, $16\,U = 493500608922449/315000000000000 < 1.5668$ and $1.5668/16 - U = 41391077551/5040000000000000 > 8.21 \cdot 10^{-6}$, certifying and slightly sharpening the floating value reported without a certificate in [Sikora-Kuc v3, Appendix B](https://arxiv.org/pdf/2612.14000v3#page=32).

For $P_7$, a Cauchy deletion argument gives $I(P_7) \le I(P_7 - v)/7$; [Besevic, Thm 1.1](https://hexagonmath.org/pdf/2612.01058v1) supplies $120/2801$ for the six-vertex deletion, hence the comparator $120/19607$. The certificate beats it by $4376007362773/14117040000000000000 > 3.099\cdot10^{-7}$, and the gap to the lower witness is $8854689259/4117680000000000000 < 2.151\cdot10^{-9}$.

For other7 the strongest located rigorous comparator is the all-regular ceiling $1/64$ ([AFTD OP-3410](https://rainwangphy.github.io/aftd-platform/blog/2026-12-29-op-3410/)); the certificate improves the individual type by $1/64 - U = 5039022572021/560000000000000$. Both noncarousel regular certificates also satisfy $64\,U < 1$.

For twotop and cone, [BLPP](https://arxiv.org/pdf/2103.07047v2) give $B = (8 - 9\sqrt[3]{3} + 3\sqrt[3]{9})/8$ for a source over $C_3$; deleting a random vertex yields the comparator $5B/2$, beaten by more than $0.26437451$ and $0.18796375$ respectively, with $\sqrt[3]{3}$ bracketed between consecutive multiples of $10^{-13}$ by exact cubing.

The controls match [Coregliano-Razborov](https://arxiv.org/pdf/1501.04074) ($C_3$ maximum $1/4$), [Mantel](https://www.its.caltech.edu/~dconlon/EGT1.pdf#page=1) (triangle-free edge density $1/2$), [Falgas-Ravry-Vaughan, Thm 18](https://arxiv.org/pdf/1201.4326) (two triples on four vertices, $3/4$) and the regular-set value $1/64$.

## 5. Lower-bound constructions

The carousel samples independent uniform points on a circle, each choosing one endpoint of its diameter; in the sorted order same signs play forward and opposite signs backward. Among the 128 sign words of length seven, exactly 14 induce $G_3$ and 2 a regular tournament, proving $L = 7/64$ and $1/64$. The carousel support on seven points is exactly the ten locally transitive classes.

For $P_7$ and other7, a balanced iterated seven-part blow-up succeeds only when the sample uses seven distinct parts or lies in a single part, since neither pattern has a proper homogeneous set (checked directly). The limiting density solves $x = 7!/7^7 + 7x/7^7$, giving $5/817 = 7!/(7^7 - 7)$.

The parity witnesses assign vertices to parts with fixed weights, orient pairs between parts by a template and pairs within parts fairly, and sum the exact finite occupancy formula in integers.

$L_5$ uses the transitive template with weights $(233, 1392, 9730, 77290, 9730, 1392, 233)/100000$ and exceeds the Sikora-Kuc five-part witness $717435971/(16 \cdot 458066416)$. $L_7$ uses the mask-64 template with weights $(14794, 7179, 56054, 7179, 14794)/100000$ and improves $71/4096$.

The sandwich uses a transitive chain of internally random parts with weights $(265, 1582, 11000, 74306, 11000, 1582, 265)/100000$; the cyclic triangle contributes $5xzy^3 + \tfrac58(x+z)y^4 + \tfrac5{128}y^5$ by where it sits. Twotop splits off a recursive top part of mass $x = 317488/10^6$ over a random bottom; cone uses $x = 200258/10^6$ over a circular bottom, giving the closed form $L_D = 5x(1-x)^4/(2(1-x^5))$.

The controls are the balanced complete bipartite graph, a fair random tournament, and independent fair pair bits with a triple included when its bit sum is odd (48 of 64 assignments give two triples).

## 6. Verification evidence

All four programs were run under `python3 -I -B`, `python3 -I -O -B` and `python3 -I -B -W error`. Stdout is byte-identical across the three modes and stderr is empty in every run.

| Program | stdout SHA-256 (all three modes) | Result |
|---|---|---|
| verify_flag_algebras.py | `307ae4965196eacc2b5113e58fd4573bb5cbac802d68d3e34f4d98345e5fa2ae` | 12/12 PASS |
| independent_flag_algebras_recheck.py | `e8bbbb001034040be5334393d5bbcab9ad40919f81bb3857ba0365318e5042c0` | 12/12 PASS, all match |
| mutate_flag_algebras.py | `b4579c9ab099ae9e1611ca4ca70837f7c280bc9d29e96e22e69aadf361a1b47f` | 1547/1547 killed |
| check_boundaries.py | `b69aafdac068a99d76f039d1dc1635d618908d778d94ceba6c0b06054e625858` | 97/97 as expected |

The mutation suite kills 1547 of 1547 mutants with zero survivors: 47 cases each on Mantel and C3, 46 on two_triples, 159 on each of the eight full order-seven certificates and 135 on Reg7. Every original must pass first and every mutant must fail with the specified reason.

The boundary suite covers PSD unit tests including singular and indefinite cases, the 3000-matrix fuzz, and certificate mutations (duplicate keys, boolean entries, asymmetry, tightened $U$, swapped targets and types).

It also covers malformed-input hygiene (huge integers, truncated and deeply nested JSON, invalid UTF-8), witness and stability attacks, and AST-injection controls against the verifier's own syntax audit. It ends with zero deviations.

`sha256sum -c SHA256SUMS` reports OK for every staged file. Transcripts are in `verification.txt`, `independent_recheck.txt`, `mutation_audit.txt`, `boundary_audit.txt` and `parity.txt`.

## 7. Novelty accounting, disclosures and scope limits

Only $G_3$ among the four N2 targets is closed exactly. Both noncarousel regular tournaments improve the ceiling inherited from the full regular class; the joint regular-set maximum remains $1/64$. For $P_7$ the tighter comparison uses the six-vertex Paley claim.

No prior numerical table specific to the third regular tournament was located; its improvement concerns the individual target. The two parity objectives are sums of induced densities over several patterns, and the search cannot establish universal priority.

**Disclosure for $E_7$.** The certified upper bound is $64\,U \approx 1.8843$ in the normalisation of Sikora-Kuc, whereas their v3 Appendix B remarks, without certificates, that the normalised $E_m$-density stayed below $1.7$ in all their computations with odd $m$.

The $E_7$ N2 tag therefore rests only on the rigorous comparator $C_7 \approx 0.0518$, a specialisation of their inequality (12) of v3, numbered (11) in v4. The certificate is not an improvement on their numerical evidence.

Scope limits: the Paley gap is positive and equality at $5/817$ remains open; the parity results concern fixed orders and do not settle a uniform-in-order conjecture; the generator is a numerical search and is not part of the verification path, and other numerical environments may produce different valid certificates; no new unrestricted graph or hypergraph record is claimed.

## 8. Open questions

The Paley gap is small but positive. The third regular type and the seven-set parity objective have substantially more room. Whether the parity bounds hold uniformly over all odd orders (Sikora-Kuc Question 4.3) remains open; a fixed-order result cannot settle it.
