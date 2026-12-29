# Quadratic-field rank inventory and ten exact examples

## N0: Source lock

[Dujella's table](https://web.math.pmf.unizg.hr/~duje/tors/torsquad.html) was fetched on 2026-12-29 at 19:38 UTC. The [original HTML as text](torsquad.html.txt) preserves the full definition and all references. Dujella writes “We define B(T) as the supremum of the ranks of elliptic curves defined over any quadratic field and having torsion group T”. Here Cn is cyclic of order n, 0 is trivial, and the field is Q(√d). Each number is a reported **lower bound**. The fourth column assumes the Parity Conjecture. When the source supplies only one field, the same field is shown for both bounds. The field of smallest reported |d| can differ from the field of a matching example.

[records.json](records.json) expands the four field abbreviations to integers with 20, 38, 235 and 250 digits and preserves the reference order. The parser checks the source hash, footnote lengths and all 26 groups.

| T | B(T) ≥ | d | With parity | Source keys |
|---|---:|---:|---|---|
| 0 | 36 | -3 | - | Li2, Vo |
| C2 | 28 | -1 | - | Wa, ACP, ADJBP |
| C3 | 22 | -3 | - | Na, ER |
| C4 | 16 | 605113 | - | Vo |
| C5 | 13 | 367327 | - | EK1, Vo |
| C6 | 15 | 330374 | - | EK1, Vo |
| C7 | 10 | 30781 | - | DK, Vo |
| C8 | 10 | 1680281 | 11 in d20 | DP1, Vo, Si2 |
| C9 | 8 | 408729 | - | Du, Vo |
| C10 | 8 | 234649 | - | Ra2, Vo |
| C11 | 3 | 12601 | - | Vo |
| C12 | 8 | d250 | 9 in d250 | Ad |
| C13 | 2 | 193 | - | Ra1 |
| C14 | 3 | 430 | - | HH |
| C15 | 2 | 190 | - | Vo |
| C16 | 4 | -183443183 | - | Vo |
| C18 | 2 | 9049 | - | BBDN, Vo |
| C2 × C2 | 22 | d38 | 23 in d38 | Li1, Vo |
| C2 × C4 | 15 | 9739 | - | Si1, Vo |
| C2 × C6 | 10 | 624341 | 11 in d235 | ADJBP, Ad |
| C2 × C8 | 8 | 31230597 | - | ADJBP |
| C2 × C10 | 5 | 2740223761 | - | He, Vo |
| C2 × C12 | 5 | -295935 | - | Du, Vo |
| C3 × C3 | 10 | -3 | - | Be, Vo |
| C3 × C6 | 6 | -3 | - | JB, At, Vo, Pe |
| C4 × C4 | 8 | -1 | - | Pe |

The rows themselves have no links. Several references, including Vo, HH and Pe, are personal communications. [links.json](links.json) records checks of all URLs in the cited bibliography entries and selected additional sources using HTTPS. Of 25 requests, 23 returned 200. ACP and Be returned 403. HTTP status establishes availability only. The four linked ICARM pages and Zagreb's older curve pages give rational examples. For instance [#6647](https://elliptic-rank.icarm.cloud/curve/6647) gives 9 rational points and [#6675](https://elliptic-rank.icarm.cloud/curve/6675) gives 10, both for rational torsion C2 × C4.

## N0: Independently checked literature witnesses

[inventory_curves.json](inventory_curves.json) contains all coefficients, torsion generators and independent points. Each rank below is an unconditional lower bound. The column ℓ identifies the prime for the independence matrix. The last column gives the largest residue characteristic used in that matrix. Six of these examples match the reported unconditional bound.

| Witness | T | d | Rank ≥ | ℓ | Largest p |
|---|---|---:|---:|---:|---:|
| [Li2-36](https://elliptic-rank.icarm.cloud/curve/5641) | 0 | -3 | 36 | 7 | 1087 |
| [ER-3](https://arxiv.org/pdf/math/0403116) | C3 | -3 | 22 | 7 | 739 |
| [Li1-22](https://elliptic-rank.icarm.cloud/curve/4119) | C2 × C2 | d38 | 22 | 3 | 1321 |
| [JB-3x6](https://www.mathos.unios.hr/~mirela/papers/Q%28sqrt%28-3%29%29.pdf) | C3 × C6 | -3 | 6 | 7 | 271 |
| [BBDN-18](https://web.math.pmf.unizg.hr/~duje/pdf/ranknf.pdf#page=23) | C18 | 26521 | 2 | 5 | 83 |
| BBDN-15 | C15 | 345 | 1 | 2 | 31 |
| BBDN-2x10 | C2 × C10 | 55325286553 | 4 | 3 | 227 |
| [Fisher-2x12](https://web.math.pmf.unizg.hr/~duje/tors/z12.html) | C2 × C12 | 2947271015 | 4 | 5 | 127 |
| [DJB-4x4](https://web.math.pmf.unizg.hr/~duje/pdf/dujemirelaz4z4a.pdf#page=4) | C4 × C4 | -1 | 7 | 3 | 181 |
| [Pe-4x4](https://github.com/natanaelwf/Solving-Open-Problems/blob/main/dujella-problem-3.9/README.md) | C4 × C4 | -1 | 8 | 3 | 193 |

For Pe-4x4 the inventory verifier checks the [Diophantine triple in the errata for p. 158](https://web.math.pmf.unizg.hr/~duje/diophell-errata.html). With the constants s and β from Fraga §2, the roots of the stored cubic are β−s²ab, β−s²ac, β−s²bc. In Appendix A the first four points are rational. The other four come from the twist via (x,y) ↦ (−4x, i(8y+4x)). The two generators are S and the image of S⁻ under (U,V) ↦ (−U,iV). The split reductions at 17 and 29 have orders 16 and 32. The eight independent rows modulo 3 come from primes above 37, 101, 173, 181 and 193. This verifies the lower bound independently of any claim about an upper bound.

For Li2 and ER the curves admit the map (x,y) ↦ ((−1+√−3)x/2,y). Applying it to the 18 and 11 rational points supplied the other halves of the two lists. The verifier tests every column together. Li1 and Fisher gain the other two points of order 2 by factoring the quadratic remaining in the 2-division cubic. BBDN denotes Table 4 of the linked preprint. Its Tate origin has order 9, 5 and 5 on the C18, C15 and C2 × C10 models respectively. We added a point of order 2, 3 and 2 respectively to get the listed generators. The JB torsion comes from the 2- and 3-division polynomials. SymPy was used for polynomial factorization during witness recovery. Verification needs only Python's standard library.

Two transcription issues in the source PDFs affect exact verification. In JB §3 the displayed equation for t = −74/469 omits the x after the coefficient −187646882683490022342866999027. We used it as a4. In BBDN Table 4 the second point for C2 × C10 needs **positive** x = 1378903694270734/47323818070815 with the printed y. Substituting the negative value fails. The stored points satisfy the equations exactly.

## Replay

Run these commands from the project root. The first two are offline. The third refreshes link observations to standard output and requires curl and network access.

```sh
export CUDA_VISIBLE_DEVICES=''
python -I -B -W error inventory/verify_inventory.py
python -I -B -W error verify_torsquad_exact.py inventory/inventory_curves.json
python -I -B inventory/check_links.py
```

The 25 recorded requests took a summed 23,125,286,228 ns including curl startup. One serial replay of the inventory and ten certificates took 239,979,316 ns by Python monotonic clock, from loading both verifiers through the final check, excluding interpreter startup and printing.
