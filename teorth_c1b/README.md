# Erdős minimum overlap

$$0.380683413<C_{1b}<0.380854886788634912.$$

For measurable $0\le f\le1$ of integral one on $[-1,1]$, put $g=1-f$ on that interval and extend both functions by zero. The constant is the infimum of $\sup_x\int f(t)g(t+x)\,dt$ over those profiles.

| Certificate | What changed | Exact replay |
| --- | --- | --- |
| [Lower bound](lower/) | A cubic bound on each cell improved the integrals in 149 Fourier guards. Retargeting 163 roots left 62,882 boxes to check. | Two rational computations checked the charged comparison and closed cover. The second also checked all 844 pivots. |
| [Upper bound](upper/) | Moving mass on the existing 7,012,352 cells lowered the exact overlap by about $3.18948\cdot10^{-16}$. | One integer product and a separate five-prime autocorrelation each checked all 14,024,703 interior shifts. |

The two directories contain the derivations, data or pinned inputs, credits and replay commands. The lower bound improves [Devin Wright’s 0.38068316600012](https://github.com/d3lefts/d3lefts/tree/1233b42774a277a41909b90be3b0778de2a23f16/research/erdos-minimum-overlap/2026-12-15) by exactly 0.00000024699988. The upper bound starts from [Wright’s split of J. P. Samar’s construction](https://github.com/d3lefts/d3lefts/tree/211239ad097ed1bfa2ee3556dffde23b696d262f/research/optimization-constants/2026-12-16/1b).

OpenAI Codex (GPT-6) assisted with the search, proof, implementations, automated checks and writing. The implementations are separate. Both results await independent human review.

## Verification

The two lower programs and the upper replay each produced byte-identical output under `python3 -I -B`, `python3 -I -O -B` and `python3 -I -B -W error`. The lower oracle rejected 20 mutations, including invalid cuts, a missing piece, a duplicate piece and a nonpositive principal minor. The upper replay rejected 20 mutations of the integer changes, peak claims and binary inputs. Floating-point calculations guided the upper search. All acceptance tests used integer or rational arithmetic.
