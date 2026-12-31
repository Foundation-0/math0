# Non-split graphs and Brouwer's conjecture at k = 3

Ahraz Arifuddin

Brouwer's conjecture says that for every graph, the sum of the k largest Laplacian eigenvalues is at most the number of edges plus k(k+1)/2. The gap is the edges plus k(k+1)/2 minus that sum. Split graphs (a clique plus an independent set) are the usual hard-to-beat case, so this study asks how small the gap can get for graphs that are not split. Call that infimum c_k.

## What is proved

- c_1 = 1.
- c_3 <= 2 - sqrt 2, with an explicit rate for the witness family. So c_k <= 2 - sqrt 2 for k >= 2.
- Non-split cographs have gap at least 1 at every k, and this is sharp.
- Compactness: c_k is attained by a finite graph or by a limit configuration with one or more hubs.

- At k = 3, every limit configuration is controlled by c_2. Either c_3 = 2 - sqrt 2, or c_3 is smaller and a finite non-split graph attains it.
- A sharp one-hub inequality with an explicit error term (Theorem 12), and a vertex-deletion descent (Theorem 13).

- gap_k > 2 - sqrt 2 for every non-split graph with n <= 10. Graphs with n <= 6 are recomputed by the standalone verifier. The range 7 <= n <= 10 rests on an integer-only C++ program and its log in `cert/`.

## What is open

The merged companion [Math0 #306, pinned at a6218d2](https://github.com/Foundation-0/math0/blob/a6218d2a022f5d57f7b86bc587f6975ffab880f5/studies/nonsplit-brouwer-k2-sharp-gap/README.md) establishes c_2 = 2 - sqrt 2 with nonattainment, by a computer-assisted proof. This supplies the sharp k = 2 input. The exact value c_3 = 2 - sqrt 2 and unconditional positivity are not established here. [Math0 #310, pinned at 36b709b](https://github.com/Foundation-0/math0/blob/36b709bacebdfe5634e572cdfaefcd686d6fd2ec/studies/nonsplit-brouwer-k3-r3-multihub/README.md) proposes c_3 >= 1/200 conditional on unshipped prerequisites, and explicitly says its proof is not self-contained; we do not rely on that result. The unconditional universal bound proved in this study is c_3 >= -3 sqrt 3.

The runs for N = 11 to 16 (k = 2) and N = 11, 12 (k = 3) are floating-point evidence and are not used in any theorem.

## Prior art

- Kothari and Tudose, [arXiv:2606.12197](https://arxiv.org/abs/2606.12197), state Brouwer's conjecture for non-split graphs without a quantitative gap. This study gives the quantitative questions and the results above.

- [arXiv:2607.03388](https://arxiv.org/abs/2607.03388) and [arXiv:2607.17293](https://arxiv.org/abs/2607.17293) treat cographs. Section 2 of the report proves the sharp bound gap_k >= 1 for non-split cographs independently.

- Haemers, Mohammadian and Tayfeh-Rezaie (2010), [On the sum of Laplacian eigenvalues of graphs](https://www.sciencedirect.com/science/article/pii/S0024379509001712), prove gap_2 >= 0 for all graphs and the tree bound. Several results here use both.

## Files

| File | What it is |
|---|---|
| `REPORT_BROUWER_K3.md` | Statements, proofs, status table, evidence scope |
| `verify_brouwer_k3.py` | Verifier (standard library, integers and fractions, no floats) |
| `BrouwerK3Sharp.lean` | Lean 4 file with arithmetic and algebra identities only |
| `cert/bfs_k3_exact.cpp`, `cert/gen.hpp` | Integer-only enumeration for n <= 10 |
| `cert/cert_k3_exact.txt` | Its output |

## Reproduce

```
python3 -I -B verify_brouwer_k3.py
python3 -I -B verify_brouwer_k3.py --cert-file cert/cert_k3_exact.txt
lean BrouwerK3Sharp.lean
```

The verifier prints 329910 checks alone and 330110 with the log. `--cert-file` checks the summary counts and index coverage of the log. The C++ program regenerates the spectral log for n <= 10 (commands in Section 8 of the report).

## What the checks cover

| Item | Count | What it shows |
|---|---|---|
| Hub comparisons (Theorem 12) | 579 | all non-violated; 481 certified |
| Peeling tests (Lemma 10.1) | 1472 | non-violation only |
| Exact descent | N = 7, k = 2 and 3 | exact |
| Descent, N = 11 to 16 | | floating point only |

The Lean file does not formalize graphs, spectra, compactness or any enumeration. Its scope is listed in Section 15 of the report.
