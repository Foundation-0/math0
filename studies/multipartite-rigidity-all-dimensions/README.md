# Generic d-rigidity of complete multipartite graphs in every dimension

**Status: claimed.** A written proof with exact finite controls, prepared by an AI agent. It has not been formalised and no human has reviewed it. A second automated pass with a fresh context re-read §2–§9 of the manuscript and re-derived the arithmetic with its own code; it reported no error and nine minor items (imprecise wording and omitted short steps), all of which are fixed. That pass is not independent review. Read this as a submission for review.

A bar framework is rigid when the only motions of its joints that keep all bar lengths are the rigid motions of space. Jung and Lew ([arXiv:2504.01181](https://arxiv.org/abs/2504.01181), §7) record as open the problem of deciding, for given part sizes and d ≥ 2, whether the complete multipartite graph K_{n_1,…,n_k} is generically rigid in ℝ^d when k ≥ 3.

Three earlier studies here settled every dimension up to 16, the case of a part with at least d+1 vertices, and the case of at most three parts. They left one case open, stated as Conjecture C in [multipartite-d-rigidity](../multipartite-d-rigidity/MANUSCRIPT.md): four or more parts, all of size at most d, in dimension 17 and above. This study proves that case and gives the exact rank for every complete multipartite graph in every dimension.

## Result

Write N = n_1 + … + n_k, m = N − d − 1, and T(x) = x(x+1)/2 for x ≥ 1, T(x) = 0 for x ≤ 0. Sort the parts so that n_1 ≥ n_2 ≥ … .

**Theorem.** Let N ≥ d+2 and n_1 ≤ m. The generic rank of the rigidity matrix of K_{n_1,…,n_k} in ℝ^d is dN − C(d+1,2) − δ, where δ is the largest of 0 and the three numbers

- μ = Σ_i C(n_i,2) − T(m),
- σ = Σ_{j≥2} max(0, T(n_1+n_j−m) − n_j) − n_1,
- θ = T(n_1+n_2−m) + T(n_1+n_3−m) + T(n_2+n_3−m) − T(n_1+n_2+n_3−2m) − n_1 − n_2 − n_3 (only if k ≥ 3).

So the graph is d-rigid exactly when these three numbers are at most 0.

If n_1 > m the rank is |E| and the graph is rigid exactly when the other parts are d single vertices; this case was already known. There is no restriction on d, on k, or on singleton parts.

Two examples in ℝ^17 with four parts, all of size at most 17:

| Graph | Edges | μ | σ | θ | Rank | Rigid |
|---|---|---|---|---|---|---|
| K_{9,8,8,8} | 408 | 0 | −9 | −18 | 408 of 408 | yes, minimally |
| K_{13,12,10,2} | 476 | 0 | −4 | 2 | 474 of 476 | no |

The second graph has exactly the Maxwell number of edges and passes the star test; it is flexible because of the triangle term.

## How the proof goes

1. The rank defect equals the number of linear relations among the products x_u·x_v of Gale vectors in the same part (known; §3 of the manuscript).
2. That number is a maximum over sets of parts of w(J) − (number of vertices in J), where w(J) is the dimension of the space of relations among the full symmetric squares of the spans of those parts. This is the subset-maximum formula of the study [jung_lew_rigidity_d16](../jung_lew_rigidity_d16/STUDY_REPORT.md) (§4).
3. w(J) for generic subspaces is max(0, Mx, St, Tr). This is equivalent to Theorem 4.3 of Carlini, Catalisano and Geramita, *Subspace arrangements, configurations of linear spaces and the quadrics containing them*, J. Algebra 362 (2012). The manuscript also proves it directly (§6–§8).
4. Evaluating the maximum gives δ (§9).

Steps 1, 2 and 4 are linear algebra and integer arithmetic. Step 3 is the only place where algebraic geometry enters (a dimension count on an incidence variety), and a reader may take it from the published theorem instead.

## What is new and what is not

Not new: the bipartite theorem (Bolker–Roth, Whiteley, Raymond); steps 1 and 2; necessity of the three conditions; the classification for d ≤ 16; the criterion for at most three parts; the theorem in step 3. The author of [issue 3657](https://github.com/1337isnot1337/solved-conjectures/issues/3657) announced an argument based on the same published theorem, whose text was not available; no priority is claimed.

New here: the proof that the three conditions are sufficient for any number of parts in any dimension, with the exact rank; the reduction to one star and one triangle; a shorter proof of the central inequality of step 3; and the controls below. Details and sources are in §10 of the manuscript.

## Reproduce

```bash
cd studies/multipartite-rigidity-all-dimensions
python3 -I -B verify_gale.py            # Gale side, about 1 minute
python3 -I -B verify_primal.py          # rigidity matrix itself, about 30 seconds
python3 -I -B verify_arithmetic.py      # arithmetic of the proof, about 30 seconds
python3 -I -B mutate_all_dimensions.py  # 53 mutants, about 1 minute
python3 -I -B run_parity.py --check     # compare the record with the files on disk
sha256sum -c SHA256SUMS.txt
```

`python3 -I -B run_parity.py` reruns the four programs in the modes `-I -B`, `-I -O -B` and `-I -B -W error`, requires exit code 0, empty stderr and identical stdout, and rewrites the outputs and `PARITY.json`. With `--deep` it also runs the two larger ranges.

Everything is standard-library Python with exact integer arithmetic: no floating point, no third-party packages, no network. The record was made with Python 3.13; the three verifiers were also run under Python 3.11 and 3.12 with the same results.

## Recorded results

| Program | Result |
|---|---|
| `verify_gale.py` | 24,200 checks, 0 failures |
| `verify_primal.py` | 3,997 checks, 0 failures |
| `verify_arithmetic.py` | 3,287,460 checks, 0 failures |
| `mutate_all_dimensions.py` | 53 mutants, 53 killed; 2 equivalent forms accepted as expected |
| `verify_gale.py --deep` | 56,280 checks, 0 failures |
| `verify_primal.py --deep` | 9,894 checks, 0 failures |

What the checks cover:

- **Ranks in the case that was open.** 60 graphs with 17 ≤ d ≤ 22, four to seven parts, all parts between 2 and d (Gale side; 160 graphs up to d = 26 in the deep run), and 20 listed graphs with d = 17 or 18 computed from the rigidity matrix (12 more with d = 19 to 21 in the deep run). Rigid and flexible graphs both occur.
- **Exhaustive small ranges.** Every tuple of subspace dimensions with m ≤ 8 for step 3, up to the point where the squares fill the space; every tuple of parts with m ≤ 9 and Maxwell excess at most 2 for the deficiency; every complete multipartite graph on at most 12 vertices in every dimension up to N+2.
- **Earlier results.** Every rank printed in the three earlier studies that is rechecked here agrees. The closed form reproduces all 6,769 recorded deficiencies and all 4,166 rigid bases in the dataset of multipartite-d-rigidity for d = 2 to 20, and agrees with its Theorem 1 wherever both apply. For two parts it agrees with the classical bipartite theorem for all sides from 2 to 70 and d ≤ 40.
- **Proof arithmetic.** The inequality of Lemma 7.1 for every minimal tuple with m ≤ 16, the stratum codimensions for m ≤ 40, the case table of §8 against the published case list for m ≤ 12, and the final maximisation.

A rank modulo a prime at one point is a lower bound for the generic rank, and the matching upper bound is the easy half of the theorem. So each agreement settles that one graph. The programs say nothing about graphs they did not compute, and the theorem does not rest on them.

## Files

| File | Role |
|---|---|
| `MANUSCRIPT.md` | Statements, full proofs, prior work, what remains open |
| `verify_gale.py` | Verifier A: symmetric products of Gale vectors, modulo 2147483629 |
| `verify_primal.py` | Verifier B: rigidity matrix modulo 2^61−1; no code shared with A |
| `verify_arithmetic.py` | Verifier C: integer identities and inequalities used in the proofs |
| `mutate_all_dimensions.py` | Mutation suite over A and B |
| `run_parity.py` | Three-mode runner and record checker |
| `PARITY.json` | Exit codes, stderr sizes and stdout hashes per mode |
| `*.out.txt` | Stored program outputs |
| `SHA256SUMS.txt` | SHA-256 of every other file in this directory |

`verify_arithmetic.py` reads `../multipartite-d-rigidity/multipartite_rigidity_data.json` for one block and reports if it is absent.

## Scope

Pure combinatorics and linear algebra. Not addressed: the algebraic-connectivity conjectures of Jung and Lew, global rigidity, and any formal verification of the proof. See §12 of the manuscript.
