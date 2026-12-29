# Exact tensor lower bounds

**Main results.** Over \(\mathbb C\), MM222 has rank and border rank 7. MM333 has **border rank at least 17 and ordinary rank at least 20**. An independent argument already gives 19. All 35 sorted shapes with physical dimensions in 2 through 6 have exact lower certificates. Nine have matching integral algorithms. Three explicit integer arrays attain at least \(2n-1\) for \(n=4,5,6\). The source investigation identifies a flag-rank comparison in `ShtukaOf`. An additional, explicit local constraint yields a sharp finite theorem on integral tensor decompositions.

**Novelty.** N0 denotes established results reproduced here. N1 denotes the explicit witnesses or quantitative finite model identified below. I make no first-publication, global optimality or new numerical record claim. OBSTRUCTION denotes a proved ceiling on a specified test. In particular the ordinary MM333 result is below [Ivanov's reported bound of 21](https://github.com/AIV5/mmrank21). The evidence here consists of written arguments and exact finite checks. The Lean source is a smaller, separately verified kernel.

## A · Matrix multiplication

Use the trace tensor \(\sum_{ijk}e_{ij}\otimes e_{jk}\otimes e_{ki}\). Cyclic relabelling and transposition give every permutation. In the table, all numerical bounds are **N0**. For a shape \(uvw\), LO is the uncut Koszul result. K is the best tested border-substitution result with number of deleted cells h in parentheses. The fraction column gives the minimum certified **block minor order** m at that h and the simple-tensor cost q. Thus \(K=h+\lceil wm/q\rceil\). AP is the apolarity bound. BR is the resulting geometric lower bound over \(\mathbb C\). Ordinary R applies over every field. An equality in R includes a checked integral upper algorithm. The full table with asymmetric Young scores is [tensor_lower_bounds.csv](results/tensor_lower_bounds.csv).

| shape | LO | K (h) | m/q | AP | BR ≥ | R |
|---|---:|---:|---:|---:|---:|---:|
| 222 | 6 | 6 (1) | 5/2 | 7 | 7 | =7 |
| 223 | 9 | 9 (1) | 5/2 | 10 | 10 | =11 |
| 224 | 12 | 12 (0) | 6/2 | 12 | 12 | =14 |
| 225 | 15 | 15 (0) | 6/2 | 15 | 15 | =18 |
| 226 | 18 | 18 (0) | 6/2 | 18 | 18 | =21 |
| 233 | 12 | 12 (1) | 11/3 | 14 | 14 | =15 |
| 234 | 16 | 16 (1) | 11/3 | 17 | 17 | =20 |
| 235 | 20 | 20 (1) | 11/3 | 21 | 21 | =25 |
| 236 | 24 | 24 (0) | 12/3 | 24 | 24 | =30 |
| 244 | 20 | 20 (1) | 19/4 | 22 | 22 | ≥25 |
| 245 | 25 | 25 (1) | 19/4 | 26 | 26 | ≥31 |
| 246 | 30 | 30 (1) | 19/4 | 31 | 31 | ≥37 |
| 255 | 30 | 30 (1) | 29/5 | 32 | 32 | ≥37 |
| 256 | 36 | 36 (1) | 29/5 | 38 | 38 | ≥44 |
| 266 | 42 | 42 (1) | 41/6 | 44 | 44 | ≥51 |
| 333 | 15 | 16 (1) | 29/6 | 17 | 17 | ≥20 |
| 334 | 20 | 21 (1) | 29/6 | 19 | 21 | ≥26 |
| 335 | 25 | 26 (1) | 29/6 | 23 | 26 | ≥32 |
| 336 | 30 | 30 (1) | 29/6 | 27 | 30 | ≥38 |
| 344 | 24 | 25 (1) | 59/10 | 24 | 25 | ≥32 |
| 345 | 30 | 31 (1) | 59/10 | 29 | 31 | ≥38 |
| 346 | 36 | 37 (1) | 59/10 | 34 | 37 | ≥45 |
| 355 | 35 | 36 (1) | 104/15 | 35 | 36 | ≥44 |
| 356 | 42 | 43 (1) | 104/15 | 41 | 43 | ≥52 |
| 366 | 48 | 49 (1) | 167/21 | 49 | 49 | ≥59 |
| 444 | 28 | 29 (2) | 135/20 | - | 29 | ≥36 |
| 445 | 35 | 36 (2) | 135/20 | - | 36 | ≥43 |
| 446 | 42 | 43 (2) | 135/20 | - | 43 | ≥51 |
| 455 | 40 | 42 (2) | 274/35 | - | 42 | ≥49 |
| 456 | 48 | 49 (2) | 274/35 | - | 49 | ≥58 |
| 466 | 54 | 56 (2) | 497/56 | - | 56 | ≥65 |
| 555 | 45 | 47 (2) | 624/70 | - | 47 | ≥54 |
| 556 | 54 | 56 (2) | 624/70 | - | 56 | ≥64 |
| 566 | 60 | 62 (2) | 1253/126 | - | 62 | ≥71 |
| 666 | 66 | 69 (3) | 2744/252 | - | 69 | ≥77 |

**How to read a witness.** For \(d=u+v-1,k=u-1,q=\binom{d-1}k\), the uncut block has order \(dq\). Use the direct sum of w identical minors and replicate the inverse. Primary K witnesses are rational for \(u\le3\) and modulo 101 otherwise. For 333 the orders are \(3\cdot30=90\) and \(3\cdot29=87\), giving 15 and \(1+\lceil87/6\rceil=16\). The matrices and projection are at `minor.py:23–41,120–136` and `constructions.py:89–127`. For 2nn and 3nn the uncut rule gives \((n+1)n\) and \((n+2)n\) on this grid. The table makes no claim of exhaustive search beyond it. [BORDER.md:5–26](BORDER.md) proves the tests, including Strassen commutators, Young \((2,1)\to(2,2)\) at projected dimensions 3–5 and the shifted partial derivative specialization associated with [ELSW](https://arxiv.org/abs/1609.02103).

**OBSTRUCTION.** A single projected Koszul test on the original MM222 or MM333 can give at most 6 or 16. The uncut LO projection at fixed dimension d attains its ceiling. The even cubic examples below also exceed their one-projection ceilings. This says nothing about simultaneous tests or substitution.

**Closing the border gap.** For 333 the exact [Conner–Harper–Landsberg](https://arxiv.org/abs/1911.07981) test at putative length 16 gives 174 profiles, eight 210/120 survivors and 512 triples. The eight 220 matrices have minors of orders 1998–2003 and all leave enough room. The decisive 111 matrices have 729 variables, determinant-one minors of orders 718–727 and at most eleven free variables. This excludes 16. For 222 all three length-six profiles already fail the pair test. This and Strassen give equality. See [BORDER.md:28–66](BORDER.md), `apolar.py:75–154,257–371` and `certificates/apolar.json`. For 223 and 233 only the lower halves of the known border equalities are replayed.

**Ordinary rank.** [STRONG.md:7–75](STRONG.md) proves the substitution and alternating-array inequalities. At 333, length at most 18 would force \(16\le15\). [STRONG.md:77–164](STRONG.md) then uses two spaces of coordinate multipliers to force the sole remaining dimensions \((3,5,4)\) at length 19. The resulting five-space of three-by-three matrices cannot avoid both singular ranks. The proof uses the [diagonal operator method](https://arxiv.org/abs/2609.14393) and [Peng–Wu](https://github.com/zxcipo753/all-field-matmul-lower-bounds/blob/main/all-field-matmul-lower-bounds.tex). The independent 19 reproduces the numerical [Bläser bound](https://www.sciencedirect.com/science/article/pii/S0885064X02000079) by a different argument. `verify_strong_exact.py:34–136,205–252` replays the integer case exclusions, six unimodular inverses of orders 2, 6, 12, 20, 6, 48 and every coefficient of the nine sums. No rank statement is inferred from floating-point searches.

### Small arrays and algebras

All the following border bounds are geometric. Minor orders and determinants are in the actual pivot order of [minors.csv](results/minors.csv). See [BORDER.md:68–98](BORDER.md) and `constructions.py:129–324`.

| table | BR | ordinary R | decisive certificate | class |
|---|---:|---:|---|---|
| integer side 4, entries −18 to 16 | 7 | 7 | quotient quartic, order 220, det 91 mod 101 and 7 terms | N1 witness |
| integer side 5, entries −24 to 24 | 9 | 9 | order 50, det 56 mod 101 and 9 terms | N1 witness |
| integer side 6, 32 positive entries ≤8 | ≥11 | ≥11 | six order-55 minors mod 101, det 25,87,80,29,12,27 | N1 witness |
| little CW squares, q=2,3,4 | ≥15,25,36 respectively | same lower bounds | projected orders 85,150,72 mod 101, det 96,90,81 | N0 |
| Hamilton H | 7 | 7 over C, 8 over Q and R | MM222, norm identity and Walsh formula | N0 |
| compact octonion table | ≥14 | ≥14 over C, ≥18 over Q and R | order 280, det 17 mod 101 and norm identity | N0 |
| Clifford (3,0) and (0,3) over C | ≥13 | 14 | two MM222 copies, 8 border and 9,680 ordinary triple tests | N1 witness |
| Clifford (2,2) and (0,4) over C | ≥29 | ≥36 | rational order-16 basis minor and sign changes to MM444 | N0 |

The CW tests follow [CGLV's Kronecker construction](https://people.tamu.edu/~jml/CGLVkron-Sept28.pdf). The N1 labels refer to these explicit arrays and proofs, including the two-copy specialization in `double.py:115–154`. The ordinary proof for the double uses actual spanning vectors, a hypothesis lost at the border. No example above reaches \(2n\), and no maximality over all size-n arrays is asserted.

### Polynomial products

N0 throughout. Write \(x^n=s\), so \(+1\) means cyclic and \(-1\) negacyclic. Every row uses an order-n identity minor from the unit. The upper checks use exact evaluation or CRT matrices. [BORDER.md:100–104](BORDER.md) proves the field-product and truncation lower bounds, including the finite-field unit argument. See `constructions.py:327–486` and `products.json`, `transforms.json` under `certificates/`.

| base | n | s | geometric BR | R over base | auxiliary order |
|---|---|---|---:|---:|---|
| F97 | 3,4,6,8,12,16 | ±1 | n | n | n |
| F257 | 32,64,128 | ±1 | n | n | n |
| Q and F97 | 2,3,4,6,8,12,16 | 0 | n | 2n−1 | 2n−1 |
| F7 | 8 | −1 | 8 | 12 | 8, four quadratics |
| F3329 | 256 | +1 | 256 | 256 | 256 |
| F3329 | 256 | −1 | 256 | 384 | 128 twice, 128 quadratics |
| F8380417, F2013265921, F2130706433 | 256 | ±1 | 256 | 256 | 256 |
| Z/8192 | 256 | −1 | - | ≥511 | unit mod 2, then truncation |

These measure only the public bilinear operation. Parameter references are [FIPS 203](https://nvlpubs.nist.gov/nistpubs/fips/nist.fips.203.pdf), [FIPS 204](https://tsapps.nist.gov/publication/get_pdf.cfm?pub_id=958463), [Saber](https://csrc.nist.gov/CSRC/media/Events/third-pqc-standardization-conference/documents/accepted-papers/abdulgadir-lightweight-implementation-gmu-pqc2021.pdf), [BabyBear](https://github.com/Plonky3/Plonky3/blob/main/baby-bear/src/baby_bear.rs) and [KoalaBear](https://github.com/Plonky3/Plonky3/blob/main/koala-bear/src/koala_bear.rs). The composite ring row counts ring-bilinear formulas. No scheme hardness, implementation cost or security claim follows.

## B · The operator behind `ShtukaOf`

**N0, conditional on the source hypotheses.** The lower bound actually applied in [Existence.lean:140–169](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Motives/AbelianVarieties/Shtukas/Shtuka/Existence.lean#L140-L169) uses normalized negative flag pairing \(\rho(Y,f)=-\langle Y,\mathrm{quot}(\ker f)\rangle\). For the marked spread S, truncation \(D_t\), module ranks \(d=\mathrm{rk}_R O,u=\mathrm{rk}_R M\), one obtains
\[
 \rho(S,D_t)\ge\rho(S,\mathrm{id})=d\rho(Y,\mathrm{id})
 =du\log\ell\lim_{\mathcal U}t_i/U_i=L.
\]
Trace covectors give the comparison. The squared norm upper bound \(\|S_i\|^2\le du t_i\log\ell+\varepsilon U_i\) combines with it to give normalized opposition defect at most \(L-2L+L=0\). The multiplicative factor is free module rank. Uniqueness uses the outgoing comparison at exponent zero and shortness in [RepresentationHasShtuka.lean:88–93](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Motives/AbelianVarieties/Shtukas/Shtuka/RepresentationHasShtuka.lean#L88-L93).

The height allowance \(s_i\sqrt{U_i}/m_i\) applies to a representative for each admissible test. It controls the integrated positive excess of specialized meet ranks through the Liouville inequality. For two capped flags of widths \(L_F,L_G\) the depth-weighted positive pairing excess costs at most \(L_G\mathrm{ht}(F)+L_F\mathrm{ht}(G)\). [SHTUKA.md:5–46](SHTUKA.md) traces this chain through the two earlier notes, local gln copies and the Jugendtraum check. The source supplies no unrestricted CP rank bound from that allowance.

**N1 finite theorem.** On saturated integral flags use dyadic Gram heights with combined height H. For each level pair, prime and depth, let g be the generic meet dimension, \(g+\delta\) the dimension of reductions admitting common lifts, and \(d_p\) the output rank modulo p. Let D be the weighted sum of \((d_p-g)_+\), and \(\Delta\) the same sum of \(\delta\). Impose an extra condition that each integral simple term has total weight at most b where its reduced image lies outside the common lifts. Index divisibility, a Gram volume bound and local rank subadditivity give
\[
 D\le\Delta+rb\le H+rb,\qquad
 m^2H^2\le s^2U\implies m^2(D-rb)_+^2\le s^2U.
\]
For q odd primes and 2, the d-coordinate diagonal example with h tilted directions has ordinary rank \(d^k\) and exact budget-one length \((q+1)d^k-h^k\) on its kth power. At \(k=1\), every extra bit of combined height saves exactly one term. For \(d=q=2,h=1\) the first two lengths are 5 and 11. The ordinary rank stays independent of h. See [SHTUKA.md:48–162](SHTUKA.md) for the proof, all 26 exact lengths and the boundary tables. `verify_shtuka_tensor_height_exact.py:195–370,398–488` checks the witnesses, 96 local inverses, 16 rational Gaussian charts and eight covector frames.

## C · Kernel and replay

[TensorLowerBounds.lean](TensorLowerBounds.lean) is **verified** for Lean v4.37.1: `lake build` returns RC=0 and `leanchecker --fresh TensorLowerBounds` returns RC=0, with 48 theorems and no `sorry`, `admit`, `axiom`, `native_decide` or `unsafe`. It imports only Init. Lines 27–98 give decomposition costs and flattening, 132–187 substitution, 191–249 the dual and \(MN=I\) arguments, 276–432 the three-slice cost and a 12 by 12 inverse for MM222 giving **6**, 445–481 the unit bounds for negacyclic multiplication, H and O, and 543–580 the local matrix estimate, weighted summation and squared height implication. The seven proof, algebraic geometry, lattice volume estimate and universal arguments in the appendices remain outside the kernel.

Run from this directory with the Python standard library. The recorded replay used Python 3.14.8.

```sh
export CUDA_VISIBLE_DEVICES=""
python -I -B run_r4_all.py
sha256sum -c SHA256SUMS
```

[R4.txt](R4.txt) records three identical runs per verifier, including optimization and warnings as errors, zero bare assertions and 43 + 8 + 22 rejected mutations per mode. `run_r4_all.py:16–52` also scans the sources. The default verifiers never regenerate stored evidence on disk. The tensor verifier reconstructs it in memory, checks inverse products and compares canonical bytes. Its optional `--emit` writes the reconstructed tensor artifacts and CSVs. Existence of a nonzero residue proves nonvanishing of the integer determinant. A modular failure alone proves no upper bound in characteristic zero.

**Artifact key.** [minors.csv](results/minors.csv) indexes 11,327 entries, including repeated, local and contracted blocks. Paths begin with the JSON basename. Ordinary sparse matrix rows store zero-based `[column,value]` pairs, with rational fractions as strings and p=0 for rational arithmetic. M is the selected minor, N its inverse. The large transforms use dense rows. Forest minors store edges, parent column (−1 for an omitted root), and inverse row supports with coefficients one. Their vertices are one-based with zero grounded. `strong.json` uses sparse triples. The separate height artifact is documented in `SHTUKA.md:162`. The manifest covers the deliverables, excluding itself.
