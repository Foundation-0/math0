# Checking the proofs

Run the checks from the study directory. The arithmetic checks need Python 3.10 or later, a C++17 compiler and the development headers and libraries for GMP and its C++ interface. The formal proofs use Lean 4.37.1 with Init alone.

```sh
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2 LEAN_NUM_THREADS=2
sha256sum -c SHA256SUMS
python3 -I -B verify/audit.py
python3 -I -B verify/example.py
python3 -I -B search.py > replay.txt
cmp certificates.txt replay.txt
cd lean
lake build --wfail
lake env lean Audit.lean
for module in Records.Base Records.Hamming Records.Johnson Records.Parity Records.Dual Records.Linked Records
do
    lake env "$HOME/.local/bin/leanchecker" --fresh -v "$module" || exit 1
done
```

The [formal log](evidence/lean.log) records a clean build and seven fresh replays. The first five supporting modules passed before the addition of the linked inequality. Their compiled objects were byte identical after the final clean build. The last two modules passed after that build. The peak sampled sum of resident memory across a formal check was 933,896 KiB.

The [axiom report](evidence/axioms.log) covers 60 supporting theorems and 67 bound statements. Each bound uses only `propext`, `Classical.choice` and `Quot.sound`. The kernel evaluates the certificates directly. The optimiser supplies data and has no role in the trusted proof.

## Interpretation

`Bounds.Bound q n d w b` says that every code of those parameters has at most $b$ words. A list of distinct row indices labels the words. Each of the $n$ columns is a function from indices to natural numbers below $q$ on those rows. The distance counts unequal columns. A positive weight specifies the number of ones per word in the binary cases. Zero in the weight field denotes an unrestricted code.

Every ordinary certificate rules out $m=b+1$ rows. A larger example would contain that many rows. The proof uses ordered word pairs, including the diagonal. Write $x$ for the number of agreements, or common ones for constant weight. Its diagonal value is $X=n$ or $X=w$ respectively. The permitted off-diagonal values run from zero to $n-d$ or $w-d/2$.

The [certificate stream](certificates.txt) has one line per theorem. The first six integers match [the targets](targets.tsv) in the order $q,n,d,w$, old upper bound, proved upper bound. The next letter determines the remaining fields.

| Route | Fields following the letter | Meaning |
|:---|:---|:---|
| D | `r t c L k1 a1 ...` | Count projections of size $r$ with tangent at $t$ |
| N | `r A B u v z c L k1 a1 ...` | Link sizes $r$ and $r+1$ |
| S | `s` | Shorten using the earlier row of length $n-1$ |

For S and zero weight the bound is $q$ times the parent bound. Otherwise the parent has weight $w-s$. Take the integer part of $n$ times the parent bound divided by $w$ if $s=1$, or by $n-w$ if $s=0$. Each numerator counts incidences between rows and columns with a fixed symbol.

## Scores and margins

In D and N, the trailing pairs give degrees and positive multipliers. The spectral part of the score is $\sum_k a_k P_k(x)$. In the unrestricted case $P_k$ is $k!$ times the coefficient of $T^k$ in

$$(1+(q-1)T)^x(1-T)^{n-x}.$$

In the binary constant weight case, with descending products $(x)_k$, it is

$$P_k(x)=\sum_{j=0}^k (-1)^j\binom{k}{j}(x)_{k-j}(n-2w+x)_{k-j}(w-x)_j^2.$$

Each spectral sum over word pairs is nonnegative by the square identities in the proofs. For odd $m$ in the unrestricted binary case the signed sum for each ordered coordinate choice is odd. Its square is at least one, so degree $k$ contributes at least $a_k(n)_k$.

In D add $c(x)_r$ to the score. There are $N=(n)_r q^r$ ordered patterns for unrestricted codes and $N=(n)_r$ ordered supports for constant weight codes. Each word contributes to $(X)_r$ of them. The contribution to the lower bound on the total is

$$c\big((2t+1)m(X)_r-Nt(t+1)\big),\qquad t=\lfloor m(X)_r/N\rfloor.$$

In N add $c(A(x)_{r+1}-B(x)_r)$ instead. Put $p=n-r$ and $y=w-r$. For every parent load $e$, the sum $U$ of the squared loads of its $p$ extensions satisfies $AU-Be^2\ge ue+v$. Summing contributes at least $c(um(w)_r+v(n)_r)$.

To check the local inequality, minimise $U$ at total $ye$ by balancing. The proof checks $0\le e<z+p$. For larger loads it adds $p$ to $e$ and $y$ to the balancing quotient. This increases the excess by $(Ay^2-Bp)(2e+p)-up$ at the starting load $e$. The certificate ensures this is nonnegative for $e\ge z$.

For either route the complete score $F$ is at most $L$ off the diagonal. The contradiction margin is the proved lower total minus $m(F(X)+bL)$. The [arithmetic log](evidence/oracles.log) gives each diagonal score, off-diagonal maximum and positive margin.

## Independent computations

The C++ checker multiplies generating functions and checks all parent loads up to the tested code size. Python orthogonalises the binomial basis against the exact distribution of intersections or agreements. It minimises a quadratic on each residue class of parent loads. Both check the signed totals with arbitrary precision.

The audit regenerates the declarations byte for byte. It compares the C++ output with three Python runs, then requires exit status one on each of 16 altered files in all four runs. The [worked calculation](evidence/example.log) separately checks the obstruction at size 156.

## Search and sources

The exact simplex search uses rational arithmetic. It tries shortening first, then seeks a dual with one projection size or one linked inequality. The order of trials can affect which proof is found. The linked search restricts its starting average to the range 1 to 350 after rounding down and uses a finite window of breakpoints. Neither the search nor its size probes certify optimality.

The scan included 529 binary constant weight intervals and 129 unrestricted intervals. At distance four the constant weight table lists lower bounds and exact values. It supplied no open numeric upper endpoint. The other tables supplied 40 binary, 39 ternary, 27 quaternary and 23 quinary intervals.

The [directory index](https://aeb.win.tue.nl/codes/) listed mixed binary and ternary codes, a different problem. The requested ternary constant weight address returned HTTP 404. The index and its constant weight directory showed no separate table of doubly constant weight or constant composition codes. No comparison is inferred from a missing page.

The [source check](verify/source_check.py) reads the five live pages and stops if their hashes have changed. Its [log](evidence/recheck.log) records the second retrieval. Given the original five HTML files in a directory named `raw`, the following optional check reproduces the input data.

```sh
python3 -I -B collect.py raw > intervals.json
cmp intervals.json evidence/baselines.json
```

The archive contains numerical transcriptions and hashes. Checking the certificates offline needs no original pages. Where two rows give different lower bounds, the transcription keeps the larger. The exclusion list also omits the full rectangle of lengths 29 to 32 at distance ten and weights eleven and twelve.
