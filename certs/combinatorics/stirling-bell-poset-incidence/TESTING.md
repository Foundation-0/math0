# Reproducing the checks

The full run needs a little-endian x86-64 Linux system with AVX2 and
AVX-512F enabled, GCC with its address and undefined behaviour sanitiser
runtimes, GNU Make, coreutils and Python 3.10 or later. The scripts use
only the standard library. No network access is needed after checkout.

```sh
OMP_NUM_THREADS=1 make check
```

The default target sets the thread count to one, fails on the first error
and removes its build products on success. The native executable checks
CPU support before calling the vector functions. A missing instruction
set fails the full run. On other processors the mathematical checks can
be run separately with `make python`.

| Target | Work |
|---|---|
| `make python` | Check the manifest, regenerate in memory, verify, inject faults and replay binary64 |
| `make generate` | Rewrite the three certificates and their manifest, then verify |
| `make native` | Compile at `-O3`, compare every word and inject input mutations |
| `make sanitize` | Repeat the native tests with ASan and UBSan together, with recovery disabled |
| `make faults` | Compile nine separate faulty kernels and require precise failure diagnostics |
| `make bench` | Verify all paths and report seven-trial CPU-time medians |
| `make clean` | Remove only the designated build products |

## Independent checks

The Python stage runs the following sequence for each of `-I -B`,
`-I -O -B` and `-I -B -W error`. For example, the last run is

```sh
python3 -I -B -W error generate.py --check
python3 -I -B -W error verify.py
python3 -I -B -W error mutate.py
python3 -I -B -W error replay.py
```

[Generation](generate.py) compares every byte of each JSON file and
`SHA256SUMS`. [Verification](verify.py) checks the fixed manifest, rejects
duplicate fields and non-integral numbers, and tests the mathematics of
the stored data. The following conventions specify the records.

* In [stirling.json](data/stirling.json), row and column numbers start
  at zero. A margin record holds `[n,k,S_gap,c_gap]`. Congruence records
  hold `[modulus,n,left,right]` with canonical residues. A valley holds
  `[family,n,coefficients]`.
* In [lattices.json](data/lattices.json), elements index both axes of
  each dense matrix. A partition records the block of each point. Labels
  start at zero and increase in order of first appearance. More refined
  partitions come first, with lexicographic order within each rank.
  Subsets use increasing bit masks. Generation compares equal-point pairs.
  Verification groups the blocks of each lower partition to enumerate
  its coarsenings, then checks every interval and every zero.
* In [cancellation.json](data/cancellation.json), a step holds
  `[j,exact_product,rounded_s,rounded_S,rounded_product,running_sum]`.
  All values are integers. Generation uses division with remainder to
  round to a 53-bit significand. Verification checks representability
  and both adjacent midpoints, including the change in spacing at a
  power of two. Only [replay.py](replay.py) performs the binary64
  experiment. It uses separate multiplication and addition operations.

## Arithmetic and coverage

[The exporter](corpus.py) converts verified data into a temporary stream
of little-endian 64-bit words. [The reader](native/corpus.c) checks its
header, fixed dimensions, padding, operand ranges and end of file.
The C11 build disables automatic vectorisation with
`-fno-tree-vectorize`. Only the explicit intrinsic functions have
instruction-set target attributes. Both vector paths use 32-by-32-bit
unsigned multiplies with 64-bit products. No wider integer extension or
AVX-512DQ instruction is required.

**Triangular products.** The modulus is $P=2^{61}-1$. The exporter
checks the complete prime factorisation of $P-1$ and proves that 37 has
order $P-1$ modulo $P$. Its powers account for every non-zero residue.
The [scalar kernel](native/kernels.c) splits factors after 31 bits.
The [vector kernels](native/kernels.inc) split after 32 bits. Writing
$x=x_0+2^{32}x_1$ and similarly for $y$, the product reduces to

$$
x_0 y_0+2^{32}(x_0 y_1+x_1 y_0)+8x_1 y_1\pmod P .
$$

The middle coefficient fits in 62 bits. Its low 29 bits are shifted
left by 32 and its remaining bits added at unit weight. Folding the
low product at bit 61 also uses $2^{61}\equiv1$. The three folded
terms and the previous residue each lie below $2^{61}+2^{33}$.
Their sum fits in 64 bits. A further fold after each multiply-add
leaves at most $P+7$ before final normalisation.

Each pair includes the original inputs and deterministic conjugates
$DAD^{-1},DBD^{-1}$ for invertible diagonal $D$. The product stays
equal to the identity in both orders. Incidence matrices use the reverse
element order to put them in lower triangular form. The 48 Stirling pairs
give 2,496 output rows. Four versions of each of the twelve incidence
pairs give 3,232. Two products of a further dense pair of order 33 have
independently computed, non-trivial outputs. Including zero padding
gives 489,936 matrix words per path.

**Touchard residues.** A Bell triangle extends the verified prefix to
$B_{524}$. For each of the nine moduli, 512 consecutive values of $n$
start at zero. Another 512 cases vary the modulus between lanes up to
$P$. Each kernel returns the full residue of $B_{n+p}-B_n-B_{n+1}$.
Adding $2p$ before subtraction keeps the vector intermediate in
$[0,3p)$, so two conditional subtractions suffice.

**Strict inequalities.** Each coefficient is below $2^{90}$. The scalar
path compares two full six-limb products. The vector paths form
$ac-b^2$ by convolution in base $2^{30}$. At most three digit products
contribute on either side of each coefficient. Even with its incoming
carry, the signed difference has magnitude below $2^{62}$. Propagating
four floor carries leaves a negative leading coefficient precisely when
$b^2>ac$. The 2,048 triples include all 600 Stirling tests, all 44 valleys,
ties and differences of one at nearly full precision.

## Mutation tests and timing

[Python](mutate.py) rejects 25 table faults, 94 lattice faults, 33 trace
faults and six invalid encodings. Ten altered generators must run to
completion and produce invalid evidence. The mathematical tests see
the changed objects directly, bypassing the checksum check.

[Native tests](native/verify.c) inject 384 matrix faults, 27 Bell
operand changes and 644 changes to central coefficients on each path.
Each test requires the predicted changed result at a specific position.
The same 1,055 cases run on all three paths in both builds.
[Source mutations](faults.py) change one operation in each kernel on
each path. Each compiled mutant must fail the corresponding arithmetic
comparison. A compilation failure, crash or unrelated rejection fails
the test suite. Detection rates apply to these injections only.

[Timing](native/bench.c) uses process CPU time from the C11 clock.
For each group and path a warm-up doubles the sweep count until a
batch takes at least 20 ms. Seven timed batches rotate the order of the
three paths. The report divides the median by the sweep count and gives
the ratio of scalar time to vector time for the same work. Loading,
verification, mutations and compilation are outside the timer. Results
depend on the machine and its load. No minimum speedup is required.
