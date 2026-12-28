# Sparse CSS codes with exact distance certificates

Two square hypergraph products have exact distances 280 and 300. A separate 1,270-qubit code has no logical operator of weight below 25. Its shortest certified witness here weighs 32. [Results and proofs](RESULTS.md) gives the ranks, scores and scope of the exclusions.

## Reproduce the results

Use a 64-bit Linux host with Python 3.10 or later, GNU C++17, Bash and GNU coreutils. No Python packages or accelerator are required. Run the commands from this directory. The full replay uses up to three simultaneous single-threaded solvers, limits each process to 3,000,000 KiB of virtual memory and writes temporary files outside the package.

```sh
export OMP_NUM_THREADS=4
sha256sum -c SHA256SUMS
python3 -I -B tests/check.py
python3 -I -O -B tests/check.py
python3 -I -B -W error tests/check.py
./reproduce.sh
```

Use `./reproduce.sh products` or `./reproduce.sh rectangle` to repeat one experiment. Reproduction recompiles the solvers, regenerates the data, repeats the exclusions and compares the results byte for byte.

The short tests check six smaller products against full seed enumeration, check two of those directly through weight three, recover a weight-19 logical at period 61 and reject altered ranks, checks, witnesses and distance cutoffs.

## Read the data

Every index starts at zero. In each JSON file under `codes/`, row i of `H_X` or `H_Z` lists the column indices of its ones. The two arrays in `logical_witnesses` give occupied coordinates. The matching `.bits` file gives the full binary X vector on line one and Z vector on line two, with coordinate zero at the left.

The `.lean` files are data modules. Each namespace defines `n`, `k`, `rows`, `H_X`, `H_Z` and `logical_witnesses`. Apply a check function to any index below `rows` to obtain a list of occupied coordinates. The witness pair is ordered X then Z. The products store the two factor tables and expand one requested row at a time. These exports have not been compiled or formally checked.

The product `.search` files give seed weight, orbit count and running minimum. The final line gives check weight, prime, multiplier, distance, direction and seed. Direction 1 starts on layer zero of the forward kernel. Direction -1 starts on the last layer of the transpose kernel. The `.replay` files record exclusions from independent Gaussian elimination and gap enumeration.

For the rectangle, `.search` tests Z and `.replay` tests X. Each partition line gives period, inclusive cutoff, root number, partition number, number of partitions, column block, node visits, zero-syndrome leaves and outcome. Read all partitions together. The logs are reproducible computation receipts. Replaying the solvers checks the lower bounds.

## Source files

| File | Role |
| :-- | :-- |
| `src/layers.cpp` | Search classical kernels by increasing minimum layer weight |
| `src/product.py` | Build expanded products and both logicals |
| `src/rectangle.py` | Expand the pair-deleted checks and shorten a cofactor by adding stabilisers |
| `src/exclude.cpp` | Exclude short logicals on the expanded rectangle |
| `src/verify.py` | Verify checks, ranks, supports and sector symmetries directly from JSON |
| `src/gaps.cpp` | Verify product distance from independent kernel bases |
| `src/export.py` | Write dense binary vectors and sparse data modules |
