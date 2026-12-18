# A distinct covering system has a modulus at most 13081 (conditional on Sonny's estimates at 13100)

**Status: conditional, unrefereed.** The extension below starts from [Sonny's](https://github.com/SonnyChecksIn/erdos-covering-90a-ub/tree/1114c5b51b0cd78d1145a5005fed5047445457e1) unrefereed Theorem 1++ (inequality (1) in [PROOF.md](PROOF.md)) and the seven numerical estimates at 13100, as printed in `mpfr.txt` and `arb.txt`. The scripts here check the extension given those printed endpoints; they do not recompute the endpoints. The statement "every finite covering system with distinct moduli greater than one has a modulus at most 13081" therefore holds conditional on Sonny's Theorem 1++ and those estimates. The endpoint computation can be replayed with the commands in the section below; that replay has not been run as part of this PR, and even a successful replay would leave the result resting on the unrefereed Theorem 1++.

The seventeen moduli in $[13082,13099]$ with a prime factor above 31 all have different largest prime factors. That lets us bound the change each makes to the distortion argument at a single prime. We can charge the remaining modulus, 13090, directly to the initial measure.

The [proof](PROOF.md) starts from [Sonny's seven estimates at 13100](https://github.com/SonnyChecksIn/erdos-covering-90a-ub/tree/1114c5b51b0cd78d1145a5005fed5047445457e1). Two savings cover the cost of those eighteen changes. Pairing small divisors with their complements recovers a term on 3,745,563 smooth integers. Averaging the cubic estimate over a block of primes cuts the infinite tail by more than 78%. Even with rounded rational bounds, coverage would imply $1<0.99999620767491$.

## Reproduce the upper bound

Run from this directory with Python 3.11 or later. The extension uses only the standard library.

```sh
sha256sum -c SHA256SUMS
python3 -I -B check.py
python3 -I -B oracle.py
python3 -I -B controls.py
```

| Calculation | `check.py` | `oracle.py` |
| --- | --- | --- |
| Parent estimates | MPFR dyadics | Arb dyadics and exact $1-Q$ |
| Extra divisor term | Integer floors per smooth integer | Exact common denominators by threshold |
| Tail multiplier | Upper bound from elementary symmetric sums | Lower bounds on 32 atoms, charging missing mass in full |
| Seventeen stage costs | Sparse distribution at scale $10^{35}$ | Dense convolution at scale $2^{128}$ |
| Printed $L_{\rm tail}^+$ against the cubic majorant | Exact Shearer moment, product rounded up at scale $2^{512}$ | Exact Shearer moment, product rounded up at scale $2^{600}$ |
| Strict margin | $>0.00000385546$ | $>0.00000418054$ |

The two verifiers share no implementation code. The supporting certificate `cert_90a_ub.json` and logs `mpfr.txt` and `arb.txt` come from [Sonny's pinned repository](https://github.com/SonnyChecksIn/erdos-covering-90a-ub/tree/1114c5b51b0cd78d1145a5005fed5047445457e1) under [MIT](LICENSE-Sonny). The MPFR log has LF line endings here. Both scripts check their input hashes and recompute the extension from the individual endpoints. The full computation behind those endpoints is separate. To repeat it with GMP, MPFR and FLINT installed, run the following in a fresh directory.

```sh
gh api repos/SonnyChecksIn/erdos-covering-90a-ub/tarball/1114c5b51b0cd78d1145a5005fed5047445457e1 | tar xz --strip-components=1
sha256sum -c SHA256SUMS.txt
gcc -std=c99 -O3 -Wall -Wextra -Werror verify_mpfr.c -lmpfr -lgmp -o verify_mpfr
./verify_mpfr cert_90a_ub.json
gcc -std=c99 -O3 -Wall -Wextra -Werror -fPIC -shared verify_arb_flint.c -lflint -o libverify_arb_flint.so
python3 -I -B verify_arb.py cert_90a_ub.json
```

## What happens if the class of modulus 48 is removed?

The two [cover checks](lower/LOWER.md) agree on a 369,537-bit LCM and zero uncovered residues in the [Zhao–Bi construction](https://github.com/Naszt/covering-system-papers/tree/46a5adeb6056beb03b9e2d354ee0f158590237b9/verifier/lean48). They use the same pinned LRAT witness. One reconstructs the formula, the other checks the meaning of each clause by recursive refinement on the prime coordinates. Both check distinctness and the completion at 491.

Only $22+48\mathbb Z$ covers 1894. If the other classes stay fixed, [a repair requires at least one modulus of 249001 or more](lower/OBSTRUCTION.md). A [second restriction](lower/LOWER.md) allows unbounded exponents on a smaller set of primes. Neither gives a global obstruction to minimum modulus 49.

To repeat all checks, including 24 upper and 20 lower negative controls, use an empty directory for the four source files. Run these commands from the directory containing `replay.py`.

```sh
data=$(mktemp -d)
for file in tree.dat orders.txt full.cnf.gz core.lrat.gz
do
    curl -fsSL "https://raw.githubusercontent.com/Naszt/covering-system-papers/46a5adeb6056beb03b9e2d354ee0f158590237b9/verifier/lean48/$file" -o "$data/$file"
done
python3 -I -B replay.py "$data"
```

The driver checks the four input hashes and compares the complete output under `-I -B`, `-I -O -B` and `-I -B -W error`. The lower checks read the data directly. They do not compile Lean.

AI assisted with the mathematics, implementation and writing. The result is unrefereed.
