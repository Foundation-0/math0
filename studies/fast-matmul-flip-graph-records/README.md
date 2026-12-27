# Multiplying two skew-symmetric 4 × 4 matrices

This integer circuit computes all 16 entries of the product in **22 multiplications and 54 additions or subtractions**. It gives researchers an executable formula and a proof they can check locally. The two inputs are independent, with zero diagonals and six free entries each.

The circuit uses coefficients in $\{-1,0,1\}$ and no division. The left input costs 12 additions, the right costs 12 and the output costs 30. Signs and copies are free. The [comparison](FINDINGS.md) gives lower bounds of 65 and 59 additions for two earlier sets of linear maps at the same product count.

## Reproduce the result

Run `./verify.sh` with a C++17 compiler supporting the supplied flags, Python 3, Lean 4.37.1 and the matching checker installed at `$HOME/.local/bin/leanchecker`. The script uses Bash and standard Unix utilities. With the toolchain installed, all data and proof dependencies are local.

The script checks the hashes, rebuilds the search and compares its output byte for byte with the factors, circuit and Lean definitions. It compares six runs of the two Python checks, builds the proof in a temporary directory and replays the module in a fresh process. It returns a nonzero status on failure.

For a quick check of both formulas used for comparison and the new circuit, run

```sh
python3 -I -B oracle_a.py
python3 -I -B oracle_b.py
```

## Use the formula

Pack each input in the order $12,13,14,23,24,34$, using indices starting at one. Fill the lower triangle by opposite signs. Read the output by rows. The product need not have either input's symmetry.

Each of the 22 lines after the header in [factors.txt](factors.txt) specifies a left form of length 6, a right form of length 6 and 16 output weights. Multiply the two forms in that order and distribute the result using the weights. The [circuit](circuit.txt) shares sums to save 26 additions over separate evaluation.

The [technical report](REPORT.md) defines the wire format, describes the search and proves the comparison bounds. [Skew.lean](Skew.lean) checks the identity on the tensor and proves the executable formula for arbitrary integer inputs. [Source notes](THIRD_PARTY_NOTICES.md) identify the comparison data and their licences.
