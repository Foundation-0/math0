# Searches

These programs produced the data in `../data`. They are not part of `replay.sh`; the checkers in `../checks` verify their saved output.

## Derived-system and outer-layer searches

`orbit_search.cpp` is a deterministic, integer-only Algorithm X with dancing links. It writes a two-line header (parameters, then status, node count and maximum depth) followed by the cover, if one was found, to standard output. Run it in a scratch directory so the saved files are not overwritten.

```sh
g++ -std=c++20 -O3 -Wall -Wextra -pedantic orbit_search.cpp -o search
./search 2 1000                       # derived2.txt
./search 3 1000000                    # derived3.txt (b = 3, 4, 5 likewise)
./search affine 3 2 2 2000000         # a3_2_2.txt
./search outer 300000                 # outer.txt
./search join a3_2_2.txt 500000       # join.txt (reads the triple system)
./search extend3 1 a3_2_2.txt 4000000 # ext3_cyclic.txt
./search extend3 2 a3_2_2.txt 4000000 # ext3_reflect.txt
```

The general multiplier run is `./search affine b s CYCLES BUDGET`, with the parameters in each saved header. On 18 December 2026 the commands above for `derived2`, `a3_2_2`, `outer`, `join` and `a4_2_21` were rerun with GCC and reproduced the saved files byte for byte. The 4,000,000-node lifts take minutes; the budget-limited runs are not unsatisfiability certificates.

## Extension of the cyclic partial colouring

`extend_triples.py` reads `seed.txt` from the working directory and rewrites `triples.txt` there after each successful orbit. It uses a fixed pseudorandom seed and node budgets of 5,000 and then 30,000.

```sh
mkdir work && cp ../data/partial/seed.txt work/ && cd work
python3 -I -B ../extend_triples.py > extension.txt
cmp triples.txt ../../data/partial/triples.txt
```

The rerun took under two minutes and reproduced `triples.txt` exactly; the output of that run is saved as [extension.txt](extension.txt). Each log line gives the orbit representative, its number of interacting assigned translates, whether a cover was found within budget, and the number of orbits assigned so far. A `False` entry is a budget failure, not a proof that the orbit cannot be added.

The seed itself is recomputed and compared by `../checks/cyclic_restriction.py`.
