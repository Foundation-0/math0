# Fourteen covering designs

Fourteen covers use 17,848 blocks, saving 69 against the [Gordon archive](https://doi.org/10.5281/zenodo.24119701). They cover 568,594 required subsets across the fourteen instances. The files give explicit upper bounds for researchers checking covering numbers.

A block is a set of k points. The covering number C(v,k,t) is the least number of blocks needed to contain every set of t points among v points. Each file in `blocks` lists one increasing block per line. The filename gives v, k, t and the block count. Points start at zero.

## Bounds

| Cell | LJCR | Certified | Saved | Subsets | Later report | Method |
|---|---:|---:|---:|---:|---:|---|
| C(19,9,6) | 574 | 550 | 24 | 27132 | 550 | direct orbit search |
| C(31,8,4) | 615 | 614 | 1 | 31465 | 613 | weighted repair |
| C(35,10,4) | 441 | 438 | 3 | 52360 | 392 | weighted repair |
| C(35,6,4) | 4413 | 4390 | 23 | 52360 | 4404 | weighted repair |
| C(38,10,4) | 590 | 588 | 2 | 73815 | 535 | weighted repair |
| C(38,6,4) | 6011 | 6009 | 2 | 73815 | 6000 | weighted repair |
| C(38,7,4) | 3047 | 3046 | 1 | 73815 | 3030 | weighted repair |
| C(45,14,3) | 59 | 58 | 1 | 14190 | n/a | weighted repair |
| C(47,8,3) | 345 | 344 | 1 | 16215 | 344 | weighted repair |
| C(53,15,3) | 77 | 76 | 1 | 23426 | n/a | weighted repair |
| C(55,10,3) | 311 | 310 | 1 | 26235 | n/a | weighted repair |
| C(55,9,3) | 374 | 368 | 6 | 26235 | n/a | weighted repair |
| C(62,14,3) | 149 | 148 | 1 | 37820 | 138 | weighted repair |
| C(63,8,3) | 911 | 909 | 2 | 39711 | 829 | weighted repair |

The savings use the November 2026 archive as the baseline. A later report gives a count found in a subsequent source. The entry n/a means that this review found no later count for that cell. The live table was only partly accessible. These results establish neither priority nor optimality.

The 550 blocks match a [December listing](https://coveringrepository.com/systems.aspx). For C(35,6,4), the 4,390 blocks improve on the [November count of 4,404](https://www.coveringrepository.com/history.aspx?id=112688) by 14. Several other cells already have smaller reported covers. See `sources.json` for the dates, credits and comparisons, including [Korol's data](https://doi.org/10.5281/zenodo.25654452).

## Check the files

Use Python 3.10 or later, a C++17 compiler and Lean 4.37.1. Run the following from the extracted directory. Building one module at a time limits memory use.

```sh
set -e
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2 LEAN_NUM_THREADS=2
sha256sum -c SHA256SUMS
python3 -I -B check.py
python3 -I -B pack_lean.py
cd lean
for m in Coverings Repairs Triples Quads Larger Sixes Sevens Tens
do
  lake build --wfail "$m"
  lake env "$HOME/.local/bin/leanchecker" --fresh -v "$m"
done
lake build --wfail
```

Each module imports Init alone and includes its own copy of the common proof. The timings in `verification.txt` apply to individual modules. The full loop takes longer than two minutes.

The [method](METHOD.md) explains the orbit search, the changes to the archived blocks and the statement checked by the kernel.
