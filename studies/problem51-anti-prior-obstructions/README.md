# Search below 34 for Problem 5.1

Start with [FINDINGS.md](FINDINGS.md) and the [report and proofs](ANTI_PRIOR_SUB34_REPORT.md). Problem 5.1 of Kalmanovich and Nivasch asks for a finite set S such that in every direction, an even number of parallel lines meet S. The exact searches concern finite domains plus the real-coordinate extensions proved in the report. The unrestricted minimum is open.

## Offline replay

Use Bash, a recent GCC with libstdc++ and C++20, Python 3.10 or newer, and GNU coreutils on Linux. From this directory run

```sh
sha256sum -c SHA256SUMS
bash run.sh quick
bash run.sh full
```

The quick replay checks the manifest, builds all programs, checks the saved logs for internal consistency, extracts the recorded minimizers, runs both point verifiers, and reruns the independent Python enumerations, smaller four-height tests, wide 4-by-3 cap search, orbit tests and repair runs. The full replay also regenerates and compares the large cap and cube logs. Allow tens of minutes for a full sequential run, depending on CPU. The largest jobs need hundreds of MB of RAM.

The script works in a disposable subdirectory, disables CUDA and Python bytecode, and uses one search process at a time. It compiles with `-O3 -Wall -Wextra -Werror -std=c++20` and enables CPU POPCNT if advertised. The Python checks must agree in isolated normal, `-O` and `-OO` modes, all with `-B`. The logs omit timings and do not depend on wall-clock stopping rules. There is no network, GPU, external solver or Lean dependency for this negative-result package.

## Reusing the verifiers

Each input line contains three whitespace-separated coordinates. The C++ verifier accepts integer coordinates of magnitude at most 100,000. Python accepts rational coordinates. Both require distinct points, even size, full affine span and even line counts.

```sh
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 TMPDIR="$PWD"
g++ -std=c++20 -O3 -Wall -Wextra -Werror verify.cpp -o verify
./verify control34.txt
python3 -I -B verify.py control34.txt
```

A valid spanning set exits 0. A geometric failure exits 1. [near12.txt](near12.txt) is an intentional negative control. The histogram lists occupied-line counts followed by direction multiplicities. The scripts also reject a 32-point truncation of the control.

## Source and log map

| Files | Purpose |
|---|---|
| [layers.cpp](layers.cpp), [fixed.log](logs/fixed.log) | Direct ordered cap pairs with `-DFIXED_BOX`. The regular build takes width, height, last height, margin in doubled units and size cutoff. |
| [box.cpp](box.cpp), [cube logs](logs/) | Consecutive boxes. Arguments give horizontal site counts and occupied vertical span. The cube proof uses all three spans together. |
| [four.cpp](four.cpp), [gap.log](logs/gap.log) | Pair-edge enumeration at heights 0, 1, last minus one, last. |
| [orbits.cpp](orbits.cpp), [orbits.log](logs/orbits.log) | Complete union search for the listed orbit libraries. |
| [repair.cpp](repair.cpp), [repair.log](logs/repair.log) | Fixed-seed tabu descent and pair deletions. |
| [verify.cpp](verify.cpp), [verify.py](verify.py), [audit.py](audit.py) | Cross products, rational loss counts, independent intercept enumerations and log audit. |
| [control34.txt](control34.txt) | Integer coordinates extracted from the supplied LineEven34.lean. |

A solver exits 10 and prints coordinates on a sought hit. The layer solver prints 34-point controls and continues. A status of zero from a solver means that its stated run finished. The full proof depends on the domains, reductions and recorded counts described in the report.
