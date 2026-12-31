# 48 CSS codes that store more logical qubits

With checks on at most six qubits, [384 physical qubits store 48 logical qubits at distance 14](data/codes/384-48-14.json). The previous best under those limits stored 44. With a budget of 216 qubits and distance 10, [a smaller code](data/codes/216-36-10.json) raises the count from 34 to 36.

A CSS code checks bit and phase errors separately. Its distance is the smallest number of qubits on which an undetected error can change the stored state. The notation `[[n,k,d]]` gives the physical count, logical count and distance in that order. The weight limit `w` caps the size of each check.

| Code | w | Previous k | Gain | kd²/n |
|:--|--:|--:|--:|--:|
| `[[330,30,10]]` | 5 | 12 | +18 | 100/11 |
| `[[216,36,10]]` | 6 | 34 | +2 | 50/3 |
| `[[384,48,14]]` | 6 | 44 | +4 | 49/2 |
| `[[290,58,12]]` | 7 | 50 | +8 | 144/5 |
| `[[336,88,14]]` | 8 | 62 | +26 | 154/3 |

The [full comparison](FINDINGS.md) includes all 8,910 CSS entries on the [QEC Challenge](https://qecchallenge.com/) on 27 December 2026, 44 earlier codes and unlimited combinations of eligible blocks. Each gain survives a second test that also allows every other code here. The comparison establishes improvements over those inputs. Worldwide priority and challenge acceptance remain open.

## Use a code

Each [code file](data/codes/) lists the nonzero column indices of every row of `checks.X` and `checks.Z`, starting at zero. The two supports in `witness` give minimum logical operators. The two exact distances `dx` and `dz` agree for all 48 codes.

The [report](REPORT.md) explains the shift equations and the five shortenings. The [audit table](results/audit.csv) gives the ranks, maximum column weights and search counts. Check size alone does not determine circuit depth or connectivity on a device.

## Verify locally

Use Bash, the SHA-256 checksum utility, a C++17 compiler with population count on x86-64, Python 3.10 or later and Lean 4.37.1. The Python scripts use only the standard library. The formal package imports only `Init`. The fresh kernel checker is expected at `$HOME/.local/bin/leanchecker`.

```bash
sha256sum -c SHA256SUMS
bash verify.sh
```

Each phase can also run on its own. Temporary builds use the system temporary directory.

| Command | What it checks |
|:--|:--|
| `bash verify.sh replay` | Rebuilds the matrices and witnesses, repeats the C++ distance proofs and checks both comparisons, the saved transcripts and the negative tests. |
| `bash verify.sh roots` | Repeats all distance proofs with every physical qubit as a possible starting point. Tests C++ rejection of invalid inputs. |
| `bash verify.sh oracles` | Repeats two exhaustive Python searches in three interpreter modes. This is the longest phase. |
| `bash verify.sh formal` | Checks the matrix encoding, builds the Lean proofs with warnings treated as errors and replays them in a fresh kernel. |
| `bash verify.sh search` | Repeats the successful cyclic searches, the group sample and the block deletion tests. The group sample uses the shuffle order of libstdc++. |

Lean verifies the matrix properties and logical witnesses. The exhaustive searches establish the distance lower bounds.
