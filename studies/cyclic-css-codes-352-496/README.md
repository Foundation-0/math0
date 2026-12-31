# Fifteen cyclic CSS codes that store more logical qubits

At distance 16, [432 physical qubits can store 48 logical qubits](data/codes/432-48-16.json) with checks on at most six qubits. The best combination of earlier codes stored 24 under the same limits. Allowing checks on eight qubits gives [118 logical qubits in 456](data/codes/456-118-16.json), up from 90.

A CSS code checks bit errors and phase errors separately. Its distance is the smallest number of qubits on which an undetected error can change the stored state. The notation `[[n,k,d]]` gives the physical count, logical count and distance. The weight `w` is the largest number of qubits in a check.

## Capacity at a fixed budget

Each comparison allows up to `n` physical qubits, checks of weight at most `w` and distance at least `d`. Earlier capacity includes all 8,910 entries on the [QEC Challenge](https://qecchallenge.com/) on 27 December 2026, 92 earlier codes and arbitrary direct sums. An entry with only an upper bound on distance gets full credit for that bound.

The last column gives the remaining gain when the comparison also admits every other code in this study. The [comparison table](results/comparison.csv) identifies a best combination in each case.

| Code | w | Earlier k | Gain | kd²/n | Gain with peers |
|:--|--:|--:|--:|--:|--:|
| [352, 32, 11](data/codes/352-32-11.json) | 5 | 12 | +20 | 11 | +20 |
| [396, 36, 11](data/codes/396-36-11.json) | 5 | 14 | +22 | 11 | +4 |
| 432, 48, 16 | 6 | 24 | +24 | 256/9 | +24 |
| [448, 56, 15](data/codes/448-56-15.json) | 6 | 24 | +32 | 225/8 | +8 |
| [464, 58, 15](data/codes/464-58-15.json) | 6 | 24 | +34 | 225/8 | +2 |
| [480, 60, 15](data/codes/480-60-15.json) | 6 | 52 | +8 | 225/8 | +2 |
| [486, 54, 16](data/codes/486-54-16.json) | 6 | 52 | +2 | 256/9 | +2 |
| [496, 62, 15](data/codes/496-62-15.json) | 6 | 52 | +10 | 225/8 | +2 |
| [390, 78, 14](data/codes/390-78-14.json) | 7 | 48 | +30 | 196/5 | +30 |
| [410, 82, 14](data/codes/410-82-14.json) | 7 | 50 | +32 | 196/5 | +4 |
| [440, 88, 14](data/codes/440-88-14.json) | 7 | 50 | +38 | 196/5 | +6 |
| [470, 94, 15](data/codes/470-94-15.json) | 7 | 52 | +42 | 45 | +36 |
| [480, 96, 14](data/codes/480-96-14.json) | 7 | 66 | +30 | 196/5 | +2 |
| 456, 118, 16 | 8 | 90 | +28 | 3776/57 | +28 |
| [464, 120, 16](data/codes/464-120-16.json) | 8 | 92 | +28 | 1920/29 | +2 |

The board also lists [396, 36, 11 at weight twelve](https://qecchallenge.com/codes/396-36-11.html). The weight-five code here meets a tighter check limit. None of the fifteen combinations of length, weight and distance occurs in the comparison data.

The score rewards distance quadratically. A smaller code with fewer logical qubits may score higher. At weight eight, a 434-qubit listing with an upper bound of 22 on distance scores up to 484/7. Both new codes improve capacity at distance 16. These comparisons establish neither worldwide priority nor acceptance by the challenge.

## Using the matrices

Each [code file](data/codes/) lists the nonzero columns of each row in `checks.X` and `checks.Z`, indexed from zero. The entries `distance.X.witness` and `distance.Z.witness` give minimum logical operators. Both distances equal the stated minimum in every case. The files use anonymous attribution pending identification of a submitter.

Two independent exhaustive searches exclude lighter logical operators. A separate formal check covers the algebra, cyclic symmetry, translated witnesses and search rules. The [verification guide](METHODS.md) explains how to repeat each check. The [construction study](WHY_PEEL.md) gives exact distance limits for several finite families and explains why changing one shift coordinate can lose two units of distance.
