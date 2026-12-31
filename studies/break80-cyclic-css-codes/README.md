# Fourteen CSS codes that store more logical qubits

At distance 18, a [608-qubit code](data/codes/608-156-18.json) stores 156 logical qubits using checks of weight eight. That gives a score of 83.13. With checks limited to six qubits, [612 qubits store 68](data/codes/612-68-18.json) at the same distance. The earlier capacity there was 32.

A CSS code uses separate checks for bit and phase errors. The distance is the least number of qubits an undetected error can act on while changing the stored state. The notation `[[n,k,d]]` gives the physical count, logical count and distance. The largest check acts on `w` qubits.

## Which code fits a given budget?

The [comparison](results/comparison.csv) gives each earlier code up to `n` physical qubits, check weight at most `w` and distance at least `d`. It includes the 8,910 CSS entries on the [QEC Challenge](https://qecchallenge.com/) on 27 December 2026 and [107 earlier codes](data/prior.csv). Each listed distance gets full credit, including upper bounds.

Earlier capacity allows any number of copies of each eligible block. The final column repeats the comparison after admitting all thirteen other codes in this study. All gains count additional logical qubits.

| Code | w | Earlier capacity | Gain | kd²/n | Gain with peers |
|:--|--:|--:|--:|--:|--:|
| [484, 44, 12](data/codes/484-44-12.json) | 5 | 16 | +28 | 144/11 | +28 |
| [506, 46, 12](data/codes/506-46-12.json) | 5 | 16 | +30 | 144/11 | +2 |
| [528, 48, 12](data/codes/528-48-12.json) | 5 | 16 | +32 | 144/11 | +2 |
| [572, 52, 12](data/codes/572-52-12.json) | 5 | 50 | +2 | 144/11 | +2 |
| [616, 56, 12](data/codes/616-56-12.json) | 5 | 54 | +2 | 144/11 | +2 |
| [720, 60, 13](data/codes/720-60-13.json) | 5 | 20 | +40 | 169/12 | +40 |
| 612, 68, 18 | 6 | 32 | +36 | 36 | +36 |
| [590, 118, 16](data/codes/590-118-16.json) | 7 | 66 | +52 | 256/5 | +52 |
| [610, 122, 16](data/codes/610-122-16.json) | 7 | 68 | +54 | 256/5 | +4 |
| [620, 124, 16](data/codes/620-124-16.json) | 7 | 70 | +54 | 256/5 | +2 |
| [630, 126, 16](data/codes/630-126-16.json) | 7 | 72 | +54 | 256/5 | +2 |
| [640, 128, 17](data/codes/640-128-17.json) | 7 | 72 | +56 | 289/5 | +56 |
| 608, 156, 18 | 8 | 150 | +6 | 3159/38 | +6 |
| [616, 158, 18](data/codes/616-158-18.json) | 8 | 150 | +8 | 6399/77 | +2 |

Thirteen codes fit within 640 qubits. The five weight-five codes in that range score 13.09. The 720-qubit extension raises the score to 14.08. At weight eight, the extra eight physical qubits in the second code buy two logical qubits while the score drops slightly.

The score rewards distance quadratically. Under the 608-qubit budget the board already lists [a score of 96](https://qecchallenge.com/codes/564-94-24.html) at weight eight when upper bounds count. The improvements here concern capacity at fixed limits. Worldwide priority and challenge acceptance remain open.

## Smaller devices

The [budget table](results/windows.csv) covers every length from 40 to 400 at weight four and 72 to 240 at weight six. The search found no gain for square lattice tori in the first window. Three families of cyclic codes also matched or fell below existing capacity in the second.

The [construction study](WHY_PEEL.md) explains the limits of these searches and why distance 19 is impossible in the eight-column family. Check weight alone says little about routing or the time needed to measure the checks.

## Matrices and evidence

Each [code file](data/codes/) gives the occupied columns of every row in `checks.X` and `checks.Z`, indexed from zero. The fields `distance.X.witness` and `distance.Z.witness` identify minimum logical operators. Both have the stated distance in every code. The files use anonymous attribution pending identification of a submitter.

Two independent exhaustive searches exclude every lighter logical operator. The formal proofs cover commutation, check sizes, dimension, logical witnesses, scores and the search rules. The [verification guide](METHODS.md) explains how to reproduce the numerical exclusions and check the proofs.
