# Capacity gains at fixed length, distance and check size

Fifteen weight-six codes improve the comparison. Fourteen have `kd²/n > 15`. The largest score is `49/2` for `[[384,48,14]]`. At weight eight, sixteen scores exceed 36. The largest gain is 26 logical qubits, at both 334 and 336 physical qubits.

Each row sets a maximum length and check weight and a minimum distance. **Single** is the most logical qubits stored by one eligible board entry. **Prior** also allows the 44 earlier codes and any direct sum, including repeated blocks. **Gain** is the new capacity minus Prior. **Others** adds the rest of this collection to the available blocks.

The [comparison table](results/comparison.csv) also gives the best single entry labelled exact and a combination attaining each prior value. The comparison credits every upper bound at its listed distance. Every new code has `dX = dZ = d`.

## Weight 5

| Code | Single | Prior | Gain | Others | kd²/n |
|:--|--:|--:|--:|--:|--:|
| [`[[220,20,9]]`](data/codes/220-20-9.json) | 8 | 10 | +10 | 10 | 81/11 |
| [`[[264,24,10]]`](data/codes/264-24-10.json) | 8 | 10 | +14 | 10 | 100/11 |
| [`[[286,26,10]]`](data/codes/286-26-10.json) | 10 | 12 | +14 | 24 | 100/11 |
| [`[[308,28,10]]`](data/codes/308-28-10.json) | 10 | 12 | +16 | 26 | 100/11 |
| [`[[330,30,10]]`](data/codes/330-30-10.json) | 10 | 12 | +18 | 28 | 100/11 |

## Weight 6

| Code | Single | Prior | Gain | Others | kd²/n |
|:--|--:|--:|--:|--:|--:|
| [`[[192,32,9]]`](data/codes/192-32-9.json) | 30 | 30 | +2 | 30 | 27/2 |
| [`[[216,36,10]]`](data/codes/216-36-10.json) | 34 | 34 | +2 | 34 | 50/3 |
| [`[[252,42,10]]`](data/codes/252-42-10.json) | 40 | 40 | +2 | 40 | 50/3 |
| [`[[264,44,10]]`](data/codes/264-44-10.json) | 40 | 40 | +4 | 42 | 50/3 |
| [`[[300,50,11]]`](data/codes/300-50-11.json) | 48 | 48 | +2 | 48 | 121/6 |
| [`[[312,52,11]]`](data/codes/312-52-11.json) | 48 | 48 | +4 | 50 | 121/6 |
| [`[[324,54,11]]`](data/codes/324-54-11.json) | 48 | 48 | +6 | 52 | 121/6 |
| [`[[336,56,11]]`](data/codes/336-56-11.json) | 48 | 48 | +8 | 54 | 121/6 |
| [`[[360,60,11]]`](data/codes/360-60-11.json) | 58 | 58 | +2 | 58 | 121/6 |
| [`[[384,64,11]]`](data/codes/384-64-11.json) | 62 | 62 | +2 | 62 | 121/6 |
| [`[[294,42,12]]`](data/codes/294-42-12.json) | 40 | 40 | +2 | 40 | 144/7 |
| [`[[308,44,12]]`](data/codes/308-44-12.json) | 40 | 40 | +4 | 42 | 144/7 |
| [`[[352,44,13]]`](data/codes/352-44-13.json) | 42 | 42 | +2 | 42 | 169/8 |
| [`[[368,46,13]]`](data/codes/368-46-13.json) | 42 | 42 | +4 | 44 | 169/8 |
| [`[[384,48,14]]`](data/codes/384-48-14.json) | 44 | 44 | +4 | 44 | 49/2 |

## Weight 7

| Code | Single | Prior | Gain | Others | kd²/n |
|:--|--:|--:|--:|--:|--:|
| [`[[230,46,11]]`](data/codes/230-46-11.json) | 44 | 44 | +2 | 44 | 121/5 |
| [`[[260,52,11]]`](data/codes/260-52-11.json) | 50 | 50 | +2 | 50 | 121/5 |
| [`[[270,54,12]]`](data/codes/270-54-12.json) | 50 | 50 | +4 | 50 | 144/5 |
| [`[[280,56,12]]`](data/codes/280-56-12.json) | 50 | 50 | +6 | 54 | 144/5 |
| [`[[290,58,12]]`](data/codes/290-58-12.json) | 50 | 50 | +8 | 56 | 144/5 |
| [`[[330,66,12]]`](data/codes/330-66-12.json) | 64 | 64 | +2 | 64 | 144/5 |

## Weight 8

| Code | Single | Prior | Gain | Others | kd²/n |
|:--|--:|--:|--:|--:|--:|
| [`[[270,72,11]]`](data/codes/270-72-11.json) | 70 | 70 | +2 | 70 | 484/15 |
| [`[[302,80,11]]`](data/codes/302-80-11.json) | 78 | 78 | +2 | 78 | 4840/151 |
| [`[[310,82,11]]`](data/codes/310-82-11.json) | 78 | 78 | +4 | 80 | 4961/155 |
| [`[[272,72,12]]`](data/codes/272-72-12.json) | 70 | 70 | +2 | 70 | 648/17 |
| [`[[304,80,12]]`](data/codes/304-80-12.json) | 78 | 78 | +2 | 78 | 720/19 |
| [`[[312,82,12]]`](data/codes/312-82-12.json) | 78 | 78 | +4 | 80 | 492/13 |
| [`[[210,42,13]]`](data/codes/210-42-13.json) | 34 | 34 | +8 | 34 | 169/5 |
| [`[[220,44,13]]`](data/codes/220-44-13.json) | 34 | 34 | +10 | 42 | 169/5 |
| [`[[230,46,13]]`](data/codes/230-46-13.json) | 38 | 38 | +8 | 44 | 169/5 |
| [`[[334,88,13]]`](data/codes/334-88-13.json) | 62 | 62 | +26 | 66 | 7436/167 |
| [`[[342,90,13]]`](data/codes/342-90-13.json) | 68 | 68 | +22 | 88 | 845/19 |
| [`[[240,48,14]]`](data/codes/240-48-14.json) | 40 | 40 | +8 | 40 | 196/5 |
| [`[[250,50,14]]`](data/codes/250-50-14.json) | 40 | 40 | +10 | 48 | 196/5 |
| [`[[260,52,14]]`](data/codes/260-52-14.json) | 42 | 42 | +10 | 50 | 196/5 |
| [`[[270,54,14]]`](data/codes/270-54-14.json) | 44 | 44 | +10 | 52 | 196/5 |
| [`[[280,56,14]]`](data/codes/280-56-14.json) | 46 | 46 | +10 | 54 | 196/5 |
| [`[[290,58,14]]`](data/codes/290-58-14.json) | 46 | 46 | +12 | 56 | 196/5 |
| [`[[336,88,14]]`](data/codes/336-88-14.json) | 62 | 62 | +26 | 66 | 154/3 |
| [`[[344,90,14]]`](data/codes/344-90-14.json) | 68 | 68 | +22 | 88 | 2205/43 |
| [`[[300,60,15]]`](data/codes/300-60-15.json) | 46 | 46 | +14 | 46 | 45 |
| [`[[320,64,15]]`](data/codes/320-64-15.json) | 52 | 52 | +12 | 60 | 45 |
| [`[[330,66,15]]`](data/codes/330-66-15.json) | 54 | 54 | +12 | 64 | 45 |

## How the score changes with the budget

At weight six and a budget of 384, the previous maximum score was `616/27`. Raising the budget to 400 lets the listed `[[400,50,14]]` match `49/2`. No weight-six code here exceeds 25.

At weight eight and a budget of 336, the previous maximum was `324/7`. The new maximum is `154/3`. At 350 the board already lists a score of 54 for `[[348,58,18]]`, with distance labelled as an upper bound. The [score table](results/scores.csv) removes the minimum distance requirement and compares the two collections at each budget.
