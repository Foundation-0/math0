# Capacity gains at four check weights

Seven codes score above 32 on `kd²/n`. The highest score here is `3751/115` for the 230-qubit code. The largest gain at 180 qubits or fewer is six logical qubits, from 24 to 30 at distance seven. At distance 13 the 142-qubit code raises the limit from 14 to 18.

In each table, the budget is at most `n` physical qubits, at least the stated distance and at most the section's check weight. Both error types have that distance. Each link gives the matrices and witnesses.

* **Single** is the largest listed capacity, including distances supported only by upper bounds.
* **Sum** allows unlimited copies of eligible entries and nine earlier results.
* **Others** also allows all the other codes in this collection.
* **Gain** subtracts Sum from the new capacity. The [comparison](results/comparison.txt) separates the board totals from the earlier results. They agree throughout.

## Checks of weight at most 5

| Exact code | Single | Sum | Others | Gain | kd²/n |
|:--|--:|--:|--:|--:|--:|
| [95, 6, 7](data/codes/95-6-7.json) | 4 | 4 | 4 | +2 | 294/95 |
| [122, 6, 9](data/codes/122-6-9.json) | 4 | 4 | 4 | +2 | 243/61 |

## Checks of weight at most 6

| Exact code | Single | Sum | Others | Gain | kd²/n |
|:--|--:|--:|--:|--:|--:|
| [115, 10, 9](data/codes/115-10-9.json) | 8 | 8 | 8 | +2 | 162/23 |
| [164, 10, 13](data/codes/164-10-13.json) | 8 | 8 | 8 | +2 | 845/82 |
| [186, 12, 13](data/codes/186-12-13.json) | 10 | 10 | 10 | +2 | 338/31 |

## Checks of weight at most 7

| Exact code | Single | Sum | Others | Gain | kd²/n |
|:--|--:|--:|--:|--:|--:|
| [114, 38, 6](data/codes/114-38-6.json) | 36 | 36 | 36 | +2 | 12 |
| [118, 10, 11](data/codes/118-10-11.json) | 8 | 8 | 8 | +2 | 605/59 |
| [138, 48, 6](data/codes/138-48-6.json) | 46 | 46 | 46 | +2 | 288/23 |
| [144, 50, 6](data/codes/144-50-6.json) | 48 | 48 | 48 | +2 | 25/2 |
| [150, 52, 6](data/codes/150-52-6.json) | 50 | 50 | 50 | +2 | 312/25 |
| [156, 54, 6](data/codes/156-54-6.json) | 52 | 52 | 52 | +2 | 162/13 |
| [162, 56, 6](data/codes/162-56-6.json) | 54 | 54 | 54 | +2 | 112/9 |
| [174, 60, 6](data/codes/174-60-6.json) | 58 | 58 | 58 | +2 | 360/29 |
| [204, 70, 6](data/codes/204-70-6.json) | 68 | 68 | 68 | +2 | 210/17 |

## Checks of weight at most 8

| Exact code | Single | Sum | Others | Gain | kd²/n |
|:--|--:|--:|--:|--:|--:|
| [90, 30, 7](data/codes/90-30-7.json) | 24 | 24 | 24 | +6 | 49/3 |
| [138, 46, 8](data/codes/138-46-8.json) | 44 | 44 | 44 | +2 | 64/3 |
| [142, 18, 13](data/codes/142-18-13.json) | 14 | 14 | 14 | +4 | 1521/71 |
| [162, 20, 13](data/codes/162-20-13.json) | 18 | 18 | 18 | +2 | 1690/81 |
| [162, 54, 8](data/codes/162-54-8.json) | 52 | 52 | 52 | +2 | 64/3 |
| [168, 56, 8](data/codes/168-56-8.json) | 52 | 52 | 54 | +4 | 64/3 |
| [174, 22, 13](data/codes/174-22-13.json) | 20 | 20 | 20 | +2 | 1859/87 |
| [204, 68, 8](data/codes/204-68-8.json) | 66 | 66 | 66 | +2 | 64/3 |
| [210, 70, 8](data/codes/210-70-8.json) | 66 | 66 | 68 | +4 | 64/3 |
| [222, 74, 8](data/codes/222-74-8.json) | 72 | 72 | 72 | +2 | 64/3 |
| [228, 76, 8](data/codes/228-76-8.json) | 72 | 72 | 74 | +4 | 64/3 |
| [230, 62, 11](data/codes/230-62-11.json) | 46 | 46 | 46 | +16 | 3751/115 |
| [234, 78, 8](data/codes/234-78-8.json) | 72 | 72 | 76 | +6 | 64/3 |
| [238, 64, 11](data/codes/238-64-11.json) | 62 | 62 | 62 | +2 | 3872/119 |
| [240, 80, 8](data/codes/240-80-8.json) | 72 | 76 | 78 | +4 | 64/3 |
| [246, 66, 11](data/codes/246-66-11.json) | 64 | 64 | 64 | +2 | 1331/41 |
| [246, 82, 8](data/codes/246-82-8.json) | 72 | 78 | 80 | +4 | 64/3 |
| [254, 68, 11](data/codes/254-68-11.json) | 66 | 66 | 66 | +2 | 4114/127 |
| [262, 70, 11](data/codes/262-70-11.json) | 68 | 68 | 68 | +2 | 4235/131 |
| [286, 76, 11](data/codes/286-76-11.json) | 74 | 74 | 74 | +2 | 418/13 |
| [294, 78, 11](data/codes/294-78-11.json) | 76 | 76 | 76 | +2 | 1573/49 |

At 246 qubits and distance eight, comparing only single entries would give a gain of ten. Direct sums already store 78 logical qubits, so the gain is four. Allowing the other new results raises the comparison to 80. The new code stores 82, a gain of two over that stronger comparison.

## Coverage from 1 to 1,000 physical qubits

The [block combinations](results/coverage.csv) improve 903 of 40,000 budgets using only the 35 codes above. Each budget fixes a qubit limit, a weight limit from five to eight and a distance floor from five to fourteen. Multiple budgets can use the same code.

For example, at weight eight the 230-qubit code beats the distance-ten capacity of 56 as well as the distance-eleven capacity of 46. Two copies fit in 460 qubits and store 124. The previous maxima at that length were 122 at distance ten and 118 at distance eleven.

## Limits on the claims

These are gains at fixed budgets. The full board lists much higher scores at larger sizes. Crediting upper bounds at face value, the maximum is `529/9` at weight six and `722/3` at weight eight. The highest score among the new weight-six codes is `338/31`, below `64/5`. The weight-six gains are at distances nine and thirteen.

The new weight-eight distances are seven, eight, eleven and thirteen. No claim is made for a new distance-ten, twelve or fourteen point. The search used no constraints on layout or error-correction circuits.
