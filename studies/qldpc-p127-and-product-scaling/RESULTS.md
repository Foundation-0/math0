# Exact product distances and a bound on the pair-deleted code

| Data | Check weight | n | k | Rank per sector | dX = dZ | kd²/n |
| :-- | --: | --: | --: | --: | --: | --: |
| [Weight six](codes/w6.json) | 6 | 1,344,800 | 3,200 | 670,800 | 280 | 313600/1681 = 186.55562… |
| [Weight eight](codes/w8.json) | 8 | 1,344,800 | 3,362 | 670,719 | 300 | 225 |
| [Pair-deleted](codes/p127.json) | 8 | 1,270 | 254 | 508 | 25 to 32 | 125 to 204.8 |

Both products exceed their respective score targets of 65 and 150. They use more than a million qubits. No length-constrained optimum or global record is claimed. At 1,270 qubits the exclusion settles the question of distance at least 25. This code would need distance at least 28 to score 150. Its exact distance remains open.

All computations use binary arithmetic. Every row has the listed weight. The verifier transposes the Z incidence lists and takes their symmetric differences over every X row. Each resulting set is empty, so every entry of the commutator vanishes. It checks each logical against every opposite check and checks nonmembership in the stabiliser space.

## Why the products have these distances

The factor F has 20 layers of 41 bits each. Let T rotate one layer by one position. At layer i set a = 13ⁱ modulo 41 and impose

```text
x[i+1] = (T^a + T^(-a) + e I) x[i]
```

Layer indices wrap modulo 20. Use e = 0 for weight six and e = 1 for weight eight. The two cases have factor row and column weights three and four. Over a full turn the update is the identity on even seeds in the first case and on all seeds in the second. In the first case an odd seed returns complemented. The updates commute and are symmetric. Reverse traversal solves the transpose equations.

Write m = 820. A Z operator consists of binary matrices (U,V) of size m by m. Its X syndrome is FU + VF. The Z stabilisers are precisely the pairs (WF,FW) for arbitrary W. These have zero syndrome, and transposing both squares exchanges the sectors. This is a square hypergraph product. The three-row monomial cofactor bound does not apply to these checks.

### Rank by binary elimination

The verifier recovers F from the expanded input. For each sector it checks every row against the two recovered factors after undoing any square transposition. Group the left square by column. Each group needs the same Gaussian elimination on F, so r pivots of F give mr pivots. Track the row operations to retain a basis of the m−r dependencies.

The remaining rows on the right square are products of these dependency vectors with rows of the transpose of F. Eliminating the dependencies to systematic form separates m−r copies of that transpose on pivot coordinates. Other coordinates are fixed linear combinations. Binary elimination on the copies gives (m−r)r more pivots.

The two factor ranks are 780 and 779, respectively. Subtract both sector ranks from 2m² to obtain k.

### Reduction to two classical minima

Suppose FU = VF. For any c in the kernel of F, Uc belongs to that kernel. For any b in the kernel of the transpose, bᵀV is in the left kernel. Either nonzero image has weight at most the total number of occupied positions in (U,V).

If both maps vanish, define W on the image of F by W(Fx) = Ux. This is well defined because U kills the kernel. Then FW agrees with V on that image. Every column of V belongs to the image of F since all left kernel vectors annihilate it. Extend W on a complementary basis by choosing preimages of the corresponding V values. This gives (U,V) = (WF,FW), a stabiliser.

Thus every logical has weight at least the smaller classical minimum. Conversely choose a minimum word c and a position j in its support. For a forward kernel word, use (ceⱼᵀ,0). For a transpose kernel word, use (0,eⱼcᵀ). Each is a cycle. Its transpose is an opposite cycle and their supports meet only at (j,j) in the occupied square. This odd intersection proves both nonmembership claims and attains the lower bound.

### Two exhaustive computations

A simultaneous rotation of all layers preserves F. Advancing one layer and multiplying every residue by 13 also preserves F, including the wrap since 13²⁰ = −1 modulo 41. The verifier checks both permutations on the recovered matrix. They act on both kernels. Each nonzero word has a nonempty lightest layer, which can therefore serve as the starting layer.

A word lighter than D has some layer of weight at most floor((D−1)/20). For D = 280 this permits even weights 2 through 12. For D = 300 it permits weights 1 through 14. Each such seed has exactly 41 distinct rotations.

The search extends lexicographically minimal rotations, checks the binomial orbit count for every weight and applies both recurrences. If a later layer is lighter, that word is covered from its lighter layer.

The independent computation solves for all other bits from layer zero by Gaussian elimination in each kernel. It enumerates circular gaps between consecutive ones, anchoring a longest gap before bit zero. Integer comparison breaks ties. Each gap sequence determines one seed. Again the number of seeds times 41 must equal the binomial count.

The verifier tests the two kernel images and stops a branch if its remaining layers cannot bring the weight below D while keeping the starting layer lightest.

| Check weight | Seed orbits tested | Winning kernel | Seed integer, bit zero least significant |
| :-- | --: | :-- | --: |
| 6 | 222,436,611 | Forward | 1240190681088 |
| 8 | 1,597,882,383 | Transpose | 1448746192896 |

Both computations exclude every smaller weight. The two expanded witnesses for each code attain the stated minimum.

## Period 127

The binary input matches the prior pair-deleted instance byte for byte in the sparse text format. Each base row omits one pair of column blocks. An entry of shift s in block j at row offset r occupies 127j + ((r+s) mod 127).

Reflection exchanges paired blocks and replaces each offset x by h−x modulo 127. The five phases are 81, 63, 125, 67 and 87. This involution exchanges the check sets and proves equality of the sector distances.

The shortest of the 252 five-block cofactor supports weighs 36. A bounded search over sums with Z checks shortened a different cofactor to weight 32.

Start with blocks 0, 1, 2, 3, 5, using negative shifts for the polynomial map from bits to syndromes. Toggle Z rows 13, 429, 244 and 388 in that order. The successive weights are 38, 40, 40, 36 and 32. The final word spans nine blocks. Appending it to the Z checks raises their rank from 508 to 509. The reflected witness passes the same test for X.

### Why the exclusion covers every logical through weight 24

Choose the lexicographically first sorted support among minimum logicals, ordering blocks as 8, 9, 0 through 7 and offsets increasingly. Simultaneous cyclic translation forces offset zero in the earliest occupied block. Try this root in each block and ban earlier blocks.

A nonempty proper subset cannot have zero syndrome. If it were a logical it would be shorter, and if it were a stabiliser, deleting it would shorten the original logical.

A stabiliser row overlapping the chosen support in more than four positions would reduce its weight when toggled. At exactly four positions the least coordinate of the row must be present, since otherwise toggling gives a lexicographically earlier minimum. The running count scores the least coordinate as one and each other coordinate as two. A count of eight excludes the branch.

Maintain odd checks in two lists. In the first, no two checks share an available qubit. Each needs its own future qubit. Defer the rest. For a check in the first list, branch on the first possible incident qubit used by a completion, banning earlier choices in later branches. Selecting it removes that check and toggles the other endpoints. An endpoint already deferred cancels.

The remaining budget minus the size of the first list is the slack. A fresh endpoint costs one unit if it can enter that list. A mask flags possible exceptions, including absent endpoints, cancellation and any other shared column with a retained check. When two new endpoints share a second column the later one is flagged too. This last case matters because the input contains four-cycles.

Unflagged endpoints are disjoint from the retained checks and from one another after the branch column is spent. If their count exceeds the slack, the branch is impossible. With slack above two no mask rejection is needed. A flagged check can be reconsidered for the first list when it has no contact with that list. Counting even unavailable contacts as possible only weakens the bound.

At zero syndrome the solver tests membership by elimination. It divides branches from depth three to four among three residue classes of a deterministic counter. All earlier nodes are repeated.

In the Z search the 30 partition and root combinations visited 6,019,124,458 nodes including repeated prefixes. None reached a zero-syndrome leaf. The direct X exclusion reversed the input matrices and visited 6,117,625,409 nodes, also with no zero-syndrome leaf. These are computational certificates. They do not establish a weight-25 witness.
