# An integer circuit for two alternating matrices

Write $E_{ij}$ for the matrix with a single one in position $(i,j)$. An input is a linear combination of the six matrices $D_{ij}=E_{ij}-E_{ji}$ for $i<j$, ordered by row. The output has 16 entries. Its diagonal is part of the problem.

For six-vectors $a,b$, form $m_t=(U_t a)(V_t b)$ in the given order. Row $t$ of the data holds $U_t,V_t$ and the column $W_t$ of the output map. The identity checked at every input pair $i,j$ and output coordinate $o$ is

$$
\sum_{t=1}^{22} U_{ti}V_{tj}W_{ot}=(D_iD_j)_o.
$$

There are 576 integer equalities, 36 with a nonzero right side. Bilinearity extends them to all inputs. The calculation preserves the order of the two factors, so the same coefficients work even for noncommuting entries with opposite entries below the diagonal. Ordinary block skew symmetry uses transposes below the diagonal and requires separate analysis.

## How to read the program

[circuit.txt](circuit.txt) contains the left, right and output stages, in order. Each starts with the number of inputs, gates and outputs. Number the inputs from one. Each pair of signed references appends the sum of the indicated values, negating a value when its index has a minus sign. The last line of a stage selects its outputs.

Start the third stage with the 22 pairwise products of the first two stages. For example, its first gate computes $m_6+m_2$ on wire 23. Wires 34 and 45 use that sum in two different output entries. The program uses 12, 12 and 30 binary gates. No multiplication by a constant other than a sign is needed.

## From the published formula to the circuit

[The search](engine.cpp) represents each factor by a bit mask modulo two. If two terms share $x$, replace $x\otimes y\otimes z+x\otimes v\otimes w$ by

$$
x\otimes(y+v)\otimes z+x\otimes v\otimes(w+z).
$$

The two copies of the extra term cancel. Permuting the roles of the factors gives the other flips. A plus transition splits a factor $x=(x+x')+x'$ before a flip. The walk allows up to 24 terms. It merges terms sharing two factors and deletes zero terms.

For an elementary shear $G=I\pm E_{ij}$ with $i\ne j$, the paired changes $A'=GAG^T$ and $B'=G^{-T}BG^{-1}$ preserve alternating inputs and give $A'B'=GABG^{-1}$. The output weights are pulled back by the inverse conjugation. All costs refer to the resulting maps on ordinary coordinates.

The walk scores a state by its number of nonzeros plus 12 per term. It samples uphill moves using integer thresholds and restarts every 1,000 proposals. Each pass starts from the previous integer result reduced modulo two. The first uses [the original formula](reference.txt). The table gives the selected runs, including proposals rejected by the walk.

| Seed | Proposals | Flips | Plus transitions | Shears | Step of best lift | Nonzeros |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 94 | 200000 | 173949 | 6020 | 20031 | 141523 | 147 |
| 38 | 90000 | 78207 | 2678 | 9115 | 40693 | 143 |
| 19 | 80000 | 69681 | 2375 | 7944 | 77805 | 140 |

To lift a candidate, keep zero positions fixed and replace each present bit by $1-2e$, where $e$ is binary. At a coordinate with $k$ active terms and target $d$, the sum of their sign bits, with multiplicity, must equal $(k-d)/2$ modulo two. This follows by expanding the three factors modulo four.

The engine solves the simultaneous binary equations by bitwise elimination. It tries up to six assignments of the free bits. A lift must pass all 576 equalities again over the integers. This restricted lifting procedure can miss solutions.

The circuit search starts with the required forms and the input coordinates. It repeatedly adds any required form expressible as a signed sum of two available forms. If this stalls, greedy common subexpression elimination supplies candidate intermediate forms. Each deletion test computes exact reachability within the remaining set.

The search uses seed 21 for ties and tries 64 sets when it needs intermediates. Both input stages attain their lower bound of 12 distinct forms beyond the inputs. The transpose of the output map takes 24 additions in this construction. Reversing it gives the 30 additions in the program.

As a separate test, the engine applies all 24 signed elementary shears over the integers to each endpoint. For the original formula the smallest support was 216 and none had height one. For the new formula the smallest was 161. Eight had height one, and the best circuit found for those used 60 additions. The test covers single shears only.

## Lower bounds for the earlier formulas

Consider linear circuits with binary signed sums, arbitrary reuse and free signs. Count the three stages separately. Fix each map, including all of its signs and coordinates. Distinct requested forms other than input wires each require a gate, identifying a form with its negative. This gives the following input costs.

| Formula | Left forms | Extra left gates required | Right forms | Output transpose forms |
| --- | ---: | ---: | ---: | ---: |
| Khoruzhii, Gelß and Pokutta | 15 | 0 | 18 | 21 |
| Arab | 17 | 1 | 13 | 18 |

The zero denotes a trivial lower bound on extra gates. In the second formula the fourteenth left form is $(0,1,1,1,-1,-1)$. It cannot be obtained by adding or subtracting any two left input wires or requested forms, even with repetition and free signs. It needs at least one extra intermediate.

For a linear map from $n$ inputs to $m$ outputs, reverse a circuit with $g$ gates. Send one contribution back from each output and two from each gate, with their original signs. Summing all contributions at each of the $n+g$ nodes takes $(2g+m)-(n+g)=g+m-n$ additions. This computes the transpose by distributivity.

This count assumes each input contributes and all gates are used. Both maps and their transposes have no zero rows, and unused gates may be removed. Thus a lower bound on the transpose cost gives a lower bound six larger for the map from 22 products to 16 outputs.

For the transpose, call the 16 unit vectors and all requested forms up to sign the terminals. Let $t$ be the number of nonunit terminals, and $h$ the number of other forms created, called helpers. A shortest circuit never computes zero or a repeated form up to sign, since the old wire could be reused. It has $t+h$ gates.

Each gate gives a signed relation among three forms. An unordered triple can occur only once. Its last available wire must be the result, and that wire is computed only once. A repeated input is allowed. Both oracles enumerate the following data over integer vectors.

| Formula | Terminals | Triples entirely among terminals | Outside forms with 1, 2, 3 pair representations |
| --- | ---: | ---: | --- |
| Khoruzhii, Gelß and Pokutta | 37 | 5 | 1320, 17, 0 |
| Arab | 34 | 6 | 1097, 19, 1 |

For each unordered terminal pair, including equal members, take its sum and difference up to sign. Discard zero. A terminal result gives a triple. For each outside result count how many pairs produce it. All terminals in each row have distinct, nonzero residues modulo two.

* A gate with no helper contributes one of the listed triples.

* With one helper, the other two terminals give a pair representation of that helper. There are at most $2h$ such gates in the first case and $2h+\min(h,1)$ in the second.

* With two helpers, a repeated helper cannot produce a terminal because a double has zero residue. Two distinct helpers can give at most one terminal up to sign since their sum and difference agree modulo two. This permits at most $\binom h2$ gates.

* Each gate with three helpers creates a helper, giving at most $h$ gates.

For the first formula, $21+h\le 5+3h+\binom h2$ fails for $0\le h\le4$. For the second, $18+h\le6+3h+\min(h,1)+\binom h2$ fails for $0\le h\le3$. The lower bounds on total additions are

$$
15+18+(21+5+6)=65,\qquad
(17+1)+13+(18+4+6)=59
$$

respectively. A different decomposition changes the terminal sets. These inequalities impose no universal minimum on 22-product circuits.

## Verification boundary

The compiled search regenerates the factors, program and embedded Lean data. The C++ tests include every pair of basis inputs and 10,000 pairs with entries from $-100$ through $100$, using seed 20261227. The exact tensor check also rejects a sign change.

The first Python check builds dense skew matrices and executes the program on basis wires. The second joins signed matrix indices and expands sparse symbolic wires. They test different single-coefficient corruptions. Both reconstruct the comparison counts. The counting argument above is a mathematical proof with the finite enumerations checked by both programs.

The Lean module proves validity of references, product and addition counts, coefficient height, support size, the tensor equation, the rank upper bound and correctness on arbitrary integer inputs. It uses one private lemma for list equality. The comparison bounds, search procedure and published rank lower bound are outside the Lean proof.
