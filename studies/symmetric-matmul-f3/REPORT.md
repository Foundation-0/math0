# Choosing a basis for the full symmetric product

The same change of basis can make one input harder to prepare and the output cheaper to recover. The choice below reduces both the total support and the number of gates needed for the full 3 × 3 product over the field of three elements. The calculation includes the diagonal and all six ordered off-diagonal entries.

## Formula and wire format

Use $x=(A_{00},A_{01},A_{02},A_{11},A_{12},A_{22})$ and pack $y$ the same way. Let $S_i$ be the symmetric matrix obtained by setting coordinate $i$ to one and the others to zero. The columns of $W$ are the nine output weights of each product. With $t$ indexing the 14 products, the tensor identity is

$$
\sum_t U_{ti}V_{tj}W_{ot}=(S_iS_j)_{\lfloor o/3\rfloor,\,o\bmod 3}
\quad\text{in }\mathbb F_3.
$$

There are $6\cdot6\cdot9=324$ equalities. Exactly 27 right sides are nonzero. By bilinearity the coefficients therefore give the desired product on every input.

The [program](circuit.txt) contains three stages. A header gives the input, gate and output counts. Number the inputs from one. Each pair of signed references appends their sum as a new wire. A negative reference negates its value. The final line selects outputs. Between stages two and three, multiply corresponding outputs of the first two stages.

For example, left wire 7 holds $A_{02}+A_{01}$. The second product uses it directly. Wires 11, 14 and 17 reuse it. On the output side, wire 15 holds $-m_1-m_{11}$, where $m_t$ is product $t$ numbered from one. The program uses wire 15 to form wires 16 and 35.

## Which bases were searched

Start with the [published formula](published.txt). Its only denominators are powers of two, so reduction modulo three is defined. Put $Q=P^{-T}$ for any invertible 3 × 3 matrix $P$. Substitute $PAP^T$ and $QBQ^T$ in the two input maps. These matrices are symmetric and their product is $PABP^{-1}$. Replace each output weight matrix $M$ by $P^{-1}MP$.

The engine incorporates these substitutions into the coefficient rows before it builds the circuit. All reported additions start from ordinary input entries and end at ordinary output entries. The minimizing matrix is

$$
P=\begin{pmatrix}1&1&0\\0&1&0\\-1&-1&1\end{pmatrix}.
$$

Right multiplication of $P$ by a signed permutation matrix changes only signs and order on the three coordinate spaces. Those operations are free. Every nonzero column has two sign choices. Out of the 26 nonzero vectors there are therefore 13 lines. Choose three distinct lines and discard dependent triples.

The result is $(27-1)(27-3)(27-9)/(2^3\cdot 6)=234$ representatives. Exactly one has minimum support 119. Each factor list has distinct forms up to sign, so ordinary flips that require an equal factor cannot start at this decomposition.

The two published formulas are related. For the reference in [reference.txt](reference.txt), use the substitution above with

$$
P'=\begin{pmatrix}1&-1&0\\-1&0&0\\0&1&1\end{pmatrix}.
$$

Then exchange the inputs and transpose each output weight. After normalizing the signs and sorting the terms, [orbit.py](orbit.py) obtains Reed's coefficients. This exchange preserves the tensor because $(BA)^T=AB$ for symmetric inputs. It also preserves the sum of the three stage costs.

## Counting gates exactly

A stage computes linear forms from coordinate wires by binary signed sums. With free negation, a nonzero form and its negative cost the same. A shortest program needs neither zero nor a second copy of a form. Adding a wire to itself only negates it in this field. Thus two distinct available forms $a,b$ give just the two candidates $a+b,a-b$ up to sign.

For a map from $n$ inputs to $m$ outputs with $g$ gates, reverse the wires and accumulate their signed contributions. Every input participates and unused gates can be removed. There are $2g+m$ contributions to $n+g$ nodes. Summing them costs $g+m-n$ gates and computes the transpose by distributivity. Reversing again gives the opposite inequality for minima.

Consequently the cost of the output stage equals the cost of its transpose plus $14-9=5$. The search uses the transpose so that all three searches request 14 forms. All the maps and their transposes have full support on their input coordinates, as follows from the nonzero factors and the tensor identity.

Call the coordinates and requested forms terminals. Let $t$ count distinct requested forms beyond the coordinates, up to sign. Every other form in the program is a helper. With $h$ helpers a shortest program takes $t+h$ gates.

1. Start with all coordinate wires. Add every reachable requested form until no more can be added. This is safe because each must eventually be computed and remains available.

2. Branch over all new nonterminal sums and differences of available forms. Spend one helper, close the requested forms again and repeat up to the budget.

3. A failed branch with no budget left excludes all programs using its chosen helpers. Conversely, following any feasible program's helpers in order reproduces its outputs. Moving required forms earlier can only supply more wires.

The [C++ engine](engine.cpp) skips a later occurrence of a helper already considered at an earlier sibling. That wire could have been computed first, so the earlier branch covers it. If a missing terminal has no relation with two other terminals or chosen helpers, the last helper must participate in a relation containing it. The engine enumerates these possibilities and tests reachability.

The independent Python search uses a different final step. The last helper must immediately unlock a missing terminal. It intersects the available sums with all sums and differences of one missing and one available form. It checks all orders without the sibling rule.

## Exclusions and witnesses

| Maps | Left terminals beyond inputs | Right | Output transpose | Left helpers | Right helpers | Output transpose helpers |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Khoruzhii, Gelß and Pokutta | 13 | 13 | 13 | 1 | 0 | 6 to 7 |
| Reed | 11 | 14 | 14 | 1 | 1 | 5 |
| New basis | 12 | 11 | 13 | 1 | 1 | 4 |

For the first two rows the engine excludes five and four output helpers respectively. The Python basis check supplies helper sets for both upper bounds and verifies that they generate every requested form. The first row costs at least $39+1+6+5=51$. The second costs $39+2+5+5=51$. The new program achieves $36+2+4+5=47$.

For every basis, count the three terminal costs, the five gates from reversal and a lower bound on the input helpers. Each input needs zero helpers, one, or at least two depending on whether the first two searches succeed. This gives the following distribution before allowing output helpers.

| Lower bound | 43 | 44 | 45 | 46 | 47 | 48 | 49 | 50 | 51 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Bases | 3 | 12 | 7 | 9 | 30 | 38 | 57 | 49 | 29 |

Only 31 bases could still reach 46 gates. For these, the engine and the independent Python search rule out completion with the remaining three, two, one or zero helpers. This proves the minimum within the stated family under the separate stage convention.

## Verification boundary

The C++ engine checks every coordinate, every one of the $729^2$ input pairs and 10,000 random pairs. It rejects all 588 replacements of a single factor coefficient by either other residue. It reconstructs the circuit and the stage definitions embedded in Lean.

[One oracle](oracle_a.py) runs the program on coordinate wires and compares dense products. [The other](oracle_b.py) expands sparse symbolic expressions and joins matrix indices. Each checks 10,000 independently seeded random pairs and all coefficient replacements. They also flip one operand sign in each of the 47 gates, testing opposite operands.

Lean evaluates the stage definitions on basis wires, takes balanced residues and checks height, support, dimensions, valid references, costs and the contracted tensor. A separate theorem covers arbitrary integer representatives. Each output expands to the ordinary product plus three times an explicit polynomial. Taking residues proves equality for all inputs.

The comparison bounds and the search over bases are finite computations outside Lean. The attribution and conversions are listed in the [source notes](SOURCES.md).
