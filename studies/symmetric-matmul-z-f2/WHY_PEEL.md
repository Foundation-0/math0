# Why longer sums can cost less

For symmetric inputs, use the six coordinates 11, 12, 13, 22, 23, 33. The nine outputs stay in row order because AB need not be symmetric. Each of 15 terms multiplies a linear form in A by a linear form in B. The last stage combines those 15 products into nine answers.

## Changing the products

Write each bilinear form as a 6 × 6 coefficient matrix. A product of two linear forms gives an outer product, with entry ij equal to the left coefficient i times the right coefficient j. The nine output matrices span a space L of dimension nine.

A working set of 15 independent products spans a larger space containing L. Once we ignore components in L, only six dimensions remain. The search changes those six directions, then chooses a basis of 15 products whose span recovers L. Solving for the nine outputs fixes every output coefficient.

This changes the basis of the space of bilinear forms. The inputs and outputs keep their original coordinates. There is no conversion cost hidden at either end.

## What sharing buys

If each form starts from scratch, a sum of k terms costs k − 1 additions. There are 15 left forms, 15 right forms and nine outputs. Subtracting 39 from the total coefficient count gives the separate cost.

| Formula | Separate sums | Shared sums | Sums avoided |
| --- | ---: | ---: | ---: |
| Published | 69 | 48 | 21 |
| Integer | 76 | 47 | 29 |
| Binary | 83 | 44 | 39 |

In the integer circuit the left side first forms `a8 = a4 + a5`, then `a15 = a2 − a8`, then `a16 = a3 + a15`. Products 9, 10 and 12 use those three wires directly. Two further additions to a16 produce the left factors of products 11 and 13. The right side now takes 13 sums instead of 15. The left costs one more and the output cost stays at 21.

The binary circuit uses all three off-diagonal entries of each input directly. Every other input form costs just one more gate once its predecessors exist. The two input stages therefore take 12 sums each. In the output stage, wire 16 holds the sum of products 7 and 1. It enters wire 18 and returns at wire 27. Its two copies cancel in C32, while C21 keeps one copy.

## Counting the output gates backwards

Take a circuit for a linear map from 15 products to nine outputs. Discard unused gates. Every product matters. For g two-input gates there are 2g + 9 uses of wires, including the output selections. Reverse the graph and add the contributions at each wire. A wire with d uses needs d − 1 additions. There are 15 + g wires, so the reverse cost is g − 6.

The reversed map builds 15 forms in nine variables, one per product. Copying a variable costs nothing. Every distinct form involving two or more variables needs at least one gate. This argument works modulo two, where signs disappear. Reducing an integer circuit modulo two cannot increase its cost.

For the [published factors](data/kgp.txt), the left, right and reversed maps have 12, 15 and 15 distinct forms involving multiple variables. The forward cost is at least 12 + 15 + 15 + 6 = 48. The supplied schedule attains it over the integers. Reducing its subtractions to additions attains it over the binary field too.

## Two intermediate sums in each new output map

Start with the nine variables and build every required form that can be obtained by adding two available forms. Repeat until no required form can be added. A further step must now create an auxiliary sum. The [independent check](checks/packed.py) tries every possible first auxiliary and repeats the same process.

| Output map reduced modulo two | Distinct required sums | Still missing | Possible first auxiliaries | Fewest still missing after one |
| --- | ---: | ---: | ---: | ---: |
| Integer | 13 | 3 | 104 | 2 |
| Binary | 12 | 5 | 86 | 3 |

Both maps need at least two auxiliaries. Restoring the six gates for the forward direction gives 21 and 20. The [circuits](CIRCUITS.md) attain both bounds.

At unit cost the direct algorithm uses 27 products and 18 sums. Minimizing additions at rank 15 is useful when products are expensive. Compared with that direct algorithm, the integer schedule wins when a product costs more than 29/12 sums. The binary threshold is 26/12.
