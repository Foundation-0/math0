# Five Ramsey lower bounds

Five edge colourings certify lower bounds for ordinary Ramsey numbers. One raises a printed endpoint in [Small Ramsey Numbers, revision 18](https://www.cs.rit.edu/~spr/ElJC/ejcram18.pdf). Four test a general inequality against explicit examples. The [source notes](sources.json) give the page references and literature checks.

## The printed entry

Table IIIa on page 16 gives $58 \le R(J_6,K_6) \le 104$, where $J_m$ means $K_m$ with one edge deleted. The lower endpoint can be raised to **59**. This already follows from Table Ia on page 6 and §3.1(b). [Exoo's graph](https://arxiv.org/abs/2310.17099) has 58 vertices, no five-clique and no independent set of size six. Every $J_6$ contains a five-clique.

## The three-colour cases

The formula column uses §6.7(h), page 71. The next column uses the stronger elementary comparisons below. The survey gives no individual interval for these four tuples. The differences from the formula do not establish four new records.

| Target | Formula | Elementary bound | Certified lower | Matrix |
| --- | ---: | ---: | ---: | --- |
| $R(C_4,C_4,J_6)$ | 21 | 25 | 26 | [25 vertices](witnesses/squareJ.txt) |
| $R(K_3,K_3,J_5)$ | 21 | 30 | 31 | [30 vertices](witnesses/triangleJ.txt) |
| $R(C_4,C_4,K_5)$ | 21 | 25 | 25 | [24 vertices](witnesses/squareFive.txt) |
| $R(C_4,C_4,K_6)$ | 26 | 31 | 31 | [30 vertices](witnesses/squareSix.txt) |

For the square pairs, take $F=G=C_4$ in the formula. Since $R(C_4,C_4)=6$, it gives $5(\chi(H)-1)+1$ here. For the triangle pair take $F=K_3$, $G=J_5$ and $H=K_3$. Then $R(F,G)=11$ gives 21. The stronger comparison of 30 follows from $R(K_3,K_3,K_4)=30$ because $J_5$ contains $K_4$.

For the other comparisons, start with a 19-vertex colouring for two squares and a four-clique from §6.3.3(a). Add a second block and give all crossing edges the last colour. A square in either of the first two colours must stay inside a block. The largest clique in the last colour has size at most the sum of the two block maxima.

A five-vertex block made of two complementary five-cycles adds one to the clique size. An 11-vertex block from Table XII, row 344, adds at most two. This gives 24 and 30 vertices respectively. The first construction also avoids $J_6$ in the last colour. Each of the five supplied matrices has a connected graph in every colour, so the elementary joins are structurally different.

## Construction and verification

The search changed whole sets of edges related by simultaneous shifts within equal blocks. Simulated annealing sometimes accepted moves that increased the count of forbidden configurations. The four retained block sizes are 5, 15, 8 and 10 in table order. [Reconstruction](reconstruct.cpp) uses one representative row per block and the graph6 record for [the two-colour example](witnesses/six.txt).

Matrix entries are colour digits in target order starting at zero, with a dot on the diagonal. The two-colour order is $K_6,J_6$. A copy need not be induced. For $J_m$, a clique of size $m-2$ must have two distinct common neighbours. Their mutual edge can have any colour. A square exists exactly when two distinct vertices have two distinct common neighbours.

Run the following from this directory with a C++17 compiler, Python 3.10 or later, Lean 4.37.1 and its matching checker installed.

```sh
bash replay.sh
```

[The audit](audit.py) compares the matrices, reconstructed rows and packed Lean integers. The first Python program searches clique cores. The second starts at the tips of a possible missing edge and uses two-step walks for squares. The C++ verifier stores each neighbourhood in two 64-bit words. The [mutations](flips.txt) list a case, two vertex indices, the old colour and its replacement.

[Bounds.lean](lean/Bounds.lean) proves that each host on one fewer vertex than the claimed bound admits a valid colouring. The kernel checks each branch of the finite search. The soundness proof splits on membership of the first candidate in a hypothetical clique. [Run results](verification.txt) cover both the proofs and the independent computations.
