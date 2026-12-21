# Adjacency Schur complement: five exact examples

For the graph family in [Budnitz, Reduced Graphs Attaining Inertia Equality](https://jacobbudnitz.com/mathematics/reduced-graphs-attaining-inertia-equality/), use adjacency block `M=[[J-I,C],[Cᵀ,J+I-CᵀC-A(D)]]`. When `k≥6`, the point block has inverse `J/(k-1)-I` and inertia `(1,0,k-1)` in positive/zero/negative order. Its Schur complement is `S=I-A(D)+(k-5)J/(k-1)`. Congruence gives the Haynsworth inertia sum.

The rational verifier constructs five k=6 examples, checks the Schur formula and inertia sum, and obtains `(16,0,5)`, `(16,0,5)`, `(15,1,5)`, `(15,0,5)`, `(15,0,5)`. The eliminated adjacency block is indefinite; the complement has positive off-diagonal entries and nonzero row sums in the first example, so it cannot be identified unchanged with an ordinary Laplacian Kron reduction. These examples do not prove the general classification; its combinatorial hypotheses and proof remain separate.
