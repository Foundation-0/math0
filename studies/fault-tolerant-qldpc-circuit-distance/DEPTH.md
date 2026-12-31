# Exact scheduling obstruction at 113 data qubits

**OBSTRUCTION.** The supplied checks of `[[113,10,9]]` cannot be measured in six CNOT ticks in the one-ancilla-per-row circuit with each edge used once. The seven-tick schedule attains the minimum. The lower bound allows every ordering on the expanded matrix.

## Six-tick formula

Give every incidence six Boolean variables in row, datum, tick order. X rows come first. Exactly one time is true per incidence. No two incidences of one wire can have the same time. A degree-six wire must be occupied at every tick.

Each nonempty intersection of opposite checks has size two. At both common sites the X gate must precede the Z gate, or at both the Z gate must precede the X gate. Otherwise one ancilla flip reaches the other through exactly one path. Introduce one Boolean for the direction of each such pair in lexicographic row order. Conditioned on this bit and a time for either gate, require an allowed time for its partner by a disjunction. Finally require the first incidence to lie in ticks 1 through 3. Reversing all six ticks preserves every pair constraint and collision constraint, so this last condition loses no solution.

## Resolution certificate

`verify_depth.py` independently constructs 45,219 clauses over 3,946 variables. Literals are signed integers. Sort each clause numerically and then sort distinct clauses lexicographically. Number them from one.

Read the seven headerless CSV parts in [depth113](results/depth113/) in numeric filename order. Each record gives a chain of earlier clause numbers. Resolve from left to right, requiring exactly one complementary pair each time and keeping the union of all other literals. Append the final resolvent of each record as the next numbered clause. These 332,714 records perform 20,316,774 resolutions. The last clause is empty. A satisfying assignment to both parents must satisfy the resolvent, so this refutes the six-tick formula.

`prove_depth.py` is an optional generator using python-sat 1.9.dev28 and drat-trim (source SHA256 `d834b649f437e091597f5347f259b9f681087f89ca0844d0cee250a1a1a0c2ee`). The stored certificate contains only clause references. Its replay requires the standard library.
