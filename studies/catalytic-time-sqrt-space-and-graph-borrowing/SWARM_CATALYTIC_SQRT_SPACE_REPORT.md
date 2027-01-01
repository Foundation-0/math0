# Borrowing a live register without changing its final bits

**Result.** A tree evaluator can borrow arbitrary bit patterns, change them while their owner is suspended, and restore them exactly on return. Weighted interpolation implements this over binary fields, odd prime fields and polynomial extensions of power-of-two residue rings. A separate finite-difference evaluator works directly modulo any integer at least two.

A single lost bit can spoil the restoration even when the answer is correct.

On a specified two-tape block family the optimised registered budget first falls strictly below one bit per padded time step at **793 steps**. The optimum there is **792 bits**. For complete binary trees with 32-bit values and height 16, a hybrid traversal reduces 593 bits to 395 at an enormous recomputation cost. These statements concern allocated state in defined machines.

**NO_PROMOTION** for learned inference, hardware memory, throughput or GPU performance.

## 1. What is being counted

[Williams, *Simulating Time With Square-Root Space*, §3 and Appendix A](https://arxiv.org/abs/2502.17779v1) reduces time-bounded computation to implicit tree evaluation. The Cook-Mertz bound there is asymptotic. We use a registered circuit with read-only input, fixed parameters, a combinational gate oracle, and a combinational decoder for the path in the unfolded tree.

Each arithmetic operation and the weight of one interpolation term can be computed by stateless logic. A grid counter selects successive terms. Circuit size, combinational depth, compilation, interpreter objects, test oracles and recording an output outside the machine are excluded. Registered control, the output block and the borrowed bits are included.

A serial implementation must also charge any scratch and addresses that it keeps across transitions.

Inputs are finite acyclic gate systems. Each gate of arity a ≤ d maps a tuple of b-bit words to one b-bit word, including on syntactically valid but unreachable inputs. Its inputs and results must be repeatable. Leaves have arity zero. Height h counts edges. A DAG path identifies an occurrence, so two wires to the same vertex cause two uses. This expansion preserves values by topological induction.

A call with target y and sign σ has exactly the following boundary behavior, for every initial contents X of the remaining d blocks.

    (X,y) → (X,y + σ enc(value))

The outer call starts with a separate zero target. The observer checks the other cells before unscaling a returning child's target. It never restores from snapshots. External observation or concurrent use during the call would invalidate this interface.

## 2. Two exact translations

### Unit-separated interpolation

Split a word into m bit groups of positive widths uᵢ summing to b, low bits first. Map each group to a grid of 2^uᵢ distinct representatives with invertible pairwise differences. Extend each output coordinate by the tensor product of the univariate Lagrange bases on these grids.

A streamed term is the encoded gate result at one Boolean input tuple times the product of its cardinal weights. Thus the extension agrees on the grid and its total degree is at most

    D = d ∑ᵢ (2^uᵢ − 1).       N = D + 1.

A gate that indicates a single grid point can attain the bound. Let v collect the encoded child values. Choose N invertible scales z with pairwise invertible differences. At each scale multiply each child block Xⱼ by z, then recursively translate it by vⱼ. The other live blocks, including y, are preserved by that call. Stream the extension at v+zX into y with sign σ and weight

    λ(z) = ∏ over z′≠z of (−z′)/(z−z′).

Next visit the children in reverse order, translate by −vⱼ, and multiply by z⁻¹. Every Xⱼ is restored. As a function of z the extension has degree at most D, so summing these weighted samples gives its constant term, exactly the desired encoding. Over a ring the Vandermonde determinant is a product of units, which proves the same interpolation identity.

This proves the call invariant by induction, with ordinary signed addition at a leaf. A negative invocation changes the sign of its own accumulation. Its forward child calls still have positive sign.

The degree condition is strict for an unweighted full multiplicative orbit. A polynomial z^(Q−1) on a field of order Q equals one at every nonzero point and vanishes at zero. Using a nonprimitive root can also repeat too few points. The weighted schedule needs no generator.

For arbitrary unknown polynomials of degree at most D, even adaptive evaluation at at most D units fails on the zero transcript. The product of the corresponding linear factors agrees with zero there and has nonzero constant. This proves sample optimality for this interpolation problem.

For a prime p ≥ D+2 use ordinary residues. For modulus 2^w take a monic degree-q polynomial irreducible modulo two and work with coefficient vectors modulo 2^w. Reduction modulo two leaves 2^q residues. An element is a unit exactly when its residue is nonzero, so the minimum extension degree for N separated units is q = ⌈log₂(D+2)⌉. All wq-bit patterns are valid.

With w=1 addition is XOR. [Ring arithmetic and its proof](RING_NOTES.md) give the construction. For arbitrary raw binary cells over odd p, the optional adapter subtracts p from each invalid code and keeps one flag per borrowed symbol. After return it undoes the conversion and clears those flags. This costs dm additional clean bits. Canonical input needs none.

### Finite differences in the unextended ring

Over the integers modulo 2^w, two units have even difference. A scalar version of the preceding multi-probe schedule cannot work. The routine `scalar_evaluate` instead uses one scalar word per bit. For a Boolean grid input bit a and a true child bit v, expand its cardinal factor using an arbitrary dirty value x.

| a | shifted term, read with v added | unshifted term |
|---|---|---|
| 1 | x+v | −x |
| 0 | 1−(x+v) | x |

The row sum equals the cardinal factor at v. Distribute the product over all input lanes. For each subset of shifted lanes request the matching output mask from each child, accumulate the signed grid sum, then undo precisely those translations. The mask on the current call filters its own output lanes. This proves the same invariant by induction using addition and multiplication alone.

A gate with a children streams 4^(ab) terms. Each child receives 2·(2^b−1)·2^((a−1)b) visits per invocation. The subset and lane masks can cost linear bits per level. The small-stack interpolation bound belongs to the first construction.

## 3. Exact bits and the packing optimum

Write L(s)=⌈log₂ s⌉ for s ≥ 1. With q bits per binary extension symbol the allocation is

    S(b,d,h;u) = (d+1)mq + db + h L(2dN) + L(h+1) + L((2d+1)N+2).

For lifted coefficients replace q in the first term by wq. For a canonical prime field use L(p). The five terms respectively reserve the data blocks, a grid counter, the suspended calls, the depth and the current program counter. For each sample the counter distinguishes d forward stages, a grid stage and d backward stages. Exit and halt are separate states.

A leaf executes from the first stage. The terminal grid increment resets its counter, and popping a frame can clear its bits. A return frame codes exactly one sample, child and direction. The sequence of children gives the entire path, and the last direction determines the sign. Starting at target d, child j has target (target+1+j) mod (d+1) for zero-based j.

There is no saved vertex address, permutation, sign stack or return pointer. The current sample also supplies the inverse on return.

These rounded widths are exact for the declared layout, including reservations for unused arity. Each independently encoded control field needs enough codes for its specified range. This is no lower bound against a different controller or a specialized circuit for one function. The grid transition uses one gate call.

If C counts invocations and G counts gate queries, both are one at leaves. At an internal vertex they satisfy

    C = 1 + 2N ∑ Cⱼ,           G = N·2^(ab) + 2N ∑ Gⱼ.

The fixed-chunk plan uses width c except for a possibly shorter final group. At fixed m=⌈b/c⌉ increasing c can only increase the degree by transferring bits away from a smallest group. Therefore the first c on each plateau suffices. Among **all** partitions into m groups, transferring one bit from width x to y when x≥y+2 decreases the sum of powers of two by 2^(x−1)−2^y.

An optimum thus uses widths differing by at most one. If b=mu+r, the degree is d((m+r)2^u−m). Enumerating m gives an exact minimum across partitions. A choice c of order log₂(db+1), capped at b, gives the usual O(db+h log(db+1)) in the fixed-fan-in regime. For very large fan-in with b smaller than log₂ d, this particular layout can pay O(d log d) for one symbol per child.

The exact expression takes precedence.

## 4. An integer crossover with a specified comparator

[The block construction](WILLIAMS_BLOCKS.md) uses two binary tapes. At each boundary exactly one head stays and reverses direction. The other continues. One candidate bit specifies the choice, and the previous vertex is always a parent. A backward scan supplies each last writer. Replay rejects inconsistent histories and propagates failure to the root. There is exactly one valid word.

The code and final two updated blocks are the output. Additional final-tape queries are available separately.

For a requested duration t, allocate B=⌈t/k⌉ complete blocks of k steps. This is capacity for Bk steps, including padding. Let b=2k+1, d=2, h=B−1. Then

    S_cat(t,k;u) = B + S(2k+1,2,B−1;u).

The B-bit hypothesis register doubles as the enumeration counter. The abstract transition on a failed root increments it and restarts with a zero target. The block machine is a family indexed by k. Varying k changes its finite control. The optimisation sizes the family and does not recompile an arbitrary fixed machine or preserve a trace across different k.

The reference line t denotes a log with one bit per requested step. A full tape implementation has its own accounting.

| t | One bit per group, best bits and k | Fixed chunk, best bits, k, c | Balanced, best bits, k, m |
|---:|---:|---:|---:|
| 793 | 1,096 · 13 | 792 · 21 · 5 | 792 · 21 · 9 |
| 10,000 | 4,689 · 31 | 3,129 · 92 · 6 | 3,116 · 88 · 29 |

At 793 the fixed plan has B=38, b=43, N=511, q=9. The five core terms are 243, 86, 407, 6 and 12 bits. Adding 38 gives 792. For b=32, d=2 and h=16, one-bit groups cost 894 bits, six-bit groups cost 453 and eight-bit groups cost 423. These are savings within this implementation. The paper supplies no exact baseline constant.

**Certificate.** Enumerate 1≤k≤t with the packing rules above. Since mq≥b, the core alone costs at least 5b, allowing an early stop. The optimised price F(t) is nondecreasing. Existing choices grow only when B increases, and a newly admitted larger single block cannot improve upon a smaller single block with its final bits trimmed. Thus when F(t)≥t, no value through F(t) can win.

Conversely a win at U certifies every integer from F(U)+1 through U. The fixed-width backward certificate is

    65536 → 8556 → 2889 → 1592 → 1176 → 991 → 899 → 847 → 821 → 808 → 800 → 794 → 792.

The independent interval scan also excludes earlier wins for both packing families by checking the largest duration below 793 in every constant-B interval. For the infinite tail choose M=2^s, s≥7, with M²≤t<4M². Use k=M and one-bit groups. Substitution with B≤4M gives at most (10s+46)M+4s+13 < M². The last inequality holds at s=7 and persists on doubling M.

Balanced groups can always realise the one-bit plan. Both first and permanent strict crossover are therefore **793**. Choosing k of order √(t log t) with logarithmic chunks gives O(√(t log t)) registered state.

**A separate log-squared comparison.** On a complete binary tree with t=2^r leaves, b=h=r, direct postorder with a fresh output slot and a step-or-halt counter costs (r+2)r+r+1 bits. At r=14 the best fixed-chunk core costs 243 versus 239. At r=15 it costs 263 versus 271. Enumeration through 64 gives the first permanent strict win at **32,768 leaves**. For r≥64 set j=⌊log₂ r⌋.

Even one-bit groups cost at most (4j+12)r+2j+6 < r². The direct baseline and this count both include the output. This is a comparison of specified traversals on the same tree. The block budget itself is at least 5(2k+1)+t/k, which eventually exceeds every fixed multiple of log² t. A universal win against such a bound on the block problem would be false.

## 5. Inference, limits and evidence

[The graph analysis](GRAPH_BOUNDS.md) gives a balanced event-transfer DAG for typed rows, an exact late-query state count and two Pareto computations. With n vertices, r relations, T rereadable events and p query hops, composition has fan-in at most n+2 and height at most L(max(1,T))+L(max(1,p)). For fixed domain it gives logarithmic active space.

A persistent record per event would take linear space. An ordinary endpoint table also works in bounded space for fixed n,r. Without rereading, even unlimited restored borrowing leaves a necessary and sufficient clean prefix capacity of

    L( ∑ from j=0 to min(T,nr) of binom(nr,j) n^j ).

The six-vertex no-sliding pebbling test gives three slots with seven visits or four with six. In the uniform 32-bit tree example there are 14 nondominated choices. The 395-bit choice needs 7+8·∑ from i=0 to 13 of 8164^i invocations. The 593-bit traversal uses 131,071. This is a space trade, with no wall-clock inference claim.

**Precision.** The single-bit test in the actual evaluator uses a unary constant-one gate and unit leaf over the four-element field. Starting at cell 2 the first translated cell is 3. Dropping its low bit changes the final borrowed cell to 3 while the root remains 1. In a separate recursive shear test, one unit of truncation gives error −(−2)^(h−i) modulo 2^w in word i.

The top error doubles in magnitude before wraparound. A collision of complete live states rules out exact restoration of both originals. Exact reversible updates are necessary on the borrowed information. An irreversible function inside a read-only gate can still be evaluated exactly by translation.

## 6. Reproduction

Run `bash verify_bundle.sh` and then `sha256sum -c SHA256SUMS.txt` in the bundle directory. [Interfaces](INTERFACES.md) describes callable entry points. Each program runs in three isolated modes. The checked output records are in [VERIFICATION.txt](VERIFICATION.txt). The core checks 5,079 line returns and 53,568 scalar returns.

Block diagnostics cover 390 traces, 8,076 candidate checks and 6,144 final block reads. The separate black-box audit calculates its own expected answers and checks 128 catalytic candidate histories, 512 one-hop queries and 265,236 cost intervals. The balanced graph exercise audits 6,545 returns. These are finite reproducibility checks. The inductions provide the general guarantees.

### Independent regression scope

The sealed field and tree oracle in `independent_replay.py` uses a multiplicative orbit and Boolean polynomial coefficients. Its bounded cases exercise arbitrary offsets and cover field sizes through 65,536 for the interpolation identity.

The external checks compare translations with independently generated values, force an observable scrambled-wire change, and enumerate pebble placements. An earlier test generated bivariate polynomials outside the total-degree hypothesis. The corrected test enforces total degree and separately checks the boundary monomial.

Odd-prime tests distinguish the unweighted factor p−1 from the normalized identity. The independent block and interval checks are in `audit_catalytic.py`. Only the files listed in the manifest constitute the reproducible edition.
