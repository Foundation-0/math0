# Exact parity T-counts and minimal relations

The five diagonal gates below have **exact binary symmetric tensor ranks** in the phase-polynomial model. The three eight-variable forms have different contraction profiles, so no invertible binary change of variables identifies them. The examples were selected for this investigation. They do not imply a bound on a whole benchmark containing internal Hadamards, measurements or feedforward.

For a row in the table, each three-digit string denotes a product of the three indexed bits. XOR the products to obtain $f$, then implement $|x⟩↦(-1)^{f(x)}|x⟩$. The profiles count nonzero directions at contraction ranks 4, 6 and 8 respectively. The baseline is the pure-cubic isotropy bound of [Mazumder, Corollary 23](https://arxiv.org/pdf/2610.01024). The improvement is the increase in the certified lower bound.

| ID | Terms of $f$ | Profile | Baseline | Exact T | Increase | CX |
|---|---|---|---:|---:|---:|---:|
| A8 | 013 016 057 124 235 467 | 49, 206, 0 | 17 | **21** | 4 | 108 |
| B8 | 014 016 023 045 124 157 256 367 | 21, 234, 0 | 17 | **21** | 4 | 96 |
| C8 | 013 024 056 126 237 457 | 35, 220, 0 | 17 | **21** | 4 | 98 |
| D9 | 036 057 146 158 238 247 256 346 578 | 21, 322, 168 | 19 | **23** | 4 | 140 |
| E10 | 016 026 035 038 049 079 127 136 138 157 248 267 279 345 349 | 15, 360, 648 | 21 | **23** | 2 | 164 |

## Model and matching upper witnesses

[The parity description of Amy and Mosca](https://arxiv.org/abs/1601.07363) and [the signature tensor of Heyfron and Campbell](https://arxiv.org/abs/1712.01557) give the following test. Form a symmetric binary tensor $S$ by setting all permutations of each listed triple to 1 and all other entries, including repeated indices, to 0. A decomposition has columns $p_j$ satisfying

$$S=\sum_j p_j^{\otimes 3} \quad\text{over }\mathbb F_2.$$

Each T or inverse T contributes one column, the parity it phases. A constant flip changes its sign, immaterial over the binary field. Repetitions cancel in pairs modulo Clifford and zero columns can be discarded. This gives a lower-bound model even for circuits using clean ancillas with Hadamard-free gates, by restricting each parity to the data inputs. The matching upper circuits use only the indicated data wires.

[certificates.json](certificates.json) lists all columns as integers with bit $i$ representing wire $i$. The parity of bits in a mask has ordinary multilinear coefficients $1,-2,4$ at degrees 1, 2, 3 modulo 8, and higher coefficients vanish. Thus the repeated-index entries enforce even one- and two-wire overlaps. After applying T at every mask, single-wire residual phases can be removed with S, its inverse or Z. Residual pair phases are CZs implemented with two CNOTs and three S or inverse S gates. The triple coefficients are exactly $4f$ modulo 8. These identities and the emitted programs are independently checked for every basis input, including global phase.

## Lower-bound proof

Write $B_v=S(v,\cdot,\cdot)$ and $r(v)=\operatorname{rank}_{2} B_v$. In every example $r(v)≥4$ for $v≠0$, as verified directly from the listed triples. Thus the radical is zero and the baseline is $2n+1$.

**Support versus rank.** Assume a decomposition with at most $L$ terms, for even $L$. Pad its list by zeros to length $L$, and set $c(v)_j=v\cdot p_j$. All dot products $c(u)\cdot c(v)$ vanish by the repeated-index condition. Consequently $C=\langle c(v),\mathbf{1}\rangle$ is self-orthogonal. For either $w=c(v)$ or $w=c(v)+\mathbf{1}$,

$$B_v=\sum_{j:w_j=1}p_jp_j^T.$$

The all-ones addition leaves the sum unchanged by self-orthogonality. For $v≠0$ neither word can vanish. Hence $\dim C=n+1$. On the $h$ coordinates in this support, the restricted rows of the parity matrix have even weight, again by orthogonality. The Gram matrix $B_v$ factors through the even subspace of $\mathbb F_2^h$. That subspace has dimension $h-1$ and contains the all-ones vector in its radical, since $h$ is positive and even. Thus $r(v)≤h-2$. In particular all nonconstant words and their complements have weight at least 6. The link between slice rank and minimum weight appears already in [Mazumder v2, Lemma 79](https://arxiv.org/pdf/2610.01024v2).

**Second moment.** Let $D≤C$ consist of words of weight divisible by four. The map $w↦\operatorname{wt}(w)/2\bmod 2$ on $C$ is linear because intersections have even size, so $|D|≥2^n$. For any binary linear code with $k$ active coordinates, a uniform word has expected weight $k/2$ and variance at least $k/4$. Each active coordinate is unbiased, and two such coordinates are either independent or identical, with nonnegative covariance. Write $W$ for the weight of a uniform word of $D$.

**Exclude 20 and below.** Use $L=20$. The word of all ones lies in $D$, so all 20 coordinates are active. Its possible weights are $0,8,12,20$, with the two endpoints each attained once. Therefore

$$5≤\operatorname{Var}W=4+192/|D|≤4+192/256=4.75,$$

a contradiction. This proves a general 21 bound for $n≥8$ with the given rank hypothesis, and matches all three eight-wire constructions.

**Exclude 21 and 22 for D9 and E10.** Reduce duplicates and zeros before padding to $L=22$. The preceding proof guarantees at least 21 distinct nonzero columns. The padded columns are therefore distinct. Now $\mathbf1$ has weight 22, so $C=D\oplus\langle\mathbf1\rangle$ and $|D|=2^n=M$. If two coordinates vanished identically on $D$, those coordinates would agree on all of $C$, violating distinctness. Thus $k$ is 21 or 22.

The nonzero weights of $D$ are among $8,12,16$. Let $a$ count weight-16 words. Comparing moments around 10 gives

$$\frac{k+(k-20)^2}{4}≤\mathbb E[(W-10)^2]=4+\frac{96+32a}{M}.$$

Each of these $a$ words has a weight-6 complement, so its direction has rank exactly 4. The directions are distinct since projection $D→C/\langle\mathbf1\rangle$ is bijective. Hence $a$ is bounded above by the number of rank-4 directions.

| Form | $k=21$ forces | $k=22$ forces | Available rank-4 directions |
|---|---:|---:|---:|
| D9 | $a≥21$ | $a≥37$ | 21 |
| E10 | $a≥45$ | $a≥77$ | 15 |

Only the D9 equality case remains. It forces every rank-4 direction to have a weight-16 representative in $D$. Directions 1, 2 and 3 all have rank 4 and $1⊕2=3$. The sum of two weight-16 words has weight at most 12, since it also equals the sum of their weight-6 complements. Linearity of the unique representatives in $D$ rules out this triple. This proves both 23 bounds.

## Minimal identities

A CCZ term $[a,b,c]$ multiplies a basis state by $(-1)^{(a\cdot x)(b\cdot x)(c\cdot x)}$. Each row is independent, so this is a CCZ in a reversible linear basis. Its leading cubic part is the exterior product $a∧b∧c$. The CCZ relation lengths below count these terms. The T counts give the unreduced, explicit seven-T expansion of each term. All identity circuits simplify to zero gates.

| ID | Wires | Relation length | Binary column rank | T | CX |
|---|---:|---:|---:|---:|---:|
| ccz5 | 5 | 5 CCZ | 4 | 35 | 98 |
| ccz19 | 7 | 19 CCZ | 18 | 133 | 678 |
| ccz23 | 7 | 23 CCZ | 22 | 161 | 806 |
| t15 | 4 | 15 T | 14 | 15 | 34 |
| t23 | 6 | 23 T | 22 | 23 | 82 |

For CCZ columns we use the leading cubic coefficients, and for parity T columns all signature entries. A zero sum of $s$ columns of rank $s-1$ has a one-dimensional kernel generated by all ones. Thus **no nonempty proper subset** is a relation, even up to diagonal Clifford. The checker also evaluates the lower-degree coefficients and every input to establish exact identities. The explicit masks in [certificates.json](certificates.json) are the gate listings in these coordinates. [cycles.py](cycles.py) independently regenerates the 19- and 23-term examples by sampling independent cubic columns, finding a dependent column, solving the quadratic corrections, and checking the remaining linear part.

### Shortest CCZ relation without a mergeable pair

With no condition on intersections, three distinct terms already suffice by $abc+abd+ab(c+d)=0$ over the binary field. Two terms with identical leading cubics cancel modulo Clifford. For a stronger notion of nontriviality, exclude pairs whose three-dimensional spans meet in dimension two or more. Such pairs reduce to at most one CCZ modulo Clifford by multilinearity. **All three supplied CCZ cycles obey this restriction.** The shortest has five terms

```text
[1,2,16]  [4,8,16]  [5,15,16]  [9,7,16]  [13,6,16]
```

To prove minimality, the support of an exterior 3-vector is the span of its double contractions by covectors. For two allowed summands the support of their sum is exactly the sum of their spans. Indeed, by a change of basis the two normal forms are $e_{012}+e_{345}$ and $e_{012}+e_{034}$, writing $e_{ijk}=e_i∧e_j∧e_k$. In either form contractions recover every indicated basis vector. This excludes relations with three terms because a single summand has support dimension three. Four terms would give equality between two such pair sums. Both pairs must then live on the same support, of dimension at most six. The checker enumerates all 1,395 three-spaces of a six-dimensional space by echelon bases. For each of the two normal pairs it tries every third space and looks up the forced fourth exterior product. Every match has a pair with intersection dimension at least two. This proof is valid for every ambient wire count. The longer examples are inclusion-minimal.

### Distinct T parities

The first identity uses every nonzero parity on four bits. For the second subtract the parity phases on the affine flat $4+\langle1,2,16,32\rangle$ from those on $\langle1,2,4,8\rangle$. The origin contributes nothing and the four common points cancel, leaving 23 signed terms. Every input gives a multiple of eight ones on each flat. These are standard Reed–Muller constructions, related to [spider nest identities](https://arxiv.org/abs/2004.05164).

A 19-term identity of **distinct nonzero T parities** is impossible. Here is a direct proof of the gap. Append the zero mask to an odd support. The resulting even set has vanishing binary moments through degree three, including the constant. A nonempty set with vanishing moments through degree $d$ has at least $2^{d+1}$ points. The case $d=0$ follows from parity. Split on any nonconstant coordinate and both nonempty halves inherit zero moments through degree $d-1$ by multiplying the test polynomial by that coordinate or its complement. This proves the minimum of 15 punctured terms.

For a putative support of 17 to 22 terms the extended size is 18, 20 or 22. Work in its affine span of dimension $b$. Let $C$ be the evaluations of all affine functions, with $|C|=2^{b+1}$. It is self-orthogonal by the moments. Every nonconstant word and its complement have weight at least eight by the split argument. If $b≥7$, lengths 18 and 20 contradict the variance bound on $C$. At length 18 the variance is at most $1+160/256$, and at length 20 at most $4+192/256$. For length 22 the doubly even subcode has size at least 128 with nonzero weights among 8 and 12. Its second moment around 10 is at most $4+96/128$, whereas $(k+(k-20)^2)/4≥5$ for all integer active lengths $k$.

For $b≤6$ the indicator on the affine span has degree at most $b-4$. Indeed, the coefficient indexed by a set of variables is the parity of the indicator on the coordinate subspace where the other variables vanish. For a set of size at least $b-3$ that restriction is tested by a product of at most three complemented variables. Dimension at most four is too small. In dimension five the indicator is affine. In dimension six the squared sum of the signs of a quadratic is zero or $2^{6+r}$, where $r$ is its polar radical dimension. This follows by squaring the sum and grouping pairs by their difference. Only radical differences survive, with signs given by a character of the radical. None of $18,20,22$ has the required weight. The gap also follows from the classical [low-weight classification of Kasami and Tokura, reviewed here](https://arxiv.org/abs/2308.10024).

## Reproduction and prior-art limits

Run from this directory with the Python standard library.

```sh
export CUDA_VISIBLE_DEVICES=""
python3 -I -B emit.py
python3 -I -B check.py
python3 -I -O -B check.py
python3 -I -B -W error check.py
sha256sum --check SHA256SUMS
```

The checked-in [receipts](R4.txt) contain both file hashes in QC, QASM order. The [manifest](SHA256SUMS) also pins scripts and input data. The verifier imports none of the generator code. It independently expands Boolean polynomials, computes contraction ranks, checks the numerical inequalities in the proof, compares the two parsed gate streams, tracks their signed parity labels and executes all basis inputs in integer arithmetic modulo eight. A deliberately omitted cubic term is rejected. This is a mathematical argument supported by executable finite checks. It has no proof-assistant dependency.

The binary tensor and coding frameworks and the isotropy comparison are established results. [Khoruzhii, Gelß and Pokutta](https://arxiv.org/abs/2602.15285) also use alternating decompositions for CCZ optimization, and [a 2026 report on certified phase-polynomial bounds](https://hexagonmath.org/2612.02456v1) gives additional code-based bounds in other settings. The rank-profile obstruction and explicit witnesses here give verifiable instance results beyond the stated baseline. I did not establish historical priority for the five orbit-specific optima or the CCZ relations. No claim of an unrestricted Clifford+T optimum or a public benchmark win follows from this appendix.
