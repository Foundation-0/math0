# Finite identities, scaled Kannan argument and unchecked formal sketch

This document presents prose derivations of the matching and table identities, analyzes the three-page counting argument, and specifies unchecked Lean 4 targets. The finite identities can be used without assuming either circuit separation.

## A. Coloured matchings

### Filling a finite union (NEXP.tex:1446–1502)

Use augmented simplicial chains over $\mathbb F_2$. A face of size $a$ has dimension $a-1$, including the empty face. Boundary deletes one vertex in all possible ways. Each double deletion occurs twice. The boundary of a singleton is the empty face, so filling through dimension $-1$ requires a vertex.

**Union theorem.** For a nonempty finite family, suppose each $b$-fold intersection fills through $t+1-b$ for $1\le b\le t+2$ whenever that many members exist. Then the union fills through $t$, for $t\ge-1$.

For a cover by two complexes, partition the support of a cycle into chains $p,q$ in the two pieces. In dimension at least zero their common boundary is a cycle in the intersection, hence equals $\partial b$. Then $p+b,q+b$ are cycles in the pieces. Add their fillings. In dimension $-1$ take any vertex.

Induct on $t$, then on the family size. The cases $t=-1$ and a single member follow directly. Intersect the last member with the preceding union. Its $b$-fold intersections inside that cover are $(b+1)$-fold original intersections and fill through $t-b$. Apply the theorem at $t-1$, then glue the last piece by the two-piece argument.

### Filling the matching complex (NEXP.tex:1504–1571)

**Theorem.** Let $r,j\ge1$, $-1\le s\le j-2$ and $N\ge rj+s+1$. The complex $K(j,N)$ of distinct colours in $[j]$ assigned pairwise disjoint $r$-sets in $[N]$ fills through $s$.

Induct on $j$. For $s=-1$ there is a vertex, covering $j=1$. A star is a cone. Append its apex to faces lacking it and map the other faces to zero. Calling this map $P$, one has $\partial P+P\partial=1$, also on the empty face. The last-colour stars cover since a face without that colour leaves at least $N-r(j-1)\ge r$ points.

Attach the stars in lexicographic order of their supports. In the intersection with previous stars a face uses no last colour. It avoids the new support $A$ and some earlier support exactly when it also avoids some $x\notin A$ with $x<\max A$. Take the least element of the symmetric difference for the forward implication. Conversely replace $\max A$ by $x$.

Thus the intersection is a nonempty family union of smaller complexes with ground sets excluding $A\cup\{x\}$. Its $b$-fold intersections are $K(j-1,N-r-b)$. For $1\le b\le s+1$,

$$
-1\le s-b\le j-3,\qquad N-r-b\ge r(j-1)+(s-b)+1 .
$$

Apply induction and the union theorem with $t=s-1$. The new intersection fills through $s-1$, sufficient for gluing the star through $s$. This argument never assumes arbitrary many stars intersect in a cone.

### Deletion marginals and translation (NEXP.tex:1422–1444, 1573–1665)

**Theorem.** For $D=2^e,\ e\ge0,\ r\ge1,\ N\ge rD+D-1$, there are binary weights on disjoint $D$-slot matchings such that

$$
 \sum_{M\supseteq L}g_M=[L=\varnothing]\quad (|L|<D).
$$

Here slots are $r$-subsets of $[N]$. The source takes equality in the bound on $N$.

Construct ordered marginals $w_j$ for all $0\le j\le D$. Set $w_0(())=1$. Give each face of $j-1$ colours among $j$ the coefficient $w_{j-1}$ on its tuple in increasing colour order. For $j=1$ this is the empty cycle. Otherwise a codimension-two face omits two colours. Inserting either missing colour and summing extensions gives the same $w_{j-2}$ by induction.

The two contributions cancel. Since $N\ge rj+j-1$, fill the cycle by a chain of $j$-colour faces. Read its weights as $w_j$. A face missing colour $i$ gives one equation for each remaining tuple $B$,

$$
 \sum_{\operatorname{del}_i A=B}w_j(A)=w_{j-1}(B).
$$

In particular total mass is one. The ordered construction did not use that $D$ was a power of two.

Sum $w_D$ over orderings of each $M$. For a fixed matching $L$ of size $j<D$, choose the positions of its slots and their order. Summing the unused positions by deletion leaves $w_j$ of that order. The position choices contribute $\binom Dj$, even for $0<j<D$ by Frobenius. At $j=0$ the mass is one. Equivalently one may solve the resulting incidence equations directly.

Put

$$
 G(z,\alpha)=\sum_M g_M\alpha^{[N]\setminus\bigcup M}\prod_{S\in M}z_S .
$$

After subtracting $G(z,\alpha)$ from its translate by $(\sigma\alpha^S)_S$, a retained proper submatching $L$ contributes its incidence sum times

$$
 \sigma^{D-|L|}\alpha^{[N]\setminus\bigcup L}\prod_{S\in L}z_S .
$$

Disjointness makes the coefficient independent of the larger matching. Only the empty choice remains. In the formal ring this gives $\sigma^D\alpha^{[N]}$. On bits $\sigma^D=\sigma$, and subtraction is addition. This also handles $D=1$.

**Scope of the power condition.** Summing all size-$j$ constraints counts total weight $\binom Dj$ times. For $D$ with at least two set bits, choose $j$ equal to its lowest set bit. That coefficient is odd, contradicting the required zero. The script rejects every one of the 1,024 choices of weights at $r=1,D=3,N=5$ by the singleton equations alone.

**Extension to prime characteristic.** Orient faces by colour order. The union proof uses $\partial p=-\partial q$, and corrects by $-b,+b$. Coning uses the orientation sign. Give the chain missing colour $i$ the sign $(-1)^{i-1}$ times its marginal. Two insertions have opposite signs. The boundary of the filling has the same deletion sign, recovering unsigned marginals over any field.

Over characteristic $p$, take $D=p^e$. The same binomial proof gives the formal difference $\sigma^D\alpha^{[N]}$, equal to $\sigma\alpha^{[N]}$ for $\sigma\in\mathbb F_p$. Conversely factor $(1+X)^D$ by base-$p$ digits. Unless $D$ is a power of $p$, its first nonconstant coefficient is nonzero at a proper degree. The script checks the ternary triple example with all ten weights one.

### The sign change for disjoint supports

At $D=2,\ r=h$ even and $N=2h+1$, view a slot as a vertex and a disjoint pair as an edge. The weights pick a graph with even degree at every vertex and odd edge count. A concrete choice is the cycle of length $2h+1$ on cyclic windows of length $h$, advancing by $h$ positions each time. Consecutive windows are disjoint and $\gcd(h,2h+1)=1$.

Use the sign from SELECTORS.md, lines 5–7, of the concatenated sorted supports followed by the leftover point. Swapping blocks costs $(-1)^{h^2}=1$. If $\epsilon_\pi(S)$ is the sorting sign on the permuted support, then

$$
 d(\pi S,\pi T)=\operatorname{sgn}(\pi)\epsilon_\pi(S)\epsilon_\pi(T)d(S,T).
$$

Multiply over the selected edges. Every endpoint sign occurs an even number of times. The ambient sign survives because the edge count is odd. An odd coordinate permutation reverses this product, including after local sign choices. The script checks the pair formula for every adjacent transposition at $h=4$.

The common mechanism is cancellation of endpoint contributions. The signs live in $\{\pm1\}$ and the incidence equations live in $\mathbb F_2$. Reducing the signs modulo two would erase the distinction. At $N=2h$ disjointness is a perfect matching, so no odd edge set has all degrees even. The direct transfer here uses the single spare coordinate.

## B. Summing the word tables

**Theorem (NEXP.tex:1677–1693).** For $T=2^t,\ t\ge0,\ b\ge1,\ M_0\ge2,\ L\ge2^{16}T^{11}b$, given factors $Y_i(x_{-i},\lambda)$ over $\mathbb Z/M_0\mathbb Z$ on $T$ words of $L$ bits and a $b$-bit index, all $2^{TL}$ entries of $\sum_\lambda\prod_iY_i$ are computable deterministically on fixed tapes in $2^{TL}\mathrm{poly}(TL,\log M_0)$ time.

The identities below hold over any commutative ring. The bit bound specialises to the finite residue representation. At an internal instance $(K,l,a,s)$, let the omitted positions be $S_i$ for index $i$, common to the $K$ factors in their respective own words. Each has size at least $s$. Here the letter $i$ indexes the summation.

**Leaf.** Put $V_i=[l]\setminus S_i$. For each $f_i$ on subsets of $V_i$ take

$$
 c_i(U)=\sum_{A\subseteq U}(-1)^{|U\setminus A|}f_i(A)
 \quad(U\subseteq V_i).
$$

Embed by zero elsewhere. A single zeta transform of $\sum_i c_i$ gives $\sum_i f_i(Q\cap V_i)$ at every $Q$ because each interval sum is $(1-1)^d$ for its dimension $d$, with the singleton interval contributing one. This works for distinct, even incomparable, $V_i$.

**Pairing.** Fix all $r$-bit prefixes except that of word $x_1$, which codes one selector $C$. At suffix coordinate $e$, pair $x_j,y_j$ into $z_j$ by reading coordinates $B_C(e),1-B_C(e)$ respectively. The two reads permute the pair. For fixed new words let $F(C,i)$ be the product of all decoded $x$-factors and $G(C,i)$ that of all $y$-factors.

**Selectors.** Choose a family $\mathcal C$ whose members meet every ordered difference $W_j\setminus W_i$ for $i\ne j$. Define arrays on all subsets of the selector universe.

$$
 A(U)=\sum_{i,C_1:C_1\cap W_i=U} F(C_1,i),\qquad
 B(V)=\sum_{i,C_2:C_2\setminus W_i=V} G(C_2,i).
$$

The variables $C_1,C_2$ range only over $\mathcal C$. This is a pair of child sums indexed by an old index and an encoded selector, one sum for each subset key.

**Ranked transform.** For each subset $Q$ form $\sum_{U\subseteq Q}A(U)w^{|U|}$ and the analogous polynomial for $B$. Multiply and invert over subsets. At $C$ a pair $U,V$ has coefficient

$$
 \sum_{U\cup V\subseteq Q\subseteq C}(-1)^{|C\setminus Q|}=[U\cup V=C].
$$

Retain rank $|C|$, forcing $U\cap V=\varnothing$. Hence the result is $H(C)=\sum_{U\subseteq C} A(U)B(C\setminus U)$. Each zeta sweep adds from the key with one bit cleared and subtraction undoes it. All ranks and products cost $O(d^2 2^d)$ ring operations. No division or character transform is used.

**Correction.** A surviving term with left index $i$ and right index $j$ has $C\subseteq W_i\cup W_j^c$. For $C\in\mathcal C$, this forces $i=j$. For this common index define

$$
 \mathcal R_i(C)=\{(C_1,C_2)\in\mathcal C^2:
 C_1\cap W_i=C\cap W_i,\ C_2\setminus W_i=C\setminus W_i\}.
$$

Each such pair occurs once, since its disjoint split is determined. Its only possible diagonal is $(C,C)$. Therefore

$$
 H(C)-\sum_i\sum_{\substack{(C_1,C_2)\in\mathcal R_i(C)\\C_1\ne C_2}}
 F(C_1,i)G(C_2,i)=\sum_i F(C,i)G(C,i).
$$

For example take $W_0=\{1,3\},W_1=\{2,4\}$, $C=\{1,2\}$, $C'=\{1,2,3\}$. Both selectors are admissible. At $C$, the left factor at $C$ and right factor at $C'$ survive for index zero. If just these entries equal one and every other entry is zero, the convolution is one and the target is zero. The correction subtracts one.

**Recursion.** In the correction, combine the two factors for each new word before summing. For $e\in S_i$ beyond the prefix where the two codes differ, the left omission $(e,B_{C_1}(e))$ is the right omission $(e,1-B_{C_2}(e))$. The intersection has size at least $(s-r)/4$. This works on the same $z$ even though the two decoded parents differ.

There are $K/2$ words of length $2(l-r)$, with common padded index length $a+2r$. Invalid labels are zero. Decode each resulting selector and all outer prefixes once. Induction on $\log K$ now proves correctness. The selector existence, bound $s_i/a_i\ge2^{14}$, child volume $5Q_0$ and tape implementation are proved in AUDIT_REPORT.md, §4.

**Finite coverage.** The script enumerates every family of one to four complexes on three vertices up to order, allowing repetitions, for $t=-1,0,1,2$. It tests the 9,157 qualifying cases among 35,416. Boundary ranks give exactness in every required degree for 44 complexes with $r=1,2,3,4$, at the size threshold and one above. It also checks failure of connectivity at $r=1,j=2,N=2$.

It solves ordered boundary equations for $(r,D)=(1,1),(1,2),(1,4),(2,2),(3,2),(4,2)$, checks every deletion and proper coefficient, and packs all Boolean assignments for the first four into bit vectors. Scalar tables use moduli $2,4,9,17,64$, with 32 replacing 64 for leaf tests. There are 6,820 leaf cases and 5,112 off-diagonal selector contributions in the incidence grid.

The recursive tests use $(K,l,r)=(2,6,3),(2,4,1),(4,3,1)$. They enumerate all words and prefixes for the stated factors, check the common-omission requirement at leaves and compare every result to direct sums. They use small admissible subfamilies and discard zero indices. These are algebraic instances. The asymptotic packing constants would make a literal root table infeasible.

For the recursive grid the script uses a common multiple $64\cdot9\cdot17$. Reduction to each of the five stated moduli commutes with the tested sums and products. The explicit rank-by-rank calculation is checked against direct disjoint sums and a packed calculation on the subset grids.

The packed version evaluates the rank polynomial at $2^w$ over integer lifts. For $n=2^d$ entries choose $2^w>n^2(M_0-1)^2$. Even with all pairs present no coefficient can overflow a digit. After integer inversion the coefficients are nonnegative union sums, so shifting extracts the desired rank. This optimisation belongs to the finite tests.

## C. Scaled Kannan, pages 1–3

**Theorem 1 with the boundary from Remark 7.** Assuming P = NP, there is one language $L\in\mathrm{DTIME}(n^{O(\log n)})$ whose restriction to every length $n\ge256$ needs more than $2^{\lceil\log n\rceil^2}$ gates over binary AND, binary OR and unary NOT. This threshold is at least $n^{\log n}$. Smaller lengths can all reject.

### Page 1 and page 2, Lemma 3

Write $\ell=\lceil\log n\rceil,\ b=\ell^2,\ s=2^b,\ m=2b,\ N=2^m=s^2$. In particular $n=256$ gives $(\ell,m,s,N)=(8,128,2^{64},2^{128})$. This equality case alone would miss the jumps in the ceiling.

For $\ell=8$ and $n\ge256$ the only length is 256. For $\ell\ge9$, $2\ell^2\le2^{\ell-1}<n$. The base is $162\le256$ and $(\ell+1)^2\le2\ell^2$ propagates the inequality. At $n=257$ the arity is 162. Also $m\le n\le2^\ell\le s$, $b\ge64$ and $\ell\le2\log n$. Hence $s\le n^{4\log n}$ and $N\le n^{8\log n}$.

Pad a circuit to exactly $s$ gates with its output **last**. Discard unused gates first. Copy the output by AND with itself until the required length, including when it was an input. A NOT gate can repeat its predecessor in the unused field. This explains why no output-choice factor appears. A fixed topological order gives at most $m+s\le2s$ possible predecessor names per field.

There are at most $(3(2s)^2)^s=(12s^2)^s\le2^{s(2b+4)}$ gate strings, allowing illegal names as an overcount. For $b\ge4$, $2b+4<2^b$ by induction from $12<16$. The note's bound for all real $s\ge16$ also follows since $s-2\log s-4$ is positive at 16 and has derivative $1-2/(s\ln 2)>0$. Thus $s(2b+4)<s^2=N$. There are $2^N$ tables, so some table is missing.

### Page 2, Lemma 4 and the search

Hard receives an explicit power-of-two-length table $T$ and a unary gate bound $s$. Ext receives a prefix $p$, unary $N$ and unary $s$. The encoding can reject malformed inputs deterministically, including an excessive prefix or a table length other than a positive power of two. Handle $m=0$ by the chosen constant-gate convention. It does not enter the diagonal.

**Local correction to Lemma 4.** On arbitrary valid pairs the displayed $O(s\log s)$ description length need not hold. Take $m=2^{s^2}$ as $s$ grows. The $m$ projections alone need $s^2$ bits in the worst case. Use $O((s+1)\log(m+s+2))$ bits including the output and small cases. This is polynomial in $|T|+s$. On the theorem's instances $m\le s$ the shorter estimate is valid.

To recognise the complement of Hard, accept malformed strings or guess a legal small circuit and compare all $2^m=|T|$ outputs with the table. The verification takes $\mathrm{poly}(|T|+s)$ time. Thus Hard is in coNP. P = NP and closure of P under complement put Hard in P. Guessing a full $N$-bit extension and applying that decider puts Ext in NP, hence in P by the second use of the assumption.

Choose the next bit zero exactly when Ext accepts the zero extension. The empty prefix extends by counting. If zero fails, some extension exists and therefore uses one. Induction gives the lexicographically first hard table $T_n$ after $N$ queries, including the last query of length $N$ in the prefix field. The explicit unary fields and prefix have total length $O(N+s)$ per query.

Compute the input's first $m$ bits as a binary address and return the indexed bit of $T_n$. Scanning the table takes at most polynomial time in $N$. The $N$ queries cost at most $N\mathrm{poly}(N+s)=\mathrm{poly}(s)=2^{O(\ell^2)}=n^{O(\log n)}$. The decider is fixed across lengths. This is one language, independent of the exponent of any putative polynomial circuit family.

For the lower bound, a circuit for the length-$n$ slice can have all unused suffix inputs rerouted to its first input since $m>0$. The slice is independent of that suffix. This yields a size-$\le s$ circuit for $T_n$ on $m$ inputs without adding constants. Equivalently, fixing zeros and simplifying works, with a constant result implementable by two gates when $m\ge1,s\ge2$. Both contradict hardness.

Since $n\le 2^\ell$ and $\log n\le\ell$, $n^{\log n}\le n^\ell\le 2^{\ell^2}$. For any fixed $k$, $n>2^k$ gives $n^k<n^{\log n}$. Thus even an infinite subsequence with one fixed polynomial bound is impossible. The constant factor of a polynomial is absorbed by increasing its degree.

### Corollary 2 and Remarks 5–9

* The two uses of P = NP suffice. For every fixed $\epsilon>0$, $O(\log^2 n)=o(n^\epsilon)$, so this language belongs to QP, SUBEXP and NSUBEXP. Nonuniform NC¹ lies in P/poly. The same language witnesses every claimed noncontainment under P = NP.

* In Remark 6, $2\log s$ is not generally an integer. The first admissible example is $n=s=5$, where $16<s^2<32$. Take $m=\lceil\log(s^2)\rceil$. Then $s^2\le2^m<2s^2$, and $s^2\le2^n$ implies $m\le n$. For an integer time-constructible $n\le s(n)\le2^{n/2}$ this gives the same argument in $\mathrm{poly}(s(n))$ time for all large $n$.

* Taking $s=n^k$ for fixed positive integer $k$ gives a P language outside SIZE$(n^k)$, separately for each $k$. Taking $s=\lfloor2^{n/2}\rfloor$ gives a language in $\mathrm E=\mathrm{DTIME}(2^{O(n)})$ beyond that size.

  Integer gate counts make the floor harmless. The superpolynomial conclusion uses growth beyond every fixed polynomial eventually. A larger requested scale can be capped at the exponential range for the outside-P/poly conclusion.

* The contrapositive is $\mathrm{QP}\subseteq\mathrm{P/poly}\Rightarrow\mathrm P\ne\mathrm{NP}$, with either stronger inclusion in Remark 8 also sufficient. P = NP implies the second Kintali separation through this independent argument. It does not refute it.

* Without the hypothesis, Ext has one existential table followed by a universal bounded circuit description. Invalid circuits pass that universal test. Checking all explicit table entries is polynomial.

  Thus Ext belongs to $\Sigma_2^p$, and the very same language is unconditionally in $\mathrm{QP}^{\Sigma_2^p}$ with the same almost-everywhere gate bound. No unconditional deterministic QP upper bound follows here.

## D. Unchecked Lean 4 sketch

The following sketch targets Lean 4.36.0 and matching Mathlib; no buildable package or verification receipt is included. Its elaboration has not been verified from this PR. It defines a binary-branching machine with one two-way tape. A branch that runs out of fuel yields none, and a timeout on either branch propagates.

This enforces an all-branch bound. A fixed multitape computation can be simulated on one tape with polynomial overhead, which preserves the P, NP and quasi-polynomial classes used here.

Gate indices are zero-based and counted gates append one wire. The predicate Small validates each predecessor and the designated output. The unary fields have explicit delimiters where a further field follows. Word zero is the first table entry. The family parameter in fills is the largest face size, equal to the dimension bound plus one. Repeated members of a cover can be reduced to one representative.

Six axiom-check commands are written at the end of the block; there is no recorded output, so their success is not asserted. These cover length_sq, fits, count_gap, count_strict, log_budget and common_omission. The 15 declarations ending in a Lean placeholder are targets. The final implication and its almost-everywhere consequence use these targets. They are not completed formal proofs.

The suggested order is to prove padding and enumeration, identify tables with functions by binary addressing, then formalise restriction and the search invariant. For matchings, use the empty-face grading before proving the marginal equations. For tables, prove the interval sum once, apply it to the leaf and ranked identities, then reindex correction by the surviving split.

```lean
import Mathlib

namespace Scaled
open Finset
abbrev Bits := List Bool
abbrev Lang := Bits → Prop
abbrev Word (n : ℕ) := Fin n → Bool

def ell (n : ℕ) := Nat.clog 2 n
def budget (n : ℕ) : ℕ := 2 ^ (ell n ^ 2)
def arity (n : ℕ) := 2 * ell n ^ 2
def lengthTT (n : ℕ) : ℕ := 2 ^ arity n

theorem length_sq (n : ℕ) : lengthTT n = budget n ^ 2 := by
  unfold lengthTT arity budget
  rw [mul_comm, pow_mul]

theorem fits (n : ℕ) (hn : 256 ≤ n) : arity n ≤ n := by
  have low : 8 ≤ ell n := by
    have h := Nat.clog_mono_right 2 hn
    exact le_trans (by decide : 8 ≤ Nat.clog 2 256) h
  have grow (a : ℕ) (ha : 9 ≤ a) : 2*a^2 ≤ 2^(a-1) := by
    induction a, ha using Nat.le_induction with
    | base => decide
    | succ i hi ih =>
      have eq : i+1-1 = (i-1)+1 := by omega
      rw [eq, pow_succ 2 (i-1)]
      nlinarith
  unfold arity
  rcases low.eq_or_lt with h|h
  · rw [← h]
    omega
  · exact (grow (ell n) h).trans
      (Nat.le_of_lt (Nat.pow_pred_clog_lt_self 2 (by omega : 1 < n)))

theorem count_gap (b : ℕ) (hb : 4 ≤ b) : 2*b+4 < 2^b := by
  induction b, hb using Nat.le_induction with
  | base => decide
  | succ i hi ih =>
    rw [pow_succ]
    omega

theorem count_strict (n : ℕ) (hn : 256 ≤ n) :
    (3 * (2 * budget n)^2)^budget n < 2 ^ lengthTT n := by
  have low : 8 ≤ ell n :=
    le_trans (by decide : 8 ≤ Nat.clog 2 256) (Nat.clog_mono_right 2 hn)
  have h : 2 * ell n ^ 2 + 4 < budget n := count_gap _ (by nlinarith)
  have hbase : 3*(2*budget n)^2 ≤ 2^(2*ell n^2+4) := by
    rw [pow_add, mul_comm 2 (ell n ^ 2), pow_mul]
    unfold budget
    nlinarith
  refine lt_of_le_of_lt (Nat.pow_le_pow_left hbase (budget n)) ?_
  rw [← pow_mul, length_sq, pow_two (budget n)]
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr
    (Nat.mul_lt_mul_of_pos_right h (by unfold budget; positivity : 0 < budget n))

inductive Op | conj | disj | inv
structure Gate where
  op : Op
  a : ℕ
  b : ℕ
def step (w : Bits) (g : Gate) : Bits :=
  let x := w[g.a]?.getD false
  let y := w[g.b]?.getD false
  w ++ [match g.op with
        | .conj => x && y
        | .disj => x || y
        | .inv => !x]

def Small (n s : ℕ) (f : Word n → Bool) : Prop :=
  ∃ (gs : List Gate) (o : ℕ), gs.length ≤ s ∧ o < n + gs.length ∧
    (∀ i : Fin gs.length, gs[i].a < n+i.val ∧ gs[i].b < n+i.val) ∧
    ∀ x : Word n, (gs.foldl step (List.ofFn x))[o]?.getD false = f x

def idx (x : Bits) := x.foldl (fun i b => 2*i + b.toNat) 0
def tab (T : Bits) (m : ℕ) (x : Word m) : Bool :=
  T[idx (List.ofFn x)]?.getD false
def hardAt (T : Bits) (m s : ℕ) :=
  T.length = 2^m ∧ ¬ Small m s (tab T m)
def unary (s : ℕ) : Bits := List.replicate s true
def frame (w : Bits) := unary w.length ++ [false] ++ w
def Hard : Lang := fun w => ∃ T m s, w = frame T ++ unary s ∧ hardAt T m s
def Ext : Lang := fun w => ∃ p m s T t,
  w = frame p ++ frame (unary (2^m)) ++ unary s ∧ T = p ++ t ∧ hardAt T m s
def First (n : ℕ) (T : Bits) : Prop :=
  hardAt T (arity n) (budget n) ∧
  ∀ V, hardAt V (arity n) (budget n) → T ≤ V
def diag : Lang := fun x => 256 ≤ x.length ∧ ∃ T, First x.length T ∧
  T[idx (x.take (arity x.length))]?.getD false = true
noncomputable def slice (L : Lang) (n : ℕ) (x : Word n) : Bool := by
  classical
  exact decide (L (List.ofFn x))

theorem padded_count (m s : ℕ) (hm : 0 < m) (hs : m ≤ s) :
    Set.ncard {f : Word m → Bool | Small m s f} ≤ (3*(2*s)^2)^s := by sorry
theorem missing (n : ℕ) (hn : 256 ≤ n) : ∃ T, First n T := by sorry
theorem restriction (m n s : ℕ) (hm : 0 < m) (hmn : m ≤ n)
    (g : Word m → Bool) (f : Word n → Bool)
    (heq : ∀ x, f x = g (fun i => x (Fin.castLE hmn i))) :
    Small n s f → Small m s g := by sorry

-- One tape, cells in a finite alphabet. Left and right stacks are nearest first.
structure TM where
  states : ℕ
  symbols : ℕ
  start : Fin states
  blank : Fin symbols
  input : Bool → Fin symbols
  sep : Function.Injective (fun b : Option Bool => b.elim blank input)
  act : Fin states → Fin symbols → Bool →
    Bool ⊕ (Fin states × Fin symbols × Fin 3)

def move {α : Type} (blank write : α) (d : Fin 3) (l r : List α) :
    List α × List α :=
  if d.val = 0 then (l.tail, l.headD blank :: write :: r.tail)
  else if d.val = 1 then (l, write :: r.tail)
  else (write :: l, r.tail)

def run (M : TM) : ℕ → Fin M.states → List (Fin M.symbols) →
    List (Fin M.symbols) → Option Bool
  | 0, _, _, _ => none
  | t+1, q, l, r =>
    let branch := fun choice => match M.act q (r.headD M.blank) choice with
      | .inl ans => some ans
      | .inr (q', a, d) =>
        let lr := move M.blank a d l r
        run M t q' lr.1 lr.2
    match branch false, branch true with
    | some a, some b => some (a || b)
    | _, _ => none

def Decides (det : Bool) (L : Lang) (time : ℕ → ℕ) : Prop :=
  ∃ M : TM, (det = true → ∀ q a, M.act q a true = M.act q a false) ∧
    ∀ x : Bits, ∃ b, run M (time x.length) M.start [] (x.map M.input) = some b ∧
      (b = true ↔ L x)
def Poly (det : Bool) (L : Lang) :=
  ∃ k : ℕ, Decides det L (fun n => (n+2)^k)
def P_eq_NP := ∀ L, Poly true L ↔ Poly false L
def Quasi (L : Lang) :=
  ∃ c : ℕ, Decides true L (fun n => (n+2)^(c * Nat.clog 2 (n+2)))

theorem log_budget (n : ℕ) (hn : 256 ≤ n) :
    (n : ℝ) ^ (Real.logb 2 n) ≤ (budget n : ℝ) := by
  have h1 : 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have h2 : n ≤ 2^ell n := Nat.le_pow_clog (by decide : 1 < 2) n
  have h3 : Real.logb 2 n ≤ (ell n : ℝ) := by
    apply (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2)
      (zero_lt_one.trans_le h1)).mpr
    rw [Real.rpow_natCast]
    exact_mod_cast h2
  refine (Real.rpow_le_rpow_of_exponent_le h1 h3).trans ?_
  rw [Real.rpow_natCast]
  unfold budget
  rw [pow_two (ell n), pow_mul]
  exact_mod_cast (Nat.pow_le_pow_left h2 (ell n))
theorem hard_poly (h : P_eq_NP) : Poly true Hard := by sorry
theorem ext_poly (h : P_eq_NP) : Poly true Ext := by sorry
theorem prefix_search (h : Poly true Ext) : Quasi diag := by sorry
theorem lower (n : ℕ) (hn : 256 ≤ n) :
    ¬ Small n (budget n) (slice diag n) := by sorry
theorem scaled_kannan (h : P_eq_NP) :
    ∃ L : Lang, Quasi L ∧ ∀ n, 256 ≤ n → ¬ Small n (2^(Nat.clog 2 n ^ 2)) (slice L n) :=
  ⟨diag, prefix_search (ext_poly h), lower⟩
theorem almost_everywhere (h : P_eq_NP) :
    ∃ L : Lang, Quasi L ∧ ∀ k : ℕ, ∃ N, ∀ n ≥ N, ¬ Small n (n^k) (slice L n) := by
  obtain ⟨L, hq, hl⟩ := scaled_kannan h
  refine ⟨L, hq, fun k => ⟨max 256 (2^k+1), ?_⟩⟩
  intro n hn hc
  obtain ⟨hn1, hn2⟩ := max_le_iff.mp hn
  have hk : k ≤ Nat.clog 2 n :=
    le_of_lt ((Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr hn2)
  have hsize : n^k ≤ 2^(Nat.clog 2 n ^ 2) := by
    rw [pow_two (Nat.clog 2 n), pow_mul]
    exact (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) n) k).trans
      (Nat.pow_le_pow_right (by positivity) hk)
  obtain ⟨gs, o, hs, ho, hw, he⟩ := hc
  exact hl n hn1 ⟨gs, o, hs.trans hsize, ho, hw, he⟩
end Scaled

namespace MatchCore
open Finset
abbrev Family (α : Type) := Finset (Finset α)
variable {α : Type} [DecidableEq α]
def complex (K : Family α) :=
  ∅ ∈ K ∧ ∀ f ∈ K, ∀ g, g ⊆ f → g ∈ K
def bd (c : Family α) : Family α :=
  (c.biUnion fun f => f.powerset).filter fun g =>
    Odd ((c.filter fun f => g ⊆ f ∧ f.card = g.card + 1).card)
def chain (K : Family α) (a : ℕ) (c : Family α) :=
  c ⊆ K ∧ ∀ f ∈ c, f.card = a
def fills (K : Family α) (a : ℕ) :=
  ∀ b ≤ a, ∀ c, chain K b c → bd c = ∅ →
    ∃ e, chain K (b+1) e ∧ bd e = c
def meet (F : Finset (Family α)) : Family α :=
  (F.biUnion id).filter fun f => ∀ K ∈ F, f ∈ K
theorem filling_union (F : Finset (Family α)) (a : ℕ)
    (hne : F.Nonempty) (hc : ∀ K ∈ F, complex K)
    (hi : ∀ G ⊆ F, G.Nonempty → G.card ≤ a+1 →
      fills (meet G) (a+1-G.card)) : fills (F.biUnion id) a := by sorry

abbrev Slot (n : ℕ) := Finset (Fin n)
def colored (r j n : ℕ) : Family (Fin j × Slot n) :=
  univ.filter fun f => (∀ v ∈ f, v.2.card = r) ∧
    ∀ v ∈ f, ∀ w ∈ f, v ≠ w → v.1 ≠ w.1 ∧ Disjoint v.2 w.2
theorem filling_colored (r j n a : ℕ) (hr : 0 < r) (hj : 0 < j)
    (ha : a+1 ≤ j) (hn : r*j+a ≤ n) : fills (colored r j n) a := by sorry
def mats (r D n : ℕ) : Family (Slot n) :=
  univ.filter fun M => M.card = D ∧ (∀ S ∈ M, S.card = r) ∧
    ∀ S ∈ M, ∀ T ∈ M, S ≠ T → Disjoint S T
abbrev Bit := ZMod 2
def G {n : ℕ} (r D : ℕ) (g : Family (Fin n) → Bit)
    (z : Slot n → Bit) (a : Fin n → Bit) : Bit :=
  ∑ M ∈ mats r D n, g M * (∏ i ∈ (univ \ M.biUnion id), a i) * ∏ S ∈ M, z S
abbrev Ordered (n j : ℕ) := Fin j → Slot n
def orderedOK {n j : ℕ} (r : ℕ) (A : Ordered n j) :=
  (∀ i, (A i).card = r) ∧ ∀ i k, i ≠ k → Disjoint (A i) (A k)
theorem marginals (r D n : ℕ) (hr : 0 < r) (hn : r*D+D-1 ≤ n) :
    ∃ w : (j : ℕ) → Ordered n j → Bit,
      w 0 Fin.elim0 = 1 ∧
      (∀ j ≤ D, ∀ A, ¬ orderedOK r A → w j A = 0) ∧
      ∀ j < D, ∀ (i : Fin (j+1)) (B : Ordered n j),
        (∑ A : Ordered n (j+1), if A ∘ i.succAbove = B then w (j+1) A else 0) =
          w j B := by sorry
theorem incidence (r D n : ℕ) (hr : 0 < r) (hp : ∃ t : ℕ, D = 2^t)
    (hn : r*D+D-1 ≤ n) :
    ∃ g : Family (Fin n) → Bit, ∀ j < D, ∀ L ∈ mats r j n,
      (∑ M ∈ (mats r D n).filter (fun M => L ⊆ M), g M) =
        if j = 0 then 1 else 0 := by sorry
theorem translation (r D n : ℕ) (hr : 0 < r) (hp : ∃ t : ℕ, D = 2^t)
    (hn : r*D+D-1 ≤ n) :
    ∃ g : Family (Fin n) → Bit, ∀ (z : Slot n → Bit) (a : Fin n → Bit) (σ : Bit),
      G r D g (fun S => z S + σ * ∏ i ∈ S, a i) a + G r D g z a =
        σ * ∏ i, a i := by sorry
end MatchCore

namespace Tables
open Finset
variable {α I R : Type} [DecidableEq α] [Fintype I] [CommRing R]
abbrev Subsets (α : Type) := Finset (Finset α)
def zeta (f : Finset α → R) (C : Finset α) := ∑ U ∈ C.powerset, f U
def mob (f : Finset α → R) (C : Finset α) :=
  ∑ U ∈ C.powerset, (-1 : R)^(C.card-U.card) * f U
def liftRank (f : Finset α → R) (h : ℕ) :=
  zeta (fun U => if U.card = h then f U else 0)
def ranked (f g : Finset α → R) (C : Finset α) : R :=
  mob (fun Q => ∑ i ∈ range (C.card+1),
    liftRank f i Q * liftRank g (C.card-i) Q) C
theorem ranked_eq (f g : Finset α → R) (C : Finset α) :
    ranked f g C = ∑ U ∈ C.powerset, f U * g (C \ U) := by sorry
theorem leaf (V : I → Finset α) (f : I → Finset α → R) (Q : Finset α) :
    zeta (fun U => ∑ i, if U ⊆ V i then mob (f i) U else 0) Q =
      ∑ i, f i (Q ∩ V i) := by sorry

variable (W : I → Finset α) (cs : Subsets α) (F G : I → Finset α → R)
def admissible := ∀ C ∈ cs, ∀ i j, i ≠ j → (C ∩ (W j \ W i)).Nonempty
def left (U : Finset α) := ∑ i, ∑ A ∈ cs, if A ∩ W i = U then F i A else 0
def right (V : Finset α) := ∑ i, ∑ B ∈ cs, if B \ W i = V then G i B else 0
def corr (C : Finset α) := ∑ i, ∑ A ∈ cs, ∑ B ∈ cs,
  if A ≠ B ∧ A ∩ W i = C ∩ W i ∧ B \ W i = C \ W i then F i A * G i B else 0
theorem correction (ok : admissible W cs) (C : Finset α) (hc : C ∈ cs) :
    ranked (left W cs F) (right W cs G) C - corr W cs F G C =
      ∑ i, F i C * G i C := by sorry

def decode (b : α → Bool) (z : α × Bool → Bool) (side : Bool) (e : α) :=
  z (e, xor (b e) side)
def ignores {β : Type} (S : Finset β) (f : (β → Bool) → R) :=
  ∀ x y, (∀ e, e ∉ S → x e = y e) → f x = f y
theorem common_omission (E : Finset α) (b c : α → Bool)
    (f g : (Bool → α → Bool) → R)
    (hf : ∀ x y, (∀ i e, (i = true ∨ e ∉ E) → x i e = y i e) → f x = f y)
    (hg : ∀ x y, (∀ i e, (i = false ∨ e ∉ E) → x i e = y i e) → g x = g y) :
    ignores ((E.filter (fun e => b e ≠ c e)).image (fun e => (e, b e)))
      (fun z => f (decode b z) * g (decode c z)) := by
  intro x y agree
  apply congrArg₂ (· * ·)
  · apply hf
    intro i e h
    apply agree
    simp only [Finset.mem_image, Finset.mem_filter, Prod.mk.injEq]
    rintro ⟨a, ⟨ha, _⟩, rfl, eq⟩
    rcases h with hi | hn
    · subst i
      cases h' : b a <;> simp [h'] at eq
    · exact hn ha
  · apply hg
    intro i e h
    apply agree
    simp only [Finset.mem_image, Finset.mem_filter, Prod.mk.injEq]
    rintro ⟨a, ⟨ha, ne⟩, rfl, eq⟩
    rcases h with hi | hn
    · subst i
      exact ne (by simpa using eq)
    · exact hn ha
end Tables

#print axioms Scaled.length_sq
#print axioms Scaled.fits
#print axioms Scaled.count_gap
#print axioms Scaled.count_strict
#print axioms Scaled.log_budget
#print axioms Tables.common_omission
```
