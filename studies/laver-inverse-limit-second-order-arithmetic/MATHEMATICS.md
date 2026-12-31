# Definitions and proofs

## 1. Conventions

`A_m` lives on `{0, ..., 2^m - 1}`, with `0` standing for `2^m`. The limit is `L`; its elements
are 2-adic integers. Put `a ∘ b = a * (b + 1) - 1`. The recursion for a row is
`a ∘ 0 = a` and `a ∘ (b + 1) = ((a ∘ b) + 1) ∘ a`.

Proofs use the complement `z = 2^m - 1 - a`. Write `z • w` for the complement of `a ∘ b`.
This operation does not depend on `m`, satisfies `z • w ⊆ z` as sets of binary digits, and obeys

    z • w = z                          if z • (w+1) = 0,
    z • w = ((z • (w+1)) - 1) • z      otherwise.

Each row is periodic. Its period is `2^o(z)`. Adding a new top digit to `z` keeps the period or
doubles it, so `o(z)` is at most the number of ones of `z`.

The operation `•` is associative, by induction on `z`, then `w`, then downwards on the last
argument. Left distributivity of `*` follows.

## 2. Formulas in the language `{*}`

| Notion | Formula |
|---|---|
| `Comp(c,a,b)` | `∀x  c*x = a*(b*x)` |
| `Num(e)` | `Comp(e,e,e) ∧ ¬∀y e*y = y` |
| `Same(e,x,y)` | `∃c  Comp(c,e,x) ∧ Comp(c,e,y)` |
| `e ≤ f` | `Comp(e,e,f)` |
| `Next(e,f)` | `Num(f) ∧ e < f ∧ ∀g (Num(g) ∧ e < g → f ≤ g)` |
| `e ∈ x` | `∀f (Next(e,f) → ∃c  Comp(c,e,x) ∧ Comp(c,f,x))` |
| `Max(k,a)` | `∀c [∀n<k (n∈a → n∈c) → ∃u,d  Comp(d,a,u) ∧ Same(k,d,c)]` |
| `Per(k,a,i)` | `∀u,v [∃p,q (Comp(p,a,u) ∧ Comp(q,a,v) ∧ Same(k,p,q)) ↔ Same(i,u,v)]` |
| `i + j = k` | `∃a,b [∀n<k (n∈a ↔ n∉b) ∧ Max(k,a) ∧ Max(k,b) ∧ Per(k,a,i) ∧ Per(k,b,j)]` |

In `Max` and `+`, `n` ranges over `Num`. Zero is the least number and one is its successor.
The set sort is all of `L`, and equality on both sorts is equality of elements.

**Meaning.** `Comp(c,a,b)` holds exactly when `c = a ∘ b`, because `c * 1 = c + 1` recovers `c`.
The number `k` is coded by `e_k = -2^k`. One computes

    e_k ∘ x = (x mod 2^k) + e_k.

So `Same(e_k,x,y)` says `x ≡ y mod 2^k`, and `e_j ∘ e_k = e_min(j,k)`. Digit `k` of `x` is one
exactly when `e_k ∘ x = e_(k+1) ∘ x`.

**No other idempotents.** In complement form the claim is that `z • z = z` forces `z = 2^k - 1`.
Induct on the top digit. The remaining case is `z = 2^M + 2^k - 1` with `k < M`. If `z • z = z`
then `z • (z+1) = 0`. The shift formula below gives `z • (z+1) = 2^M • (2^(M-k) + 1)`. This is
nonzero, because the row of `2^M` has period two and the argument is odd.

## 3. Where unboundedness comes from

The codes `e_k` are pairwise distinct 2-adic integers, and the row of `e_k` has period exactly
`2^k` in every `A_m` with `m ≥ k`. This is an elementary computation. The period of `1` in
`A_m` never enters. It could be bounded and every formula above would keep its meaning.

The obvious mask for addition, with ones exactly in positions below `i`, does fail. For `i = 1` it
is the element `1`. In `A_4` it has three zeros but period 4, not 8. The partition lemma avoids
such masks.

## 4. Absorption theorem

**Theorem.** Let `N` be a power of two dividing `c`. Let `X` have at most `N` ones, and let
`0 ≤ ρ < 2^c - 1`. Then the period of `2^c X + ρ` divides `2^c`.

**Shift formula.** Suppose the conclusion holds at `c` for all submasks of `X`. Then for `i' < 2^c`

    (2^c X + 2^c - 1) • (2^c i + i') = (2^c X) • i + i'.

*Proof of the shift formula.* Go down along the row. Inside a block of `2^c` steps, the entry minus
one has period dividing `2^c`, so it absorbs the next argument and the entry drops by one.

At a block boundary put `U = 2^c X + 2^c - 1`, and let `G + 1` be the current entry. The next entry is
`G • U = T + 2^c - 1` with `T ⊆ 2^c X`. For `V = -2^c` modulo a large power of two, the first block
gives `U • V = 2^c X` and `(T + 2^c - 1) • V = T`. Associativity gives `T = G • (2^c X)`.

*Proof of the theorem.* Induct on `c`, then on `y = 2^c X + ρ`. Let `r = o(ρ)`, so `r < c`.

1. If `N | r`, adding the ones of `X` gives `o(y) ≤ r + N ≤ c`.
2. Otherwise `r = 2^f (2q+1)` with `2^f < N`. Put `k = 2^f`, `c0 = r - k`, and
   `w = 2^r (2^(k+1) - 1) + 2^c0 - 1`.

   The shift formula at `r` and at `c0`, both below `c`, gives
   `w • 2^r = 2^(r+k)`. Also `2^r` does not divide `w + 1`. So `a = (y • (w+1)) - 1` is a smaller
   mask of the same kind, and `y • w = a • y`.

   Now
   `y • 2^(r+k) = (y • w) • 2^r = a • (y • 2^r)`. The last argument is a multiple of `2^c`, so
   this is `0` by induction. Hence `o(y) ≤ r + k ≤ c`.

The same argument gives two variants, for `E < 2^N - 1`: the period of `2^c (2^N X + E) + ρ`
divides `2^c`, and the period of `2^c (2^N X + E)` divides `2^N`.

## 5. Partition lemma

Call `z` *full* if its row contains every submask of `z`. A full mask has period `2^(number of ones)`.

**Aligned blocks.** Suppose each one of `z` lies in a block of ones on positions `[c, c+n)`, with
`n` a power of two dividing `c`, and at most `n` ones of `z` lie above the block. Then `z` is full.

*Proof.* Let `v ⊆ z` be a nonzero entry with lowest one in such a block. Then
`v - 1 = 2^c (2^n X + E) + 2^c - 1` with `E < 2^n - 1`. The variants and the shift formula give
`(v-1) • z = 2^c (2^n X + E) + (z mod 2^c)`. This is the next smaller submask of `z`.

**Lemma.** For all `i, j` the positions below `i + j` split into two full masks with `i` and `j` ones.

*Proof.* If `i` or `j` is zero, use the empty and the complete mask. Otherwise start from the
masks `10` and `01`. For `a = 0, 1, 2, ...` append below a block of `2^a` positions to the first
mask if `i - 1` has binary digit `a`, then one to the second mask if `j - 1` has digit `a`.

Before
step `a` each mask has at most `2^a` ones. All later blocks have length divisible by `2^a`. So
both masks satisfy the block condition.

**Addition.** If the formula for `i + j = k` holds, the two masks have `i` and `j` ones and together
fill `k` positions. The converse is the lemma.

## 6. Multiplication and the converse translation

Let `Q` be the unique set containing 0 and 1 in which consecutive members `a < b < c` satisfy
`c + a = b + b + 2`, with no largest member and with 0 and 1 its first two members. It is the set
of squares. Then `s = n^2` holds exactly when `s ∈ Q` and the next member is `s + 2n + 1`, and
`i·j = p` holds exactly when `(i+j)^2 = i^2 + j^2 + 2p`. This defines multiplication.

Every set of naturals is the digit set of a unique element of `L`. So the defined structure is
isomorphic to full second-order arithmetic. Conversely `A_m` is computable uniformly in `m`, so
the graph of `*` on digit sets is arithmetical. The two theories are many-one reducible to each other,
by computable translations.

## 7. Rigidity and countable subalgebras

An automorphism preserves the formulas, so it fixes each `e_k` by induction along the order. It then
preserves every digit of every element, so it is the identity.

A countable subalgebra cannot code every set of naturals, so it is not isomorphic to `L`. It need
not differ from `L` in first-order theory. By the downward Löwenheim-Skolem theorem, `L` has a
countable elementary substructure. It contains every definable element, hence all integers, so it is
dense. A claim that every dense countable subalgebra is elementarily different from `L` is false.

The computable elements do give a difference. They form a dense countable subalgebra, all formulas
keep their meaning there, and arithmetical comprehension fails.

## 8. Prior work

The bound of Section 4 is close to results of Dougherty (arXiv:math/9503204, Theorem 4.1). Masks
of maximal period were classified by Biane through binary partitions (arXiv:1810.00548), and the
block condition matches his list. The composition and the reduction maps are due to Laver.
