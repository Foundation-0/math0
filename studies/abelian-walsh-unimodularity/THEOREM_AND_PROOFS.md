# Theorems and proofs: unimodular Walsh row sets and regular matroids on abelian 2-groups

This document states four theorems and proves them on paper. Theorem 1 also has a complete Lean proof with no hypotheses. Theorems 2 and 4 have Lean proofs of single steps and exact computer checks up to order `16`. Theorem 3 has no Lean part. The computer checks all of it, since it is about two fixed matroids. Section 6 lists which step rests on what.

## 0. Setting

**Walsh rows.** Let `E = F_2^k` be the `k`-bit vectors under XOR and `N = 2^k`. The Walsh matrix has rows and columns indexed by `E` and entries `(-1)^(s.x)`. For a set `S` of rows, `H_S` is the matrix of those rows and `S^c` is the complement of `S`.

**Matroid words.** `M(H_S)` is the matroid of the columns of `H_S`: it records which sets of columns are independent. A matroid is **regular** if it comes from a totally unimodular matrix, one whose square subdeterminants are all `0`, `1` or `-1`. `H_S` is **unimodular** if all its nonzero maximal minors have the same absolute value.

**Safe.** `S` is safe if zero-drift rounding always works. For all integer weights `w`, every integer `q > 0` and every integer vector `d` with `H_S d = 0`, some integer `z` rounds `w + d/q` down or up in each coordinate, keeps integers fixed, and has `H_S z = H_S w`. This is the definition used in Lean and in track `I1-W`.

**The family `U`.** It is built from the empty subset of a point by five rules:

1. **Affine map.** Replace `S` by its image under an invertible affine map.
2. **Complement.** Replace `S` by `S^c`.
3. **Ghost.** Place `S` in a hyperplane of the space one dimension up.
4. **Cone.** Take the preimage of `S` under a projection from one dimension up.
5. **Wedge.** Take `A u B`, where `A` and `B` are linear subspaces with `A + B = E` and `A n B = {0}`.

**Projections.** For a nonzero `c`, let `pi_c(S)` be the image of `S` in `E/c`. Let `P_c(S) = S n (S + c)` be the union of the pairs `{x, x+c}` inside `S`, and `R_c(S) = S u (S + c)`. A **projection minor** of `S` is any set reached by repeated complements and projections `pi_c`.

**Excluded sets.** Up to affine maps they are the following.

| Name | Dimension | Size | Points |
| --- | --- | --- | --- |
| `O_k` | every `k >= 3` | `2^(k-1)` | A hyperplane with one point exchanged for a point outside it |
| Six-point set | `4` | `6` | `{1, 2, 4, 6, 8, 9}` |
| Its complement | `4` | `10` | `{0, 3, 5, 7, 10, 11, 12, 13, 14, 15}` |
| Eight-point set | `4` | `8` | `{0, 1, 2, 3, 4, 6, 8, 9}` |
| Fifteen-point set | `5` | `15` | `{0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 13, 14, 16, 17, 18}` |
| Its complement | `5` | `17` | The other `17` points |

## 1. Theorem 1: Walsh row sets

**Theorem 1.** For every `k` and every `S` in `F_2^k` the following are equivalent. (a) `S` is safe. (b) `H_S` is unimodular. (c) `M(H_S)` is regular. (d) `S` is in `U`. (e) No projection minor of `S` is an excluded set.

Lean proves (a), (d) and (e) equivalent for every `k` under the names `safe_iff_U` and `excluded_minor_iff_U`. The equivalence with (b) and (c) is Lemma 1.1 below, which is a paper proof.

### 1.1 Safe, unimodular and regular agree

**Lemma 1.1.** For every `S`, the conditions safe, unimodular and regular are equivalent.

*Unimodular gives regular.* Pick a basis `B` of columns and put `A = H_B^(-1) H_S`. Each square subdeterminant of `A` is, up to sign, a quotient of a maximal minor of `H_S` by `det H_B`. So `A` is totally unimodular. It has the same row space as `H_S`.

*Regular gives unimodular.* Any rational matrix for a regular matroid becomes totally unimodular after a change of row basis and column scaling. So there are `C > 0` and `d_x > 0` with `|det H_B| = C prod_(x in B) d_x` for every basis `B`.

Shifting `B` by `y` multiplies each row of `H_B` by a sign, so `|det H_(B+y)| = |det H_B|`. Multiply the formula over all `N` shifts. The result is `|det H_B|^N = C^N (prod_(x in E) d_x)^|B|`, which does not depend on `B`.

*Unimodular gives safe.* Let `A` be as above. The integer data `A z = A w` with `z` between the floor and the ceiling of `w + d/q` describe a polytope that contains `w + d/q`. Its constraint matrix is totally unimodular, so it has an integer vertex. That vertex is the required `z`.

*Safe gives regular.* If `M(H_S)` is not regular, then by Tutte some primitive integer vector `g` with `H_S g = 0` and minimal support has an entry `g(x0)` of absolute value `m >= 2`. Use the edit `d = g`, `q = m`, `w = 0`.

The rounding `z` vanishes where `g` does, so `z = t g` for some rational `t`. As `g` is primitive, `t` is an integer. But `g(x0)/m` is `1` or `-1` and must stay fixed, while `t g(x0)` is a multiple of `m`. This is a contradiction. QED

### 1.2 The family is safe, and minors stay in it

**Lemma 1.2.** Every member of `U` is safe.

An affine map permutes columns or changes their signs. Complement is matroid duality, since `H_S` and `H_(S^c)` have orthogonal row spaces. A ghost repeats columns. A cone is a direct sum of two copies. A wedge spans all functions `f(x + A') + g(x + B')` for two complementary subspaces `A'`, `B'`, which is the row space of a complete bipartite graph. All of these keep regularity.

Lean proves this step directly for rounding, without matroids, as `u_implies_safe`. It cancels cycles in the bipartite graph for the wedge.

**Lemma 1.3 (projections).** If `S` is safe then `pi_c(S)` and `S^c` are safe.

For the projection, keep only the columns `x` with `c.x = 0`. Rows `s` and `s + c` then agree, so what remains is the matrix of `pi_c(S)`. Deleting columns keeps regularity, and so does duality. Lean proves the projection part first and derives the complement part from the classification. The name is `lemmaA_projection_closure`.

**Lemma 1.4.** If `S` is in `U`, then so are `pi_c(S)` and `P_c(S)/c`.

Induct on the last rule. For a ghost in `L`, a direction outside `L` gives the original set and the empty set, and a direction in `L` gives ghosts. For a cone with period `p`, the direction `p` gives the base twice and other directions give cones. For a wedge and `c` in `A`, the results are `A/c u B` and `A/c`. For `c = a + b` with both parts nonzero, the image is a cone over `A/a u B/b`, and `P_c(S)` is one pair.

### 1.3 The excluded sets are unsafe

**`O_k`.** Put `h = 2^(k-1)`. Take the rows of `O_k` in order. Two sets of `h` columns give maximal minors in the ratio `h : (h - 2)`. The first submatrix is a Walsh matrix. The second differs in one column, where one sign is flipped. Since the inverse of the first is its transpose divided by `h`, the ratio is `1 - 2/h`.

Both minors are nonzero and they differ for every `k >= 3`. At `k = 6` the ratio `32 : 30` equals `16 : 15`. Lean proves this for all `k` as `not_safe_Ok_and_det_ratio`, and the case `k = 6` as `det_ratio_six`.

**The five others.** Each has two maximal minors with different nonzero absolute values. Each also has a primitive integer null vector with minimal support and an entry `2` or `-2`. Lean checks such null vectors and proves all five unsafe as `not_safe_sporadics`. The Python data hold a different witness: two bases with these minors, and a primitive integer vector in the row space of `H_S` with minimal support and entries of two absolute values.

| Set | Two maximal minors in absolute value |
| --- | --- |
| Six points | `64`, `128` |
| Ten points | `16384`, `32768` |
| Eight points | `1024`, `2048` |
| Fifteen points | `33554432`, `67108864` |
| Seventeen points | `1073741824`, `2147483648` |

So a safe set has no excluded projection minor, by Lemma 1.3. This is the step from (a) to (e).

### 1.4 From excluded minors to the family

Call `S` **good** if `pi_c(S)` and `pi_c(S^c)` are in `U` for all nonzero `c`.

**Theorem 1.5.** Let `k >= 6`. A good set is in `U` or is of type `O_k`.

**Theorem 1.6.** Let `k <= 5`. Every subset of `F_2^k` is in `U` or has an excluded projection minor.

These two give the step from (e) to (d). Induct on `k`. If `S` has no excluded projection minor, neither do its projections, so they are in `U` and `S` is good. For `k >= 6` use Theorem 1.5, for `k <= 5` use Theorem 1.6. Lemma 1.2 closes the circle, and Theorem 1 follows.

Theorem 1.6 is a finite statement. Lean checks it with an orbit certificate, described in section 1.9. Sections 1.5 to 1.8 prove Theorem 1.5 by hand. The proof uses no matroid decomposition and no computer search.

### 1.5 Shapes

A **V-set** is `x + (A u B)` with `A + B = E` and codimensions `alpha, beta >= 2`. Its density is `1 - (1 - 2^-alpha)(1 - 2^-beta) <= 7/16`. Put `D = A n B` and `d = dim D = k - alpha - beta`.

**Lemma S (shape).** For `k >= 1`, a member of `U` or its complement lies in an affine hyperplane or is a V-set. This follows by induction on the rules, since preimages under projections keep each shape.

**Lemma F (containment).** Suppose a V-set contains two affine flats `t + P` and `t + Q` with `P + Q = E`. Then, after a swap, each lies in one of the two flats of the V-set.

*Proof.* Write the V-set as `{f = 0} u {g = 0}`, where `f` and `g` map onto spaces with at least four elements. Suppose `f(t) = a` is nonzero, so `g(t) = 0`. On each of `P` and `Q` we have `f = a` or `g = 0` at every shifted point.

If `g` is not zero on `P`, comparing `x` with `x + p` gives `f(P)` inside `{0, a}` and `g(P)` inside a set of two elements. The same holds for `Q`. If `g` varies on both, `f(E)` has at most two elements. If it varies on at most one, `g(E)` has at most two. Both are impossible, so `f(t) = g(t) = 0`.

A linear space inside a union of two linear spaces lies in one of them. `P` and `Q` cannot lie in the same one, since `P + Q = E`. QED

**Hyperplane bound.** A V-set has at most `5N/16` points in any affine hyperplane. If neither flat lies in the hyperplane, there are at most `N/4`. If one does, the fraction is `u + v/2 - uv` with `u, v <= 1/4`, which is largest at `u = v = 1/4`.

**Reduction.** Let `S` be good and `T = S^c`. If `S` or `T` lies in a hyperplane, a projection followed by a ghost puts it in `U`. If `S` has a nonzero period, it is a cone over a projection. So assume none of this holds and call `S` **nondegenerate**.

For `X` in `{S, T}` and `c` nonzero, Lemma S applied to `P_c(X)/c` leaves three options:

- **(g)** `P_c(X)` lies in an affine hyperplane whose direction contains `c`.
- **(v)** `P_c(X)` is a V-set with `c` in `D`.
- **(w)** `R_c(X^c)` is a V-set with `c` in `D`.

The fourth option would put a whole hyperplane inside `X`, which is excluded. If `R_c(S)` lies in a V-set then it is a V-set, by comparing sizes in the options for `T`.

### 1.6 A set inside a V-set is a wedge

**Lemma W.** If `S` lies in a V-set `A u B`, then `S` is a wedge.

Choose the V-set with `d` smallest and place its centre at zero. Write `<c>` for the subgroup `{0, c}`, so `X + <c>` is `X u (X + c)`.

**Case `d = 0`.** Say `beta >= 3`. Let `c` be in `A - 0`. Then `R_c(S)` lies in `A u (B + <c>)`. This is a V-set, as `B + <c>` has codimension `beta - 1 >= 2`. So `R_c(S)` is a V-set too. By Lemma F its flats lie in `A` and in `B + <c>`.

The dimensions of its flats add up to at least `k + 1`, since both have the direction `c`. The dimensions of `A` and `B + <c>` add up to exactly `k + 1`. Hence `R_c(S) = A u (B + <c>)`. For `b` in `B - 0` the point `b + c` is outside `A u B`, so `b` is in `S`. Also `S` meets every pair `{x, x + c}` in `A`. So `B - 0` is in `S`, and at most one point `m` of `A` is missing.

Suppose `m` is missing. Take `x` in `A - {0, m}`, `y` in `B - 0` and `c = x + y`. Then `R_c(S)` is `(A + <y>) u (B + <x>)` without `m` and `m + c`, and both of these points are in `A + <y>`. The two subspaces `A + <y>` and `B + <x>` meet in the four points of `<x> + <y>`.

If `alpha >= 3`, both subspaces have codimension at least two, so `R_c(S)` is a V-set by containment. One of its flats lies in `A + <y>`. It holds all points of `A + <y>` except at most `2 + 4`, which is more than half, as `A + <y>` has at least `16` points. So this flat is all of `A + <y>` and contains `m`. This is false.

If `alpha = 2`, then `H = A + <y>` is a hyperplane and `B + <x>` has eight points, four of them outside `H`. So `R_c(S)` has `N/2 - 2 + 4 = N/2 + 2` points. It contains no hyperplane, since `H` lacks `m` and any other hyperplane has at least `N/4` points outside `H`. Neither it nor its complement has the size of a V-set, as `N/2 - 2 > 7N/16`. So `T` has no option left. Hence `S = A u B`.

**Case `d >= 1`, start.** For `c` in `D - 0`, `R_c(S)` is a V-set inside `A u B`. By Lemma F its flats lie in `A` and in `B`. By the choice of `d` they meet in as many points as `A` and `B` do, so the dimensions agree and `R_c(S) = A u B`. So each `D`-coset in `A u B` lacks at most one point of `S`. Some point is missing, since `S` has no period.

**Case `d >= 3`.** For `c` in `D - 0`, `P_c(S)` holds more than half of each `D`-coset in `A u B`, so it spans each one. Only (v) is possible, and by Lemma F its flats are `A` and `B`. So nothing is missing, a contradiction.

**Case `d = 2`, one codimension at least 3.** Say `beta >= 3` and take `c` in `A - D`. Then `R_c(S)` lies in the V-set `A u (B + <c>)`, so it is a V-set with one flat in `A` and one in `B + <c>`. On `B - D` it agrees with `S`, because `b + c` is outside `A u B` for `b` in `B - D`. A flat cannot hold exactly three points of a `D`-coset, so `B - D` is full.

Suppose two points `m`, `m'` are missing in different cosets of `A - D`, and take `c = m + m'`. Then `m` is not in `R_c(S)`, and the other three points of `m + D` are. This coset lies in `A` and outside `B + <c>`, so the first flat holds exactly three of its points, the same contradiction. So at most one coset outside `D` has a hole.

For `a` in `D - 0`, `P_a(S)` then holds more than half of `A` and of `B`. Only (v) is possible, and it fills both flats. This is a contradiction.

**Case `d = 2`, `alpha = beta = 2`.** Here `N = 64` and `|A| = |B| = 16`. For `c` in `A - D` the set `H = B + <c>` is a hyperplane, and it meets `A` in the eight points of `D + <c>`. So `24` points lie outside `H u A`, and `P_c(T)` contains them all.

`R_c(S)` has at least `12` points in `A` and `18` in `H - A`, so at least `30`. So (w) fails by size, as V-sets with a common direction have `22` or `28` points here. (v) fails by the bound `20` for the hyperplane `E - H`. So (g) holds, and the hyperplane is `E - H`.

If `b` in `B - D` were missing, `{b, b + c}` would be a pair of `T` inside `H`. So `B - D` is full, and by symmetry `A - D` is too. A hole in `D` gives `|P_a(S)| = 26` for `a` in `D - 0`. This fits neither `22` nor `28`, and the complement has `38` points. The hyperplane bound `20` excludes (g). No option is left.

**Case `d = 1`.** Let `D = {0, a}` and `beta >= 3`. For `c` in `A - D`, the V-set `R_c(S)` has one flat in `A` and one in `B + <c>`, and both have the direction `c`. The dimensions of `A` and `B + <c>` add up to `k + 2`, and those of the two flats to at least `k + 1`. So at most one flat is a proper half. If one is, the two flats share only the direction `c`, so the half does not have the direction `a`. Modulo `c` the centre of `R_c(S)` can be taken in `D`.

- If a point of `B - D` is missing, the second flat is half for every `c`. Its part in `B` is a flat of half the size of `B`. Together with `A` it covers `S`, and it meets `A` in one point. This contradicts the choice of `d`.
- Suppose nothing is missing in `B - D` and for some `c` the first flat `R` is half. It holds one point of each `D`-pair in `A`, and `S` holds at least one. So `S` agrees with `R` on `A` outside `D + <c>`.

  Take a second direction `c_2` of `R`, not in `<c>`. Its first flat `R_2` is also half, and `S` agrees with `R_2` on `A` outside `D + <c_2>`. So `R` and `R_2` agree outside the three `D`-pairs `D`, `D + c` and `D + c_2`. They share more than half of their points, since they have at least eight, so `R = R_2`. Hence `S` lies in `R u B`, and `d` was not smallest.
- Otherwise nothing is missing in `B - D` and every first flat is all of `A`. Then no two missing points differ by an element of `A - D`, so exactly one point `m` is missing, and `P_a(S)` is `A u B` without `m + D`. It spans, so (g) fails. (v) would give all of `A u B`, and (w) fails by size.

This proves Lemma W. From here on, assume neither `S` nor `T` lies in a V-set. Then (w) never occurs.

### 1.7 A flat of codimension two forces `O_k`

**Lemma J.** If `S` contains a flat `J` of codimension two, then `S` is of type `O_k`.

Make `J` linear and put `m = |J| = N/4 >= 16`. Let `J_1, J_2, J_3` be its other cosets, `S_i = S n J_i`, `s_i = |S_i|`, `T_i = J_i - S_i`. For `c` in `J - 0` let `w_i(c) = |P_c(S) n J_i|`.

Option (g) means at most one `w_i(c)` is positive. Call `c` **thin**. Option (v) means that one flat is `J` and the other meets each `J_i` in a coset of a subspace `W_c` of `J` with `c` in `W_c`. Then all `w_i(c) = |W_c| <= m/4`. Call `c` **fat**.

**A large part.** Suppose `s_1 > m/2` and put `H = J u J_1`. Then `w_1(c) > 0` for all `c`. Suppose `S_2` and `S_3` both have points `p_2`, `p_3`. The direction `u = p_2 + p_3` swaps `J` and `J_1`, and `P_u(S)` spans, so (v) holds.

One of its flats is not inside `H` and has at most `m/4` points in `J_1`. The other has at most `m/2`. So `s_1 <= 3m/4`, and `S_1` contains a flat `I` of size `m/2`. Every direction of `I` is thin, so `s_2, s_3 <= 2`. Then `P_c(T)` has at least `2m - 8` points outside `H`.

This exceeds `5m/4`, so by the hyperplane bound `P_c(T)` lies outside `H` for all `c` in `J - 0`. Thus `|T_1| <= 1`, against `s_1 <= 3m/4`.

If instead `S_3` is empty, all directions are thin. So `s_2 <= 1`, and `s_2 = 1` because `S` is not in `H`. The same count with `2m - 2` gives `|T_1| = 1`. This is `O_k`.

**Three small parts.** Now all `s_i <= m/2`, and we look for a contradiction. For `c` in `J - 0` the options for `P_c(T)` are:

- **(g1)** `S` meets every `c`-pair of some `J_i`, so `s_i >= m/2`.
- **(g2)** `S` meets every `c`-pair of a half `h_i` of each `J_i`. The three halves are cosets of `I = J n dir K`, and `c` is in `I`.
- **(v)** The two flats miss `J`. There are independent linear functions `phi`, `psi` that vanish on `J`, with the first flat in `phi = 1` and the second in `psi = 1`. Only the first flat meets the coset `phi = 1, psi = 0`, and only the second meets `phi = 0, psi = 1`.

**All directions thin.** The difference sets of `S_1, S_2, S_3` are then disjoint. In (g2), choose one point per `c`-pair of each `h_i`. The three difference sets lie in `I - {0, c}`, so `3(m/4 - 1) <= m/2 - 2`, which is false.

In (v), choose a further function for each flat that is `1` on it. In each `J_i` this leaves a coset of a common subspace of size `m/4` on which every `c`-pair meets `S`. So `3(m/8 - 1) <= m/4 - 2`, which is false.

So (g1) holds for every `c`: some `s_i = m/2` and `c` is not a difference of `S_i`. One such index has no differences at all, which is impossible. With two, one set `S_i` has exactly `m/2 - 1` nonzero differences and is a coset of a subgroup. The other has at most one point per coset of it, also impossible.

**Some direction fat.** Take a fat `c` with `w = |W_c|` largest, and `W = W_c`. For every `a` in `W - 0`, `P_a(S)` contains `P_c(S)`, so they are equal. Let `B_i` be the `W`-coset in `J_i` that lies in `S`. Every other `W`-coset of `J_i` has at most one point of `S`.

**Fat with `w >= 4`.** (g1) needs `s_i >= m/2`, but `s_i <= w + m/w - 1 <= m/4 + 3`. In (v), the first flat meets all `W`-cosets of its coset of `J` except `B_i`, so it meets that one too, which is false. So (g2) holds for every `a` in `W - 0`.

If `W` were in the direction of `K`, a coset with one point of `S` would have to meet two pairs. So the `W`-cosets are halved and `w = 4`. The three functions that define the halves add up to `1` on more than half of the space, hence everywhere. So `S = J u B u R` with `R` a flat that meets each `W`-coset once.

In coordinates `E = P + Q + W` with `|P| = |W| = 4` and `|Q| = q = 2^(k-4)`, `S` is the set of points with some coordinate zero. For a direction `u` with no zero coordinate, `P_u(S)` spans and has `2q + 10` points. At `k = 6` this is `18`, but V-sets have `22` or `28`.

For `k >= 7` a V-set with a common direction has `2^i + 2^j - 2^e` points with `e >= 1`. Working modulo `4` gives `e = 1` and `2^i + 2^j = 2^(k-3) + 8 + 4`, which has three binary digits. This is impossible.

**Fat with `w = 2`.** Let `W = {0, a}` and `n = m/4`. Each `S_i` has exactly one full `a`-pair `B_i`. Consider `P_a(T)`. (g1) would give `s_i >= m/2 + 1`.

In (v), separate each flat from `B` by a further function. Their common kernel in `J` has size `n`, and all its nonzero directions are fat. Two cosets of it in one half hold at least `m/8` and `m/8 + 1` points of `S`. Counting ordered pairs gives `m^2/32 <= 2(n - 1)`, which is false for `m >= 16`.

In (g2) let `r` be the number of `B_i` inside `h_i`. A half with its `B_i` holds at least `n + 1` points and shows every difference of `I`. A half without it holds exactly `n` points, one per `a`-pair.

- `r >= 2`: all directions of `I` are fat, so `n(n + 1) <= 2(2n - 1)`. False for `n >= 4`.
- `r = 1`: only fat directions occur in a half without `B_i`, so `n(n - 1) <= 2(2n - 2)`. This leaves `n = 4` with equality. Then every direction of `I` is fat, which is the count just excluded.
- `r = 0`: adding the three halves gives `3n(n - 1) <= (2n - 2) max(n, 6)`. Again only `n = 4` is left, with equality.

**The last case, `m = 16` and `r = 0`.** Equality makes every direction of `J` fat and gives `s_i = 6`, with each nonzero difference occurring twice in each `S_i`. For `u` in `J_1` let `b_u = |S_2 n (S_3 + u)|`. Then the sum of `b_u` is `36` and the sum of `b_u^2` is `36 + 15 * 4 = 96`.

When `b_u > 0`, `P_u(S)` spans, so (v) holds and `12 + 2 b_u >= 22`. So `b_u >= 5` and `96 >= 5 * 36`, which is false. This proves Lemma J.

### 1.8 There is always a flat of codimension two

Suppose neither `S` nor `T` contains one. Swap them if needed so that `|S| >= N/2`. In (v) both codimensions are now at least `3`, so the density is at most `15/64`. At `k = 6` option (v) cannot occur.

The sum of `|P_c(S)|` over nonzero `c` is `|S|(|S| - 1)`. The values are even, so some `a` has `|P_a(S)| >= N/4`. Then (g) holds in a hyperplane `L`, where `P_a(S)` has density at least one half. By Lemma S inside `L`, `P_a(S) = L - Z` for a V-set `Z` in `L`, with codimensions `alpha, beta` in `L` and `a` in `D`.

Let `Q = S - L`. If `P_c(S)` has density at least `9/16` in `L`, then (g) must use `L` and `Q` has no `c`-pair. This holds for all `c` in `D - 0`, so `|Q| <= N/(2|D|)`.

Also `|Q| >= N/8`. Otherwise `P_c(T)` has more than `N/4` points outside `L` for every `c` in `L`, so it lies outside `L`. Then `|T n L| <= 1` and `S` contains a flat of codimension two. So `d <= 2`.

**One codimension at least 3.** Say `alpha >= 3`. For `c` in `B - 0`, `P_c(S)` has density at least `(1 - 2^(1-alpha))(1 - 2^-beta) >= 9/16` in `L`, so `|Q| <= 2^beta`. For `beta = 2` this is below `N/8`. For `beta >= 3` the bound `9/16` holds for every `c` in `L`, so `|Q| <= 1`. Both are impossible.

So `alpha = beta = 2` and `k` is `6` or `7`.

**`k = 7`.** Here `d = 2`, `|L| = 64`, `|Z| = 28`. The same argument for each `c` in `D - 0` gives `P_c(S) = L - Z`. So `S` has at most one point in each of the seven `D`-cosets of `Z`, and `|S| <= 36 + 7 + 16 = 59 < 64`. This is false.

**`k = 6`.** Here `D = {0, a}` and `L/D` is a `4 x 4` grid of cells. The nine cells with both coordinates nonzero are full. The seven axis cells and the sixteen cells outside `L` hold at most one point each. The argument above shows `|P_c(S)| <= 18` for all `c`, and `|Q| >= 8`.

1. Suppose an axis cell `(0, j)` with `j` nonzero has a point. For each `i` nonzero and both lifts `c` of `(i, 0)`, `P_c(S)` spans `L`. So `Q` has no `c`-pair, for all nonzero `c` in a subgroup of order eight, and `|Q| <= 4`. This is false, and the other axis is the same.
2. So `P_a(T)` contains six axis cells, which span `L`. Hence it lies in `L`, no cell outside `L` is empty of `S`, and `|Q| = 16`.
3. Fix `i` nonzero and the two lifts `c`, `c + a` of `(i, 0)`. Each `P(S)` has at least `12` points in `L`. Each of the sixteen points of `Q` has a partner under exactly one of the two. So the sizes add up to at least `12 + 12 + 16 = 40`, but they add up to at most `36`.

This contradiction proves Theorem 1.5. QED

**About the Lean version.** The Lean proof of Theorem 1.5 is `large_dim`. It assumes, for `S` and for `S^c`, that every projection is in `U` and that every projection of the complement of such a projection is in `U`. By Lemma 1.4 the second part follows from the first. If neither `S` nor `S^c` is an excluded set, it concludes that `S` is in `U`.

The Lean proof follows the same plan, with the same Lemmas S, F, W and J. Its counts differ in places. It uses the weaker bound `3N/8` for a V-set in a hyperplane, and it treats sections 1.7 and 1.8 with other case splits. The Lean text is a separate proof and not a copy of this one.

### 1.9 Dimensions up to five

Every set of `n + 1` points is a set of `n` points plus one more. So it is enough to know, for each size, a list of representatives such that adding any point to a representative gives a set that an affine map carries to a representative of the next size.

The Lean certificate stores these lists as bit masks up to half the space. Each step names a short word of elementary affine maps, at most eight, and the kernel replays it. Complements cover the larger sizes. The maps on masks are proved correct once for each dimension.

| Dimension | Affine orbits | In `U` | Safe sets |
| --- | --- | --- | --- |
| `1` | `3` | `3` | `4` |
| `2` | `5` | `5` | `16` |
| `3` | `10` | `9` | `200` |
| `4` | `32` | `19` | `16,184` |
| `5` | `382` | `41` | `2,598,424` |

At `k = 5` the certificate has `210` representatives of size up to `16` and `3,492` steps. Each representative also carries a proof: a construction by the five rules, or a chain of complements and projections to an excluded set. Lean proves the classification. The counts in the table come from the Python verifier, and Lean does not state them.

## 2. Theorem 2: regular matroids on finite abelian 2-groups

Let `G` be a finite abelian group whose order is a power of two, and `D` its group of complex characters. For `S` in `D` let `H_S` be the matrix `(s(x))` with rows `S` and columns `G`. For `G = F_2^k` this is the matrix of section 0.

**The family `U(D)`.** Start from the empty subset of the trivial group. Allow translations, automorphisms and complements. Allow a set in a proper subgroup to be read in the whole group, and the preimage of a set under a quotient map. If `D = A + B` is a direct sum with `|A|, |B| >= 4`, allow `A u B`.

**Theorem 2.** Let `M` be a regular matroid whose elements are the elements of `G`, such that every translation of `G` is an automorphism. Then `M = M(H_T)`, with the given labels, for some `T` in `U(D)`. The set `T` is unique up to translation. Conversely each `T` in `U(D)` gives such a matroid. For every `S` in `D`, `M(H_S)` is regular if and only if `S` is in `U(D)`.

The proof is conceptual and uses no computer. It is not formalized as a whole. It uses four classical results: Seymour's Theorem 4.1 and his decomposition theorem, Whitney's theorem on graphs with the same cycle matroid, and the uniqueness of representations of binary matroids due to Brylawski and Lucas.

### 2.1 Uniqueness and the first reductions

**Uniqueness of `T`.** If `H_S` and `H_T` give the same labelled matroid, their row spaces differ by multiplication by a function `d` with no zero. Choose a character `b` with nonzero coefficient in `d`. For `t` in `T` the coefficient of `d t` at `b + t` is nonzero, so `b + T` is in `S`. The ranks agree, so `S = b + T`.

We show existence by induction on `|G|`. If `|G| = 1`, `M` is a loop or a coloop.

**Disconnected.** The components are the cosets of a proper subgroup `W`. By induction the component at zero is `M(H_T)` for some `T` in the characters of `W`. The preimage of `T` under restriction `D -> W^` represents the direct sum of the translates.

**Parallel or series pairs.** Let `M` be connected. Parallel classes are cosets of a subgroup `P`. If `P` is nonzero, simplify, apply induction to `G/P`, and read the result in the subgroup of `D` that kills `P`. Series pairs are the dual case. The dual of `M(H_S)` is `M(H_R)` with `R = -(S^c)`.

**Small sets.** Now `M` is connected with no loops, coloops, parallel or series pairs. The binary row space has an odd number of nonzero vectors. A 2-group acting on them fixes one, which is the all-ones vector. So every circuit and every cocircuit has even size.

Let `l(X) = r(X) + r*(X) - |X|` be the connectivity of `X`, where `r*` is the rank in the dual. By the above, `l(X) = |X|` when `|X| <= 3`. As `l(X) <= |G - X|`, we have `|G| >= 8`.

### 2.2 The missing point

**Lemma 2.1 (missing point).** Let `D` be nontrivial and `D - 0 = Q u R` a disjoint union with `Q` and `R` in `U(D)`. Then `Q` or `R` generates a proper subgroup.

*Proof.* Suppose both generate `D`. The last rule that is not an affine map or a complement shows that each colour, or its complement, lies in a coset of a subgroup of index two, or has a nonzero period, or is a translated wedge. Orders two and four are checked by hand. So let `|D| >= 8`. The complement of a colour contains zero and a generating set, so it lies in no such coset.

*A colour in a coset.* Say `Q` lies in the coset of `H` outside `H`. Then `R` contains `H - 0` and a point outside `H`, so `R` lies in no proper coset. If `R` had a period, it would have one of order two, `t`, and `t` would lie in `Q`. For another `q` in `Q`, `q + t` would lie in `Q` and in `H`, which is false.

A wedge with sides `u, v >= 4` has `u + v - 1 < uv/2` points, fewer than `R`. If `Q u {0}` is a translated wedge, one of its two cosets contains zero, so it is a subgroup of size at least four. It meets `H` in a nonzero element, which is false.

*No colour in a coset.* The sizes of `Q` and `R` add up to an odd number, so one, say `Q`, is even. Wedges and their complements have odd size here, so `Q` has a period `t` and `R` is a wedge or the complement of one. But `R` and `R + t` differ in just `0` and `t`, and a wedge and its shift differ in at least six points. QED

Lean proves this lemma for `F_2^k` and the five-rule family as `missing_point_U`.

### 2.3 A fixed marker

**Lemma 2.2 (fixed marker).** Let `W` be an abelian 2-group with `1 < |W| < |G|`. Let `N` be a regular matroid on `W` and one more element `e`, and let the translations of `W` that fix `e` be automorphisms. If `e` is neither a loop nor a coloop, `N` has a parallel or a series pair inside `W`.

*Proof.* The component of `e` is invariant and meets `W`, so `N` is connected. Take a rational representation. By uniqueness of representations, each translation lifts to a linear map that permutes the lines of the columns. Scale each lift so that it fixes the vector of `e`.

Two such lifts of one translation differ by a map that fixes every column line. It is a scalar on each circuit, hence a scalar on the whole space, and it fixes `e`. So it is the identity, and the lifts form an action of `W`. This normalization is `normalize` in Lean.

The orbit of the column at zero spans, because `e` is not a coloop. Over the complex numbers the action splits into characters, each with multiplicity at most one. The trivial character occurs because of `e`. After scaling, `N` is represented by `[H_(Q u 0) | delta_0]`, where the last column is `e`.

Let `R` be the remaining nonzero characters. Contracting `e` gives `M(H_Q)`. Deleting `e` and taking the dual gives `M(H_(-R))`. Both are regular, so by induction `Q` and `R` are in the family of `W`. By Lemma 2.1 one of them generates a proper subgroup. A nonzero `w` in `W` is killed by all its characters.

If that is `Q`, columns `0` and `w` of `H_(Q u 0)` agree and the entry of `delta_0` lies elsewhere, so they are parallel. If it is `R`, use the dual representation `[H_((-R) u 0) | -|W| delta_0]`. Lean checks that the two matrices are orthogonal and that a column repeats, as `marker_orthogonal` and `marker_pair`. QED

### 2.4 Gluing and the quad obstruction

Fix a binary representation of `M`. For `X` in `G` and `B = G - X`, let `L` be the intersection of the spans of `X` and `B`. Its dimension is `l(X)`.

**Factors.** If `dim L = 1`, adding the nonzero point of `L` to `X` gives a minor of `M`. If `dim L = 2`, `M` is 3-connected and both sides have at least four elements, add the three nonzero points of `L` to each side. `M` is the 3-sum of the two factors. By Seymour's Theorem 4.1 each factor is isomorphic to a minor of `M`, so it is regular.

If `X = W` is a subgroup, the translations of `W` act on the factor of `W`, because they preserve both spans. A linear function on the span of `W` that vanishes on `L` extends by zero to `B`. So its support on `W` is not of size one or two, as `M` has no such cocircuits. Call this the **extension fact**.

**Lemma 2.3 (no quad).** A 3-connected regular matroid with at least eight elements has no four-element set that is both a circuit and a cocircuit.

*Proof.* Let `X` be such a set. It has rank three and `dim L = 2`. The cocircuit gives a linear function that is one on `X` and zero on `L`. So the four columns and the three points of `L` are all seven nonzero vectors of a three-dimensional binary space. The factor of `X` is the Fano matroid `F_7`, which is not regular. QED

There is also a direct reason. Over the rationals scale the four columns to `v_1, v_2, v_3` and `v_4 = a v_1 + b v_2 + c v_3`. The three points where opposite pairs of lines meet are `(a, b, 0)`, `(a, 0, c)`, `(0, b, c)`. Their determinant is `-2abc`, so they do not lie in a plane. Lean proves the determinant as `quad_det` and the conclusion as `quad_obstruction`.

The Lean statement holds over any commutative ring without zero divisors in which `2` is not zero. The condition on zero divisors is needed: modulo `6` the points `3(1,1,0)`, `(1,0,1)`, `(0,1,1)` satisfy a linear relation. Lean records this as `quad_needs_domain`.

### 2.5 `M` is 3-connected

A 2-separation is a set `X` with `l(X) = 1` and at least two elements on each side. Suppose one exists and take `X` smallest. By the small-set formula, `|X| >= 4`. Let `X'` be a translate that meets `X` and differs from it.

The function `l` is submodular: `l(X n X') + l(X u X') <= l(X) + l(X')`. So `l(X n X') = 1`. The same inequality with `X'` replaced by its complement gives `l(X - X') = 1`. As `X` was smallest, both sets have one element, against `|X| >= 4`. So translates are equal or disjoint, and the translate `W` that contains zero is a subgroup.

Now `L` has one nonzero point `e`, which `W` fixes. By Lemma 2.2 the factor of `W` has a parallel pair or a series pair in `W`. The first contradicts that `M` is simple, and the second contradicts the extension fact. So `M` is 3-connected.

The step from a 2-separation to a subgroup is **abelian uncrossing**. Lean proves it for every finite abelian group and every invariant submodular function, as `FinAb.two_sep`.

### 2.6 No 3-separation with four elements on each side

Suppose `l(X) = 2` and both sides have at least four elements, and take `X` smallest. If `|X| = 4`, its rank and dual rank are three, so it is a circuit and a cocircuit, against Lemma 2.3. So `|X| >= 5`.

Let `X'` be a translate that meets `X` and differs from it, and `i = |X n X'|`. If `i >= 3`, uncrossing gives `l(X n X') = 2`. This contradicts `l = 3` on three-element sets, or that `X` is smallest. If `i <= 2`, the differences have at least three elements and connectivity two, with the same contradiction. So we get a subgroup `W` with `|W| >= 8`. Lean: `FinAb.three_sep_two`.

The 2-group `W` acts on the three nonzero points of `L` and fixes one, `e`. Let `f` be another, and let `N` be the regular factor on `W` with `e` and `f`.

**A series pair.** Delete `f` from `N`. By Lemma 2.2 there is a series pair, since `M` has no parallel pair. This is a linear function `p` that vanishes on `e` and is one on exactly two elements of `W`.

**A parallel pair.** Contract `e` in `N`. The image of `f` is fixed, since `L/e` has one nonzero point. A series pair would give a function that vanishes on `L`, against the extension fact. So there are two parallel elements `u, v`. Before contraction they satisfied `c_u + c_v = e`, where `c_x` is the column of `x`.

**A quad.** Put `a = v - u`. Translating gives `c_x + c_(x+a) = e` for all `x`. Applying it twice gives `c_x = c_(x+2a)`, so `2a = 0`. The support of `p` is one of the pairs `{x, x + a}`, because `p(e) = 0`. Move `p` by a translation to `p'` with another pair.

By the extension fact `p` and `p'` are both one on `f`, so `p + p'` vanishes on `L`. It extends to a cocycle whose support is the two pairs. The four columns add up to `e + e = 0`. As `M` has no smaller circuits or cocircuits, this is a quad, against Lemma 2.3. For `F_2^k` Lean proves this step as `cyc4`.

### 2.7 The graphic case

By Seymour's decomposition theorem, a 3-connected regular matroid with no such 3-separation is graphic, cographic or `R_10`. Since `|G|` is a power of two, it is not `R_10`. Take the dual if needed, so that `M` is the cycle matroid of a graph `K`. This graph is simple and 3-connected.

By Whitney's theorem each automorphism of `M` comes from one automorphism of `K`, so `G` acts on `K` and is transitive and free on edges. Let the edge `0` have ends `x` and `y`.

If `y = t x` for some `t` in `G`, every edge has the form `{u x, (u + t) x}`. Then each vertex has at most two neighbours, which is impossible. So `x` and `y` lie in different orbits, with stabilizers `A` and `B`. Then `A n B = 0`, as `G` is free on edges, and `A + B = G`, as `K` is connected.

So `g -> (g + A, g + B)` is a bijection onto all pairs, and `K` is a complete bipartite graph with parts of size at least four. Its row space consists of the sums of a function constant on `A`-cosets and one constant on `B`-cosets. The characters in it are those that kill `A` or kill `B`. They form a wedge of two complementary subgroups of `D`.

The converse goes rule by rule, as in Lemma 1.2. A subgroup embedding repeats columns, a preimage gives a direct sum, complement gives the dual up to the sign of the characters, and a wedge is graphic. This proves Theorem 2. QED

**Computer check.** The verifier lists all binary matroids invariant under `G` for the `11` nontrivial abelian 2-groups of order at most `16`. It finds `1671` regular ones, and they are the members of the family, group by group. For marked matroids on `F_2^m` with `m = 2, 3, 4` it lists `11`, `97` and `20861` cases of rank at most half the size, and no counterexample to Lemma 2.2.

## 3. Theorem 3: two transitive hubs

Theorem 2 needs the order of the group to be a power of two and the action to be free. One could hope that every regular matroid with a transitive automorphism group avoids 3-sums. Theorem 3 shows that this fails.

**The hubs.** A Steiner triple system on `n` points is a set of three-point lines such that each pair of points lies in one line. Take the seven lines of the Fano plane on `7` points, or the twelve lines of the affine plane on `9` points. The edges of the complete graph `K_n` split into triangles, one per line.

For each line introduce a private two-dimensional binary space with nonzero vectors `x_1, x_2, x_3`. Let `t_1, t_2, t_3` be the columns of the three edges of the triangle, so `t_1 + t_2 + t_3 = 0`. Replace them by the six columns `x_j` and `y_j = x_j + t_j`.

**Theorem 3.** The two matroids have `42` elements and rank `20`, and `72` elements and rank `32`. Both are regular, 3-connected, neither graphic nor cographic, and their automorphism groups are transitive on elements. Each is built from `M(K_n)` by a 3-sum with a copy of `M*(K_{3,3})` at every line.

*Regular.* The nine columns `t_j, x_j, y_j` have rank four. Six triples of them add up to zero, namely the `t`, `x` and `y` triples and the triples `{t_j, x_j, y_j}`. They are the six vertex stars of `K_{3,3}`. So the nine columns represent `M*(K_{3,3})`. Deleting the `t`-triangle after gluing is a 3-sum, and 3-sums of regular matroids are regular.

*Not graphic, not cographic.* Contracting all `x`-columns gives `M(K_n)`, which has `M(K_5)` as a minor and is not cographic.

To recover the block of a line `{a, b, c}`, take three further points `d, e, f`. Contract the `x`-columns of all other lines, so that their `y`-columns become edges of `K_n`. Then contract the edges `ad`, `be`, `cf` and retain `de`, `ef`, `fd`. Now `a` and `d` are one vertex, and so are `b` and `e`, and `c` and `f`. So the three retained edges have become `ab`, `bc`, `ca`, which are the columns `t_1, t_2, t_3`. With the six columns of the block they give all nine columns of `M*(K_{3,3})`, which is not graphic.

The data file lists exactly these contracted and retained elements, with the first choice of `d, e, f` in lexicographic order. The two-edge paths `a-d-b`, `b-e-c`, `c-f-a` work as well, if one edge of each is contracted and the other is retained.

*Transitive.* The symmetries of the triple system act on the points and are transitive on the edges of `K_n`. There are `168` of them for the Fano plane and `432` for the affine plane. The swap of `x_j` with `y_j` in one line is a linear map that fixes all other columns. Together they are transitive on all columns.

The point symmetries alone are not enough. They keep the `x`-columns apart from the `y`-columns, and their orbits have `21` of `42` and `36` of `72` elements.

*3-connected.* Split the elements into two sides that keep every `x`-triple and every `y`-triple together. Let `A` and `B` be the lines wholly on the left and on the right, and `C` the lines with one triple on each side. Let `r` be the rank in `M(K_n)` of a union of triangles, and `n - 1` the full rank. Projection to the private spaces gives

`l = 2|C| + r(A) + r(B) - (n - 1)`.

If `C` is empty and both sides are not, `l >= 2` because `M(K_n)` is 3-connected. If `C` is part of the lines, use `2|C| >= r(C)` and submodularity to reduce to the same bound. If `C` is all lines, `2|C| - (n - 1)` is `8` or `16`.

If two or more triples are split, each gives its own nonzero vector in both spans, so `l >= 2`. If one triple is split, move its single element to the other two. This does not raise `l`, and both sides stay nonempty. So `l >= 2` whenever both sides have at least two elements. QED

The verifier rebuilds both matrices from the lines and checks each claim again: total unimodularity, connectivity, the generators, the single orbit and both minors. This theorem is not in Lean. The sizes `42` and `72` are not powers of two, which agrees with Theorem 2.

## 4. Theorem 4: cyclic groups

Let `C_n` be the cyclic group of order `n = 2^j`, `U_n` its family from section 2, and `h = n/2`. For `S` in `C_n` let `P` be its image in `C_n / {0, h}` and let `B` be the set of classes whose two elements both lie in `S`. The quotient is a copy of `C_h`.

A set `S` is **excluded** if it is not in `U_n` but `P` and `B` are in `U_h`. As the subgroup of order two is unique, these are the sets that are minimal for projection.

**Theorem 4.** Let `n >= 2`.

1. **Parity law.** `S` is in `U_n` if and only if its even or its odd elements are all present or all absent, and the other half, read in `C_h`, is in `U_h`. So `|U_n| = (2n^2 + 4)/3`.
2. **Recursive exclusion law.** The excluded sets of `C_n` are obtained once each as follows. Choose `B` inside `P`, both in `U_h`. Take both elements above each class in `B`, none above classes outside `P`, and one of the two above each class in `P - B`. Drop the results that are in `U_n`.
3. **Transversals.** For `n >= 4`, every set with one element from each pair `{x, x + h}` is excluded. So there are at least `2^(n/2)` excluded sets.
4. **Seed.** In `C_4` the rows `{0, 1}` give the matroid `U_{2,4}`, four points on a line. It is not binary, hence not regular.

*Proof of 1.* The class described on the right contains the empty set and is closed under complement, translation and odd multipliers. A proper subgroup lies in the even elements. A preimage under a quotient doubles the set and keeps the description, by recursion. A cyclic 2-group is not a direct sum, so there are no wedges. Hence `U_n` is inside the class.

Conversely each member of the class is a set in a subgroup of index two, up to translation and complement.

For the count, there is one translation orbit for each size `r`. For `0 < r < n` its stabilizer has order `gcd(n, r)`. So `|U_n| = 2 + sum n/gcd(n, r) = 2 + 2(1 + 4 + ... + 4^(j-1))`.

*Proof of 2.* `S` is determined by `P`, `B` and one choice for each class in `P - B`, and every choice has these `P` and `B`. So the construction lists every set with `P` and `B` in `U_h` once. Dropping `U_n` leaves the excluded sets.

*Proof of 3.* For a transversal, `P` is everything and `B` is empty, so both are in `U_h`. As `h` is even, `x` and `x + h` have the same parity. So the even elements contain exactly half of their pairs' elements, and so do the odd ones. Neither parity is all present or all absent, so the set is not in `U_n`.

*Proof of 4.* The four columns are `(1, 1)`, `(1, i)`, `(1, -1)`, `(1, -i)`. Each two are independent, and a binary plane has three nonzero vectors only. QED

| Group | Labelled sets in `U_n` | Labelled excluded sets | Orbits of excluded sets under affine maps |
| --- | --- | --- | --- |
| `C_4` | `12` | `4` | `1` |
| `C_8` | `44` | `144` | `10` |
| `C_16` | `172` | `10880` | `119` |

The verifier recomputes this table and all `187` excluded orbits of the abelian 2-groups of order at most `16`, `57` of them on groups that are not cyclic. For the elementary abelian groups `F_2^k`, Theorem 1 gives a structural list of the excluded sets. For the other groups that are not cyclic, such a list is open.

Lean proves `transversal_excluded`, the lifting law (`lift_decomp`, `proj_lift`, `lift_choice_unique`, `excluded_lift`), the seed (`col_independent`, `no_binary_U24`) and the labelled counts for `C_4` and `C_8` (`counts`). These are `12` and `44` sets in the family and `4` and `144` excluded sets. The orbit counts and the row for `C_16` are results of the Python verifier only. In Lean the parity law is the definition of the family. Its agreement with the group rules is the paper proof above.

## 5. Sources

| Source | What we use or compare with |
| --- | --- |
| P. D. Seymour, *J. Combin. Theory Ser. B* 28(3):305-359, 1980 | Theorem 4.1, that the parts of a 3-sum are minors, and the decomposition of regular matroids |
| H. Whitney, *Amer. J. Math.* 55:245-254, 1933 | Graphs with the same cycle matroid |
| T. H. Brylawski and D. Lucas, *Teorie Combinatorie* II:83-104, 1976 | Uniqueness of representations of binary matroids |
| W. T. Tutte, *Trans. Amer. Math. Soc.* 88:144-174, 1958 | Regular matroids and their null vectors |
| K. Truemper, *Matroid Decomposition*, 1992 | Background on sums and decompositions |
| J. Oxley, *Matroid Theory*, 2nd edition, 2011 | Background |
| D. I. Bernstein and S. Sullivant, *J. Combin. Theory Ser. B* 123:97-125, 2017, `arXiv:1502.06131` | Theorem 6.3 classifies unimodular simplicial complexes. This is the simplicial case of Theorem 1 |
| D. I. Bernstein and C. O'Neill, *J. Algebraic Statistics* 8(2):29-43, 2017, `doi:10.18409/jas.v8i2.66`, `arXiv:1704.09018` | Proposition 5.1, circuits in the simplicial case |
| N. Giansiracusa and J. Manaker, `arXiv:1810.08674` | Group actions on matroids over the Boolean semifield. It does not treat regular matroids |
| A. Delandtsheer and H. Li, *J. Algebraic Combin.* 3(3):285-290, 1994 | Matroids whose automorphism group is transitive on bases |
| G. Ding and H. Wu, `arXiv:1410.0954` | Unavoidable parts of large 3-connected regular matroids |
| S. D. Berman, *Kibernetika* 3(1):31-39, 1967 | Group codes as ideals in group algebras. The binary row spaces in Theorem 2 are such codes |
| Track `I1-W`, `studies/walsh-placement-rounding/` for `Moissanite-Labs/pc-wsc` | The definition of safe, and the counts for `k <= 5` |

## 6. What each part rests on

| Part | Lean kernel | Exact Python | Paper proof only |
| --- | --- | --- | --- |
| Theorem 1, safe, `U` and excluded minors agree | Complete, all `k` | Unimodularity decided for every set with `k <= 5` | |
| Lemma 1.1, safe, unimodular and regular agree | The null vector test (`not_safe_of_circuit`) | | The equivalence |
| Lemma 2.1, missing point | `F_2^k` | | Other abelian 2-groups |
| Lemma 2.2, fixed marker | Normalization, orthogonality, repeated column | `F_2^m`, `m <= 4` | Splitting into characters |
| Lemma 2.3, no quad | Determinant and obstruction | | The factor `F_7` by Seymour's Theorem 4.1 |
| Sections 2.5 and 2.6 | Uncrossing, the pair step for `F_2^k` | | Connectivity of matroids |
| Section 2.7 | | | Seymour, Whitney |
| Theorem 2 as a whole | | All groups of order at most `16` | All orders |
| Theorem 3 | | Complete | Also on paper |
| Theorem 4 | Transversals, lifting, seed, labelled counts for `C_4` and `C_8` | Labelled counts and affine orbits, orders at most `16` | The parity law from the group rules |
