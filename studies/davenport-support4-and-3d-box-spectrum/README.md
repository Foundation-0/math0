# Support-4 Rectangular Davenport and 3D Box Davenport Spectrum

Moving a minimal zero-sum sequence past minimal simplicial support or up from planar rectangles into three-dimensional integer boxes changes the geometry in two opposing ways: raising support by one opens a two-dimensional kernel cone whose interior lattice points stay strictly below the extreme rays, whereas raising ambient dimension from two to three turns single-axis primitivity shifts from an $O(1)$ corner defect into a first-order codimension-1 surface-area collapse.

## Main Theorems

### 1. Exact Support-4 Rectangular Davenport Constant (`exact_davenport_four_support_rect`)

For every centered integer rectangle $R = ([-m, m] \times [-n, n]) \cap \mathbb{Z}^2 \setminus \{(0, 0)\}$ with $2 \le m \le n$, let $D^{(s)}(R)$ denote the maximum length of a minimal zero-sum sequence over $R$ with exactly $s$ distinct support elements, and let
$$\delta(m, n) = \min\bigl\{ij : i, j \ge 1,\; \gcd(i, m) = \gcd(j, n) = \gcd(2m - i, 2n - j) = 1\bigr\}.$$
Across all $2 \le m \le n$,
$$D^{(4)}(R) = D^{(3)}(R) - 1 = 4mn - \delta(m, n) - 1.$$

Two mechanisms lock this identity:
- **Universal 2D-cone Hilbert-basis pigeonhole (`int_cone_pigeonhole`):** Every rank-2 minimal 4-support sequence $a$ lies inside the two-dimensional pointed cone $\ker_{\mathbb{R}}(V) \cap \mathbb{R}_{\ge 0}^4$ spanned by two primitive support-$\le 3$ extreme rays $r_1, r_2$, so $d a = u r_1 + v r_2$ with $\gcd(u, d) = \gcd(v, d) = 1$. If $u + v > d$, the modular sets $\{k : (ku) \bmod d \le u\}$ and $\{k : (kv) \bmod d \le v\}$ have sizes $u + 1$ and $v + 1$ inside $\mathbb{Z}/d\mathbb{Z}$, forcing at least three intersections and hence a multiplier $k \in [2, d - 1]$ producing a strictly smaller nonzero kernel element $b = ((ku \bmod d) r_1 + (kv \bmod d) r_2)/d$ with $0 \le b < a$. Therefore $u + v \le d$, bounding $\|a\|_1 \le \max(\|r_1\|_1, \|r_2\|_1)$.
- **Corner-edge tie-breaking and pair-contraction (`two_cornerEdgePerm_sharing_two_ne_length`, `minZeroSum4_2d_exists_of_test`):** Two distinct near-extremal 3-support circuits ($> 4mn - 2m$) sharing two vectors cannot have equal length, forcing strict inequality $\|a\|_1 \le D^{(3)}(R) - 1$; conversely, every optimal 3-support circuit admits an in-box pairwise sum ($v_1 + v_2 = (-i, -j)$ when $i \le m, j \le n$; $v_2 + v_3 = (2m - i, 0)$ when $i > m$; $v_1 + v_3 = (0, 2n - j)$ when $j > n$), yielding an unconditionally minimal 4-support witness of length $D^{(3)}(R) - 1$.

### 2. 3D Box First-Order Volume-Collapse Ceiling & Exact Attainment Criterion

For every centered three-dimensional box $B = ([-m_1, m_1] \times [-m_2, m_2] \times [-m_3, m_3]) \cap \mathbb{Z}^3 \setminus \{(0, 0, 0)\}$ with $2 \le m_1 \le m_2 \le m_3$, define the shifted-simplex volume ceiling
$$C_3(m_1, m_2, m_3) := 8 m_1 m_2 m_3 + (2m_1 - 1)(2m_2 - 1)(2m_3 - 1) = 16 m_1 m_2 m_3 - 4(m_1 m_2 + m_2 m_3 + m_3 m_1) + 2(m_1 + m_2 + m_3) - 1.$$

- **Universal support-4 ceiling across all ranks 1, 2, 3 (`box3d_davenport4_le_ceiling`):** Although an inscribed regular tetrahedron in $B$ has $6 \operatorname{Vol}(T) = 16 m_1 m_2 m_3$, keeping all four vertices on $|x| = m_1$ (or $|y| = m_2$, or $|z| = m_3$) forces $m_k$ to divide every $3 \times 3$ Cramer minor, collapsing length to $\le 8 m_1 m_2 m_3$. Avoiding a common factor forces at least one shifted coordinate on every axis, which via the cofactor bound drops the maximum normalized volume by the full surface-area term $4(m_1 m_2 + m_2 m_3 + m_3 m_1) - 2(m_1 + m_2 + m_3) + 1$ to $D^{(4)}(B) \le C_3(m_1, m_2, m_3)$ (with rank-1 sequences bounded by $6m_3 - 4$ and coplanar rank-2 sequences bounded via Theorem 1 by $4 m_2 m_3 - 2$).
- **Exact if-and-only-if attainment (`box3d_davenport4_ceiling_iff`, `chiral_plus_prim_iff`):** Equality $6 \operatorname{Vol}(T) = C_3$ locks the four vertices into 16 chiral tetrahedra ($8$ positive, $8$ negative under $(\pm 1)^3$ reflections). A prime-free Bézout ideal witness collapses global primitivity of the four Cramer determinants to a single pair condition:
  $$D^{(4)}(B) = C_3(m_1, m_2, m_3) \iff \gcd(4 m_2 m_3 - 2 m_3 + 1,\; 4 m_3 m_1 - 2 m_1 + 1) = 1 \;\lor\; \gcd(4 m_2 m_3 - 2 m_2 + 1,\; 4 m_1 m_2 - 2 m_1 + 1) = 1.$$
- **3D Cube Obstruction (`cube3d_never_attains_ceiling`):** For every cube $[-m, m]^3$ ($m \ge 2$), both gcds equal $4m^2 - 2m + 1 \ge 13$, so no cube ever achieves $C_3(m, m, m)$ ($D^{(4)}([-m, m]^3) \le C_3(m, m, m) - 1$; concretely $D^{(4)}([-2, 2]^3) = 79 < 91$).
- **Three infinite sharp consecutive families (`box3d_sharp_consecutive_families`):** For every $m \ge 2$, the boxes $(m, m, m + 1)$, $(m, m + 1, m + 1)$, and $(m, m + 1, m + 2)$ all attain $C_3$ identically via closed-form polynomial Bézout identities.

### 3. 3D Support-5 Rank-3 Wall Collapse & Triple-Contraction Asymmetry

- **Chiral 2-vertex intersection rigidity (`two_chiral_sharing_two_eq`):** The four vertex types of a chiral ceiling tetrahedron have disjoint coordinate-magnitude signatures, and all six pairwise coordinate-wise sign products are disjoint between the two chiralities; consequently, any two distinct chiral ceiling tetrahedra share at most one vertex.
- **Unconditional rank-3 support-5 collapse (`box3d_rank3_support5_lt_ceiling`):** At support $s = 5$ in rank 3, $\dim \ker(V) = 5 - 3 = 2$ returns to the universal 2D-cone pigeonhole engine (`int_cone_pigeonhole`). Two distinct support-4 extreme rays of a 5-vector configuration share three vertices and therefore cannot both be chiral ceiling tetrahedra, forcing $L \le C_3(m_1, m_2, m_3) - 1$ for every box $2 \le m_1 \le m_2 \le m_3$.
- **Triple-contraction witness (`box3d_rank3_support5_exists_ceiling_sub_two`):** Unlike the planar case, every one of the six pairwise sums of a chiral ceiling tetrahedron exits $B$ on a shared-sign axis; only the unique triple sum $v_X + v_Y + v_Z = (m_1 - 1, -(m_2 - 1), m_3 - 1)$ cancels all three boundary axes simultaneously and yields an explicit minimal rank-3 support-5 sequence of length $C_3(m_1, m_2, m_3) - 2$ whenever `Box3DAttainsCeiling` holds.

## Open Boundaries Beyond This Study

In two dimensions, support $s = 5$ moves into a three-dimensional kernel cone where the 2D pigeonhole bound $u + v \le d$ fails (the Reeve/Sebő Hilbert-basis regime; empirically on $[-2, 2]^2$, $D^{(3)} = 13$, $D^{(4)} = 12$, and $D^{(5)} = 10$ via $\{(-2,-1), (-2,0), (0,1), (1,-2), (2,2)\}$ with multiplicities $(3,1,1,2,3)$). In three dimensions, the exact second-order drop $C_3 - D^{(4)}(B)$ on obstructed boxes (such as cubes $[-m, m]^3$ and resonant boxes like $(4, 4, 7)$) and the single-unit gap between $C_3 - 2$ and $C_3 - 1$ for rank-3 support-5 sequences remain open.

All results here are derived independently; worldwide publication priority remains unconfirmed.

## Verification

```bash
# Lean 4.36.0 (Init-only, zero warnings, kernel replay)
mkdir -p build
lean -DwarningAsError=true -o build/DavenportSupport4And3DBox.olean DavenportSupport4And3DBox.lean
LEAN_PATH=build lean -DwarningAsError=true -o build/Box3DDavenportSpectrum.olean Box3DDavenportSpectrum.lean
LEAN_PATH=build lean -DwarningAsError=true -o build/Box3DSupport5Collapse.olean Box3DSupport5Collapse.lean

LEAN_PATH=build leanchecker -v DavenportSupport4And3DBox
LEAN_PATH=build leanchecker --fresh DavenportSupport4And3DBox
LEAN_PATH=build leanchecker -v Box3DDavenportSpectrum
LEAN_PATH=build leanchecker --fresh Box3DDavenportSpectrum
LEAN_PATH=build leanchecker -v Box3DSupport5Collapse
LEAN_PATH=build leanchecker --fresh Box3DSupport5Collapse

# Exact-integer Python oracle (three isolated execution modes)
python3 -I -B verify_davenport_support4_and_3d.py
python3 -I -O -B verify_davenport_support4_and_3d.py
python3 -I -B -W error verify_davenport_support4_and_3d.py

# Checksums
sha256sum -c SHA256SUMS
```
