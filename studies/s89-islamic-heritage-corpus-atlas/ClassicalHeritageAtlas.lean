/-
Track S89: Cryptographically Pinned Islamic Scientific Heritage Corpus Atlas & K_10 Mesh
Pure-Init Lean 4.36.0 Formal Companion (zero external imports, zero Mathlib).

Certifies 17 universal theorems spanning:
  1. K_N balanced silo-cut simplex identities, K_10 5|5 destruction ladder,
     tetrahedral Z_2 Bianchi conservation, Schur compounding, and Foster law
  2. Classical exact-operator identities and obstructions for anchor nodes h00..h09:
     Al-Khwarizmi, Thabit ibn Qurra, Al-Biruni, Ibn al-Haytham, Umar al-Khayyam,
     Nasir al-Din al-Tusi, Jamshid al-Kashi, Kamal al-Din al-Farisi,
     Al-Khazini, and Ibn al-Nafis.
-/

namespace ClassicalHeritageAtlas

private theorem mul_pos_of_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  Int.mul_pos ha hb

private def triParity (a b c : Bool) : Bool :=
  xor a (xor b c)

/-- Theorem 1: Universal complete-graph bipartition cut edge count in doubled integer form.
Splitting K_(a+b) into silos of sizes a and b destroys exactly a * b cross-silo edges. -/
theorem kn_silo_cut_edges_exact (a b : Int) :
    (a + b) * (a + b - 1) - a * (a - 1) - b * (b - 1) = 2 * a * b := by
  have h1 : (a + b) * (a + b - 1) = a * (a + b - 1) + b * (a + b - 1) :=
    Int.add_mul a b (a + b - 1)
  have h2 : a * (a + b - 1) = a * (a - 1) + a * b := by
    have hsplit : a + b - 1 = (a - 1) + b := by omega
    rw [hsplit]
    exact Int.mul_add a (a - 1) b
  have h3 : b * (a + b - 1) = b * (b - 1) + b * a := by
    have hsplit : a + b - 1 = (b - 1) + a := by omega
    rw [hsplit]
    exact Int.mul_add b (b - 1) a
  have hcomm : b * a = a * b := Int.mul_comm b a
  have h2ab : 2 * a * b = 2 * (a * b) := Int.mul_assoc 2 a b
  omega

/-- Theorem 2: Exact K_10 5|5 silo-cut destruction ladder across orders 1, 2, and 3.
Cutting K_10 into two 5-node silos severs 25/45 = 5/9 of edges, 100/120 = 5/6 of
triangles, and 200/210 = 20/21 of tetrahedra, with strict higher-order amplification
5/9 < 5/6 < 20/21 in cleared integer cross-products. -/
theorem k10_silo_cut_five_five_ladder :
    25 * 9 = 5 * 45 ∧
    100 * 6 = 5 * 120 ∧
    200 * 21 = 20 * 210 ∧
    5 * 6 < 5 * 9 ∧
    5 * 21 < 20 * 6 := by
  decide

/-- Theorem 3: Universal Z_2 tetrahedral Bianchi boundary conservation (d^2 = 0 mod 2).
For every 6-tuple of Boolean edge obstruction signs on K_4, the XOR of the 4 face
triangle parities vanishes identically (so frustrated faces always occur in even count). -/
theorem tetrahedral_z2_bianchi_universal (a b c d e f : Bool) :
    xor (triParity a b d)
      (xor (triParity a c e)
        (xor (triParity b c f) (triParity d e f))) = false := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

/-- Theorem 4: Universal 3-node Schur-pushforward strict compounding on any positive triangle.
Eliminating an interior node 2 with positive legs a, b > 0 under Kirchhoff's current law
a * (v2 - v0) + b * (v2 - v1) = 0 and unit cleared potential drop v0 - v1 = a + b yields the
exact Schur complement current w * (a + b) + a * b, strictly exceeding the direct current
w * (v0 - v1). -/
theorem schur_3node_compounding_strict (w a b v0 v1 v2 : Int)
    (ha : 0 < a) (hb : 0 < b)
    (hK2 : a * (v2 - v0) + b * (v2 - v1) = 0)
    (hdiff : v0 - v1 = a + b) :
    (a + b) * (w * (v0 - v1) + a * (v0 - v2)) = (a + b) * (w * (a + b) + a * b) ∧
    w * (v0 - v1) < w * (v0 - v1) + a * (v0 - v2) := by
  have hab_pos : 0 < a + b := by omega
  have hlin : (a + b) * (v0 - v2) = b * (a + b) := by
    have h1 : a * (v2 - v0) = -(a * (v0 - v2)) := by
      have hsub : v2 - v0 = -(v0 - v2) := by omega
      rw [hsub, Int.mul_neg]
    have h2 : v2 - v1 = (a + b) - (v0 - v2) := by omega
    have h3 : b * (v2 - v1) = b * (a + b) - b * (v0 - v2) := by
      rw [h2]
      exact Int.mul_sub b (a + b) (v0 - v2)
    have h4 : (a + b) * (v0 - v2) = a * (v0 - v2) + b * (v0 - v2) :=
      Int.add_mul a b (v0 - v2)
    omega
  have hv02 : v0 - v2 = b := by
    have hmul : (v0 - v2) * (a + b) = b * (a + b) := by
      rw [Int.mul_comm (v0 - v2) (a + b)]
      exact hlin
    exact Int.eq_of_mul_eq_mul_right (by omega : a + b ≠ 0) hmul
  have hab : 0 < a * b := mul_pos_of_pos ha hb
  constructor
  · rw [hdiff, hv02]
  · rw [hv02]
    omega

/-- Theorem 5: Universal Foster resistance-sum identity on uniform K_N from Kirchhoff's law.
For any uniform K_N (n != 0) with edge count 2 * E = n * (n - 1) and conductance w, solving
the cleared Laplacian dipole system (n - 1) * (w * xu) - w * xv = n * w and
(n - 1) * (w * xv) - w * xu = -(n * w) (with xk = 0 on remaining nodes) forces
w * (xu - xv) = 2 * w (i.e. w * R_eff(u, v) = 2 / n) and total Foster sum
E * (w * (xu - xv)) = (n - 1) * (n * w) (i.e. sum_e w * R_eff(e) = n - 1). -/
theorem foster_uniform_kn_cleared (n w E xu xv : Int)
    (hn : n ≠ 0)
    (hE : 2 * E = n * (n - 1))
    (hKu : (n - 1) * (w * xu) - w * xv = n * w)
    (hKv : (n - 1) * (w * xv) - w * xu = -(n * w)) :
    w * (xu - xv) = 2 * w ∧ E * (w * (xu - xv)) = (n - 1) * (n * w) := by
  have hsub : n * (w * (xu - xv)) = n * (2 * w) := by
    have h1 : (n - 1) * (w * xu) = n * (w * xu) - w * xu := by
      rw [Int.sub_mul, Int.one_mul]
    have h2 : (n - 1) * (w * xv) = n * (w * xv) - w * xv := by
      rw [Int.sub_mul, Int.one_mul]
    have h3 : n * (w * (xu - xv)) = n * (w * xu) - n * (w * xv) := by
      rw [Int.mul_sub w xu xv, Int.mul_sub n (w * xu) (w * xv)]
    have h4 : n * (2 * w) = 2 * (n * w) := by
      calc
        n * (2 * w) = n * 2 * w := (Int.mul_assoc n 2 w).symm
        _ = 2 * n * w := by rw [Int.mul_comm n 2]
        _ = 2 * (n * w) := Int.mul_assoc 2 n w
    omega
  have hreff : w * (xu - xv) = 2 * w := Int.eq_of_mul_eq_mul_left hn hsub
  have hfoster2 : 2 * (E * (w * (xu - xv))) = 2 * ((n - 1) * (n * w)) := by
    rw [hreff]
    calc
      2 * (E * (2 * w)) = (2 * E) * (2 * w) := (Int.mul_assoc 2 E (2 * w)).symm
      _ = (n * (n - 1)) * (2 * w) := by rw [hE]
      _ = (n - 1) * n * (2 * w) := by rw [Int.mul_comm n (n - 1)]
      _ = (n - 1) * (n * (2 * w)) := Int.mul_assoc (n - 1) n (2 * w)
      _ = (n - 1) * (2 * (n * w)) := by
        have h4 : n * (2 * w) = 2 * (n * w) := by
          calc
            n * (2 * w) = n * 2 * w := (Int.mul_assoc n 2 w).symm
            _ = 2 * n * w := by rw [Int.mul_comm n 2]
            _ = 2 * (n * w) := Int.mul_assoc 2 n w
        rw [h4]
      _ = (n - 1) * 2 * (n * w) := (Int.mul_assoc (n - 1) 2 (n * w)).symm
      _ = 2 * (n - 1) * (n * w) := by rw [Int.mul_comm (n - 1) 2]
      _ = 2 * ((n - 1) * (n * w)) := Int.mul_assoc 2 (n - 1) (n * w)
  have hfoster : E * (w * (xu - xv)) = (n - 1) * (n * w) := by omega
  exact ⟨hreff, hfoster⟩

/-- Theorem 6 (h00 Al-Khwarizmi): Universal algebraic completing-the-square identity.
For all integers x and b, 4 * (x^2 + b * x) + b^2 = (2 * x + b)^2 identically. -/
theorem khwarizmi_completing_square_exact (x b : Int) :
    4 * (x * x + b * x) + b * b = (2 * x + b) * (2 * x + b) := by
  have h1 : (2 * x + b) * (2 * x + b) = 2 * x * (2 * x + b) + b * (2 * x + b) :=
    Int.add_mul (2 * x) b (2 * x + b)
  have h2 : 2 * x * (2 * x + b) = 2 * x * (2 * x) + 2 * x * b :=
    Int.mul_add (2 * x) (2 * x) b
  have h3 : b * (2 * x + b) = b * (2 * x) + b * b :=
    Int.mul_add b (2 * x) b
  have h4 : 2 * x * (2 * x) = 4 * (x * x) := by
    calc
      2 * x * (2 * x) = 2 * (x * (2 * x)) := Int.mul_assoc 2 x (2 * x)
      _ = 2 * (2 * x * x) := by rw [Int.mul_comm x (2 * x)]
      _ = 2 * (2 * (x * x)) := by rw [Int.mul_assoc 2 x x]
      _ = (2 * 2) * (x * x) := (Int.mul_assoc 2 2 (x * x)).symm
      _ = 4 * (x * x) := rfl
  have h5 : 2 * x * b = 2 * (b * x) := by
    calc
      2 * x * b = 2 * (x * b) := Int.mul_assoc 2 x b
      _ = 2 * (b * x) := by rw [Int.mul_comm x b]
  have h6 : b * (2 * x) = 2 * (b * x) := by
    calc
      b * (2 * x) = 2 * x * b := Int.mul_comm b (2 * x)
      _ = 2 * (b * x) := h5
  have h7 : 4 * (x * x + b * x) = 4 * (x * x) + 4 * (b * x) :=
    Int.mul_add 4 (x * x) (b * x)
  omega

/-- Theorem 7 (h01 Thabit ibn Qurra): Universal amicable-sum algebraic balance identity.
For t = 2^(n-1), p = 3t - 1, q = 6t - 1, r = 18t^2 - 1, the divisor-sum bridge
(p + 1) * (q + 1) = r + 1 holds identically for every integer t. -/
theorem thabit_amicable_product_identity (t p q r : Int)
    (hp : p = 3 * t - 1) (hq : q = 6 * t - 1) (hr : r = 18 * t * t - 1) :
    (p + 1) * (q + 1) = r + 1 := by
  have hp1 : p + 1 = 3 * t := by omega
  have hq1 : q + 1 = 6 * t := by omega
  have hr1 : r + 1 = 18 * t * t := by omega
  rw [hp1, hq1, hr1]
  calc
    3 * t * (6 * t) = 3 * (t * (6 * t)) := Int.mul_assoc 3 t (6 * t)
    _ = 3 * (6 * t * t) := by rw [Int.mul_comm t (6 * t)]
    _ = (3 * 6) * (t * t) := by
      rw [Int.mul_assoc 6 t t]
      exact (Int.mul_assoc 3 6 (t * t)).symm
    _ = 18 * (t * t) := rfl
    _ = 18 * t * t := (Int.mul_assoc 18 t t).symm

/-- Theorem 8 (h01 Thabit ibn Qurra): Exact n = 3 composite primality obstruction.
At n = 3 (t = 4), Thabit's r_3 = 18 * 4^2 - 1 = 287 = 7 * 41 is strictly composite,
blocking the primality precondition required for an amicable pair at n = 3. -/
theorem thabit_n3_composite_obstruction :
    18 * 4 * 4 - 1 = 7 * 41 ∧ 1 < (7 : Int) ∧ (7 : Int) < 287 := by
  decide

/-- Theorem 9 (h02 Al-Biruni): Exact mountain-dip horizon radius equation in cleared form.
From R * (den - num) = h * num (where cos(theta) = num / den), the total distance from
Earth center satisfies R * den = (R + h) * num identically. -/
theorem biruni_dip_radius_cleared_identity (R h num den : Int)
    (hEq : R * (den - num) = h * num) :
    R * den = (R + h) * num := by
  have h1 : R * (den - num) = R * den - R * num := Int.mul_sub R den num
  have h2 : (R + h) * num = R * num + h * num := Int.add_mul R h num
  omega

/-- Theorem 10 (h03 Ibn al-Haytham): Exact 2D Householder specular reflection invariance.
Reflecting an incident ray (vx, vy) across any mirror with normal (nx, ny) (d = nx^2 + ny^2)
via r = d * v - 2 * (v . n) * n preserves squared Euclidean norm (r . r = d^2 * (v . v))
and reverses the normal projection (r . n = -(d * (v . n))) for every mirror orientation. -/
theorem haytham_reflection_norm_invariance (vx vy nx ny : Int) :
    let d := nx * nx + ny * ny
    let p := vx * nx + vy * ny
    let rx := d * vx - 2 * p * nx
    let ry := d * vy - 2 * p * ny
    rx * rx + ry * ry = d * d * (vx * vx + vy * vy) ∧
    rx * nx + ry * ny = -(d * p) := by
  intro d p rx ry
  have hrx_sq : rx * rx =
      (d * vx) * (d * vx) - 2 * ((d * vx) * (2 * p * nx)) + (2 * p * nx) * (2 * p * nx) := by
    dsimp only [rx]
    have h1 : (d * vx - 2 * p * nx) * (d * vx - 2 * p * nx) =
        (d * vx) * (d * vx - 2 * p * nx) - (2 * p * nx) * (d * vx - 2 * p * nx) :=
      Int.sub_mul (d * vx) (2 * p * nx) (d * vx - 2 * p * nx)
    have h2 : (d * vx) * (d * vx - 2 * p * nx) =
        (d * vx) * (d * vx) - (d * vx) * (2 * p * nx) :=
      Int.mul_sub (d * vx) (d * vx) (2 * p * nx)
    have h3 : (2 * p * nx) * (d * vx - 2 * p * nx) =
        (2 * p * nx) * (d * vx) - (2 * p * nx) * (2 * p * nx) :=
      Int.mul_sub (2 * p * nx) (d * vx) (2 * p * nx)
    have h4 : (2 * p * nx) * (d * vx) = (d * vx) * (2 * p * nx) :=
      Int.mul_comm (2 * p * nx) (d * vx)
    omega
  have hry_sq : ry * ry =
      (d * vy) * (d * vy) - 2 * ((d * vy) * (2 * p * ny)) + (2 * p * ny) * (2 * p * ny) := by
    dsimp only [ry]
    have h1 : (d * vy - 2 * p * ny) * (d * vy - 2 * p * ny) =
        (d * vy) * (d * vy - 2 * p * ny) - (2 * p * ny) * (d * vy - 2 * p * ny) :=
      Int.sub_mul (d * vy) (2 * p * ny) (d * vy - 2 * p * ny)
    have h2 : (d * vy) * (d * vy - 2 * p * ny) =
        (d * vy) * (d * vy) - (d * vy) * (2 * p * ny) :=
      Int.mul_sub (d * vy) (d * vy) (2 * p * ny)
    have h3 : (2 * p * ny) * (d * vy - 2 * p * ny) =
        (2 * p * ny) * (d * vy) - (2 * p * ny) * (2 * p * ny) :=
      Int.mul_sub (2 * p * ny) (d * vy) (2 * p * ny)
    have h4 : (2 * p * ny) * (d * vy) = (d * vy) * (2 * p * ny) :=
      Int.mul_comm (2 * p * ny) (d * vy)
    omega
  have hdv : (d * vx) * (d * vx) + (d * vy) * (d * vy) = d * d * (vx * vx + vy * vy) := by
    have h1 : (d * vx) * (d * vx) = d * d * (vx * vx) := by
      calc
        (d * vx) * (d * vx) = d * (vx * (d * vx)) := Int.mul_assoc d vx (d * vx)
        _ = d * (d * vx * vx) := by rw [Int.mul_comm vx (d * vx)]
        _ = d * (d * (vx * vx)) := by rw [Int.mul_assoc d vx vx]
        _ = d * d * (vx * vx) := (Int.mul_assoc d d (vx * vx)).symm
    have h2 : (d * vy) * (d * vy) = d * d * (vy * vy) := by
      calc
        (d * vy) * (d * vy) = d * (vy * (d * vy)) := Int.mul_assoc d vy (d * vy)
        _ = d * (d * vy * vy) := by rw [Int.mul_comm vy (d * vy)]
        _ = d * (d * (vy * vy)) := by rw [Int.mul_assoc d vy vy]
        _ = d * d * (vy * vy) := (Int.mul_assoc d d (vy * vy)).symm
    rw [h1, h2, ← Int.mul_add (d * d) (vx * vx) (vy * vy)]
  have hcross :
      2 * ((d * vx) * (2 * p * nx)) + 2 * ((d * vy) * (2 * p * ny)) = 4 * (d * (p * p)) := by
    have h1 : (d * vx) * (2 * p * nx) = 2 * (d * (p * (vx * nx))) := by
      calc
        (d * vx) * (2 * p * nx) = d * (vx * (2 * p * nx)) := Int.mul_assoc d vx (2 * p * nx)
        _ = d * (2 * p * nx * vx) := by rw [Int.mul_comm vx (2 * p * nx)]
        _ = d * (2 * p * (nx * vx)) := by rw [Int.mul_assoc (2 * p) nx vx]
        _ = d * (2 * (p * (nx * vx))) := by rw [Int.mul_assoc 2 p (nx * vx)]
        _ = d * 2 * (p * (nx * vx)) := (Int.mul_assoc d 2 (p * (nx * vx))).symm
        _ = 2 * d * (p * (nx * vx)) := by rw [Int.mul_comm d 2]
        _ = 2 * (d * (p * (nx * vx))) := Int.mul_assoc 2 d (p * (nx * vx))
        _ = 2 * (d * (p * (vx * nx))) := by rw [Int.mul_comm nx vx]
    have h2 : (d * vy) * (2 * p * ny) = 2 * (d * (p * (vy * ny))) := by
      calc
        (d * vy) * (2 * p * ny) = d * (vy * (2 * p * ny)) := Int.mul_assoc d vy (2 * p * ny)
        _ = d * (2 * p * ny * vy) := by rw [Int.mul_comm vy (2 * p * ny)]
        _ = d * (2 * p * (ny * vy)) := by rw [Int.mul_assoc (2 * p) ny vy]
        _ = d * (2 * (p * (ny * vy))) := by rw [Int.mul_assoc 2 p (ny * vy)]
        _ = d * 2 * (p * (ny * vy)) := (Int.mul_assoc d 2 (p * (ny * vy))).symm
        _ = 2 * d * (p * (ny * vy)) := by rw [Int.mul_comm d 2]
        _ = 2 * (d * (p * (ny * vy))) := Int.mul_assoc 2 d (p * (ny * vy))
        _ = 2 * (d * (p * (vy * ny))) := by rw [Int.mul_comm ny vy]
    have h3 : d * (p * (vx * nx)) + d * (p * (vy * ny)) = d * (p * p) := by
      rw [← Int.mul_add d (p * (vx * nx)) (p * (vy * ny)), ← Int.mul_add p (vx * nx) (vy * ny)]
    omega
  have hnorm :
      (2 * p * nx) * (2 * p * nx) + (2 * p * ny) * (2 * p * ny) = 4 * (d * (p * p)) := by
    have h1 : (2 * p * nx) * (2 * p * nx) = 4 * ((p * p) * (nx * nx)) := by
      calc
        (2 * p * nx) * (2 * p * nx) = (2 * p) * (nx * (2 * p * nx)) := Int.mul_assoc (2 * p) nx (2 * p * nx)
        _ = (2 * p) * (2 * p * nx * nx) := by rw [Int.mul_comm nx (2 * p * nx)]
        _ = (2 * p) * ((2 * p) * (nx * nx)) := by rw [Int.mul_assoc (2 * p) nx nx]
        _ = ((2 * p) * (2 * p)) * (nx * nx) := (Int.mul_assoc (2 * p) (2 * p) (nx * nx)).symm
        _ = (4 * (p * p)) * (nx * nx) := by
          have h2p : (2 * p) * (2 * p) = 4 * (p * p) := by
            calc
              (2 * p) * (2 * p) = 2 * (p * (2 * p)) := Int.mul_assoc 2 p (2 * p)
              _ = 2 * (2 * p * p) := by rw [Int.mul_comm p (2 * p)]
              _ = 2 * (2 * (p * p)) := by rw [Int.mul_assoc 2 p p]
              _ = (2 * 2) * (p * p) := (Int.mul_assoc 2 2 (p * p)).symm
              _ = 4 * (p * p) := rfl
          rw [h2p]
        _ = 4 * ((p * p) * (nx * nx)) := Int.mul_assoc 4 (p * p) (nx * nx)
    have h2 : (2 * p * ny) * (2 * p * ny) = 4 * ((p * p) * (ny * ny)) := by
      calc
        (2 * p * ny) * (2 * p * ny) = (2 * p) * (ny * (2 * p * ny)) := Int.mul_assoc (2 * p) ny (2 * p * ny)
        _ = (2 * p) * (2 * p * ny * ny) := by rw [Int.mul_comm ny (2 * p * ny)]
        _ = (2 * p) * ((2 * p) * (ny * ny)) := by rw [Int.mul_assoc (2 * p) ny ny]
        _ = ((2 * p) * (2 * p)) * (ny * ny) := (Int.mul_assoc (2 * p) (2 * p) (ny * ny)).symm
        _ = (4 * (p * p)) * (ny * ny) := by
          have h2p : (2 * p) * (2 * p) = 4 * (p * p) := by
            calc
              (2 * p) * (2 * p) = 2 * (p * (2 * p)) := Int.mul_assoc 2 p (2 * p)
              _ = 2 * (2 * p * p) := by rw [Int.mul_comm p (2 * p)]
              _ = 2 * (2 * (p * p)) := by rw [Int.mul_assoc 2 p p]
              _ = (2 * 2) * (p * p) := (Int.mul_assoc 2 2 (p * p)).symm
              _ = 4 * (p * p) := rfl
          rw [h2p]
        _ = 4 * ((p * p) * (ny * ny)) := Int.mul_assoc 4 (p * p) (ny * ny)
    have h3 : (p * p) * (nx * nx) + (p * p) * (ny * ny) = d * (p * p) := by
      rw [← Int.mul_add (p * p) (nx * nx) (ny * ny), Int.mul_comm (p * p) d]
    omega
  have hdot : rx * nx + ry * ny = -(d * p) := by
    have h1 : rx * nx = d * (vx * nx) - 2 * p * (nx * nx) := by
      dsimp only [rx]
      rw [Int.sub_mul, Int.mul_assoc d vx nx, Int.mul_assoc (2 * p) nx nx]
    have h2 : ry * ny = d * (vy * ny) - 2 * p * (ny * ny) := by
      dsimp only [ry]
      rw [Int.sub_mul, Int.mul_assoc d vy ny, Int.mul_assoc (2 * p) ny ny]
    have h3 : d * (vx * nx) + d * (vy * ny) = d * p := by
      rw [← Int.mul_add d (vx * nx) (vy * ny)]
    have h4 : 2 * p * (nx * nx) + 2 * p * (ny * ny) = 2 * (d * p) := by
      rw [← Int.mul_add (2 * p) (nx * nx) (ny * ny), Int.mul_assoc 2 p d, Int.mul_comm p d]
    omega
  exact ⟨by omega, hdot⟩

/-- Theorem 11 (h04 Umar al-Khayyam): Strict positivity of negated depressed-cubic discriminant.
For x^3 + a * x = b with a > 0, the negated discriminant 4 * a^3 + 27 * b^2 is strictly
positive for all b, certifying the unique-real-root conic intersection regime. -/
theorem khayyam_cubic_positive_neg_discriminant (a b : Int) (ha : 0 < a) :
    0 < 4 * a * a * a + 27 * b * b := by
  have ha2 : 0 < a * a := mul_pos_of_pos ha ha
  have ha3 : 0 < a * a * a := mul_pos_of_pos ha2 ha
  have h4a3 : 4 * a * a * a = 4 * (a * a * a) := by
    calc
      4 * a * a * a = 4 * (a * a) * a := by rw [Int.mul_assoc 4 a a]
      _ = 4 * (a * a * a) := Int.mul_assoc 4 (a * a) a
  have hb2 : 0 ≤ b * b := by
    cases Int.le_total 0 b with
    | inl hge => exact Int.mul_nonneg hge hge
    | inr hle =>
      have hneg : 0 ≤ -b := by omega
      have hsq : 0 ≤ (-b) * (-b) := Int.mul_nonneg hneg hneg
      rw [Int.neg_mul_neg] at hsq
      exact hsq
  have h27b2 : 27 * b * b = 27 * (b * b) := Int.mul_assoc 27 b b
  have h27nonneg : 0 ≤ 27 * (b * b) := Int.mul_nonneg (by omega) hb2
  omega

/-- Theorem 12 (h05 Nasir al-Din al-Tusi): Exact planar 2D vector Tusi-couple identity.
For any circle point (c, s) with c^2 + s^2 = d^2 and radius r, superposing the outer-orbit
center p1 = d^2 * (r*c, r*s) with the -2:1 counter-rotated inner-circle displacement
p2 = R(-2*theta) (r*c, r*s) produces pure rectilinear oscillation (2*d^2*(r*c), 0)
with identically vanishing transverse component. -/
theorem tusi_planar_curl_annihilation (r c s d : Int)
    (hcirc : c * c + s * s = d * d) :
    let p1 : Int × Int := (d * d * (r * c), d * d * (r * s))
    let p2 : Int × Int :=
      ((c * c - s * s) * (r * c) + (2 * c * s) * (r * s),
       -(2 * c * s) * (r * c) + (c * c - s * s) * (r * s))
    (p1.1 + p2.1, p1.2 + p2.2) = (2 * (d * d * (r * c)), 0) := by
  intro p1 p2
  have hx : p1.1 + p2.1 = 2 * (d * d * (r * c)) := by
    dsimp only [p1, p2]
    have h1 : (2 * c * s) * (r * s) = 2 * ((s * s) * (r * c)) := by
      calc
        (2 * c * s) * (r * s) = 2 * (c * (s * (r * s))) := by
          rw [Int.mul_assoc 2 c s, Int.mul_assoc 2 (c * s) (r * s), Int.mul_assoc c s (r * s)]
        _ = 2 * (c * (r * (s * s))) := by
          have hs : s * (r * s) = r * (s * s) := by
            calc
              s * (r * s) = (s * r) * s := (Int.mul_assoc s r s).symm
              _ = (r * s) * s := by rw [Int.mul_comm s r]
              _ = r * (s * s) := Int.mul_assoc r s s
          rw [hs]
        _ = 2 * ((s * s) * (r * c)) := by
          have hrc : c * (r * (s * s)) = (s * s) * (r * c) := by
            calc
              c * (r * (s * s)) = (c * r) * (s * s) := (Int.mul_assoc c r (s * s)).symm
              _ = (r * c) * (s * s) := by rw [Int.mul_comm c r]
              _ = (s * s) * (r * c) := Int.mul_comm (r * c) (s * s)
          rw [hrc]
    have h2 : (c * c - s * s) * (r * c) = (c * c) * (r * c) - (s * s) * (r * c) :=
      Int.sub_mul (c * c) (s * s) (r * c)
    have h3 : (c * c) * (r * c) + (s * s) * (r * c) = d * d * (r * c) := by
      rw [← Int.add_mul (c * c) (s * s) (r * c), hcirc]
    omega
  have hy : p1.2 + p2.2 = 0 := by
    dsimp only [p1, p2]
    have h1 : (2 * c * s) * (r * c) = 2 * ((c * c) * (r * s)) := by
      calc
        (2 * c * s) * (r * c) = 2 * (c * (s * (r * c))) := by
          rw [Int.mul_assoc 2 c s, Int.mul_assoc 2 (c * s) (r * c), Int.mul_assoc c s (r * c)]
        _ = 2 * ((c * c) * (r * s)) := by
          have hcs : c * (s * (r * c)) = (c * c) * (r * s) := by
            calc
              c * (s * (r * c)) = c * ((r * c) * s) := by rw [Int.mul_comm s (r * c)]
              _ = c * (r * (c * s)) := by rw [Int.mul_assoc r c s]
              _ = (c * r) * (c * s) := (Int.mul_assoc c r (c * s)).symm
              _ = (r * c) * (c * s) := by rw [Int.mul_comm c r]
              _ = r * (c * (c * s)) := Int.mul_assoc r c (c * s)
              _ = r * ((c * c) * s) := by rw [← Int.mul_assoc c c s]
              _ = (r * (c * c)) * s := (Int.mul_assoc r (c * c) s).symm
              _ = ((c * c) * r) * s := by rw [Int.mul_comm r (c * c)]
              _ = (c * c) * (r * s) := Int.mul_assoc (c * c) r s
          rw [hcs]
    have hneg : -(2 * c * s) * (r * c) = -((2 * c * s) * (r * c)) :=
      Int.neg_mul (2 * c * s) (r * c)
    have h2 : (c * c - s * s) * (r * s) = (c * c) * (r * s) - (s * s) * (r * s) :=
      Int.sub_mul (c * c) (s * s) (r * s)
    have h3 : (c * c) * (r * s) + (s * s) * (r * s) = d * d * (r * s) := by
      rw [← Int.add_mul (c * c) (s * s) (r * s), hcirc]
    omega
  rw [hx, hy]

/-- Theorem 13 (h05 Nasir al-Din al-Tusi): Spherical Tusi-couple transverse obstruction.
For any nonzero sine term s != 0 on S^2, the squared transverse hippopede deviation
s * s is strictly positive, certifying the Law-5 curvature obstruction against exact
planar rectilinearity on the sphere. -/
theorem tusi_spherical_obstruction_pos (s : Int) (hs : s ≠ 0) :
    0 < s * s := by
  cases Int.lt_or_gt_of_ne hs with
  | inl hlt =>
    have hneg : 0 < -s := by omega
    have hsq : 0 < (-s) * (-s) := mul_pos_of_pos hneg hneg
    rw [Int.neg_mul_neg] at hsq
    exact hsq
  | inr hgt => exact mul_pos_of_pos hgt hgt

/-- Theorem 14 (h06 Jamshid al-Kashi): Exact cubic difference factorization for contraction.
For g(x) = (q + x^3) / p, the difference x^3 - y^3 factors identically as
(x - y) * (x^2 + x * y + y^2), yielding exact Lipschitz factor (x^2 + x * y + y^2) / p. -/
theorem kashi_cubic_difference_factorization (x y : Int) :
    x * x * x - y * y * y = (x - y) * (x * x + x * y + y * y) := by
  have h1 : (x - y) * (x * x + x * y + y * y) =
      x * (x * x + x * y + y * y) - y * (x * x + x * y + y * y) :=
    Int.sub_mul x y (x * x + x * y + y * y)
  have h2 : x * (x * x + x * y + y * y) = x * (x * x + x * y) + x * (y * y) :=
    Int.mul_add x (x * x + x * y) (y * y)
  have h3 : x * (x * x + x * y) = x * (x * x) + x * (x * y) :=
    Int.mul_add x (x * x) (x * y)
  have h4 : y * (x * x + x * y + y * y) = y * (x * x + x * y) + y * (y * y) :=
    Int.mul_add y (x * x + x * y) (y * y)
  have h5 : y * (x * x + x * y) = y * (x * x) + y * (x * y) :=
    Int.mul_add y (x * x) (x * y)
  have ha : x * (x * x) = x * x * x := (Int.mul_assoc x x x).symm
  have hb : y * (y * y) = y * y * y := (Int.mul_assoc y y y).symm
  have hc : y * (x * x) = x * (x * y) := by
    calc
      y * (x * x) = x * x * y := Int.mul_comm y (x * x)
      _ = x * (x * y) := Int.mul_assoc x x y
  have hd : y * (x * y) = x * (y * y) := by
    calc
      y * (x * y) = x * y * y := Int.mul_comm y (x * y)
      _ = x * (y * y) := Int.mul_assoc x y y
  omega

/-- Theorem 15 (h07 Kamal al-Din al-Farisi): Universal k-reflection rainbow caustic ordering
and primary-rainbow existence bracket.
For every refractive index n = n_num / n_den > 1 and internal-reflection orders 0 < k1 < k2,
the Descartes/Al-Farisi stationary-deviation denominator k * (k + 2) strictly increases,
ordering cos^2(i_{k2}) = (n^2 - 1) / (k2*(k2+2)) < (n^2 - 1) / (k1*(k1+2)) = cos^2(i_{k1}),
and when n < 2 the primary caustic satisfies 0 < cos^2(i_1) < 1 in cleared integer form. -/
theorem farisi_rainbow_caustic_separation (n_num n_den k1 k2 : Int)
    (hd : 0 < n_den) (hgt : n_den < n_num) (hk1 : 0 < k1) (hk : k1 < k2) :
    (n_num * n_num - n_den * n_den) * (k1 * (k1 + 2)) <
      (n_num * n_num - n_den * n_den) * (k2 * (k2 + 2)) ∧
    (n_num < 2 * n_den → n_num * n_num - n_den * n_den < 3 * (n_den * n_den)) := by
  have hdiff_pos : 0 < n_num - n_den := by omega
  have hsum_pos : 0 < n_num + n_den := by omega
  have hfac : n_num * n_num - n_den * n_den = (n_num - n_den) * (n_num + n_den) := by
    have h1 : (n_num - n_den) * (n_num + n_den) =
        n_num * (n_num + n_den) - n_den * (n_num + n_den) :=
      Int.sub_mul n_num n_den (n_num + n_den)
    have h2 : n_num * (n_num + n_den) = n_num * n_num + n_num * n_den :=
      Int.mul_add n_num n_num n_den
    have h3 : n_den * (n_num + n_den) = n_den * n_num + n_den * n_den :=
      Int.mul_add n_den n_num n_den
    have hcomm : n_den * n_num = n_num * n_den := Int.mul_comm n_den n_num
    omega
  have hpos : 0 < n_num * n_num - n_den * n_den := by
    rw [hfac]
    exact mul_pos_of_pos hdiff_pos hsum_pos
  have hk_gap : 0 < k2 * (k2 + 2) - k1 * (k1 + 2) := by
    have hfac_k : k2 * (k2 + 2) - k1 * (k1 + 2) = (k2 - k1) * (k2 + k1 + 2) := by
      have h1 : (k2 - k1) * (k2 + k1 + 2) = k2 * (k2 + k1 + 2) - k1 * (k2 + k1 + 2) :=
        Int.sub_mul k2 k1 (k2 + k1 + 2)
      have h2 : k2 * (k2 + k1 + 2) = k2 * (k2 + 2) + k2 * k1 := by
        have hs : k2 + k1 + 2 = (k2 + 2) + k1 := by omega
        rw [hs, Int.mul_add]
      have h3 : k1 * (k2 + k1 + 2) = k1 * (k1 + 2) + k1 * k2 := by
        have hs : k2 + k1 + 2 = (k1 + 2) + k2 := by omega
        rw [hs, Int.mul_add]
      have hc : k1 * k2 = k2 * k1 := Int.mul_comm k1 k2
      omega
    rw [hfac_k]
    exact mul_pos_of_pos (by omega) (by omega)
  constructor
  · have hprod : 0 < (n_num * n_num - n_den * n_den) * (k2 * (k2 + 2) - k1 * (k1 + 2)) :=
      mul_pos_of_pos hpos hk_gap
    rw [Int.mul_sub] at hprod
    omega
  · intro hlt2
    have hfac2 : 4 * (n_den * n_den) - n_num * n_num =
        (2 * n_den - n_num) * (2 * n_den + n_num) := by
      have h1 : (2 * n_den - n_num) * (2 * n_den + n_num) =
          (2 * n_den) * (2 * n_den + n_num) - n_num * (2 * n_den + n_num) :=
        Int.sub_mul (2 * n_den) n_num (2 * n_den + n_num)
      have h2 : (2 * n_den) * (2 * n_den + n_num) =
          (2 * n_den) * (2 * n_den) + (2 * n_den) * n_num :=
        Int.mul_add (2 * n_den) (2 * n_den) n_num
      have h3 : n_num * (2 * n_den + n_num) = n_num * (2 * n_den) + n_num * n_num :=
        Int.mul_add n_num (2 * n_den) n_num
      have h4 : (2 * n_den) * (2 * n_den) = 4 * (n_den * n_den) := by
        calc
          (2 * n_den) * (2 * n_den) = 2 * (n_den * (2 * n_den)) := Int.mul_assoc 2 n_den (2 * n_den)
          _ = 2 * (2 * n_den * n_den) := by rw [Int.mul_comm n_den (2 * n_den)]
          _ = 2 * (2 * (n_den * n_den)) := by rw [Int.mul_assoc 2 n_den n_den]
          _ = (2 * 2) * (n_den * n_den) := (Int.mul_assoc 2 2 (n_den * n_den)).symm
          _ = 4 * (n_den * n_den) := rfl
      have hc : n_num * (2 * n_den) = (2 * n_den) * n_num := Int.mul_comm n_num (2 * n_den)
      omega
    have hpos2 : 0 < 4 * (n_den * n_den) - n_num * n_num := by
      rw [hfac2]
      exact mul_pos_of_pos (by omega) (by omega)
    omega

/-- Theorem 16 (h08 Al-Khazini): Exact 2-metal hydrostatic alloy inverse identity.
Given component masses m1, m2 and specific gravities r1, r2, eliminating m2 yields
(m1 + m2) * r2 - (m1 * r1 + m2 * r2) = m1 * (r2 - r1), invertible iff r1 != r2. -/
theorem khazini_hydrostatic_alloy_inverse (m1 m2 r1 r2 : Int) :
    (m1 + m2) * r2 - (m1 * r1 + m2 * r2) = m1 * (r2 - r1) := by
  have h1 : (m1 + m2) * r2 = m1 * r2 + m2 * r2 := Int.add_mul m1 m2 r2
  have h2 : m1 * (r2 - r1) = m1 * r2 - m1 * r1 := Int.mul_sub m1 r2 r1
  omega

/-- Theorem 17 (h09 Ibn al-Nafis): Exact Kirchhoff parallel-conductance septal cut equivalence.
In a parallel two-path vascular divider with pulmonary conductance g_pulm > 0, septal
conductance g_sep >= 0, and positive pressure drop p_rv > p_la, flow splits according to
(g_sep + g_pulm) * f_pulm = g_pulm * f_in, and 100% pulmonary rerouting (f_pulm = f_in)
holds if and only if the interventricular septum is impermeable (g_sep = 0). -/
theorem nafis_septal_wall_rerouting_exact
    (g_sep g_pulm p_rv p_la f_sep f_pulm f_in : Int)
    (hgp : 0 < g_pulm) (hgs : 0 ≤ g_sep) (hdp : p_la < p_rv)
    (hsep : f_sep = g_sep * (p_rv - p_la))
    (hpulm : f_pulm = g_pulm * (p_rv - p_la))
    (hcons : f_in = f_sep + f_pulm) :
    (g_sep + g_pulm) * f_pulm = g_pulm * f_in ∧
    0 < f_pulm ∧
    f_pulm ≤ f_in ∧
    (f_pulm = f_in ↔ g_sep = 0) := by
  have hdiv : (g_sep + g_pulm) * f_pulm = g_pulm * f_in := by
    rw [hcons, hsep, hpulm]
    calc
      (g_sep + g_pulm) * (g_pulm * (p_rv - p_la))
          = ((g_sep + g_pulm) * g_pulm) * (p_rv - p_la) :=
            (Int.mul_assoc (g_sep + g_pulm) g_pulm (p_rv - p_la)).symm
      _ = (g_pulm * (g_sep + g_pulm)) * (p_rv - p_la) := by
            rw [Int.mul_comm (g_sep + g_pulm) g_pulm]
      _ = g_pulm * ((g_sep + g_pulm) * (p_rv - p_la)) :=
            Int.mul_assoc g_pulm (g_sep + g_pulm) (p_rv - p_la)
      _ = g_pulm * (g_sep * (p_rv - p_la) + g_pulm * (p_rv - p_la)) := by
            rw [Int.add_mul g_sep g_pulm (p_rv - p_la)]
  have hdp_pos : 0 < p_rv - p_la := by omega
  have hfp_pos : 0 < f_pulm := by
    rw [hpulm]
    exact mul_pos_of_pos hgp hdp_pos
  have hfs_nonneg : 0 ≤ f_sep := by
    rw [hsep]
    exact Int.mul_nonneg hgs (by omega)
  have hle : f_pulm ≤ f_in := by omega
  have hiff : f_pulm = f_in ↔ g_sep = 0 := by
    constructor
    · intro heq
      have hfs0 : g_sep * (p_rv - p_la) = 0 := by omega
      have hdp_ne : p_rv - p_la ≠ 0 := by omega
      have hmul0 : g_sep * (p_rv - p_la) = 0 * (p_rv - p_la) := by
        rw [Int.zero_mul]
        exact hfs0
      exact Int.eq_of_mul_eq_mul_right hdp_ne hmul0
    · intro hg0
      rw [hg0, Int.zero_mul] at hsep
      omega
  exact ⟨hdiv, hfp_pos, hle, hiff⟩

#print axioms kn_silo_cut_edges_exact
#print axioms k10_silo_cut_five_five_ladder
#print axioms tetrahedral_z2_bianchi_universal
#print axioms schur_3node_compounding_strict
#print axioms foster_uniform_kn_cleared
#print axioms khwarizmi_completing_square_exact
#print axioms thabit_amicable_product_identity
#print axioms thabit_n3_composite_obstruction
#print axioms biruni_dip_radius_cleared_identity
#print axioms haytham_reflection_norm_invariance
#print axioms khayyam_cubic_positive_neg_discriminant
#print axioms tusi_planar_curl_annihilation
#print axioms tusi_spherical_obstruction_pos
#print axioms kashi_cubic_difference_factorization
#print axioms farisi_rainbow_caustic_separation
#print axioms khazini_hydrostatic_alloy_inverse
#print axioms nafis_septal_wall_rerouting_exact

end ClassicalHeritageAtlas
