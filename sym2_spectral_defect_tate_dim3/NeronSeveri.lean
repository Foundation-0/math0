/-
The intersection lattice spanned by the two fibres, the diagonal and one graph
on `E × E`.

A class is written `x = f1·F₁ + f2·F₂ + dg·Δ + gr·Γ_φ`, where `F₁ = {0} × E`,
`F₂ = E × {0}`, `Δ` is the diagonal and `Γ_φ` is the graph of an endomorphism
`φ` of degree `d` and trace `t`. The geometric input is the Gram matrix

    F₁·F₂ = F₁·Δ = F₂·Δ = F₁·Γ = 1,  F₂·Γ = d,  Δ·Γ = deg(1 - φ) = 1 + d - t,

with all four classes of square zero. Everything below is integer algebra on
that matrix. Setting `gr = 0` gives the rank-three lattice of a curve without
complex multiplication.
-/

namespace NeronSeveri

/-- Coefficients of `F₁, F₂, Δ, Γ_φ`. -/
structure V4 where
  f1 : Int
  f2 : Int
  dg : Int
  gr : Int
deriving DecidableEq, Repr

instance : Add V4 := ⟨fun x y => ⟨x.f1 + y.f1, x.f2 + y.f2, x.dg + y.dg, x.gr + y.gr⟩⟩
instance : Sub V4 := ⟨fun x y => ⟨x.f1 - y.f1, x.f2 - y.f2, x.dg - y.dg, x.gr - y.gr⟩⟩

/-- Integer multiple of a class. -/
def smul (k : Int) (x : V4) : V4 := ⟨k * x.f1, k * x.f2, k * x.dg, k * x.gr⟩

@[simp] theorem add_f1 (x y : V4) : (x + y).f1 = x.f1 + y.f1 := rfl
@[simp] theorem add_f2 (x y : V4) : (x + y).f2 = x.f2 + y.f2 := rfl
@[simp] theorem add_dg (x y : V4) : (x + y).dg = x.dg + y.dg := rfl
@[simp] theorem add_gr (x y : V4) : (x + y).gr = x.gr + y.gr := rfl
@[simp] theorem sub_f1 (x y : V4) : (x - y).f1 = x.f1 - y.f1 := rfl
@[simp] theorem sub_f2 (x y : V4) : (x - y).f2 = x.f2 - y.f2 := rfl
@[simp] theorem sub_dg (x y : V4) : (x - y).dg = x.dg - y.dg := rfl
@[simp] theorem sub_gr (x y : V4) : (x - y).gr = x.gr - y.gr := rfl
@[simp] theorem smul_f1 (k : Int) (x : V4) : (smul k x).f1 = k * x.f1 := rfl
@[simp] theorem smul_f2 (k : Int) (x : V4) : (smul k x).f2 = k * x.f2 := rfl
@[simp] theorem smul_dg (k : Int) (x : V4) : (smul k x).dg = k * x.dg := rfl
@[simp] theorem smul_gr (k : Int) (x : V4) : (smul k x).gr = k * x.gr := rfl

theorem coords_ext_iff {x y : V4} : x = y ↔ x.f1 = y.f1 ∧ x.f2 = y.f2 ∧ x.dg = y.dg ∧ x.gr = y.gr := by
  cases x; cases y; simp

/-- The intersection pairing with Gram matrix `G₄(t, d)`. -/
def bil (t d : Int) (x y : V4) : Int :=
  x.f1 * (y.f2 + y.dg + y.gr) + x.f2 * (y.f1 + y.dg + d * y.gr)
  + x.dg * (y.f1 + y.f2 + (1 + d - t) * y.gr)
  + x.gr * (y.f1 + d * y.f2 + (1 + d - t) * y.dg)

/-- Self-intersection. -/
def Q (t d : Int) (x : V4) : Int := bil t d x x

/-- The Cauchy–Schwarz gap `4d - t²`; for a complex multiplication it is the
norm of `2φ - t`. -/
def disc (t d : Int) : Int := 4 * d - t * t

def F1 : V4 := ⟨1, 0, 0, 0⟩
def F2 : V4 := ⟨0, 1, 0, 0⟩
def Dg : V4 := ⟨0, 0, 1, 0⟩
def Gm : V4 := ⟨0, 0, 0, 1⟩
/-- `U = Δ - F₁ - F₂`. -/
def U : V4 := ⟨-1, -1, 1, 0⟩
/-- `W = Γ_φ - d·F₁ - F₂`. -/
def W (d : Int) : V4 := ⟨-d, -1, 0, 1⟩
/-- Product polarization `H₀ = F₁ + F₂`. -/
def H0 : V4 := ⟨1, 1, 0, 0⟩
/-- `H₁ = F₁ + F₂ + Δ`. -/
def H1 : V4 := ⟨1, 1, 1, 0⟩
/-- `2R = 2W - tU`, twice the component of `Γ_φ` orthogonal to `F₁, F₂, Δ`. -/
def twoR (t d : Int) : V4 := ⟨t - 2 * d, t - 2, -t, 2⟩
/-- The class `Γ_φ - 2R`; it has the intersection numbers of the graph of the
conjugate `φ̄ = t - φ`. -/
def GmBar (t d : Int) : V4 := ⟨2 * d - t, 2 - t, t, -1⟩

/-! ### Gram matrix and determinants -/

def det3 (a b c d e f g h i : Int) : Int :=
  a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)

def det4 (a b c d e f g h i j k l m n o p : Int) : Int :=
  a * det3 f g h j k l n o p - b * det3 e g h i k l m o p
  + c * det3 e f h i j l m n p - d * det3 e f g i j k m n o

theorem bil_symm (t d : Int) (x y : V4) : bil t d x y = bil t d y x := by
  simp only [bil]; grind

theorem gram_table (t d : Int) :
    Q t d F1 = 0 ∧ Q t d F2 = 0 ∧ Q t d Dg = 0 ∧ Q t d Gm = 0 ∧
    bil t d F1 F2 = 1 ∧ bil t d F1 Dg = 1 ∧ bil t d F2 Dg = 1 ∧
    bil t d F1 Gm = 1 ∧ bil t d F2 Gm = d ∧ bil t d Dg Gm = 1 + d - t := by
  simp only [Q, bil, F1, F2, Dg, Gm]; grind

/-- Non-CM Gram matrix `J₃ - I₃`: determinant `2`. -/
theorem gram3_det : det3 0 1 1 1 0 1 1 1 0 = 2 := by decide

/-- Characteristic polynomial of `J₃ - I₃`: `det(G - λ) = -(λ - 2)(λ + 1)²`. -/
theorem gram3_charpoly (l : Int) :
    det3 (0 - l) 1 1 1 (0 - l) 1 1 1 (0 - l) = -((l - 2) * (l + 1) * (l + 1)) := by
  simp only [det3]; grind

/-- Explicit eigenvectors: `(1,1,1)` for `2`, `(1,-1,0)` and `(1,0,-1)` for `-1`. -/
theorem gram3_eigenvectors (t d : Int) :
    (bil t d F1 H1 = 2 ∧ bil t d F2 H1 = 2 ∧ bil t d Dg H1 = 2) ∧
    (bil t d F1 ⟨1, -1, 0, 0⟩ = -1 ∧ bil t d F2 ⟨1, -1, 0, 0⟩ = 1 ∧
      bil t d Dg ⟨1, -1, 0, 0⟩ = 0) ∧
    (bil t d F1 ⟨1, 0, -1, 0⟩ = -1 ∧ bil t d F2 ⟨1, 0, -1, 0⟩ = 0 ∧
      bil t d Dg ⟨1, 0, -1, 0⟩ = 1) := by
  simp only [bil, F1, F2, Dg, H1]; grind

/-- Rank-four Gram determinant: `det G₄ = t² - 4d = -disc`. -/
theorem gram4_det (t d : Int) :
    det4 0 1 1 1 1 0 1 d 1 1 0 (1 + d - t) 1 d (1 + d - t) 0 = -disc t d := by
  simp only [det4, det3, disc]; grind

/-! ### Completed squares and the Hodge index theorem -/

/-- Coordinates in the basis `F₁, F₂, U, W`. -/
def ca (d : Int) (x : V4) : Int := x.f1 + x.dg + d * x.gr
def cb (x : V4) : Int := x.f2 + x.dg + x.gr

theorem coords_reconstruct (d : Int) (x : V4) :
    x = smul (ca d x) F1 + smul (cb x) F2 + smul x.dg U + smul x.gr (W d) := by
  rw [coords_ext_iff]; simp only [ca, cb, add_f1, add_f2, add_dg, add_gr, smul_f1, smul_f2,
    smul_dg, smul_gr, F1, F2, U, W]; grind

/-- `2Q(v) = 4ab - (2z + tw)² - (4d - t²)w²`. -/
theorem two_Q_completed (t d : Int) (x : V4) :
    2 * Q t d x = 4 * ca d x * cb x - (2 * x.dg + t * x.gr) * (2 * x.dg + t * x.gr)
      - disc t d * x.gr * x.gr := by
  simp only [Q, bil, ca, cb, disc]; grind

theorem H0_pairing (t d : Int) (x : V4) : bil t d H0 x = ca d x + cb x := by
  simp only [bil, H0, ca, cb]; grind

theorem H1_pairing (t d : Int) (x : V4) :
    bil t d H1 x = 2 * (ca d x + cb x) - (2 * x.dg + t * x.gr) := by
  simp only [bil, H1, ca, cb]; grind

theorem Q_H0 (t d : Int) : Q t d H0 = 2 := by simp only [Q, bil, H0]; grind
theorem Q_H1 (t d : Int) : Q t d H1 = 6 := by simp only [Q, bil, H1]; grind

theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have := Int.mul_nonneg (Int.neg_nonneg_of_nonpos h) (Int.neg_nonneg_of_nonpos h)
    simpa [Int.neg_mul_neg] using this

theorem sq_eq_zero {x : Int} (h : x * x = 0) : x = 0 := by
  rcases Int.mul_eq_zero.mp h with h | h <;> exact h

/-- On `H₀^⊥`: `-2Q(v) = 4a² + (2z + tw)² + (4d - t²)w²`. -/
theorem neg_two_Q_on_H0perp (t d : Int) (x : V4) (hx : bil t d H0 x = 0) :
    -(2 * Q t d x) = 4 * (ca d x * ca d x) + (2 * x.dg + t * x.gr) * (2 * x.dg + t * x.gr)
      + disc t d * (x.gr * x.gr) := by
  have h1 := two_Q_completed t d x
  have h2 := H0_pairing t d x
  have hb : cb x = -ca d x := by omega
  rw [h1, hb]; grind

/-- On `H₁^⊥`: `-2Q(v) = (2a + b)² + 3b² + (4d - t²)w²`. -/
theorem neg_two_Q_on_H1perp (t d : Int) (x : V4) (hx : bil t d H1 x = 0) :
    -(2 * Q t d x) = (2 * ca d x + cb x) * (2 * ca d x + cb x) + 3 * (cb x * cb x)
      + disc t d * (x.gr * x.gr) := by
  have h1 := two_Q_completed t d x
  have h2 := H1_pairing t d x
  have hz : 2 * x.dg + t * x.gr = 2 * (ca d x + cb x) := by omega
  rw [h1, hz]; grind

theorem eq_zero_of_coords (d : Int) (x : V4) (ha : ca d x = 0) (hb : cb x = 0)
    (hz : x.dg = 0) (hw : x.gr = 0) : x = ⟨0, 0, 0, 0⟩ := by
  obtain ⟨f1, f2, dg, gr⟩ := x
  simp only [ca, cb] at ha hb hz hw
  subst hz hw
  simp only [V4.mk.injEq]
  grind

/-- Hodge index, rank four: if `4d > t²` then `Q` is negative definite on `H₀^⊥`. -/
theorem hodge_index_H0 (t d : Int) (hD : 0 < disc t d) (x : V4)
    (hx : bil t d H0 x = 0) (hne : x ≠ ⟨0, 0, 0, 0⟩) : Q t d x < 0 := by
  have e := neg_two_Q_on_H0perp t d x hx
  have s1 := sq_nonneg (ca d x)
  have s2 := sq_nonneg (2 * x.dg + t * x.gr)
  have s3 := sq_nonneg x.gr
  have s4 := Int.mul_nonneg (Int.le_of_lt hD) s3
  refine Int.lt_of_not_ge fun hq => hne ?_
  have z1 : ca d x * ca d x = 0 := by omega
  have z3 : disc t d * (x.gr * x.gr) = 0 := by omega
  have hw : x.gr = 0 := by
    rcases Int.mul_eq_zero.mp z3 with h | h
    · omega
    · exact sq_eq_zero h
  have z2 : (2 * x.dg + t * x.gr) * (2 * x.dg + t * x.gr) = 0 := by omega
  have hz := sq_eq_zero z2
  rw [hw] at hz
  have hb := H0_pairing t d x
  have ha := sq_eq_zero z1
  exact eq_zero_of_coords d x ha (by omega) (by omega) hw

/-- Hodge index, rank four, for the polarization `H₁`. -/
theorem hodge_index_H1 (t d : Int) (hD : 0 < disc t d) (x : V4)
    (hx : bil t d H1 x = 0) (hne : x ≠ ⟨0, 0, 0, 0⟩) : Q t d x < 0 := by
  have e := neg_two_Q_on_H1perp t d x hx
  have s1 := sq_nonneg (2 * ca d x + cb x)
  have s2 := sq_nonneg (cb x)
  have s3 := sq_nonneg x.gr
  have s4 := Int.mul_nonneg (Int.le_of_lt hD) s3
  refine Int.lt_of_not_ge fun hq => hne ?_
  have z2 : cb x * cb x = 0 := by omega
  have z3 : disc t d * (x.gr * x.gr) = 0 := by omega
  have hw : x.gr = 0 := by
    rcases Int.mul_eq_zero.mp z3 with h | h
    · omega
    · exact sq_eq_zero h
  have z1 : (2 * ca d x + cb x) * (2 * ca d x + cb x) = 0 := by omega
  have hb := sq_eq_zero z2
  have ha := sq_eq_zero z1
  have hp := H1_pairing t d x
  rw [hw] at hp
  exact eq_zero_of_coords d x (by omega) hb (by omega) hw

/-- Hodge index, rank three (no graph class): negative definite on `H₀^⊥` for
every `t, d`. -/
theorem hodge_index_rank3_H0 (t d : Int) (x : V4) (h3 : x.gr = 0)
    (hx : bil t d H0 x = 0) (hne : x ≠ ⟨0, 0, 0, 0⟩) : Q t d x < 0 := by
  have e := neg_two_Q_on_H0perp t d x hx
  rw [h3] at e
  have s1 := sq_nonneg (ca d x)
  have s2 := sq_nonneg (2 * x.dg)
  refine Int.lt_of_not_ge fun hq => hne ?_
  have e' : -(2 * Q t d x) = 4 * (ca d x * ca d x) + (2 * x.dg) * (2 * x.dg) := by
    rw [e]; simp only [disc]; grind
  have z1 : ca d x * ca d x = 0 := by omega
  have z2 : (2 * x.dg) * (2 * x.dg) = 0 := by omega
  have ha := sq_eq_zero z1
  have hz := sq_eq_zero z2
  have hb := H0_pairing t d x
  exact eq_zero_of_coords d x ha (by omega) (by omega) h3

/-- Evenness: every self-intersection is even. -/
theorem Q_even (t d : Int) (x : V4) : Q t d x % 2 = 0 := by
  have : Q t d x = 2 * (x.f1 * x.f2 + x.f1 * x.dg + x.f1 * x.gr + x.f2 * x.dg
      + d * x.f2 * x.gr + (1 + d - t) * x.dg * x.gr) := by
    simp only [Q, bil]; grind
  omega

/-- Sharp minimum: a nonzero class of `H₀^⊥` has `-Q ≥ 2` (when `4d > t²`). -/
theorem min_norm_two (t d : Int) (hD : 0 < disc t d) (x : V4)
    (hx : bil t d H0 x = 0) (hne : x ≠ ⟨0, 0, 0, 0⟩) : 2 ≤ -Q t d x := by
  have h := hodge_index_H0 t d hD x hx hne
  have he := Q_even t d x
  omega

/-! ### Saturated integral bases of the primitive lattices -/

/-- `A = F₁ - F₂`. -/
def A : V4 := ⟨1, -1, 0, 0⟩
/-- `B₁ = F₁ + U`, `B₂ = F₂ + U`. -/
def B1 : V4 := ⟨0, -1, 1, 0⟩
def B2 : V4 := ⟨-1, 0, 1, 0⟩

theorem basis_in_H0perp (t d : Int) :
    bil t d H0 A = 0 ∧ bil t d H0 U = 0 ∧ bil t d H0 (W d) = 0 := by
  simp only [bil, H0, A, U, W]; grind

/-- `H₀^⊥ ∩ NS = ℤA ⊕ ℤU ⊕ ℤW` (integrally). -/
theorem H0perp_basis (t d : Int) (x : V4) :
    bil t d H0 x = 0 ↔ ∃ α β γ : Int, x = smul α A + smul β U + smul γ (W d) := by
  constructor
  · intro hx
    have hp := H0_pairing t d x
    refine ⟨ca d x, x.dg, x.gr, ?_⟩
    rw [coords_ext_iff]; simp only [ca, cb] at hp ⊢
    simp only [add_f1, add_f2, add_dg, add_gr, smul_f1, smul_f2, smul_dg, smul_gr, A, U, W]
    grind
  · rintro ⟨α, β, γ, rfl⟩
    simp only [bil, H0, add_f1, add_f2, add_dg, add_gr, smul_f1, smul_f2, smul_dg, smul_gr,
      A, U, W]; grind

/-- Gram matrix of `-Q` on `A, U, W`: `⟨2⟩ ⊕ [[2, t], [t, 2d]]`. -/
theorem H0perp_gram (t d : Int) :
    -Q t d A = 2 ∧ -Q t d U = 2 ∧ -Q t d (W d) = 2 * d ∧
    -bil t d A U = 0 ∧ -bil t d A (W d) = 0 ∧ -bil t d U (W d) = t := by
  simp only [Q, bil, A, U, W]; grind

/-- Discriminant of `H₀^⊥`: `4` in rank three, `2(4d - t²)` in rank four. -/
theorem H0perp_disc (t d : Int) :
    2 * 2 = 4 ∧ det3 2 0 0 0 2 t 0 t (2 * d) = 2 * disc t d := by
  simp only [det3, disc]; grind

theorem basis_in_H1perp (t d : Int) : bil t d H1 B1 = 0 ∧ bil t d H1 B2 = 0 ∧
    bil t d H1 (twoR t d) = 0 := by
  simp only [bil, H1, B1, B2, twoR]; grind

/-- Gram matrix of `-Q` on `B₁, B₂`: `[[2, 1], [1, 2]]`, discriminant `3`. -/
theorem H1perp_gram (t d : Int) :
    -Q t d B1 = 2 ∧ -Q t d B2 = 2 ∧ -bil t d B1 B2 = 1 ∧
    bil t d B1 (twoR t d) = 0 ∧ bil t d B2 (twoR t d) = 0 ∧ 2 * 2 - 1 * 1 = 3 := by
  simp only [Q, bil, B1, B2, twoR]; grind

/-- Odd trace: `H₁^⊥ ∩ NS = ℤB₁ ⊕ ℤB₂ ⊕ ℤ(2R)`. -/
theorem H1perp_basis_odd (t d : Int) (ht : t % 2 = 1) (x : V4) :
    bil t d H1 x = 0 ↔ ∃ α β m : Int, x = smul α B1 + smul β B2 + smul m (twoR t d) := by
  constructor
  · intro hx
    have hp := H1_pairing t d x
    -- `t·w` is even, so `w` is even
    have hw : x.gr % 2 = 0 := by
      rcases Int.emod_two_eq x.gr with h | h
      · exact h
      · exfalso
        have : (t * x.gr) % 2 = 1 := by
          rw [Int.mul_emod, ht, h]; decide
        omega
    obtain ⟨m, hm⟩ : ∃ m, x.gr = 2 * m := ⟨x.gr / 2, by omega⟩
    refine ⟨x.f1 + x.dg + d * x.gr - 0, cb x, m, ?_⟩
    -- solve for the coordinates
    simp only [ca, cb] at hp ⊢
    rw [coords_ext_iff]
    simp only [add_f1, add_f2, add_dg, add_gr, smul_f1, smul_f2, smul_dg, smul_gr, B1, B2,
      twoR]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> grind
  · rintro ⟨α, β, m, rfl⟩
    simp only [bil, H1, add_f1, add_f2, add_dg, add_gr, smul_f1, smul_f2, smul_dg, smul_gr,
      B1, B2, twoR]; grind

/-- Even trace `t = 2s`: `R = W - sU` is integral and `H₁^⊥ ∩ NS = ℤB₁ ⊕ ℤB₂ ⊕ ℤR`. -/
def Reven (s d : Int) : V4 := ⟨s - d, s - 1, -s, 1⟩

theorem H1perp_basis_even (s d : Int) (x : V4) :
    bil (2 * s) d H1 x = 0 ↔
      ∃ α β γ : Int, x = smul α B1 + smul β B2 + smul γ (Reven s d) := by
  constructor
  · intro hx
    have hp := H1_pairing (2 * s) d x
    refine ⟨x.f1 + x.dg + d * x.gr, cb x, x.gr, ?_⟩
    simp only [ca, cb] at hp ⊢
    rw [coords_ext_iff]
    simp only [add_f1, add_f2, add_dg, add_gr, smul_f1, smul_f2, smul_dg, smul_gr, B1, B2,
      Reven]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> grind
  · rintro ⟨α, β, γ, rfl⟩
    simp only [bil, H1, add_f1, add_f2, add_dg, add_gr, smul_f1, smul_f2, smul_dg, smul_gr,
      B1, B2, Reven]; grind

/-- Discriminants of `H₁^⊥`: odd trace `det(M ⊕ ⟨2D⟩) = 6D`; even trace
`det(M ⊕ ⟨D/2⟩) = 3D/2` with `D/2 = 2(d - s²)`. -/
theorem H1perp_disc (t d s : Int) :
    -Q t d (twoR t d) = 2 * disc t d ∧ det3 2 1 0 1 2 0 0 0 (2 * disc t d) = 6 * disc t d ∧
    -Q (2 * s) d (Reven s d) = 2 * (d - s * s) ∧ 2 * (2 * (d - s * s)) = disc (2 * s) d ∧
    bil (2 * s) d B1 (Reven s d) = 0 ∧ bil (2 * s) d B2 (Reven s d) = 0 ∧
    det3 2 1 0 1 2 0 0 0 (2 * (d - s * s)) = 3 * (2 * (d - s * s)) := by
  simp only [Q, bil, twoR, Reven, B1, B2, det3, disc]; grind

/-! ### The new graph direction and the rank-gap criterion -/

/-- `2R` is orthogonal to `F₁, F₂, Δ`, hence to `H₀` and `H₁`. -/
theorem twoR_orthogonal (t d : Int) :
    bil t d F1 (twoR t d) = 0 ∧ bil t d F2 (twoR t d) = 0 ∧ bil t d Dg (twoR t d) = 0 ∧
    bil t d H0 (twoR t d) = 0 ∧ bil t d H1 (twoR t d) = 0 := by
  simp only [bil, F1, F2, Dg, H0, H1, twoR]; grind

/-- Primitive norm of the new direction: `-Q(2R) = 2(4d - t²)`. -/
theorem twoR_norm (t d : Int) : -Q t d (twoR t d) = 2 * disc t d := by
  simp only [Q, bil, twoR, disc]; grind

/-- `2R = Γ_φ - Γ_φ̄` and `Γ_φ̄` has the graph intersection numbers of
`φ̄ = t - φ`: `F₁·Γ = 1`, `F₂·Γ = deg φ̄ = d`, `Δ·Γ = deg(1 - φ̄) = 1 + d - t`,
`Γ² = 0`, `Γ_φ·Γ_φ̄ = deg(φ - φ̄) = 4d - t²`. -/
theorem conjugate_graph (t d : Int) :
    twoR t d = Gm - GmBar t d ∧
    bil t d F1 (GmBar t d) = 1 ∧ bil t d F2 (GmBar t d) = d ∧
    bil t d Dg (GmBar t d) = 1 + d - t ∧ Q t d (GmBar t d) = 0 ∧
    bil t d Gm (GmBar t d) = disc t d := by
  refine ⟨?_, ?_⟩
  · rw [coords_ext_iff]; simp only [twoR, Gm, GmBar, sub_f1, sub_f2, sub_dg, sub_gr]; grind
  · simp only [bil, Q, F1, F2, Dg, Gm, GmBar, disc]; grind

/-- Decomposition `2Γ_φ = 2v_old + 2R` with `2v_old = (2d - t)F₁ + (2 - t)F₂ + tΔ`
in the old lattice `⟨F₁, F₂, Δ⟩`. -/
def twoVold (t d : Int) : V4 := ⟨2 * d - t, 2 - t, t, 0⟩

theorem graph_split (t d : Int) :
    smul 2 Gm = twoVold t d + twoR t d ∧ bil t d (twoVold t d) (twoR t d) = 0 ∧
    Q t d (twoVold t d) = 2 * disc t d := by
  refine ⟨?_, ?_⟩
  · rw [coords_ext_iff]; simp only [smul_f1, smul_f2, smul_dg, smul_gr, add_f1, add_f2, add_dg,
      add_gr, Gm, twoVold, twoR]; grind
  · simp only [bil, Q, twoVold, twoR, disc]; grind

/-- The rank-gap criterion as integer arithmetic: `4d = t²` iff `t = 2m` and `d = m²`. -/
theorem disc_zero_iff (t d : Int) : disc t d = 0 ↔ ∃ m : Int, t = 2 * m ∧ d = m * m := by
  constructor
  · intro h
    simp only [disc] at h
    rcases Int.emod_two_eq t with ht | ht
    · obtain ⟨m, hm⟩ : ∃ m, t = 2 * m := ⟨t / 2, by omega⟩
      refine ⟨m, hm, ?_⟩
      subst hm
      have : 4 * d = 4 * (m * m) := by grind
      omega
    · exfalso
      obtain ⟨m, hm⟩ : ∃ m, t = 2 * m + 1 := ⟨t / 2, by omega⟩
      subst hm
      have : (2 * m + 1) * (2 * m + 1) = 4 * (m * m + m) + 1 := by grind
      omega
  · rintro ⟨m, rfl, rfl⟩; simp only [disc]; grind

/-- Degree form of `m + nφ`: `4·deg = (2m + nt)² + n²(4d - t²)`. -/
theorem degree_form (t d m n : Int) :
    4 * (m * m + m * n * t + n * n * d) = (2 * m + n * t) * (2 * m + n * t)
      + n * n * disc t d := by
  simp only [disc]; grind

/-- `deg(2φ - t) = 4d - t²`: the gap is itself a degree, so degree positivity
forces `4d - t² ≥ 0`. -/
theorem disc_is_degree (t d : Int) :
    (-t) * (-t) + (-t) * 2 * t + 2 * 2 * d = disc t d := by
  simp only [disc]; grind

/-- If `4d > t²`, the degree form is positive definite on `ℤ + ℤφ`. -/
theorem degree_form_definite (t d m n : Int) (hD : 0 < disc t d)
    (h0 : m * m + m * n * t + n * n * d = 0) : m = 0 ∧ n = 0 := by
  have e := degree_form t d m n
  rw [h0] at e
  have s1 := sq_nonneg (2 * m + n * t)
  have s2 := Int.mul_nonneg (sq_nonneg n) (Int.le_of_lt hD)
  have z2 : n * n * disc t d = 0 := by omega
  have hn : n = 0 := by
    rcases Int.mul_eq_zero.mp z2 with h | h
    · exact sq_eq_zero h
    · omega
  subst hn
  have z1 : (2 * m) * (2 * m) = 0 := by grind
  have := sq_eq_zero z1
  omega

/-- Quadratic orders: for `φ = r + sω`, `ω² - Tω + N = 0`, the gap factors as
`s²(4N - T²)`. -/
theorem order_disc (r s T N : Int) :
    disc (2 * r + s * T) (r * r + r * s * T + s * s * N) = s * s * (4 * N - T * T) := by
  simp only [disc]; grind

/-- Matrix model: an integral `2 × 2` matrix of trace `t`, determinant `d` has
`4d - t² = -((p - u)² + 4qr)`; scalar matrices have gap `0`. -/
theorem matrix_gap (p q r u : Int) :
    disc (p + u) (p * u - q * r) = -((p - u) * (p - u) + 4 * q * r) := by
  simp only [disc]; grind

theorem scalar_gap (m : Int) : disc (m + m) (m * m - 0 * 0) = 0 := by
  simp only [disc]; grind

/-! ### Projection off the polarization alone does not see the gap -/

/-- `Q(2v - (H₀·v)H₀) = 4Q(v) - 2(H₀·v)²`, i.e. `2q(P_H v) = (H·v)² - 2Q(v)`. -/
theorem proj_H0 (t d : Int) (x : V4) :
    Q t d (smul 2 x - smul (bil t d H0 x) H0) = 4 * Q t d x - 2 * (bil t d H0 x * bil t d H0 x) := by
  simp only [Q, bil, smul_f1, smul_f2, smul_dg, smul_gr, sub_f1, sub_f2, sub_dg, sub_gr, H0]
  grind

/-- For the graph: `-Q(2P_{H₀}Γ_φ) = 2(1 + d)²`, whatever the gap. -/
theorem proj_H0_graph (t d : Int) :
    -Q t d (smul 2 Gm - smul (bil t d H0 Gm) H0) = 2 * ((1 + d) * (1 + d)) := by
  rw [proj_H0]; simp only [Q, bil, Gm, H0]; grind

/-- Counterexample: the identity (`t = 2`, `d = 1`) has gap `0` but nonzero
projection off `H₀`. -/
theorem one_step_counterexample :
    disc 2 1 = 0 ∧ -Q 2 1 (smul 2 Gm - smul (bil 2 1 H0 Gm) H0) = 8 := by
  refine ⟨by decide, ?_⟩
  rw [proj_H0_graph]; decide

/-! ### The Frobenius graph at a good prime -/

/-- With `t = a_p`, `d = p` and `b_p = a_p² - p`: the gap is `4p - a_p² = 3p - b_p`
and `-Q(2R_p) = 2(3p - b_p)`. -/
theorem frobenius_norm (a p : Int) :
    disc a p = 3 * p - (a * a - p) ∧ -Q a p (twoR a p) = 2 * (3 * p - (a * a - p)) := by
  refine ⟨by simp only [disc]; grind, ?_⟩
  rw [twoR_norm]; simp only [disc]; grind

end NeronSeveri
