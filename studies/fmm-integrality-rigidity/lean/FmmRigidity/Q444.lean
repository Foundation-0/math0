import FmmRigidity.Gauge
import FmmRigidity.Bipartite
import FmmRigidity.IntBridge
import FmmRigidity.Data444

/-!
# The rank-48 `⟨4,4,4⟩` scheme: Brent equations, conflicts and the bound of 32

All finite checks below are `decide +kernel`: the kernel evaluates the Boolean checker, with no
compiled code involved.
-/

set_option linter.unusedSimpArgs false

namespace FmmRigidity

open CRing Data444

/-- Row-major lookup into flattened matrix data. -/
def matOf (D : List (List Int)) (t : Nat) : Mat 4 4 Int :=
  fun i j => lget (lget D t []) (4 * i.val + j.val) 0

/-- The integer scheme `(U2, V2, W1)`. -/
def q444Int : Scheme 4 4 4 48 Int where
  U t := matOf u2 t.val
  V t := matOf v2 t.val
  W t := matOf w1 t.val

/-- One half. -/
def half : Q := Q.inv 1

/-- The rank-48 scheme over `ℚ`: `U t = U2 t / 2`, `V t = V2 t / 2`, `W t = W1 t`. -/
def q444 : Scheme 4 4 4 48 Q where
  U t := half • Mat.ofInt (q444Int.U t)
  V t := half • Mat.ofInt (q444Int.V t)
  W t := Mat.ofInt (q444Int.W t)

/-- The Brent equations for `C = A B` in cyclic form: `∑_t U_{ij} V_{kl} W_{hg}` equals
`[j = k] [l = h] [g = i]`, so `∑_t U_t ⊗ V_t ⊗ W_t = ∑ E_{ij} ⊗ E_{jl} ⊗ E_{li}`. -/
def Brent {n m p r : Nat} {R : Type} [CRing R] (S : Scheme n m p r R) : Prop :=
  ∀ (i : Fin n) (j k : Fin m) (l h : Fin p) (g : Fin n),
    sumF r (fun t => S.U t i j * S.V t k l * S.W t h g) = if j = k ∧ l = h ∧ g = i then 1 else 0

/-- The 4096 scaled Brent equations, checked by the kernel. -/
theorem q444Int_brent : ∀ (i j k l h g : Fin 4),
    sumF 48 (fun t => q444Int.U t i j * q444Int.V t k l * q444Int.W t h g) =
      if j = k ∧ l = h ∧ g = i then 4 else 0 := by
  decide +kernel

theorem half_half_four : half * half * Q.ofInt 4 = 1 := Q.sound (by decide)

theorem two_mul_half_pow (x : Q) (hx : x = half * half * half * half * Q.ofInt 8) :
    Q.ofInt 2 * x = Q.ofInt 1 := by
  rw [hx]; exact Q.sound (by decide)

/-- **The scheme satisfies all 4096 Brent equations over `ℚ`.** -/
theorem q444_satisfies_brent : Brent q444 := by
  intro i j k l h g
  have e : ∀ t, q444.U t i j * q444.V t k l * q444.W t h g =
      half * half * Q.ofInt (q444Int.U t i j * q444Int.V t k l * q444Int.W t h g) := by
    intro t
    show half * Q.ofInt _ * (half * Q.ofInt _) * Q.ofInt _ = _
    rw [Q.ofInt_mul, Q.ofInt_mul]
    simp only [CRing.mul_assoc, CRing.mul_comm, CRing.mul_left_comm]
  rw [sumF_congr e, ← mul_sumF, ← Q.ofInt_sumF, q444Int_brent]
  by_cases hc : j = k ∧ l = h ∧ g = i
  · simp only [eq_true hc, ↓reduceIte]
    exact half_half_four
  · simp only [eq_false hc, ↓reduceIte]
    rw [Q.ofInt_zero, CRing.mul_zero]

/-! ## The conflict graph -/

/-- The 32 terms with integral outer product. -/
def A444 (t : Fin 48) : Bool := integral.contains t.val

/-- The 16 terms with fractional outer product. -/
def B444 (t : Fin 48) : Bool := fractional.contains t.val

/-- Conflict relation between a term of `A` and a term of `B`. -/
def E444 (a b : Fin 48) : Bool := edges.any fun e => e.1 == a.val && e.2.1 == b.val

/-- Which word certifies the conflict. -/
def bsel (a b : Fin 48) : Bool := edges.any fun e => e.1 == a.val && e.2.1 == b.val && e.2.2

theorem A444_card : cnt 48 A444 = 32 := by decide +kernel
theorem B444_card : cnt 48 B444 = 16 := by decide +kernel
theorem A444_B444_disjoint : ∀ x, A444 x = true → B444 x = false := by decide +kernel
theorem A444_B444_cover : ∀ x, A444 x = true ∨ B444 x = true := by decide +kernel

/-- Every term of `A` has exactly eight conflicts. -/
theorem q444_degree_A : ∀ a, A444 a = true → cnt 48 (fun b => B444 b && E444 a b) = 8 := by
  decide +kernel

/-- Every term of `B` has exactly sixteen conflicts. -/
theorem q444_degree_B : ∀ b, B444 b = true → cnt 48 (fun a => A444 a && E444 a b) = 16 := by
  decide +kernel

/-- The edge set has 256 elements, all between `A` and `B`. -/
theorem q444_edges_count : cnt 48 (fun a => A444 a) * 8 = 256 ∧
    ∀ a b, E444 a b = true → A444 a = true ∧ B444 b = true := by
  decide +kernel

/-- Each of the 256 certified words has scaled trace `8`, i.e. trace `1/2` over `ℚ`. -/
theorem q444_conflict_traces : ∀ a b, E444 a b = true →
    Mat.trace (word q444Int a b true (bsel a b)) = 8 := by
  decide +kernel

theorem q444_word_trace (a b : Fin 48) (ai bi : Bool) :
    Mat.trace (word q444 a b ai bi) =
      half * half * half * half * Q.ofInt (Mat.trace (word q444Int a b ai bi)) := by
  simp only [word, q444, Mat.smul_mul, Mat.mul_smul, Mat.smul_smul, ← Mat.ofInt_mul,
    Mat.trace_smul, Mat.trace_ofInt, CRing.mul_assoc]

/-- **All 256 conflict edges have non-integral six-factor trace.** -/
theorem q444_conflict_edges_nonint (a b : Fin 48) (h : E444 a b = true) :
    ¬ Q.IsInt (Mat.trace (word q444 a b true (bsel a b))) := by
  apply Q.not_isInt_of_mul (k := 2) (a := 1) (by decide) (by decide)
  apply two_mul_half_pow
  rw [q444_word_trace, q444_conflict_traces a b h]

/-! ## The bound -/

/-- A set `I` of terms is simultaneously integral in the transformed scheme. -/
def SimulIntegral (g : Gauge 4 4 4 48 Q) (I : Fin 48 → Bool) : Prop :=
  ∀ t, I t = true → OuterIn Q.intSub (g.act q444) t

theorem q444_independent (g : Gauge 4 4 4 48 Q) (I : Fin 48 → Bool) (hI : SimulIntegral g I) :
    ∀ a b, A444 a = true → B444 b = true → E444 a b = true → I a = true → I b = false := by
  intro a b _ _ hE hIa
  cases hIb : I b
  · rfl
  · exfalso
    have h := integral_pair_has_int_trace Q.intSub (g.act q444) a b true (bsel a b)
      (hI a hIa) (hI b hIb)
    rw [six_word_trace_gauge_invariant] at h
    exact q444_conflict_edges_nonint a b hE h

/-- **Main theorem.** For every rational gauge transformation `(P, Q, R) ∈ GL_4(ℚ)^3` and every
rescaling `α_t β_t γ_t = 1`, any set `I` of simultaneously integral terms satisfies
`|I| + |I ∩ B| ≤ 32`; hence `|I| ≤ 32`, at least 16 terms stay fractional, and `|I| = 32`
holds exactly when `I = A`. -/
theorem q444_integrality_rigidity_32 (g : Gauge 4 4 4 48 Q) (I : Fin 48 → Bool)
    (hI : SimulIntegral g I) :
    cnt 48 I + cnt 48 (fun t => B444 t && I t) ≤ 32 ∧ cnt 48 I ≤ 32 ∧
    16 ≤ cnt 48 (fun t => !I t) ∧ (cnt 48 I = 32 ↔ ∀ t, I t = A444 t) := by
  have hB : ∀ b, B444 b = true → 2 * 8 ≤ cnt 48 (fun a => A444 a && E444 a b) :=
    fun b hb => by rw [q444_degree_B b hb]; exact Nat.le_refl 16
  have hA : ∀ a, A444 a = true → cnt 48 (fun b => B444 b && E444 a b) ≤ 8 :=
    fun a ha => by rw [q444_degree_A a ha]; exact Nat.le_refl 8
  have hcover : ∀ x, I x = true → A444 x = true ∨ B444 x = true := fun x _ => A444_B444_cover x
  obtain ⟨_, h2, h3⟩ := conflict_count_bound 8 (by decide) A444 B444 I E444 hB hA
    (q444_independent g I hI) hcover A444_B444_disjoint
  rw [A444_card] at h2 h3
  have hle : cnt 48 I ≤ 32 := Nat.le_trans (Nat.le_add_right _ _) h2
  refine ⟨h2, hle, ?_, ?_⟩
  · have hs := cnt_split 48 (fun _ => true) I
    have h48 : cnt 48 (fun _ => true) = 48 := by decide +kernel
    rw [h48] at hs
    have hs' : 32 + 16 ≤ 32 + cnt 48 (fun t => !I t) := by
      have e : 32 + 16 = cnt 48 I + cnt 48 (fun t => !I t) := hs
      rw [e]
      exact Nat.add_le_add hle (Nat.le_refl _)
    exact Nat.le_of_add_le_add_left hs'
  · constructor
    · exact h3
    · intro h
      rw [cnt_congr h, A444_card]

/-- The same bound when integrality means that the three factors themselves have integer
entries (after the rescaling, which is part of the gauge data). -/
theorem q444_integrality_rigidity_32_factors (g : Gauge 4 4 4 48 Q) (I : Fin 48 → Bool)
    (hI : ∀ t, I t = true → FactorsIn Q.intSub (g.act q444) t) :
    cnt 48 I + cnt 48 (fun t => B444 t && I t) ≤ 32 ∧ cnt 48 I ≤ 32 ∧
    16 ≤ cnt 48 (fun t => !I t) ∧ (cnt 48 I = 32 ↔ ∀ t, I t = A444 t) :=
  q444_integrality_rigidity_32 g I fun t ht => outerIn_of_factorsIn _ _ t (hI t ht)

/-! ## The bound is attained -/

/-- The identity gauge transformation. -/
def Gauge.id (n m p r : Nat) (R : Type) [CRing R] : Gauge n m p r R where
  P := ⟨1, 1, Mat.mul_one 1, Mat.mul_one 1⟩
  Q := ⟨1, 1, Mat.mul_one 1, Mat.mul_one 1⟩
  R' := ⟨1, 1, Mat.mul_one 1, Mat.mul_one 1⟩
  α _ := 1
  β _ := 1
  γ _ := 1
  scal _ := by rw [CRing.one_mul', CRing.one_mul']

theorem Gauge.act_id {n m p r : Nat} {R : Type} [CRing R] (S : Scheme n m p r R) :
    (Gauge.id n m p r R).act S = S := by
  simp only [Gauge.act, Gauge.id, Mat.mul_one, Mat.one_mul, Mat.one_smul]

/-- Every outer product entry of a term of `A` is divisible by 4 after scaling. -/
theorem q444Int_A_outer : ∀ t, A444 t = true → ∀ a b c d e f : Fin 4,
    (q444Int.U t a b * q444Int.V t c d * q444Int.W t e f) % 4 = 0 := by
  decide +kernel

theorem half_prod (x y z : Int) (h : (x * y * z) % 4 = 0) :
    half * Q.ofInt x * (half * Q.ofInt y) * Q.ofInt z = Q.ofInt (x * y * z / 4) := by
  have h4 := Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero h)
  have e1 : half * Q.ofInt x * (half * Q.ofInt y) * Q.ofInt z = half * half * Q.ofInt (x * y * z) := by
    rw [Q.ofInt_mul, Q.ofInt_mul]
    simp only [CRing.mul_assoc, CRing.mul_comm, CRing.mul_left_comm]
  rw [e1]
  conv => lhs; rw [← h4]
  rw [Q.ofInt_mul, CRing.mul_comm (Q.ofInt _) (Q.ofInt 4), ← CRing.mul_assoc, half_half_four,
    CRing.one_mul']

theorem q444_A_integral (t : Fin 48) (ht : A444 t = true) : OuterIn Q.intSub q444 t :=
  fun a b c d e f => ⟨_, half_prod _ _ _ (q444Int_A_outer t ht a b c d e f)⟩

/-- The bound 32 is sharp: with the identity transformation all of `A` is integral. -/
theorem q444_bound_attained : SimulIntegral (Gauge.id 4 4 4 48 Q) A444 ∧ cnt 48 A444 = 32 :=
  ⟨fun t ht => by rw [Gauge.act_id]; exact q444_A_integral t ht, A444_card⟩

end FmmRigidity
