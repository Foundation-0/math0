import FmmRigidity.Q444
import FmmRigidity.Content

/-!
# Rigidity at equality: the gauge matrices are unimodular up to scalars

In each mode the cyclic products `U V W`, `V W U`, `W U V` of a term transform by conjugation
with `P`, `Q`, `R` respectively. Sixteen words of length one or two in the products of terms of
`A` form a basis of `M_4(ℤ)`: the `16 × 16` integer matrix of the basis has an integer inverse.
If all 32 terms of `A` are integral after the transformation, conjugation by each of `P, Q, R`
therefore maps every matrix unit into `M_4(ℤ)`, and the normalizer lemma applies.
-/

set_option linter.unusedSimpArgs false

namespace FmmRigidity

open CRing Data444

variable {R : Type} [CRing R] {n r : Nat}

/-- The cyclic product of mode `k`: `U V W`, `V W U` or `W U V` (`k ≥ 2` means mode 2). -/
def cycProd (S : Scheme n n n r R) (k : Nat) (t : Fin r) : Mat n n R :=
  match k with
  | 0 => S.U t * S.V t * S.W t
  | 1 => S.V t * S.W t * S.U t
  | _ + 2 => S.W t * S.U t * S.V t

/-- The gauge matrix acting on mode `k`. -/
def modeGL (g : Gauge n n n r R) (k : Nat) : GL n R :=
  match k with
  | 0 => g.P
  | 1 => g.Q
  | _ + 2 => g.R'

theorem Mat.smul_eq_self {m' n' : Nat} {c : R} {X : Mat m' n' R} (h : c = 1) : c • X = X := by
  rw [h, Mat.one_smul]

theorem cycProd_act (g : Gauge n n n r R) (S : Scheme n n n r R) (k : Nat) (t : Fin r) :
    cycProd (g.act S) k t = (modeGL g k).M * (cycProd S k t * (modeGL g k).inv) := by
  match k with
  | 0 =>
    simp only [cycProd, modeGL, Gauge.act, Mat.smul_mul, Mat.mul_smul, Mat.smul_smul,
      Mat.mul_assoc, GL.inv_mul_cancel_left]
    rw [Mat.smul_eq_self]
    rw [← g.scal t]; simp only [CRing.mul_assoc, CRing.mul_comm, CRing.mul_left_comm]
  | 1 =>
    simp only [cycProd, modeGL, Gauge.act, Mat.smul_mul, Mat.mul_smul, Mat.smul_smul,
      Mat.mul_assoc, GL.inv_mul_cancel_left]
    rw [Mat.smul_eq_self]
    rw [← g.scal t]; simp only [CRing.mul_assoc, CRing.mul_comm, CRing.mul_left_comm]
  | _ + 2 =>
    simp only [cycProd, modeGL, Gauge.act, Mat.smul_mul, Mat.mul_smul, Mat.smul_smul,
      Mat.mul_assoc, GL.inv_mul_cancel_left]
    rw [Mat.smul_eq_self]
    rw [← g.scal t]; simp only [CRing.mul_assoc, CRing.mul_comm, CRing.mul_left_comm]

theorem cycProd_mem (Z : SubSemiring R) (S : Scheme n n n r R) (k : Nat) (t : Fin r)
    (h : OuterIn Z S t) : ∀ a b, Z.mem (cycProd S k t a b) := by
  intro a b
  match k with
  | 0 =>
    simp only [cycProd, Mat.mul_apply, sumF_mul]
    exact Z.sum_mem _ _ fun x => Z.sum_mem _ _ fun y => h _ _ _ _ _ _
  | 1 =>
    simp only [cycProd, Mat.mul_apply, sumF_mul]
    exact Z.sum_mem _ _ fun x => Z.sum_mem _ _ fun y => Z.mem_of_eq (h x b a y y x)
      (by simp only [CRing.mul_assoc, CRing.mul_comm, CRing.mul_left_comm])
  | _ + 2 =>
    simp only [cycProd, Mat.mul_apply, sumF_mul]
    exact Z.sum_mem _ _ fun x => Z.sum_mem _ _ fun y => Z.mem_of_eq (h y x x b a y)
      (by simp only [CRing.mul_assoc, CRing.mul_comm, CRing.mul_left_comm])

/-! ## Data access -/

/-- Term index from a natural number. -/
def fin48 (x : Nat) : Fin 48 := ⟨x % 48, Nat.mod_lt _ (by decide)⟩

def wordsD : Nat → List (Nat × Option Nat)
  | 0 => words0
  | 1 => words1
  | _ + 2 => words2

def basisD : Nat → List (List Int)
  | 0 => basis0
  | 1 => basis1
  | _ + 2 => basis2

def coeffD : Nat → List (List Int)
  | 0 => coeff0
  | 1 => coeff1
  | _ + 2 => coeff2

/-- Basis word `w` of mode `k`. -/
def bword (k : Nat) (w : Fin 16) : Nat × Option Nat := lget (wordsD k) w.val (0, none)

/-- Basis matrix `w` of mode `k`. -/
def bmat (k : Nat) (w : Fin 16) : Mat 4 4 Int := matOf (basisD k) w.val

/-- Coefficient of basis matrix `w` in the matrix unit `E_{rs}`. -/
def bcoeff (k : Nat) (r s : Fin 4) (w : Fin 16) : Int :=
  lget (lget (coeffD k) (4 * r.val + s.val) []) w.val 0

/-- The product of cyclic products named by a word. -/
def wordProd (S : Scheme n n n 48 R) (k : Nat) (w : Nat × Option Nat) : Mat n n R :=
  match w.2 with
  | none => cycProd S k (fin48 w.1)
  | some t => cycProd S k (fin48 w.1) * cycProd S k (fin48 t)

/-- Scale factor between the integer and rational words. -/
def wscale (w : Nat × Option Nat) : Int :=
  match w.2 with
  | none => 4
  | some _ => 16

/-! ## Kernel certificates -/

/-- Every basis word uses only terms of `A`. -/
theorem bword_in_A : ∀ k : Fin 3, ∀ w : Fin 16, A444 (fin48 (bword k w).1) = true ∧
    A444 (fin48 ((bword k w).2.getD 0)) = true := by
  decide +kernel

/-- The basis matrices are the (scaled) integer words. -/
theorem bmat_eq : ∀ k : Fin 3, ∀ w : Fin 16,
    wordProd q444Int k (bword k w) = wscale (bword k w) • bmat k w := by
  decide +kernel

/-- Every matrix unit is an integer combination of the basis matrices. -/
theorem bspan : ∀ k : Fin 3, ∀ r s a b : Fin 4,
    sumF 16 (fun w => bcoeff k r s w * bmat k w a b) = if a = r ∧ b = s then 1 else 0 := by
  decide +kernel

/-- The flattened basis as a `16 × 16` integer matrix. -/
def basisMat (k : Nat) : Mat 16 16 Int := fun w e => lget (lget (basisD k) w.val []) e.val 0

/-- The integer inverse. -/
def coeffMat (k : Nat) : Mat 16 16 Int := fun e w => lget (lget (coeffD k) e.val []) w.val 0

/-- **Unimodular spanning.** In each mode the `16 × 16` basis matrix has a two-sided integer
inverse, so it lies in `GL_16(ℤ)`. -/
theorem q444_basis_unimodular : ∀ k : Fin 3,
    basisMat k * coeffMat k = 1 ∧ coeffMat k * basisMat k = 1 := by
  decide +kernel

/-! ## Rational words -/

theorem half_four : half * half * Q.ofInt 4 = 1 := half_half_four

theorem half4_sixteen : half * half * (half * half) * Q.ofInt 16 = 1 := Q.sound (by decide)

theorem cycProd_q444 (k : Nat) (t : Fin 48) :
    cycProd q444 k t = (half * half) • Mat.ofInt (cycProd q444Int k t) := by
  match k with
  | 0 =>
    simp only [cycProd, q444, q444Int, Mat.smul_mul, Mat.mul_smul, Mat.smul_smul,
      ← Mat.ofInt_mul]
  | 1 =>
    simp only [cycProd, q444, q444Int, Mat.smul_mul, Mat.mul_smul, Mat.smul_smul,
      ← Mat.ofInt_mul]
  | _ + 2 =>
    simp only [cycProd, q444, q444Int, Mat.smul_mul, Mat.mul_smul, Mat.smul_smul,
      ← Mat.ofInt_mul]

theorem wordProd_q444 (k : Fin 3) (w : Fin 16) :
    wordProd q444 k (bword k w) = Mat.ofInt (bmat k w) := by
  have e := bmat_eq k w
  revert e
  unfold wordProd wscale
  cases (bword k w).2 with
  | none =>
    intro e
    simp only at e ⊢
    rw [cycProd_q444, e, Mat.ofInt_smul, Mat.smul_smul, half_four, Mat.one_smul]
  | some t =>
    intro e
    simp only at e ⊢
    rw [cycProd_q444, cycProd_q444, Mat.smul_mul, Mat.mul_smul, Mat.smul_smul, ← Mat.ofInt_mul,
      e, Mat.ofInt_smul, Mat.smul_smul, half4_sixteen, Mat.one_smul]

theorem unit_eq_lsum (k : Fin 3) (r s : Fin 4) :
    (Mat.unit r s : Mat 4 4 Q) =
      Mat.lsum (fun w => Q.ofInt (bcoeff k r s w)) (fun w => Mat.ofInt (bmat k w)) := by
  apply Mat.ext; intro a b
  have e := congrArg Q.ofInt (bspan k r s a b)
  rw [Q.ofInt_sumF] at e
  simp only [Mat.lsum, Mat.ofInt_apply, Mat.unit]
  rw [show sumF 16 (fun w => Q.ofInt (bcoeff k r s w) * Q.ofInt (bmat k w a b)) =
      sumF 16 (fun w => Q.ofInt (bcoeff k r s w * bmat k w a b)) from
    sumF_congr fun w => (Q.ofInt_mul _ _).symm, e]
  by_cases h : a = r ∧ b = s
  · simp only [eq_true h, ↓reduceIte, Q.ofInt_one]
  · simp only [eq_false h, ↓reduceIte, Q.ofInt_zero]

/-- **Rigidity at equality.** If all 32 terms of `A` are integral after a rational gauge
transformation, then each of `P, Q, R` is a rational multiple of a matrix in `GL_4(ℤ)`. -/
theorem q444_equality_unimodular (g : Gauge 4 4 4 48 Q)
    (hA : ∀ t, A444 t = true → OuterIn Q.intSub (g.act q444) t) :
    ScalarUnimodular g.P ∧ ScalarUnimodular g.Q ∧ ScalarUnimodular g.R' := by
  have mode : ∀ k : Fin 3, ScalarUnimodular (modeGL g k) := by
    intro k
    apply normalizer_units (by decide : 0 < 4)
    intro r s i j
    rw [unit_eq_lsum k r s, Mat.conj_lsum]
    refine Q.intSub.sum_mem _ _ fun w => Q.intSub.mul_mem (Q.isInt_ofInt _) ?_
    rw [← wordProd_q444]
    have hw := bword_in_A k w
    unfold wordProd
    revert hw
    cases (bword k w).2 with
    | none =>
      intro hw
      simp only
      rw [← cycProd_act]
      exact cycProd_mem Q.intSub _ k _ (hA _ hw.1) i j
    | some t =>
      intro hw
      simp only [Option.getD_some] at hw ⊢
      rw [GL.conj_mul, ← cycProd_act, ← cycProd_act]
      exact mat_mem_mul Q.intSub _ _ (cycProd_mem Q.intSub _ k _ (hA _ hw.1))
        (cycProd_mem Q.intSub _ k _ (hA _ hw.2)) i j
  exact ⟨mode 0, mode 1, mode 2⟩

/-- **Combined statement.** Thirty-two simultaneously integral terms force the integral set to
be exactly `A` and force `P, Q, R ∈ ℚ^* · GL_4(ℤ)`. -/
theorem q444_rigidity_at_32 (g : Gauge 4 4 4 48 Q) (I : Fin 48 → Bool) (hI : SimulIntegral g I)
    (h32 : cnt 48 I = 32) :
    (∀ t, I t = A444 t) ∧ ScalarUnimodular g.P ∧ ScalarUnimodular g.Q ∧ ScalarUnimodular g.R' := by
  have hset := (q444_integrality_rigidity_32 g I hI).2.2.2.mp h32
  refine ⟨hset, q444_equality_unimodular g fun t ht => hI t ?_⟩
  rw [hset t]; exact ht

end FmmRigidity
