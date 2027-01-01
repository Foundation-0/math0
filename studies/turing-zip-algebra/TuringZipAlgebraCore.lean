/-
  TuringZipAlgebraCore.lean
  Standalone pure-Init Lean 4.37.1 formalization (zero external imports,
  zero Mathlib, zero sorry/admit/native_decide/bv_decide, zero custom axioms)
  for the `turing-zip` Algebraic Closure Study:

  Section 0 : Constructive Finite Pigeonhole, Fin Injectivity/Surjectivity,
              and Iteration Infrastructure.
  Part I    : GF(2)[X]/(P(X)) for ISO 3309 / IEEE 802.3 CRC-32 (`0x104C11DB7` /
              reflected `0xEDB88320`), exact depth-5 binary-tree reducer `B32`,
              Frobenius `p^(2^32) ≡ p (mod P)`, exact primitive order `2^32 - 1`
              of `X`, Field Completeness & Invertibility of `GF(2)[X]/(P)`,
              Universal Cubic Non-Residue `Z`-CRC Theorem (`g_Z(L) ≠ 1` and
              unique `own_crc` solution for EVERY `L : Nat`), and Universal
              Sherman-Morrison Invertibility Reduction (`M = diag(a_i) + 1*v^T`)
              over any commutative ring / field.
  Part II   : Universal Affine-Mod-5 Bit-Atom Ceiling Theorem:
              XOR-addition curvature identity, odd-modulus bit-atom divisibility,
              universal bound `2 * d <= e` for every odd `m >= 3`, sharp mod-5
              parity bound `d <= e / 2 - 1_{e == 2 (mod 4)}` for ALL `e >= 1`,
              universal achievability construction + explicit table for
              `e = 1..8` (`0, 0, 1, 2, 2, 2, 3, 4`), and carryless linear CRC-32
              lower bounds (`>= 64` extra bits, `>= 136` fixed-Huffman token bits).
  Part III  : Bicyclic Monoid `<C, E | E C = 1>` (§11), exact `C^a E^b` normal
              form, multiplication law, erasure defect `C E ≠ 1`, power
              trichotomy (`e > c`, `e = c`, `c > e`), §11 mixed-loop collapse,
              and Injective-Orbit Pure-Cycle Theorem (lossless non-erasing
              face: pure disjoint cycles, zero halting transients).
-/

namespace TuringZipAlgebraCore

/-! ==========================================================================
    SECTION 0 : ITERATION & CONSTRUCTIVE FINITE PIGEONHOLE INFRASTRUCTURE
    ========================================================================== -/

def iterate {α : Type u} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (iterate f n x)

theorem iterate_zero {α : Type u} (f : α → α) (x : α) :
    iterate f 0 x = x := rfl

theorem iterate_succ {α : Type u} (f : α → α) (n : Nat) (x : α) :
    iterate f (n + 1) x = f (iterate f n x) := rfl

theorem iterate_succ_apply {α : Type u} (f : α → α) (n : Nat) (x : α) :
    iterate f (n + 1) x = iterate f n (f x) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show f (iterate f (k + 1) x) = f (iterate f k (f x))
    rw [ih]

theorem iterate_add {α : Type u} (f : α → α) (a b : Nat) (x : α) :
    iterate f (a + b) x = iterate f a (iterate f b x) := by
  induction a with
  | zero =>
    show iterate f (0 + b) x = iterate f b x
    rw [Nat.zero_add]
  | succ k ih =>
    have h : k + 1 + b = (k + b) + 1 := by omega
    rw [h, iterate_succ, ih, iterate_succ]

theorem iterate_inj {α : Type u} {f : α → α}
    (hf : ∀ x y, f x = f y → x = y) :
    ∀ (n : Nat) {x y : α}, iterate f n x = iterate f n y → x = y
  | 0, _, _, h => h
  | k + 1, _, _, h => iterate_inj hf k (hf _ _ h)

theorem bool_cases (b : Bool) : b = false ∨ b = true := by
  cases b <;> simp

/-- Strong induction on `Nat` (self-contained in pure `Init`). -/
theorem natStrongInd (P : Nat → Prop)
    (step : ∀ n, (∀ m, m < n → P m) → P n) : ∀ n, P n := by
  have haux : ∀ k n, n < k → P n := by
    intro k
    induction k with
    | zero => intro n hn; omega
    | succ k' ih =>
      intro n hn
      exact step n (fun m hm => ih m (by omega))
  intro n
  exact haux (n + 1) n (Nat.lt_succ_self n)

/-- Constructive linear search on `Fin n`. -/
def findFin : (n : Nat) → (Fin n → Bool) → Option (Fin n)
  | 0, _ => none
  | n + 1, p =>
    if p ⟨n, Nat.lt_succ_self n⟩ then
      some ⟨n, Nat.lt_succ_self n⟩
    else
      match findFin n (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) with
      | some j => some ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
      | none => none

theorem findFin_some {n : Nat} {p : Fin n → Bool} {i : Fin n}
    (h : findFin n p = some i) : p i = true := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    simp only [findFin] at h
    split at h
    · rename_i hp
      cases h
      exact hp
    · cases hf : findFin k (fun j => p ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) with
      | none =>
        rw [hf] at h
        cases h
      | some j =>
        rw [hf] at h
        cases h
        exact ih hf

theorem findFin_none {n : Nat} {p : Fin n → Bool}
    (h : findFin n p = none) : ∀ i : Fin n, p i = false := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ k ih =>
    simp only [findFin] at h
    split at h
    · cases h
    · rename_i hp
      have hpF : p ⟨k, Nat.lt_succ_self k⟩ = false := by
        cases hv : p ⟨k, Nat.lt_succ_self k⟩
        · rfl
        · exfalso; exact hp hv
      cases hf : findFin k (fun j => p ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) with
      | some j =>
        rw [hf] at h
        cases h
      | none =>
        intro i
        by_cases hi : i.val = k
        · have heq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hi
          rw [heq]; exact hpF
        · have hlt : i.val < k := by omega
          exact ih hf ⟨i.val, hlt⟩

/-- Constructive removal of one value `y` from `Fin (N + 1)` into `Fin N`. -/
def shrinkFin {N : Nat} (y x : Fin (N + 1)) (h : x ≠ y) : Fin N :=
  if hlt : x.val < y.val then
    ⟨x.val, by omega⟩
  else
    ⟨x.val - 1, by
      have hne : x.val ≠ y.val := fun hv => h (Fin.ext hv)
      omega⟩

theorem shrinkFin_inj {N : Nat} (y x1 x2 : Fin (N + 1))
    (h1 : x1 ≠ y) (h2 : x2 ≠ y)
    (heq : shrinkFin y x1 h1 = shrinkFin y x2 h2) : x1 = x2 := by
  have hv := congrArg Fin.val heq
  dsimp only [shrinkFin] at hv
  have hne1 : x1.val ≠ y.val := fun h => h1 (Fin.ext h)
  have hne2 : x2.val ≠ y.val := fun h => h2 (Fin.ext h)
  by_cases c1 : x1.val < y.val <;> by_cases c2 : x2.val < y.val
  · simp only [c1, c2, ↓reduceDIte] at hv; exact Fin.ext hv
  · simp only [c1, c2, ↓reduceDIte] at hv; exact Fin.ext (by omega)
  · simp only [c1, c2, ↓reduceDIte] at hv; exact Fin.ext (by omega)
  · simp only [c1, c2, ↓reduceDIte] at hv; exact Fin.ext (by omega)

/-- Constructive Finite Pigeonhole Principle. -/
theorem fin_pigeonhole :
    ∀ {N : Nat} (g : Fin (N + 1) → Fin N),
      ∃ i j : Fin (N + 1), i ≠ j ∧ g i = g j
  | 0, g => Fin.elim0 (g ⟨0, Nat.lt_succ_self 0⟩)
  | N + 1, g => by
    let last : Fin (N + 2) := ⟨N + 1, Nat.lt_succ_self (N + 1)⟩
    let p : Fin (N + 1) → Bool := fun i =>
      decide (g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = g last)
    cases hf : findFin (N + 1) p with
    | some i =>
      have hi : g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = g last :=
        of_decide_eq_true (findFin_some hf)
      have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (N + 2)) ≠ last := by
        intro h
        have hv : i.val = N + 1 := congrArg (fun x : Fin (N + 2) => x.val) h
        omega
      exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, last, hne, hi⟩
    | none =>
      have hneAll : ∀ i : Fin (N + 1),
          g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠ g last := by
        intro i hEq
        have hfalse := findFin_none hf i
        have htrue : p i = true := decide_eq_true hEq
        rw [htrue] at hfalse
        cases hfalse
      let g' : Fin (N + 1) → Fin N := fun i =>
        shrinkFin (g last) (g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (hneAll i)
      obtain ⟨i, j, hij, hEq'⟩ := fin_pigeonhole g'
      have hEq : g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ =
          g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ :=
        shrinkFin_inj (g last) _ _ (hneAll i) (hneAll j) hEq'
      have hij' : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (N + 2)) ≠
          ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ := by
        intro h
        have hv : i.val = j.val := congrArg (fun x : Fin (N + 2) => x.val) h
        exact hij (Fin.ext hv)
      exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩,
             ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, hij', hEq⟩

/-- Any injection `Fin M → Fin N` implies `M ≤ N`. -/
theorem fin_inj_le {M N : Nat} (f : Fin M → Fin N)
    (hinj : ∀ x y, f x = f y → x = y) : M ≤ N := by
  by_cases h : M ≤ N
  · exact h
  · exfalso
    have hlt : N + 1 ≤ M := by omega
    let g : Fin (N + 1) → Fin N := fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt hlt⟩
    obtain ⟨i, j, hij, hEq⟩ := fin_pigeonhole g
    have hEq' := hinj _ _ hEq
    have hv : i.val = j.val := congrArg (fun x : Fin M => x.val) hEq'
    exact hij (Fin.ext hv)

/-- Any injective endomap on `Fin N` is surjective (constructively). -/
theorem fin_inj_surj {N : Nat} (f : Fin N → Fin N)
    (hinj : ∀ x y, f x = f y → x = y) :
    ∀ y : Fin N, ∃ x : Fin N, f x = y := by
  intro y
  cases hf : findFin N (fun x => decide (f x = y)) with
  | some x =>
    exact ⟨x, of_decide_eq_true (findFin_some hf)⟩
  | none =>
    exfalso
    have hmiss : ∀ x : Fin N, f x ≠ y := by
      intro x hEq
      have hfalse := findFin_none hf x
      have htrue : decide (f x = y) = true := decide_eq_true hEq
      rw [htrue] at hfalse
      cases hfalse
    let g : Fin (N + 1) → Fin N := fun i =>
      if h : i.val < N then f ⟨i.val, h⟩ else y
    obtain ⟨i, j, hij, hEq⟩ := fin_pigeonhole g
    dsimp [g] at hEq
    by_cases hi : i.val < N <;> by_cases hj : j.val < N
    · simp only [hi, hj, ↓reduceDIte] at hEq
      have hxy := hinj _ _ hEq
      have hv : i.val = j.val := congrArg (fun x : Fin N => x.val) hxy
      exact hij (Fin.ext hv)
    · simp only [hi, hj, ↓reduceDIte] at hEq
      exact hmiss ⟨i.val, hi⟩ hEq
    · simp only [hi, hj, ↓reduceDIte] at hEq
      exact hmiss ⟨j.val, hj⟩ hEq.symm
    · exact hij (Fin.ext (by omega))


/-! ==========================================================================
    PART I : GF(2)[X]/(P) FOR ISO 3309 CRC-32, UNIVERSAL CUBIC NON-RESIDUE
             `Z`-CRC THEOREM, FIELD COMPLETENESS, & SHERMAN-MORRISON REDUCTION
    ========================================================================== -/

abbrev F2Poly := List Bool

def pZero : F2Poly := []
def pOne  : F2Poly := [true]
def pX    : F2Poly := [false, true]

def pCoeff : F2Poly → Nat → Bool
  | [], _ => false
  | a :: _, 0 => a
  | _ :: tl, n + 1 => pCoeff tl n

def pEq (a b : F2Poly) : Prop := ∀ n : Nat, pCoeff a n = pCoeff b n

theorem pEq_refl (a : F2Poly) : pEq a a := fun _ => rfl
theorem pEq_symm {a b : F2Poly} (h : pEq a b) : pEq b a := fun n => (h n).symm
theorem pEq_trans {a b c : F2Poly} (h1 : pEq a b) (h2 : pEq b c) : pEq a c :=
  fun n => (h1 n).trans (h2 n)

def pAdd : F2Poly → F2Poly → F2Poly
  | [], b => b
  | a, [] => a
  | x :: xs, y :: ys => xor x y :: pAdd xs ys

theorem pCoeff_pAdd (a b : F2Poly) (n : Nat) :
    pCoeff (pAdd a b) n = xor (pCoeff a n) (pCoeff b n) := by
  induction a generalizing b n with
  | nil => cases b <;> cases n <;> simp [pAdd, pCoeff]
  | cons x xs ih =>
    cases b with
    | nil => cases n <;> simp [pAdd, pCoeff]
    | cons y ys =>
      cases n with
      | zero => rfl
      | succ k => exact ih ys k

theorem pAdd_comm (a b : F2Poly) : pEq (pAdd a b) (pAdd b a) := by
  intro n
  rw [pCoeff_pAdd, pCoeff_pAdd]
  cases pCoeff a n <;> cases pCoeff b n <;> rfl

theorem pAdd_assoc (a b c : F2Poly) :
    pEq (pAdd (pAdd a b) c) (pAdd a (pAdd b c)) := by
  intro n
  simp only [pCoeff_pAdd]
  cases pCoeff a n <;> cases pCoeff b n <;> cases pCoeff c n <;> rfl

theorem pAdd_self (a : F2Poly) : pEq (pAdd a a) pZero := by
  intro n
  rw [pCoeff_pAdd]
  cases pCoeff a n <;> rfl

theorem pAdd_zero_left (a : F2Poly) : pEq (pAdd pZero a) a := fun _ => rfl

theorem pAdd_zero_right (a : F2Poly) : pEq (pAdd a pZero) a :=
  pEq_trans (pAdd_comm a pZero) (pAdd_zero_left a)

theorem pAdd_congr {a1 a2 b1 b2 : F2Poly}
    (ha : pEq a1 a2) (hb : pEq b1 b2) : pEq (pAdd a1 b1) (pAdd a2 b2) := by
  intro n
  rw [pCoeff_pAdd, pCoeff_pAdd, ha n, hb n]

def pMulX (a : F2Poly) : F2Poly := false :: a

theorem pMulX_congr {a b : F2Poly} (h : pEq a b) : pEq (pMulX a) (pMulX b) := by
  intro n
  cases n with
  | zero => rfl
  | succ k => exact h k

theorem pMulX_zero : pEq (pMulX pZero) pZero := by
  intro n; cases n <;> rfl

theorem pMulX_add (a b : F2Poly) :
    pEq (pMulX (pAdd a b)) (pAdd (pMulX a) (pMulX b)) := by
  intro n
  cases n with
  | zero => rfl
  | succ k => simp [pMulX, pCoeff, pCoeff_pAdd]

def pMul : F2Poly → F2Poly → F2Poly
  | [], _ => []
  | a :: as, b => pAdd (if a then b else []) (pMulX (pMul as b))

theorem pMul_zero_left (b : F2Poly) : pEq (pMul pZero b) pZero :=
  pEq_refl pZero

theorem pMul_zero_right (a : F2Poly) : pEq (pMul a pZero) pZero := by
  induction a with
  | nil => exact pEq_refl pZero
  | cons x xs ih =>
    intro n
    simp only [pMul, pCoeff_pAdd]
    have h1 : pCoeff (if x then pZero else []) n = false := by cases x <;> rfl
    have h2 : pCoeff (pMulX (pMul xs pZero)) n = false := by
      cases n with
      | zero => rfl
      | succ k => exact ih k
    rw [h1, h2]; rfl

theorem pMul_one_left (b : F2Poly) : pEq (pMul pOne b) b := by
  intro n
  simp only [pOne, pMul, ↓reduceIte, pCoeff_pAdd]
  have h : pCoeff (pMulX []) n = false := by cases n <;> rfl
  rw [h]; cases pCoeff b n <;> rfl

theorem pMul_one_right_aux (a : F2Poly) : pEq (pMul a pOne) a := by
  induction a with
  | nil => exact pEq_refl pZero
  | cons x xs ih =>
    intro n
    simp only [pMul, pCoeff_pAdd]
    cases n with
    | zero => cases x <;> rfl
    | succ k =>
      have h1 : pCoeff (if x then pOne else []) (k + 1) = false := by cases x <;> rfl
      rw [h1, Bool.false_xor]
      exact ih k

theorem pMul_add_right (a b c : F2Poly) :
    pEq (pMul a (pAdd b c)) (pAdd (pMul a b) (pMul a c)) := by
  induction a with
  | nil => exact pEq_refl pZero
  | cons x xs ih =>
    intro n
    simp only [pMul, pCoeff_pAdd]
    have h1 : pCoeff (if x then pAdd b c else []) n =
        xor (pCoeff (if x then b else []) n) (pCoeff (if x then c else []) n) := by
      cases x
      · rfl
      · exact pCoeff_pAdd b c n
    have h2 : pCoeff (pMulX (pMul xs (pAdd b c))) n =
        xor (pCoeff (pMulX (pMul xs b)) n) (pCoeff (pMulX (pMul xs c)) n) := by
      cases n with
      | zero => rfl
      | succ k =>
        show pCoeff (pMul xs (pAdd b c)) k =
          xor (pCoeff (pMul xs b) k) (pCoeff (pMul xs c) k)
        rw [ih k, pCoeff_pAdd]
    rw [h1, h2]
    cases pCoeff (if x then b else []) n <;>
    cases pCoeff (if x then c else []) n <;>
    cases pCoeff (pMulX (pMul xs b)) n <;>
    cases pCoeff (pMulX (pMul xs c)) n <;> rfl

theorem pMul_congr_right {a b1 b2 : F2Poly} (h : pEq b1 b2) :
    pEq (pMul a b1) (pMul a b2) := by
  induction a with
  | nil => exact pEq_refl pZero
  | cons x xs ih =>
    apply pAdd_congr
    · cases x
      · exact pEq_refl []
      · exact h
    · exact pMulX_congr ih

theorem pMul_mulX_right (a b : F2Poly) :
    pEq (pMul a (pMulX b)) (pMulX (pMul a b)) := by
  induction a with
  | nil => exact pEq_symm pMulX_zero
  | cons x xs ih =>
    intro n
    simp only [pMul, pCoeff_pAdd]
    cases n with
    | zero => cases x <;> rfl
    | succ k =>
      have h1 : pCoeff (if x then pMulX b else []) (k + 1) = pCoeff (if x then b else []) k := by
        cases x <;> rfl
      have h2 : pCoeff (pMulX (pMul xs (pMulX b))) (k + 1) = pCoeff (pMul xs (pMulX b)) k := rfl
      have h3 : pCoeff (pMulX (pAdd (if x then b else []) (pMulX (pMul xs b)))) (k + 1) =
          xor (pCoeff (if x then b else []) k) (pCoeff (pMulX (pMul xs b)) k) :=
        pCoeff_pAdd (if x then b else []) (pMulX (pMul xs b)) k
      rw [h1, h2, h3, ih k]

theorem pMul_comm (a b : F2Poly) : pEq (pMul a b) (pMul b a) := by
  induction a with
  | nil => exact pEq_symm (pMul_zero_right b)
  | cons x xs ih =>
    have hsplit : pEq (x :: xs) (pAdd (if x then pOne else pZero) (pMulX xs)) := by
      intro n
      rw [pCoeff_pAdd]
      cases n with
      | zero => cases x <;> rfl
      | succ k => cases x <;> simp [pOne, pZero, pMulX, pCoeff]
    have hR := pMul_congr_right (a := b) hsplit
    have hR2 := pEq_trans hR (pMul_add_right b (if x then pOne else pZero) (pMulX xs))
    have hHead : pEq (if x then b else []) (pMul b (if x then pOne else pZero)) := by
      cases x
      · exact pEq_symm (pMul_zero_right b)
      · exact pEq_symm (pMul_one_right_aux b)
    have hTail : pEq (pMulX (pMul xs b)) (pMul b (pMulX xs)) :=
      pEq_trans (pMulX_congr ih) (pEq_symm (pMul_mulX_right b xs))
    exact pEq_trans (pAdd_congr hHead hTail) (pEq_symm hR2)

theorem pMul_one_right (a : F2Poly) : pEq (pMul a pOne) a := pMul_one_right_aux a

theorem pMul_congr_left {a1 a2 b : F2Poly} (h : pEq a1 a2) :
    pEq (pMul a1 b) (pMul a2 b) :=
  pEq_trans (pMul_comm a1 b) (pEq_trans (pMul_congr_right h) (pMul_comm b a2))

theorem pMul_congr {a1 a2 b1 b2 : F2Poly} (ha : pEq a1 a2) (hb : pEq b1 b2) :
    pEq (pMul a1 b1) (pMul a2 b2) :=
  pEq_trans (pMul_congr_left ha) (pMul_congr_right hb)

theorem pMul_add_left (a b c : F2Poly) :
    pEq (pMul (pAdd a b) c) (pAdd (pMul a c) (pMul b c)) :=
  pEq_trans (pMul_comm (pAdd a b) c)
    (pEq_trans (pMul_add_right c a b) (pAdd_congr (pMul_comm c a) (pMul_comm c b)))

theorem pMul_assoc (a b c : F2Poly) :
    pEq (pMul (pMul a b) c) (pMul a (pMul b c)) := by
  induction a with
  | nil => exact pEq_refl pZero
  | cons x xs ih =>
    simp only [pMul]
    have hL := pMul_add_left (if x then b else []) (pMulX (pMul xs b)) c
    have h1 : pEq (pMul (if x then b else []) c) (if x then pMul b c else []) := by
      cases x <;> exact pEq_refl _
    have h2 : pEq (pMul (pMulX (pMul xs b)) c) (pMulX (pMul xs (pMul b c))) := by
      have hcomm1 := pMul_comm (pMulX (pMul xs b)) c
      have hmx := pMul_mulX_right c (pMul xs b)
      have hcomm2 := pMulX_congr (pMul_comm c (pMul xs b))
      exact pEq_trans hcomm1 (pEq_trans hmx (pEq_trans hcomm2 (pMulX_congr ih)))
    exact pEq_trans hL (pAdd_congr h1 h2)

def pPow (a : F2Poly) : Nat → F2Poly
  | 0 => pOne
  | n + 1 => pMul a (pPow a n)

theorem pPow_zero (a : F2Poly) : pPow a 0 = pOne := rfl
theorem pPow_one (a : F2Poly) : pEq (pPow a 1) a := pMul_one_right a

theorem pPow_congr {a b : F2Poly} (h : pEq a b) :
    ∀ n, pEq (pPow a n) (pPow b n)
  | 0 => pEq_refl pOne
  | k + 1 => pMul_congr h (pPow_congr h k)

theorem pPow_add (a : F2Poly) (m n : Nat) :
    pEq (pPow a (m + n)) (pMul (pPow a m) (pPow a n)) := by
  induction m with
  | zero =>
    rw [Nat.zero_add]
    exact pEq_symm (pMul_one_left (pPow a n))
  | succ k ih =>
    have h : k + 1 + n = (k + n) + 1 := by omega
    rw [h, pPow, pPow]
    exact pEq_trans (pMul_congr_right ih) (pEq_symm (pMul_assoc a (pPow a k) (pPow a n)))

theorem pPow_mul (a : F2Poly) (m n : Nat) :
    pEq (pPow a (m * n)) (pPow (pPow a m) n) := by
  induction n with
  | zero => rw [Nat.mul_zero]; exact pEq_refl pOne
  | succ k ih =>
    rw [Nat.mul_succ, pPow]
    have hcomm : m * k + m = m + m * k := Nat.add_comm _ _
    rw [hcomm]
    exact pEq_trans (pPow_add a m (m * k)) (pMul_congr_right ih)

theorem pPow_mul_distrib (a b : F2Poly) (n : Nat) :
    pEq (pPow (pMul a b) n) (pMul (pPow a n) (pPow b n)) := by
  induction n with
  | zero => exact pEq_symm (pMul_one_left pOne)
  | succ k ih =>
    simp only [pPow]
    have h1 := pMul_congr_right (a := pMul a b) ih
    have s1 := pMul_assoc a b (pMul (pPow a k) (pPow b k))
    have s2 := pMul_congr_right (a := a) (pEq_symm (pMul_assoc b (pPow a k) (pPow b k)))
    have s3 := pMul_congr_right (a := a) (pMul_congr_left (b := pPow b k) (pMul_comm b (pPow a k)))
    have s4 := pMul_congr_right (a := a) (pMul_assoc (pPow a k) b (pPow b k))
    have s5 := pEq_symm (pMul_assoc a (pPow a k) (pMul b (pPow b k)))
    exact pEq_trans h1 (pEq_trans s1 (pEq_trans s2 (pEq_trans s3 (pEq_trans s4 s5))))

theorem pPow_zero_pos (n : Nat) (h : n ≥ 1) : pEq (pPow pZero n) pZero := by
  cases n with
  | zero => omega
  | succ k => exact pMul_zero_left _

theorem pPow_one_base (n : Nat) : pEq (pPow pOne n) pOne := by
  induction n with
  | zero => exact pEq_refl pOne
  | succ k ih => exact pEq_trans (pMul_one_left _) ih

/-- Characteristic-2 Frobenius square: `(a + b)^2 = a^2 + b^2`. -/
theorem pSq_add (a b : F2Poly) :
    pEq (pPow (pAdd a b) 2) (pAdd (pPow a 2) (pPow b 2)) := by
  have hsq : ∀ x : F2Poly, pEq (pPow x 2) (pMul x x) := fun x =>
    pMul_congr_right (pMul_one_right x)
  have h1 := hsq (pAdd a b)
  have h2 := pMul_add_left a b (pAdd a b)
  have h3 := pAdd_congr (pMul_add_right a a b) (pMul_add_right b a b)
  have hcancel : pEq (pAdd (pAdd (pMul a a) (pMul a b)) (pAdd (pMul b a) (pMul b b)))
                     (pAdd (pMul a a) (pMul b b)) := by
    intro n
    simp only [pCoeff_pAdd]
    rw [pMul_comm b a n]
    cases pCoeff (pMul a a) n <;> cases pCoeff (pMul a b) n <;>
    cases pCoeff (pMul b b) n <;> rfl
  exact pEq_trans h1 (pEq_trans h2 (pEq_trans h3
    (pEq_trans hcancel (pAdd_congr (pEq_symm (hsq a)) (pEq_symm (hsq b))))))

/-- Iterated Frobenius: `(a + b)^(2^k) = a^(2^k) + b^(2^k)`. -/
theorem pFrob_add (a b : F2Poly) :
    ∀ k : Nat, pEq (pPow (pAdd a b) (2 ^ k)) (pAdd (pPow a (2 ^ k)) (pPow b (2 ^ k)))
  | 0 => pEq_trans (pPow_one _) (pAdd_congr (pEq_symm (pPow_one a)) (pEq_symm (pPow_one b)))
  | k + 1 => by
    have hexp : 2 ^ (k + 1) = (2 ^ k) * 2 := Nat.pow_succ 2 k
    rw [hexp]
    have h1 := pPow_mul (pAdd a b) (2 ^ k) 2
    have h2 := pPow_congr (pFrob_add a b k) 2
    have h3 := pSq_add (pPow a (2 ^ k)) (pPow b (2 ^ k))
    have h4 := pAdd_congr (pEq_symm (pPow_mul a (2 ^ k) 2)) (pEq_symm (pPow_mul b (2 ^ k) 2))
    exact pEq_trans h1 (pEq_trans h2 (pEq_trans h3 h4))

/-- Exact char-2 cubic expansion: `(1 + a)^3 = 1 + a + a^2 + a^3`. -/
theorem pCube_one_add (a : F2Poly) :
    pEq (pPow (pAdd pOne a) 3)
        (pAdd pOne (pAdd a (pAdd (pPow a 2) (pPow a 3)))) := by
  have h1 : pEq (pPow (pAdd pOne a) 3) (pMul (pAdd pOne a) (pPow (pAdd pOne a) 2)) :=
    pEq_refl _
  have h2 := pMul_congr_right (a := pAdd pOne a) (pSq_add pOne a)
  have h3 := pMul_congr_right (a := pAdd pOne a) (pAdd_congr (pPow_one_base 2) (pEq_refl (pPow a 2)))
  have h4 := pMul_add_left pOne a (pAdd pOne (pPow a 2))
  have h5 := pAdd_congr (pMul_one_left (pAdd pOne (pPow a 2)))
                        (pMul_add_right a pOne (pPow a 2))
  have h6 := pAdd_congr (pEq_refl (pAdd pOne (pPow a 2)))
                        (pAdd_congr (pMul_one_right a) (pEq_refl (pMul a (pPow a 2))))
  have hrearr : pEq (pAdd (pAdd pOne (pPow a 2)) (pAdd a (pMul a (pPow a 2))))
                    (pAdd pOne (pAdd a (pAdd (pPow a 2) (pPow a 3)))) := by
    intro n
    simp only [pCoeff_pAdd, pPow]
    cases pCoeff pOne n <;> cases pCoeff a n <;>
    cases pCoeff (pMul a (pMul a pOne)) n <;>
    cases pCoeff (pMul a (pMul a (pMul a pOne))) n <;> rfl
  exact pEq_trans h1 (pEq_trans h2 (pEq_trans h3 (pEq_trans h4 (pEq_trans h5 (pEq_trans h6 hrearr)))))

/-! ### Depth-5 Exact 32-Bit Vector (`B32`) for Fast Kernel-Verified `GF(2)[X]/(P)` -/

structure B2 where
  lo : Bool
  hi : Bool
  deriving DecidableEq, Repr

structure B4 where
  lo : B2
  hi : B2
  deriving DecidableEq, Repr

structure B8 where
  lo : B4
  hi : B4
  deriving DecidableEq, Repr

structure B16 where
  lo : B8
  hi : B8
  deriving DecidableEq, Repr

structure B32 where
  lo : B16
  hi : B16
  deriving DecidableEq, Repr

def B2.zero  : B2  := ⟨false, false⟩
def B4.zero  : B4  := ⟨B2.zero, B2.zero⟩
def B8.zero  : B8  := ⟨B4.zero, B4.zero⟩
def B16.zero : B16 := ⟨B8.zero, B8.zero⟩
def B32.zero : B32 := ⟨B16.zero, B16.zero⟩

def B2.xor  (u v : B2)  : B2  := ⟨Bool.xor u.lo v.lo, Bool.xor u.hi v.hi⟩
def B4.xor  (u v : B4)  : B4  := ⟨B2.xor u.lo v.lo, B2.xor u.hi v.hi⟩
def B8.xor  (u v : B8)  : B8  := ⟨B4.xor u.lo v.lo, B4.xor u.hi v.hi⟩
def B16.xor (u v : B16) : B16 := ⟨B8.xor u.lo v.lo, B8.xor u.hi v.hi⟩
def B32.xor (u v : B32) : B32 := ⟨B16.xor u.lo v.lo, B16.xor u.hi v.hi⟩

theorem B2.xor_comm  (u v : B2)  : u.xor v = v.xor u := by cases u; cases v; simp [B2.xor, Bool.xor_comm]
theorem B4.xor_comm  (u v : B4)  : u.xor v = v.xor u := by cases u; cases v; simp [B4.xor, B2.xor_comm]
theorem B8.xor_comm  (u v : B8)  : u.xor v = v.xor u := by cases u; cases v; simp [B8.xor, B4.xor_comm]
theorem B16.xor_comm (u v : B16) : u.xor v = v.xor u := by cases u; cases v; simp [B16.xor, B8.xor_comm]
theorem B32.xor_comm (u v : B32) : u.xor v = v.xor u := by cases u; cases v; simp [B32.xor, B16.xor_comm]

theorem B2.xor_assoc  (u v w : B2)  : (u.xor v).xor w = u.xor (v.xor w) := by cases u; cases v; cases w; simp [B2.xor]
theorem B4.xor_assoc  (u v w : B4)  : (u.xor v).xor w = u.xor (v.xor w) := by cases u; cases v; cases w; simp [B4.xor, B2.xor_assoc]
theorem B8.xor_assoc  (u v w : B8)  : (u.xor v).xor w = u.xor (v.xor w) := by cases u; cases v; cases w; simp [B8.xor, B4.xor_assoc]
theorem B16.xor_assoc (u v w : B16) : (u.xor v).xor w = u.xor (v.xor w) := by cases u; cases v; cases w; simp [B16.xor, B8.xor_assoc]
theorem B32.xor_assoc (u v w : B32) : (u.xor v).xor w = u.xor (v.xor w) := by cases u; cases v; cases w; simp [B32.xor, B16.xor_assoc]

theorem B2.xor_self  (u : B2)  : u.xor u = B2.zero  := by cases u; simp [B2.xor, B2.zero]
theorem B4.xor_self  (u : B4)  : u.xor u = B4.zero  := by cases u; simp [B4.xor, B4.zero, B2.xor_self]
theorem B8.xor_self  (u : B8)  : u.xor u = B8.zero  := by cases u; simp [B8.xor, B8.zero, B4.xor_self]
theorem B16.xor_self (u : B16) : u.xor u = B16.zero := by cases u; simp [B16.xor, B16.zero, B8.xor_self]
theorem B32.xor_self (u : B32) : u.xor u = B32.zero := by cases u; simp [B32.xor, B32.zero, B16.xor_self]

theorem B2.xor_zero_left  (u : B2)  : B2.zero.xor u = u  := by cases u; simp [B2.xor, B2.zero]
theorem B4.xor_zero_left  (u : B4)  : B4.zero.xor u = u  := by cases u; simp [B4.xor, B4.zero, B2.xor_zero_left]
theorem B8.xor_zero_left  (u : B8)  : B8.zero.xor u = u  := by cases u; simp [B8.xor, B8.zero, B4.xor_zero_left]
theorem B16.xor_zero_left (u : B16) : B16.zero.xor u = u := by cases u; simp [B16.xor, B16.zero, B8.xor_zero_left]
theorem B32.xor_zero_left (u : B32) : B32.zero.xor u = u := by cases u; simp [B32.xor, B32.zero, B16.xor_zero_left]

theorem B32.xor_zero_right (u : B32) : u.xor B32.zero = u := by
  rw [B32.xor_comm, B32.xor_zero_left]

theorem B32.xor_eq_zero_iff (u v : B32) : u.xor v = B32.zero ↔ u = v := by
  constructor
  · intro h
    have h1 := congrArg (B32.xor u) h
    rw [← B32.xor_assoc, B32.xor_self, B32.xor_zero_left, B32.xor_zero_right] at h1
    exact h1.symm
  · intro h; rw [h, B32.xor_self]

/-- Left shift by 1 bit with incoming carry `cin`, plus top bit (zero `Prod` overhead). -/
def B2.topBit  (u : B2)  : Bool := u.hi
def B4.topBit  (u : B4)  : Bool := u.hi.topBit
def B8.topBit  (u : B8)  : Bool := u.hi.topBit
def B16.topBit (u : B16) : Bool := u.hi.topBit
def B32.topBit (u : B32) : Bool := u.hi.topBit

def B2.shiftL  (cin : Bool) (u : B2)  : B2  := ⟨cin, u.lo⟩
def B4.shiftL  (cin : Bool) (u : B4)  : B4  := ⟨u.lo.shiftL cin, u.hi.shiftL u.lo.topBit⟩
def B8.shiftL  (cin : Bool) (u : B8)  : B8  := ⟨u.lo.shiftL cin, u.hi.shiftL u.lo.topBit⟩
def B16.shiftL (cin : Bool) (u : B16) : B16 := ⟨u.lo.shiftL cin, u.hi.shiftL u.lo.topBit⟩
def B32.shiftL (cin : Bool) (u : B32) : B32 := ⟨u.lo.shiftL cin, u.hi.shiftL u.lo.topBit⟩

theorem B2.topBit_xor  (u v : B2)  : (u.xor v).topBit = Bool.xor u.topBit v.topBit := by cases u; cases v; rfl
theorem B4.topBit_xor  (u v : B4)  : (u.xor v).topBit = Bool.xor u.topBit v.topBit := by cases u; cases v; exact B2.topBit_xor _ _
theorem B8.topBit_xor  (u v : B8)  : (u.xor v).topBit = Bool.xor u.topBit v.topBit := by cases u; cases v; exact B4.topBit_xor _ _
theorem B16.topBit_xor (u v : B16) : (u.xor v).topBit = Bool.xor u.topBit v.topBit := by cases u; cases v; exact B8.topBit_xor _ _
theorem B32.topBit_xor (u v : B32) : (u.xor v).topBit = Bool.xor u.topBit v.topBit := by cases u; cases v; exact B16.topBit_xor _ _

theorem B2.shiftL_xor  (c1 c2 : Bool) (u v : B2)  : (u.xor v).shiftL (Bool.xor c1 c2) = (u.shiftL c1).xor (v.shiftL c2) := by cases u; cases v; rfl
theorem B4.shiftL_xor  (c1 c2 : Bool) (u v : B4)  : (u.xor v).shiftL (Bool.xor c1 c2) = (u.shiftL c1).xor (v.shiftL c2) := by
  cases u; cases v; simp only [B4.xor, B4.shiftL, B2.shiftL_xor, B2.topBit_xor]
theorem B8.shiftL_xor  (c1 c2 : Bool) (u v : B8)  : (u.xor v).shiftL (Bool.xor c1 c2) = (u.shiftL c1).xor (v.shiftL c2) := by
  cases u; cases v; simp only [B8.xor, B8.shiftL, B4.shiftL_xor, B4.topBit_xor]
theorem B16.shiftL_xor (c1 c2 : Bool) (u v : B16) : (u.xor v).shiftL (Bool.xor c1 c2) = (u.shiftL c1).xor (v.shiftL c2) := by
  cases u; cases v; simp only [B16.xor, B16.shiftL, B8.shiftL_xor, B8.topBit_xor]
theorem B32.shiftL_xor (c1 c2 : Bool) (u v : B32) : (u.xor v).shiftL (Bool.xor c1 c2) = (u.shiftL c1).xor (v.shiftL c2) := by
  cases u; cases v; simp only [B32.xor, B32.shiftL, B16.shiftL_xor, B16.topBit_xor]

def B2.ofNat  (n : Nat) : B2  := ⟨n % 2 == 1, (n / 2) % 2 == 1⟩
def B4.ofNat  (n : Nat) : B4  := ⟨B2.ofNat n, B2.ofNat (n / 4)⟩
def B8.ofNat  (n : Nat) : B8  := ⟨B4.ofNat n, B4.ofNat (n / 16)⟩
def B16.ofNat (n : Nat) : B16 := ⟨B8.ofNat n, B8.ofNat (n / 256)⟩
def B32.ofNat (n : Nat) : B32 := ⟨B16.ofNat n, B16.ofNat (n / 65536)⟩

def B2.toNat  (u : B2)  : Nat := (if u.lo then 1 else 0) + 2 * (if u.hi then 1 else 0)
def B4.toNat  (u : B4)  : Nat := u.lo.toNat + 4 * u.hi.toNat
def B8.toNat  (u : B8)  : Nat := u.lo.toNat + 16 * u.hi.toNat
def B16.toNat (u : B16) : Nat := u.lo.toNat + 256 * u.hi.toNat
def B32.toNat (u : B32) : Nat := u.lo.toNat + 65536 * u.hi.toNat

theorem B2.toNat_lt  (u : B2)  : u.toNat < 4 := by cases u; rename_i a b; cases a <;> cases b <;> decide
theorem B4.toNat_lt  (u : B4)  : u.toNat < 16 := by cases u with | mk l h => have := l.toNat_lt; have := h.toNat_lt; dsimp [B4.toNat]; omega
theorem B8.toNat_lt  (u : B8)  : u.toNat < 256 := by cases u with | mk l h => have := l.toNat_lt; have := h.toNat_lt; dsimp [B8.toNat]; omega
theorem B16.toNat_lt (u : B16) : u.toNat < 65536 := by cases u with | mk l h => have := l.toNat_lt; have := h.toNat_lt; dsimp [B16.toNat]; omega
theorem B32.toNat_lt (u : B32) : u.toNat < 2 ^ 32 := by cases u with | mk l h => have := l.toNat_lt; have := h.toNat_lt; dsimp [B32.toNat]; omega

theorem B2.toNat_inj {u v : B2} (h : u.toNat = v.toNat) : u = v := by
  cases u with | mk a b => cases v with | mk c d =>
  cases a <;> cases b <;> cases c <;> cases d <;> simp [B2.toNat] at h <;> rfl
theorem B4.toNat_inj {u v : B4} (h : u.toNat = v.toNat) : u = v := by
  cases u with | mk l1 h1 => cases v with | mk l2 h2 =>
  have := l1.toNat_lt; have := l2.toNat_lt; dsimp [B4.toNat] at h
  rw [B2.toNat_inj (by omega : l1.toNat = l2.toNat), B2.toNat_inj (by omega : h1.toNat = h2.toNat)]
theorem B8.toNat_inj {u v : B8} (h : u.toNat = v.toNat) : u = v := by
  cases u with | mk l1 h1 => cases v with | mk l2 h2 =>
  have := l1.toNat_lt; have := l2.toNat_lt; dsimp [B8.toNat] at h
  rw [B4.toNat_inj (by omega : l1.toNat = l2.toNat), B4.toNat_inj (by omega : h1.toNat = h2.toNat)]
theorem B16.toNat_inj {u v : B16} (h : u.toNat = v.toNat) : u = v := by
  cases u with | mk l1 h1 => cases v with | mk l2 h2 =>
  have := l1.toNat_lt; have := l2.toNat_lt; dsimp [B16.toNat] at h
  rw [B8.toNat_inj (by omega : l1.toNat = l2.toNat), B8.toNat_inj (by omega : h1.toNat = h2.toNat)]
theorem B32.toNat_inj {u v : B32} (h : u.toNat = v.toNat) : u = v := by
  cases u with | mk l1 h1 => cases v with | mk l2 h2 =>
  have := l1.toNat_lt; have := l2.toNat_lt; dsimp [B32.toNat] at h
  rw [B16.toNat_inj (by omega : l1.toNat = l2.toNat), B16.toNat_inj (by omega : h1.toNat = h2.toNat)]

def B2.toList  (u : B2)  : List Bool := [u.lo, u.hi]
def B4.toList  (u : B4)  : List Bool := u.lo.toList ++ u.hi.toList
def B8.toList  (u : B8)  : List Bool := u.lo.toList ++ u.hi.toList
def B16.toList (u : B16) : List Bool := u.lo.toList ++ u.hi.toList
def B32.toList (u : B32) : List Bool := u.lo.toList ++ u.hi.toList

theorem B2.toList_len  (u : B2)  : u.toList.length = 2   := rfl
theorem B4.toList_len  (u : B4)  : u.toList.length = 4   := by simp [B4.toList, B2.toList_len]
theorem B8.toList_len  (u : B8)  : u.toList.length = 8   := by simp [B8.toList, B4.toList_len]
theorem B16.toList_len (u : B16) : u.toList.length = 16  := by simp [B16.toList, B8.toList_len]
theorem B32.toList_len (u : B32) : u.toList.length = 32  := by simp [B32.toList, B16.toList_len]

theorem pCoeff_append (l1 l2 : List Bool) (n : Nat) :
    pCoeff (l1 ++ l2) n = if n < l1.length then pCoeff l1 n else pCoeff l2 (n - l1.length) := by
  induction l1 generalizing n with
  | nil => simp
  | cons a as ih =>
    cases n with
    | zero => simp [pCoeff]
    | succ k =>
      simp only [List.cons_append, pCoeff, List.length_cons, ih k]
      by_cases hk : k < as.length
      · have hk1 : k + 1 < as.length + 1 := by omega
        simp [hk, hk1]
      · have hk1 : ¬ (k + 1 < as.length + 1) := by omega
        have hsub : k + 1 - (as.length + 1) = k - as.length := by omega
        simp [hk, hk1, hsub]

theorem pCoeff_ge_len (l : List Bool) (n : Nat) (h : l.length ≤ n) : pCoeff l n = false := by
  induction l generalizing n with
  | nil => rfl
  | cons a as ih =>
    cases n with
    | zero => simp at h
    | succ k => exact ih k (by simp at h; omega)

theorem B2.pCoeff_xor  (u v : B2)  (n : Nat) : pCoeff (u.xor v).toList n = Bool.xor (pCoeff u.toList n) (pCoeff v.toList n) := by
  cases u; cases v; cases n with | zero => rfl | succ k => cases k with | zero => rfl | succ _ => rfl
theorem B4.pCoeff_xor  (u v : B4)  (n : Nat) : pCoeff (u.xor v).toList n = Bool.xor (pCoeff u.toList n) (pCoeff v.toList n) := by
  cases u; cases v; simp only [B4.xor, B4.toList, pCoeff_append, B2.toList_len]
  by_cases h : n < 2 <;> simp [h, B2.pCoeff_xor]
theorem B8.pCoeff_xor  (u v : B8)  (n : Nat) : pCoeff (u.xor v).toList n = Bool.xor (pCoeff u.toList n) (pCoeff v.toList n) := by
  cases u; cases v; simp only [B8.xor, B8.toList, pCoeff_append, B4.toList_len]
  by_cases h : n < 4 <;> simp [h, B4.pCoeff_xor]
theorem B16.pCoeff_xor (u v : B16) (n : Nat) : pCoeff (u.xor v).toList n = Bool.xor (pCoeff u.toList n) (pCoeff v.toList n) := by
  cases u; cases v; simp only [B16.xor, B16.toList, pCoeff_append, B8.toList_len]
  by_cases h : n < 8 <;> simp [h, B8.pCoeff_xor]
theorem B32.pCoeff_xor (u v : B32) (n : Nat) : pCoeff (u.xor v).toList n = Bool.xor (pCoeff u.toList n) (pCoeff v.toList n) := by
  cases u; cases v; simp only [B32.xor, B32.toList, pCoeff_append, B16.toList_len]
  by_cases h : n < 16 <;> simp [h, B16.pCoeff_xor]

theorem B32.toList_xor_pEq (u v : B32) : pEq (u.xor v).toList (pAdd u.toList v.toList) := by
  intro n; rw [B32.pCoeff_xor, pCoeff_pAdd]

theorem list_append_cons_eq (a b : List Bool) (x : Bool) : a ++ x :: b = (a ++ [x]) ++ b := by
  simp

theorem B2.shiftL_toList (c : Bool) (u : B2) :
    (u.shiftL c).toList ++ [u.topBit] = c :: u.toList := by
  cases u; rfl
theorem B4.shiftL_toList (c : Bool) (u : B4) :
    (u.shiftL c).toList ++ [u.topBit] = c :: u.toList := by
  cases u with | mk l h =>
  dsimp only [B4.shiftL, B4.topBit, B4.toList]
  rw [List.append_assoc, B2.shiftL_toList, list_append_cons_eq, B2.shiftL_toList, List.cons_append]
theorem B8.shiftL_toList (c : Bool) (u : B8) :
    (u.shiftL c).toList ++ [u.topBit] = c :: u.toList := by
  cases u with | mk l h =>
  dsimp only [B8.shiftL, B8.topBit, B8.toList]
  rw [List.append_assoc, B4.shiftL_toList, list_append_cons_eq, B4.shiftL_toList, List.cons_append]
theorem B16.shiftL_toList (c : Bool) (u : B16) :
    (u.shiftL c).toList ++ [u.topBit] = c :: u.toList := by
  cases u with | mk l h =>
  dsimp only [B16.shiftL, B16.topBit, B16.toList]
  rw [List.append_assoc, B8.shiftL_toList, list_append_cons_eq, B8.shiftL_toList, List.cons_append]
theorem B32.shiftL_toList (c : Bool) (u : B32) :
    (u.shiftL c).toList ++ [u.topBit] = c :: u.toList := by
  cases u with | mk l h =>
  dsimp only [B32.shiftL, B32.topBit, B32.toList]
  rw [List.append_assoc, B16.shiftL_toList, list_append_cons_eq, B16.shiftL_toList, List.cons_append]

/-! ### ISO 3309 / IEEE 802.3 CRC-32 Polynomial (`0x104C11DB7` / `0xEDB88320`) -/

def crcLow32 : B32 := B32.ofNat 0x04C11DB7
def one32    : B32 := B32.ofNat 1
def x32      : B32 := B32.ofNat 2

/-- Full degree-32 IEEE 802.3 CRC-32 polynomial `P(X)` (`0x104C11DB7`). -/
def crcPoly : F2Poly := crcLow32.toList ++ [true]

def bitsToNat : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

theorem crcPoly_hex_normal : bitsToNat crcPoly = 0x104C11DB7 := by decide
theorem crcLow32_hex_reflected : bitsToNat crcLow32.toList.reverse = 0xEDB88320 := by decide

/-- Quotient equivalence in `GF(2)[X]/(P(X))`. -/
def modP (a b : F2Poly) : Prop :=
  ∃ q : F2Poly, pEq (pAdd a b) (pMul crcPoly q)

theorem modP_of_pEq {a b : F2Poly} (h : pEq a b) : modP a b :=
  ⟨pZero, pEq_trans (pEq_trans (pAdd_congr h (pEq_refl b)) (pAdd_self b))
    (pEq_symm (pMul_zero_right crcPoly))⟩

theorem modP_refl (a : F2Poly) : modP a a := modP_of_pEq (pEq_refl a)

theorem modP_symm {a b : F2Poly} (h : modP a b) : modP b a := by
  obtain ⟨q, hq⟩ := h
  exact ⟨q, pEq_trans (pAdd_comm b a) hq⟩

theorem modP_trans {a b c : F2Poly} (h1 : modP a b) (h2 : modP b c) : modP a c := by
  obtain ⟨q1, hq1⟩ := h1
  obtain ⟨q2, hq2⟩ := h2
  refine ⟨pAdd q1 q2, ?_⟩
  have hsum : pEq (pAdd a c) (pAdd (pAdd a b) (pAdd b c)) := by
    intro n; simp only [pCoeff_pAdd]
    cases pCoeff a n <;> cases pCoeff b n <;> cases pCoeff c n <;> rfl
  exact pEq_trans hsum (pEq_trans (pAdd_congr hq1 hq2)
    (pEq_symm (pMul_add_right crcPoly q1 q2)))

theorem modP_add {a1 a2 b1 b2 : F2Poly}
    (ha : modP a1 a2) (hb : modP b1 b2) : modP (pAdd a1 b1) (pAdd a2 b2) := by
  obtain ⟨q1, hq1⟩ := ha
  obtain ⟨q2, hq2⟩ := hb
  refine ⟨pAdd q1 q2, ?_⟩
  have hre : pEq (pAdd (pAdd a1 b1) (pAdd a2 b2)) (pAdd (pAdd a1 a2) (pAdd b1 b2)) := by
    intro n; simp only [pCoeff_pAdd]
    cases pCoeff a1 n <;> cases pCoeff a2 n <;>
    cases pCoeff b1 n <;> cases pCoeff b2 n <;> rfl
  exact pEq_trans hre (pEq_trans (pAdd_congr hq1 hq2)
    (pEq_symm (pMul_add_right crcPoly q1 q2)))

theorem modP_mul {a1 a2 b1 b2 : F2Poly}
    (ha : modP a1 a2) (hb : modP b1 b2) : modP (pMul a1 b1) (pMul a2 b2) := by
  obtain ⟨q1, hq1⟩ := ha
  obtain ⟨q2, hq2⟩ := hb
  refine ⟨pAdd (pMul b1 q1) (pMul a2 q2), ?_⟩
  have hsplit : pEq (pAdd (pMul a1 b1) (pMul a2 b2))
                    (pAdd (pMul (pAdd a1 a2) b1) (pMul a2 (pAdd b1 b2))) := by
    have hL := pMul_add_left a1 a2 b1
    have hR := pMul_add_right a2 b1 b2
    intro n; simp only [pCoeff_pAdd]; rw [hL n, hR n]; simp only [pCoeff_pAdd]
    cases pCoeff (pMul a1 b1) n <;> cases pCoeff (pMul a2 b1) n <;>
    cases pCoeff (pMul a2 b2) n <;> rfl
  have ht1 : pEq (pMul (pAdd a1 a2) b1) (pMul crcPoly (pMul b1 q1)) :=
    pEq_trans (pMul_congr_left hq1)
      (pEq_trans (pMul_assoc crcPoly q1 b1) (pMul_congr_right (pMul_comm q1 b1)))
  have ht2 : pEq (pMul a2 (pAdd b1 b2)) (pMul crcPoly (pMul a2 q2)) :=
    pEq_trans (pMul_congr_right hq2)
      (pEq_trans (pEq_symm (pMul_assoc a2 crcPoly q2))
        (pEq_trans (pMul_congr_left (pMul_comm a2 crcPoly)) (pMul_assoc crcPoly a2 q2)))
  exact pEq_trans hsplit (pEq_trans (pAdd_congr ht1 ht2)
    (pEq_symm (pMul_add_right crcPoly (pMul b1 q1) (pMul a2 q2))))

theorem modP_pow {a b : F2Poly} (h : modP a b) :
    ∀ n, modP (pPow a n) (pPow b n)
  | 0 => modP_refl pOne
  | k + 1 => modP_mul h (modP_pow h k)

theorem modP_crcPoly_zero : modP crcPoly pZero :=
  ⟨pOne, pEq_trans (pAdd_zero_right crcPoly) (pEq_symm (pMul_one_right crcPoly))⟩

/-! ### Exact Depth-5 `mulX32`, `remP`, and `mul32` on `B32` -/

def mulX32 (u : B32) : B32 :=
  if u.topBit then (u.shiftL false).xor crcLow32 else u.shiftL false

theorem mulX32_zero : mulX32 B32.zero = B32.zero := rfl

theorem mulX32_xor (u v : B32) : mulX32 (u.xor v) = (mulX32 u).xor (mulX32 v) := by
  dsimp only [mulX32]
  have hs := B32.shiftL_xor false false u v
  simp only [Bool.false_xor] at hs
  rw [B32.topBit_xor, hs]
  cases u.topBit <;> cases v.topBit
  · rfl
  · simp [B32.xor_assoc]
  · simp only [Bool.xor_false, ↓reduceIte, Bool.false_eq_true]
    rw [B32.xor_assoc, B32.xor_comm (v.shiftL false) crcLow32, ← B32.xor_assoc]
  · simp only [Bool.xor_self, Bool.false_eq_true, ↓reduceIte]
    rw [B32.xor_assoc, ← B32.xor_assoc crcLow32, B32.xor_comm crcLow32 (v.shiftL false),
        B32.xor_assoc (v.shiftL false), ← B32.xor_assoc, B32.xor_self, B32.xor_zero_right]

/-- Exact canonical remainder `remP : F2Poly → B32`. -/
def remP : F2Poly → B32
  | [] => B32.zero
  | b :: bs =>
    let s := mulX32 (remP bs)
    if b then one32.xor s else s

theorem remP_pMulX (p : F2Poly) : remP (pMulX p) = mulX32 (remP p) := rfl

theorem remP_pAdd (a b : F2Poly) : remP (pAdd a b) = (remP a).xor (remP b) := by
  induction a generalizing b with
  | nil => simp only [pAdd, remP, B32.xor_zero_left]
  | cons x xs ih =>
    cases b with
    | nil => simp only [pAdd, remP, B32.xor_zero_right]
    | cons y ys =>
      simp only [pAdd, remP, ih ys, mulX32_xor]
      cases x <;> cases y
      · rfl
      · simp only [Bool.false_xor, Bool.false_eq_true, ↓reduceIte]
        rw [← B32.xor_assoc, B32.xor_comm one32, B32.xor_assoc]
      · simp only [Bool.xor_false, ↓reduceIte, Bool.false_eq_true]
        rw [B32.xor_assoc]
      · simp only [Bool.xor_self, Bool.false_eq_true, ↓reduceIte]
        rw [B32.xor_assoc, ← B32.xor_assoc (mulX32 (remP xs)),
            B32.xor_comm (mulX32 (remP xs)) one32, B32.xor_assoc one32,
            ← B32.xor_assoc, B32.xor_self, B32.xor_zero_left]

theorem remP_eq_zero_of_pEq_zero {p : F2Poly} (h : pEq p pZero) :
    remP p = B32.zero := by
  induction p with
  | nil => rfl
  | cons b bs ih =>
    have hb : b = false := h 0
    have hbs : pEq bs pZero := fun k => h (k + 1)
    simp only [remP, hb, Bool.false_eq_true, ↓reduceIte, ih hbs, mulX32_zero]

theorem remP_pEq {a b : F2Poly} (h : pEq a b) : remP a = remP b := by
  have hzero : pEq (pAdd a b) pZero :=
    pEq_trans (pAdd_congr h (pEq_refl b)) (pAdd_self b)
  have hrem := remP_eq_zero_of_pEq_zero hzero
  rw [remP_pAdd] at hrem
  exact (B32.xor_eq_zero_iff (remP a) (remP b)).mp hrem

/-- List-driven multiplication in `GF(2)[X]/(P)`. -/
def mul32List : List Bool → B32 → B32
  | [], _ => B32.zero
  | c :: cs, v =>
    let s := mulX32 (mul32List cs v)
    if c then v.xor s else s

theorem mul32List_zero_right (u : List Bool) : mul32List u B32.zero = B32.zero := by
  induction u with
  | nil => rfl
  | cons c cs ih =>
    simp only [mul32List, ih, mulX32_zero]
    cases c
    · rfl
    · exact B32.xor_zero_left B32.zero

theorem remP_pMul_left (a b : F2Poly) : remP (pMul a b) = mul32List a (remP b) := by
  induction a with
  | nil => rfl
  | cons c cs ih =>
    simp only [pMul, remP_pAdd, remP_pMulX, ih, mul32List]
    cases c
    · exact B32.xor_zero_left _
    · rfl

/-- Fast depth-5 `B32` multiplier equivalent to `mul32List u.toList v`. -/
def mulStep (acc : B32) (b : Bool) (v : B32) : B32 :=
  let s := mulX32 acc
  if b then v.xor s else s

def mulB2  (u : B2)  (acc v : B32) : B32 := mulStep (mulStep acc u.hi v) u.lo v
def mulB4  (u : B4)  (acc v : B32) : B32 := mulB2 u.lo (mulB2 u.hi acc v) v
def mulB8  (u : B8)  (acc v : B32) : B32 := mulB4 u.lo (mulB4 u.hi acc v) v
def mulB16 (u : B16) (acc v : B32) : B32 := mulB8 u.lo (mulB8 u.hi acc v) v
def mul32  (u v : B32) : B32 := mulB16 u.lo (mulB16 u.hi B32.zero v) v

def mul32Fold : List Bool → B32 → B32 → B32
  | [], acc, _ => acc
  | c :: cs, acc, v => mulStep (mul32Fold cs acc v) c v

theorem mul32Fold_append (l1 l2 : List Bool) (acc v : B32) :
    mul32Fold (l1 ++ l2) acc v = mul32Fold l1 (mul32Fold l2 acc v) v := by
  induction l1 with
  | nil => rfl
  | cons c cs ih => simp only [List.cons_append, mul32Fold, ih]

theorem mulB2_eq  (u : B2)  (acc v : B32) : mulB2 u acc v = mul32Fold u.toList acc v := rfl
theorem mulB4_eq  (u : B4)  (acc v : B32) : mulB4 u acc v = mul32Fold u.toList acc v := by
  simp only [mulB4, B4.toList, mul32Fold_append, mulB2_eq]
theorem mulB8_eq  (u : B8)  (acc v : B32) : mulB8 u acc v = mul32Fold u.toList acc v := by
  simp only [mulB8, B8.toList, mul32Fold_append, mulB4_eq]
theorem mulB16_eq (u : B16) (acc v : B32) : mulB16 u acc v = mul32Fold u.toList acc v := by
  simp only [mulB16, B16.toList, mul32Fold_append, mulB8_eq]

theorem mul32Fold_zero_eq (l : List Bool) (v : B32) :
    mul32Fold l B32.zero v = mul32List l v := by
  induction l with
  | nil => rfl
  | cons c cs ih => simp only [mul32Fold, mul32List, mulStep, ih]

theorem mul32_eq_mul32List (u v : B32) : mul32 u v = mul32List u.toList v := by
  rw [mul32, B32.toList, mulB16_eq, mulB16_eq, ← mul32Fold_append, mul32Fold_zero_eq]

theorem modP_pMulX_mulX32 (u : B32) : modP (pMulX u.toList) (mulX32 u).toList := by
  dsimp only [mulX32]
  have hsh := B32.shiftL_toList false u
  have hlen : (u.shiftL false).toList.length = 32 := B32.toList_len _
  cases hhi : u.topBit
  · simp only [Bool.false_eq_true, ↓reduceIte]
    apply modP_of_pEq
    intro n
    show pCoeff (false :: u.toList) n = pCoeff (u.shiftL false).toList n
    rw [← hsh, pCoeff_append, hlen, hhi]
    by_cases hn : n < 32
    · simp [hn]
    · simp only [hn, ↓reduceIte]
      have hge := pCoeff_ge_len (u.shiftL false).toList n (by omega)
      rw [hge]
      cases hsub : n - 32 <;> rfl
  · simp only [↓reduceIte]
    refine ⟨pOne, ?_⟩
    have hx := B32.toList_xor_pEq (u.shiftL false) crcLow32
    have hc1 := pMul_one_right crcPoly
    intro n
    rw [pCoeff_pAdd, hx n, pCoeff_pAdd, hc1 n]
    show Bool.xor (pCoeff (false :: u.toList) n)
           (Bool.xor (pCoeff (u.shiftL false).toList n) (pCoeff crcLow32.toList n)) =
         pCoeff (crcLow32.toList ++ [true]) n
    rw [← hsh, pCoeff_append, pCoeff_append, hlen, B32.toList_len, hhi]
    by_cases hn : n < 32
    · simp only [hn, ↓reduceIte]
      cases pCoeff (u.shiftL false).toList n <;> cases pCoeff crcLow32.toList n <;> rfl
    · simp only [hn, ↓reduceIte]
      have h0a := pCoeff_ge_len (u.shiftL false).toList n (by omega)
      have h0b := pCoeff_ge_len crcLow32.toList n (by rw [B32.toList_len]; omega)
      rw [h0a, h0b]; simp

theorem modP_remP (p : F2Poly) : modP p (remP p).toList := by
  induction p with
  | nil =>
    apply modP_of_pEq
    intro n
    have hz : pEq B32.zero.toList pZero := by
      intro m
      have hzero : B32.zero.toList = List.replicate 32 false := by decide
      rw [hzero]
      have hrep : ∀ k j, pCoeff (List.replicate k false) j = false := by
        intro k j; induction k generalizing j with
        | zero => rfl
        | succ k' ih' => cases j <;> simp [List.replicate_succ, pCoeff, ih']
      exact hrep 32 m
    exact (hz n).symm
  | cons b bs ih =>
    have h1 : pEq (b :: bs) (pAdd (if b then pOne else pZero) (pMulX bs)) := by
      intro n; rw [pCoeff_pAdd]
      cases n with
      | zero => cases b <;> rfl
      | succ k => cases b <;> simp [pOne, pZero, pMulX, pCoeff]
    have hmx : modP (pMulX bs) (mulX32 (remP bs)).toList := by
      have hlift : modP (pMulX bs) (pMulX (remP bs).toList) := by
        obtain ⟨q, hq⟩ := ih
        exact ⟨pMulX q, pEq_trans (pEq_symm (pMulX_add bs (remP bs).toList))
          (pEq_trans (pMulX_congr hq) (pEq_symm (pMul_mulX_right crcPoly q)))⟩
      exact modP_trans hlift (modP_pMulX_mulX32 (remP bs))
    simp only [remP]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hmx
    · simp only [↓reduceIte]
      have hone : pEq pOne one32.toList := by
        intro n
        have h1L : one32.toList = true :: List.replicate 31 false := by decide
        rw [h1L]
        cases n with
        | zero => rfl
        | succ k =>
          have hrep : ∀ m j, pCoeff (List.replicate m false) j = false := by
            intro m j; induction m generalizing j with
            | zero => rfl
            | succ m' ih' => cases j <;> simp [List.replicate_succ, pCoeff, ih']
          exact (hrep 31 k).symm
      exact modP_trans (modP_of_pEq h1)
        (modP_trans (modP_add (modP_of_pEq hone) hmx)
          (modP_of_pEq (pEq_symm (B32.toList_xor_pEq one32 (mulX32 (remP bs))))))

def remPAcc : F2Poly → B32 → B32
  | [], acc => acc
  | b :: bs, acc =>
    let s := mulX32 (remPAcc bs acc)
    if b then one32.xor s else s

theorem remP_append (l1 l2 : F2Poly) : remP (l1 ++ l2) = remPAcc l1 (remP l2) := by
  induction l1 with
  | nil => rfl
  | cons b bs ih => simp only [List.cons_append, remP, remPAcc, ih]

theorem remPAcc_append (l1 l2 : F2Poly) (acc : B32) :
    remPAcc (l1 ++ l2) acc = remPAcc l1 (remPAcc l2 acc) := by
  induction l1 with
  | nil => rfl
  | cons b bs ih => simp only [List.cons_append, remPAcc, ih]

theorem remP_crcPoly : remP crcPoly = B32.zero := by
  dsimp only [crcPoly, B32.toList, B16.toList]
  rw [remP_append, remPAcc_append, remPAcc_append, remPAcc_append]
  have hc4 : remP [true] = B32.ofNat 0x00000001 := rfl
  rw [hc4]
  have hc3 : remPAcc crcLow32.hi.hi.toList (B32.ofNat 0x00000001) = B32.ofNat 0x00000104 := rfl
  rw [hc3]
  have hc2 : remPAcc crcLow32.hi.lo.toList (B32.ofNat 0x00000104) = B32.ofNat 0x000104c1 := rfl
  rw [hc2]
  have hc1 : remPAcc crcLow32.lo.hi.toList (B32.ofNat 0x000104c1) = B32.ofNat 0x0104c11d := rfl
  rw [hc1]
  rfl

theorem mul32_bytes {u v : B32} (r3 r2 r1 r0 : B32)
    (h3 : mulB8 u.hi.hi B32.zero v = r3)
    (h2 : mulB8 u.hi.lo r3 v = r2)
    (h1 : mulB8 u.lo.hi r2 v = r1)
    (h0 : mulB8 u.lo.lo r1 v = r0) :
    mul32 u v = r0 := by
  simp only [mul32, mulB16, h3, h2, h1, h0]

theorem remP_of_modP {a b : F2Poly} (h : modP a b) : remP a = remP b := by
  obtain ⟨q, hq⟩ := h
  have h1 := remP_pEq hq
  rw [remP_pAdd] at h1
  have h2 := remP_pEq (pMul_comm crcPoly q)
  rw [h2, remP_pMul_left, remP_crcPoly, mul32List_zero_right] at h1
  exact (B32.xor_eq_zero_iff (remP a) (remP b)).mp h1

theorem modP_iff_remP (a b : F2Poly) : modP a b ↔ remP a = remP b :=
  ⟨remP_of_modP, fun h => modP_trans (modP_remP a) (h ▸ modP_symm (modP_remP b))⟩

theorem remP_pMul (a b : F2Poly) : remP (pMul a b) = mul32 (remP a) (remP b) := by
  have hm := modP_mul (modP_remP a) (modP_remP b)
  rw [remP_of_modP hm, remP_pMul_left, ← remP_of_modP (modP_remP b), mul32_eq_mul32List]

theorem remP_pOne : remP pOne = one32 := rfl
theorem remP_pX   : remP pX   = x32   := rfl

theorem remP_sq1 {a : F2Poly} {k : Nat} {u v : B32}
    (ha : remP (pPow a k) = u) (hstep : mul32 u u = v) :
    remP (pPow a (2 * k)) = v := by
  have hadd : 2 * k = k + k := by omega
  rw [hadd, remP_pEq (pPow_add a k k), remP_pMul, ha, hstep]

theorem remP_sq2 {a : F2Poly} {k : Nat} {u mid v : B32}
    (ha : remP (pPow a k) = u) (h1 : mul32 u u = mid) (h2 : mul32 mid mid = v) :
    remP (pPow a (4 * k)) = v := by
  have hstep1 : remP (pPow a (2 * k)) = mid := remP_sq1 ha h1
  have h4 : 4 * k = 2 * (2 * k) := by omega
  rw [h4]
  exact remP_sq1 hstep1 h2

theorem remP_mul_pow {a : F2Poly} {m n : Nat} {u v w : B32}
    (hm : remP (pPow a m) = u) (hn : remP (pPow a n) = v) (hstep : mul32 u v = w) :
    remP (pPow a (m + n)) = w := by
  rw [remP_pEq (pPow_add a m n), remP_pMul, hm, hn, hstep]

theorem remP_mul_pow_eq {a : F2Poly} {m n k : Nat} {u v w : B32}
    (hm : remP (pPow a m) = u) (hn : remP (pPow a n) = v) (hstep : mul32 u v = w)
    (hexp : m + n = k) : remP (pPow a k) = w :=
  hexp ▸ remP_mul_pow hm hn hstep

/-! ### Fast Kernel-Checked Frobenius `X^(2^32) ≡ X` & Exact Order `2^32 - 1` -/

theorem remP_X_frob32 : remP (pPow pX (2 ^ 32)) = x32 := by
  have h0 : remP (pPow pX 1) = B32.ofNat 0x00000002 := by rw [remP_pEq (pPow_one pX), remP_pX]; rfl
  have s_1 := remP_sq1 h0 (v := B32.ofNat 0x00000004) (mul32_bytes (B32.ofNat 0x00000000) (B32.ofNat 0x00000000) (B32.ofNat 0x00000000) (B32.ofNat 0x00000004) rfl rfl rfl rfl)
  have s_2 := remP_sq1 s_1 (v := B32.ofNat 0x00000010) (mul32_bytes (B32.ofNat 0x00000000) (B32.ofNat 0x00000000) (B32.ofNat 0x00000000) (B32.ofNat 0x00000010) rfl rfl rfl rfl)
  have s_3 := remP_sq1 s_2 (v := B32.ofNat 0x00000100) (mul32_bytes (B32.ofNat 0x00000000) (B32.ofNat 0x00000000) (B32.ofNat 0x00000000) (B32.ofNat 0x00000100) rfl rfl rfl rfl)
  have s_4 := remP_sq1 s_3 (v := B32.ofNat 0x00010000) (mul32_bytes (B32.ofNat 0x00000000) (B32.ofNat 0x00000000) (B32.ofNat 0x00000100) (B32.ofNat 0x00010000) rfl rfl rfl rfl)
  have s_5 := remP_sq1 s_4 (v := B32.ofNat 0x04c11db7) (mul32_bytes (B32.ofNat 0x00000000) (B32.ofNat 0x00010000) (B32.ofNat 0x01000000) (B32.ofNat 0x04c11db7) rfl rfl rfl rfl)
  have s_6 := remP_sq1 s_5 (v := B32.ofNat 0x490d678d) (mul32_bytes (B32.ofNat 0x130476dc) (B32.ofNat 0x1c6fac87) (B32.ofNat 0x6b6d9ab7) (B32.ofNat 0x490d678d) rfl rfl rfl rfl)
  have s_7 := remP_sq1 s_6 (v := B32.ofNat 0xe8a45605) (mul32_bytes (B32.ofNat 0x0e2e63d5) (B32.ofNat 0x3afd9602) (B32.ofNat 0xf86290a3) (B32.ofNat 0xe8a45605) rfl rfl rfl rfl)
  have s_8 := remP_sq1 s_7 (v := B32.ofNat 0x75be46b7) (mul32_bytes (B32.ofNat 0x41052e93) (B32.ofNat 0x527674b5) (B32.ofNat 0x195c1045) (B32.ofNat 0x75be46b7) rfl rfl rfl rfl)
  have s_9 := remP_sq1 s_8 (v := B32.ofNat 0xe6228b11) (mul32_bytes (B32.ofNat 0x7b2efc20) (B32.ofNat 0x9688c2bb) (B32.ofNat 0x9c50b74a) (B32.ofNat 0xe6228b11) rfl rfl rfl rfl)
  have s_10 := remP_sq1 s_9 (v := B32.ofNat 0x567fddeb) (mul32_bytes (B32.ofNat 0x62eac95d) (B32.ofNat 0x3a268958) (B32.ofNat 0x2076d8f1) (B32.ofNat 0x567fddeb) rfl rfl rfl rfl)
  have s_11 := remP_sq1 s_10 (v := B32.ofNat 0x88fe2237) (mul32_bytes (B32.ofNat 0x45daaecd) (B32.ofNat 0xb0451aba) (B32.ofNat 0x7184a3b9) (B32.ofNat 0x88fe2237) rfl rfl rfl rfl)
  have s_12 := remP_sq1 s_11 (v := B32.ofNat 0x0e857e71) (mul32_bytes (B32.ofNat 0x0c667a4f) (B32.ofNat 0x30800ae1) (B32.ofNat 0x1611556e) (B32.ofNat 0x0e857e71) rfl rfl rfl rfl)
  have s_13 := remP_sq1 s_12 (v := B32.ofNat 0x7001e426) (mul32_bytes (B32.ofNat 0x5334f6ae) (B32.ofNat 0x294accee) (B32.ofNat 0x3337d05f) (B32.ofNat 0x7001e426) rfl rfl rfl rfl)
  have s_14 := remP_sq1 s_13 (v := B32.ofNat 0x075de2b2) (mul32_bytes (B32.ofNat 0x5b8f7f3b) (B32.ofNat 0xaca2bf40) (B32.ofNat 0x1544fe33) (B32.ofNat 0x075de2b2) rfl rfl rfl rfl)
  have s_15 := remP_sq1 s_14 (v := B32.ofNat 0xf12a7f90) (mul32_bytes (B32.ofNat 0x1491ad1e) (B32.ofNat 0x481a5451) (B32.ofNat 0x9dd69105) (B32.ofNat 0xf12a7f90) rfl rfl rfl rfl)
  have s_16 := remP_sq1 s_15 (v := B32.ofNat 0xf0b4a1c1) (mul32_bytes (B32.ofNat 0x763098fc) (B32.ofNat 0xeefb6b3d) (B32.ofNat 0x9f948d5b) (B32.ofNat 0xf0b4a1c1) rfl rfl rfl rfl)
  have s_17 := remP_sq1 s_16 (v := B32.ofNat 0x58f46c0c) (mul32_bytes (B32.ofNat 0x05f4749c) (B32.ofNat 0xe5c2a49e) (B32.ofNat 0x1a9b2156) (B32.ofNat 0x58f46c0c) rfl rfl rfl rfl)
  have s_18 := remP_sq1 s_17 (v := B32.ofNat 0xc3395ade) (mul32_bytes (B32.ofNat 0x3d2e6567) (B32.ofNat 0xbd5a7ec8) (B32.ofNat 0x21f6ea07) (B32.ofNat 0xc3395ade) rfl rfl rfl rfl)
  have s_19 := remP_sq1 s_18 (v := B32.ofNat 0x96837f8c) (mul32_bytes (B32.ofNat 0x6f279ce5) (B32.ofNat 0x78a8043a) (B32.ofNat 0xf3ba1582) (B32.ofNat 0x96837f8c) rfl rfl rfl rfl)
  have s_20 := remP_sq1 s_19 (v := B32.ofNat 0x544037f9) (mul32_bytes (B32.ofNat 0x6ec45228) (B32.ofNat 0xb54faea8) (B32.ofNat 0x5ebabb0e) (B32.ofNat 0x544037f9) rfl rfl rfl rfl)
  have s_21 := remP_sq1 s_20 (v := B32.ofNat 0x23b7b136) (mul32_bytes (B32.ofNat 0x4dde98f3) (B32.ofNat 0x900a4bff) (B32.ofNat 0x721d63cb) (B32.ofNat 0x23b7b136) rfl rfl rfl rfl)
  have s_22 := remP_sq1 s_21 (v := B32.ofNat 0xb2e16ba8) (mul32_bytes (B32.ofNat 0x012a8346) (B32.ofNat 0x004769e0) (B32.ofNat 0xa0dd74e3) (B32.ofNat 0xb2e16ba8) rfl rfl rfl rfl)
  have s_23 := remP_sq1 s_22 (v := B32.ofNat 0x725e7bfa) (mul32_bytes (B32.ofNat 0x440fd7cc) (B32.ofNat 0xaf900a4d) (B32.ofNat 0x15891591) (B32.ofNat 0x725e7bfa) rfl rfl rfl rfl)
  have s_24 := remP_sq1 s_23 (v := B32.ofNat 0xec709b5d) (mul32_bytes (B32.ofNat 0x46de798f) (B32.ofNat 0x93ee1f56) (B32.ofNat 0x6d71b03b) (B32.ofNat 0xec709b5d) rfl rfl rfl rfl)
  have s_25 := remP_sq1 s_24 (v := B32.ofNat 0xf77a7274) (mul32_bytes (B32.ofNat 0x13ad7827) (B32.ofNat 0x073d88c1) (B32.ofNat 0x57a440b7) (B32.ofNat 0xf77a7274) rfl rfl rfl rfl)
  have s_26 := remP_sq1 s_25 (v := B32.ofNat 0x2845d572) (mul32_bytes (B32.ofNat 0x507951e0) (B32.ofNat 0xa53da8b9) (B32.ofNat 0xda2da47e) (B32.ofNat 0x2845d572) rfl rfl rfl rfl)
  have s_27 := remP_sq1 s_26 (v := B32.ofNat 0x034e2515) (mul32_bytes (B32.ofNat 0x5990730c) (B32.ofNat 0x7d805de4) (B32.ofNat 0x16a90d3a) (B32.ofNat 0x034e2515) rfl rfl rfl rfl)
  have s_28 := remP_sq1 s_27 (v := B32.ofNat 0x79695942) (mul32_bytes (B32.ofNat 0x05d26f3f) (B32.ofNat 0x07f6e7fd) (B32.ofNat 0x8f12bee4) (B32.ofNat 0x79695942) rfl rfl rfl rfl)
  have s_29 := remP_sq1 s_28 (v := B32.ofNat 0x540cb128) (mul32_bytes (B32.ofNat 0x081fcfa9) (B32.ofNat 0xb90a4f34) (B32.ofNat 0x88c31325) (B32.ofNat 0x540cb128) rfl rfl rfl rfl)
  have s_30 := remP_sq1 s_29 (v := B32.ofNat 0x0b65d023) (mul32_bytes (B32.ofNat 0x5b055ae7) (B32.ofNat 0xab92ec5f) (B32.ofNat 0x54670d4c) (B32.ofNat 0x0b65d023) rfl rfl rfl rfl)
  have s_31 := remP_sq1 s_30 (v := B32.ofNat 0x3c344723) (mul32_bytes (B32.ofNat 0x4680f17d) (B32.ofNat 0x308efa13) (B32.ofNat 0x994e35e5) (B32.ofNat 0x3c344723) rfl rfl rfl rfl)
  have s_32 := remP_sq1 s_31 (v := B32.ofNat 0x00000002) (mul32_bytes (B32.ofNat 0x437ad8af) (B32.ofNat 0xe50405ae) (B32.ofNat 0x57ba4386) (B32.ofNat 0x00000002) rfl rfl rfl rfl)
  exact s_32

theorem modP_X_frob32 : modP (pPow pX (2 ^ 32)) pX :=
  (modP_iff_remP _ _).mpr (remP_X_frob32.trans remP_pX.symm)

/-- Universal Frobenius identity: `p^(2^32) ≡ p (mod P(X))` for EVERY `p : F2Poly`. -/
theorem frobenius_32 (p : F2Poly) : modP (pPow p (2 ^ 32)) p := by
  induction p with
  | nil => exact modP_of_pEq (pPow_zero_pos (2 ^ 32) (by decide))
  | cons b bs ih =>
    have hx : pEq (pMul pX bs) (pMulX bs) := by
      intro m
      simp only [pX, pMul, Bool.false_eq_true, ↓reduceIte, pCoeff_pAdd]
      cases m with
      | zero => rfl
      | succ j =>
        show Bool.xor false (pCoeff (pMul pOne bs) j) = pCoeff bs j
        rw [Bool.false_xor]
        exact pMul_one_left bs j
    have hsplit : pEq (b :: bs) (pAdd (if b then pOne else pZero) (pMul pX bs)) := by
      intro n
      rw [pCoeff_pAdd, hx n]
      cases n with
      | zero => cases b <;> rfl
      | succ k => cases b <;> simp [pOne, pZero, pMulX, pCoeff]
    have h1 := modP_pow (modP_of_pEq hsplit) (2 ^ 32)
    have h2 := modP_of_pEq (pFrob_add (if b then pOne else pZero) (pMul pX bs) 32)
    have hb : modP (pPow (if b then pOne else pZero) (2 ^ 32)) (if b then pOne else pZero) := by
      cases b
      · exact modP_of_pEq (pPow_zero_pos (2 ^ 32) (by decide))
      · exact modP_of_pEq (pPow_one_base (2 ^ 32))
    have hxb : modP (pPow (pMul pX bs) (2 ^ 32)) (pMul pX bs) :=
      modP_trans (modP_of_pEq (pPow_mul_distrib pX bs (2 ^ 32)))
        (modP_mul modP_X_frob32 ih)
    exact modP_trans h1 (modP_trans h2
      (modP_trans (modP_add hb hxb) (modP_of_pEq (pEq_symm hsplit))))

/-- IEEE 802.3 CRC-32 multiplicative order `2^32 - 1` and Fermat factorization. -/
def crcOrder    : Nat := 4294967295
def crcCubicExp : Nat := 1431655765

theorem crcOrder_eq : crcOrder = 2 ^ 32 - 1 := rfl
theorem crcOrder_factorization : crcOrder = 3 * 5 * 17 * 257 * 65537 := rfl
theorem crcCubicExp_spec : 3 * crcCubicExp + 1 = 2 ^ 32 := rfl

/-- Explicit inverse of `X` in `GF(2)[X]/(P)`: `(P(X) + 1) / X = 0x82608EDB`. -/
def xInvPoly : F2Poly := (B32.ofNat 0x82608EDB).toList

theorem remP_xInvPoly : remP xInvPoly = B32.ofNat 0x82608EDB := by
  dsimp only [xInvPoly, B32.toList, B16.toList]
  rw [remP_append, remPAcc_append, remP_append]
  have h3 : remP (B32.ofNat 0x82608EDB).hi.hi.toList = B32.ofNat 0x00000082 := rfl
  rw [h3]
  have h2 : remPAcc (B32.ofNat 0x82608EDB).hi.lo.toList (B32.ofNat 0x00000082) = B32.ofNat 0x00008260 := rfl
  rw [h2]
  have h1 : remPAcc (B32.ofNat 0x82608EDB).lo.hi.toList (B32.ofNat 0x00008260) = B32.ofNat 0x0082608e := rfl
  rw [h1]
  rfl

theorem remP_X_mul_xInv : modP (pMul pX xInvPoly) pOne := by
  rw [modP_iff_remP, remP_pMul, remP_pX, remP_xInvPoly, remP_pOne]
  exact mul32_bytes (B32.ofNat 0x00000000) (B32.ofNat 0x00000000) (B32.ofNat 0x00000000) (B32.ofNat 0x00000001) rfl rfl rfl rfl

/-- `X^(2^32 - 1) ≡ 1 (mod P(X))`, deduced directly from `X^(2^32) ≡ X` and `X * X^{-1} ≡ 1`. -/
theorem modP_X_pow_order : modP (pPow pX crcOrder) pOne := by
  have h1 : modP (pMul pX (pPow pX crcOrder)) pX := modP_X_frob32
  have h2 := modP_mul (modP_refl xInvPoly) h1
  have hL : modP (pPow pX crcOrder) (pMul xInvPoly (pMul pX (pPow pX crcOrder))) := by
    have s1 := modP_of_pEq (pEq_symm (pMul_one_left (pPow pX crcOrder)))
    have s2 := modP_mul (modP_trans (modP_symm remP_X_mul_xInv) (modP_of_pEq (pMul_comm pX xInvPoly)))
      (modP_refl (pPow pX crcOrder))
    have s3 := modP_of_pEq (pMul_assoc xInvPoly pX (pPow pX crcOrder))
    exact modP_trans s1 (modP_trans s2 s3)
  have hR : modP (pMul xInvPoly pX) pOne :=
    modP_trans (modP_of_pEq (pMul_comm xInvPoly pX)) remP_X_mul_xInv
  exact modP_trans hL (modP_trans h2 hR)

private theorem remP_X_3 : remP (pPow pX 3) = B32.ofNat 0x00000008 := by
  have h1 : remP (pPow pX 1) = B32.ofNat 0x00000002 := by rw [remP_pEq (pPow_one pX), remP_pX]; rfl
  have h2 := remP_sq1 h1 (v := B32.ofNat 0x00000004) (mul32_bytes (B32.ofNat 0x00000000) (B32.ofNat 0x00000000) (B32.ofNat 0x00000000) (B32.ofNat 0x00000004) rfl rfl rfl rfl)
  exact remP_mul_pow h2 h1 (w := B32.ofNat 0x00000008) (mul32_bytes (B32.ofNat 0x00000000) (B32.ofNat 0x00000000) (B32.ofNat 0x00000000) (B32.ofNat 0x00000008) rfl rfl rfl rfl)

private theorem remP_X_15 : remP (pPow pX 15) = B32.ofNat 0x00008000 := by
  have y2 := remP_X_3
  have s_1 := remP_sq1 y2 (v := B32.ofNat 0x00000040) (mul32_bytes (B32.ofNat 0x00000000) (B32.ofNat 0x00000000) (B32.ofNat 0x00000000) (B32.ofNat 0x00000040) rfl rfl rfl rfl)
  have s_2 := remP_sq1 s_1 (v := B32.ofNat 0x00001000) (mul32_bytes (B32.ofNat 0x00000000) (B32.ofNat 0x00000000) (B32.ofNat 0x00000000) (B32.ofNat 0x00001000) rfl rfl rfl rfl)
  exact remP_mul_pow s_2 y2 (w := B32.ofNat 0x00008000) (mul32_bytes (B32.ofNat 0x00000000) (B32.ofNat 0x00000000) (B32.ofNat 0x00000080) (B32.ofNat 0x00008000) rfl rfl rfl rfl)

private theorem remP_X_255 : remP (pPow pX 255) = B32.ofNat 0xb8bfad80 := by
  have y4 := remP_X_15
  have s_1 := remP_sq1 y4 (v := B32.ofNat 0x40000000) (mul32_bytes (B32.ofNat 0x00000000) (B32.ofNat 0x00000000) (B32.ofNat 0x00400000) (B32.ofNat 0x40000000) rfl rfl rfl rfl)
  have s_2 := remP_sq1 s_1 (v := B32.ofNat 0xf7142da3) (mul32_bytes (B32.ofNat 0x4c11db70) (B32.ofNat 0x10519b13) (B32.ofNat 0x1d8ac870) (B32.ofNat 0xf7142da3) rfl rfl rfl rfl)
  have s_3 := remP_sq1 s_2 (v := B32.ofNat 0x07f6e306) (mul32_bytes (B32.ofNat 0x76e4d715) (B32.ofNat 0x86fbb28d) (B32.ofNat 0x9ac36fad) (B32.ofNat 0x07f6e306) rfl rfl rfl rfl)
  have s_4 := remP_sq1 s_3 (v := B32.ofNat 0xd60a6c79) (mul32_bytes (B32.ofNat 0x17c0a912) (B32.ofNat 0x0c30fa2f) (B32.ofNat 0xfc7a8840) (B32.ofNat 0xd60a6c79) rfl rfl rfl rfl)
  exact remP_mul_pow_eq s_4 y4 (w := B32.ofNat 0xb8bfad80) (mul32_bytes (B32.ofNat 0x006b0000) (B32.ofNat 0x6b050000) (B32.ofNat 0x82d80df6) (B32.ofNat 0xb8bfad80) rfl rfl rfl rfl) rfl

/-- Exact remainders of `X^((2^32 - 1)/q)` for all 5 Fermat prime factors `q`. -/
theorem remP_X_div65537 : remP (pPow pX (crcOrder / 65537)) = B32.ofNat 0xfa3ade3b := by
  have y8 := remP_X_255
  have s_1 := remP_sq1 y8 (v := B32.ofNat 0xfad86b72) (mul32_bytes (B32.ofNat 0x2567df1c) (B32.ofNat 0xeb2378ce) (B32.ofNat 0x1b8fcf8b) (B32.ofNat 0xfad86b72) rfl rfl rfl rfl)
  have s_2 := remP_sq1 s_1 (v := B32.ofNat 0x541bab68) (mul32_bytes (B32.ofNat 0x6085f1f8) (B32.ofNat 0x97f30cb1) (B32.ofNat 0x7a8e68b8) (B32.ofNat 0x541bab68) rfl rfl rfl rfl)
  have s_3 := remP_sq1 s_2 (v := B32.ofNat 0x83ecb1e4) (mul32_bytes (B32.ofNat 0x5fee07e7) (B32.ofNat 0xadd3b1c7) (B32.ofNat 0x50a3e5ab) (B32.ofNat 0x83ecb1e4) rfl rfl rfl rfl)
  have s_4 := remP_sq1 s_3 (v := B32.ofNat 0xfe0ca72f) (mul32_bytes (B32.ofNat 0x46eb505b) (B32.ofNat 0x5b96d417) (B32.ofNat 0xa9bf4d4a) (B32.ofNat 0xfe0ca72f) rfl rfl rfl rfl)
  have s_5 := remP_sq1 s_4 (v := B32.ofNat 0xd6de9fba) (mul32_bytes (B32.ofNat 0x3f38e0a6) (B32.ofNat 0xcfcea535) (B32.ofNat 0x33a7e270) (B32.ofNat 0xd6de9fba) rfl rfl rfl rfl)
  have s_6 := remP_sq1 s_5 (v := B32.ofNat 0x494af331) (mul32_bytes (B32.ofNat 0x3f903f0c) (B32.ofNat 0xefa05343) (B32.ofNat 0x6cd9206b) (B32.ofNat 0x494af331) rfl rfl rfl rfl)
  have s_7 := remP_sq1 s_6 (v := B32.ofNat 0xe231385d) (mul32_bytes (B32.ofNat 0x1db07d89) (B32.ofNat 0x0bcebc79) (B32.ofNat 0x8b650033) (B32.ofNat 0xe231385d) rfl rfl rfl rfl)
  have s_8 := remP_sq1 s_7 (v := B32.ofNat 0xcb2caf7c) (mul32_bytes (B32.ofNat 0x7d049f01) (B32.ofNat 0x1770cc07) (B32.ofNat 0x0df370f6) (B32.ofNat 0xcb2caf7c) rfl rfl rfl rfl)
  exact remP_mul_pow_eq s_8 y8 (w := B32.ofNat 0xfa3ade3b) (mul32_bytes (B32.ofNat 0x86326ad5) (B32.ofNat 0x3d07c92c) (B32.ofNat 0x419d6d67) (B32.ofNat 0xfa3ade3b) rfl rfl rfl rfl) rfl

theorem remP_X_div257 : remP (pPow pX (crcOrder / 257)) = B32.ofNat 0x934438ac := by
  have y8 := remP_X_255
  have s_1 := remP_sq1 y8 (v := B32.ofNat 0xfad86b72) (mul32_bytes (B32.ofNat 0x2567df1c) (B32.ofNat 0xeb2378ce) (B32.ofNat 0x1b8fcf8b) (B32.ofNat 0xfad86b72) rfl rfl rfl rfl)
  have s_2 := remP_sq1 s_1 (v := B32.ofNat 0x541bab68) (mul32_bytes (B32.ofNat 0x6085f1f8) (B32.ofNat 0x97f30cb1) (B32.ofNat 0x7a8e68b8) (B32.ofNat 0x541bab68) rfl rfl rfl rfl)
  have s_3 := remP_sq1 s_2 (v := B32.ofNat 0x83ecb1e4) (mul32_bytes (B32.ofNat 0x5fee07e7) (B32.ofNat 0xadd3b1c7) (B32.ofNat 0x50a3e5ab) (B32.ofNat 0x83ecb1e4) rfl rfl rfl rfl)
  have s_4 := remP_sq1 s_3 (v := B32.ofNat 0xfe0ca72f) (mul32_bytes (B32.ofNat 0x46eb505b) (B32.ofNat 0x5b96d417) (B32.ofNat 0xa9bf4d4a) (B32.ofNat 0xfe0ca72f) rfl rfl rfl rfl)
  have s_5 := remP_sq1 s_4 (v := B32.ofNat 0xd6de9fba) (mul32_bytes (B32.ofNat 0x3f38e0a6) (B32.ofNat 0xcfcea535) (B32.ofNat 0x33a7e270) (B32.ofNat 0xd6de9fba) rfl rfl rfl rfl)
  have s_6 := remP_sq1 s_5 (v := B32.ofNat 0x494af331) (mul32_bytes (B32.ofNat 0x3f903f0c) (B32.ofNat 0xefa05343) (B32.ofNat 0x6cd9206b) (B32.ofNat 0x494af331) rfl rfl rfl rfl)
  have s_7 := remP_sq1 s_6 (v := B32.ofNat 0xe231385d) (mul32_bytes (B32.ofNat 0x1db07d89) (B32.ofNat 0x0bcebc79) (B32.ofNat 0x8b650033) (B32.ofNat 0xe231385d) rfl rfl rfl rfl)
  have s_8 := remP_sq1 s_7 (v := B32.ofNat 0xcb2caf7c) (mul32_bytes (B32.ofNat 0x7d049f01) (B32.ofNat 0x1770cc07) (B32.ofNat 0x0df370f6) (B32.ofNat 0xcb2caf7c) rfl rfl rfl rfl)
  have s_9 := remP_sq1 s_8 (v := B32.ofNat 0x2f701d53) (mul32_bytes (B32.ofNat 0x21fb4063) (B32.ofNat 0x0efda1d3) (B32.ofNat 0xdcf3e541) (B32.ofNat 0x2f701d53) rfl rfl rfl rfl)
  have s_10 := remP_sq1 s_9 (v := B32.ofNat 0x97d3d14d) (mul32_bytes (B32.ofNat 0x4ad7649d) (B32.ofNat 0x3c618b55) (B32.ofNat 0x93c7d29a) (B32.ofNat 0x97d3d14d) rfl rfl rfl rfl)
  have s_11 := remP_sq1 s_10 (v := B32.ofNat 0xd38491b0) (mul32_bytes (B32.ofNat 0x43a9e973) (B32.ofNat 0xfe5a3c4c) (B32.ofNat 0xaa1ab7cc) (B32.ofNat 0xd38491b0) rfl rfl rfl rfl)
  have s_12 := remP_sq1 s_11 (v := B32.ofNat 0xb086cbe6) (mul32_bytes (B32.ofNat 0x13feab60) (B32.ofNat 0xb08c1328) (B32.ofNat 0xa7094785) (B32.ofNat 0xb086cbe6) rfl rfl rfl rfl)
  have s_13 := remP_sq1 s_12 (v := B32.ofNat 0x3f9dd313) (mul32_bytes (B32.ofNat 0x78932abc) (B32.ofNat 0xe639676d) (B32.ofNat 0x319612b6) (B32.ofNat 0x3f9dd313) rfl rfl rfl rfl)
  have s_14 := remP_sq1 s_13 (v := B32.ofNat 0x738f3bbc) (mul32_bytes (B32.ofNat 0x5f9d99da) (B32.ofNat 0xaaad2e6e) (B32.ofNat 0xa23f1a34) (B32.ofNat 0x738f3bbc) rfl rfl rfl rfl)
  have s_15 := remP_sq1 s_14 (v := B32.ofNat 0x7a670cfa) (mul32_bytes (B32.ofNat 0x659fdf9f) (B32.ofNat 0xda8f35d9) (B32.ofNat 0xdf52cf8d) (B32.ofNat 0x7a670cfa) rfl rfl rfl rfl)
  have s_16 := remP_sq1 s_15 (v := B32.ofNat 0x28343728) (mul32_bytes (B32.ofNat 0x0f70a05f) (B32.ofNat 0xb6e9beeb) (B32.ofNat 0x7d20449a) (B32.ofNat 0x28343728) rfl rfl rfl rfl)
  exact remP_mul_pow_eq s_16 y8 (w := B32.ofNat 0x934438ac) (mul32_bytes (B32.ofNat 0x979b3c1e) (B32.ofNat 0xae08d0e1) (B32.ofNat 0x061e5949) (B32.ofNat 0x934438ac) rfl rfl rfl rfl) rfl

theorem remP_X_div17 : remP (pPow pX (crcOrder / 17)) = B32.ofNat 0x053c1431 := by
  have y4 := remP_X_15
  have r_1 := remP_sq1 y4 (v := B32.ofNat 0x40000000) (mul32_bytes (B32.ofNat 0x00000000) (B32.ofNat 0x00000000) (B32.ofNat 0x00400000) (B32.ofNat 0x40000000) rfl rfl rfl rfl)
  have r_2 := remP_sq1 r_1 (v := B32.ofNat 0xf7142da3) (mul32_bytes (B32.ofNat 0x4c11db70) (B32.ofNat 0x10519b13) (B32.ofNat 0x1d8ac870) (B32.ofNat 0xf7142da3) rfl rfl rfl rfl)
  have r_3 := remP_sq1 r_2 (v := B32.ofNat 0x07f6e306) (mul32_bytes (B32.ofNat 0x76e4d715) (B32.ofNat 0x86fbb28d) (B32.ofNat 0x9ac36fad) (B32.ofNat 0x07f6e306) rfl rfl rfl rfl)
  have r_4 := remP_sq1 r_3 (v := B32.ofNat 0xd60a6c79) (mul32_bytes (B32.ofNat 0x17c0a912) (B32.ofNat 0x0c30fa2f) (B32.ofNat 0xfc7a8840) (B32.ofNat 0xd60a6c79) rfl rfl rfl rfl)
  have r_5 := remP_sq1 r_4 (v := B32.ofNat 0xd3504ec7) (mul32_bytes (B32.ofNat 0x6f603af6) (B32.ofNat 0xf6d06615) (B32.ofNat 0x5f5d86c1) (B32.ofNat 0xd3504ec7) rfl rfl rfl rfl)
  have r_6 := remP_sq1 r_5 (v := B32.ofNat 0x2ecc3300) (mul32_bytes (B32.ofNat 0x40965bc9) (B32.ofNat 0xb5317958) (B32.ofNat 0xeac0b2ef) (B32.ofNat 0x2ecc3300) rfl rfl rfl rfl)
  have r_7 := remP_sq1 r_6 (v := B32.ofNat 0x3cb34bf1) (mul32_bytes (B32.ofNat 0x5a4b24dc) (B32.ofNat 0x79a1e872) (B32.ofNat 0x3bc3caed) (B32.ofNat 0x3cb34bf1) rfl rfl rfl rfl)
  have r_8 := remP_sq1 r_7 (v := B32.ofNat 0x1ac28d51) (mul32_bytes (B32.ofNat 0x5dcfda17) (B32.ofNat 0xa436d2d1) (B32.ofNat 0x64ea2e03) (B32.ofNat 0x1ac28d51) rfl rfl rfl rfl)
  have z16 := remP_mul_pow r_8 y4 (w := B32.ofNat 0xf3b9f807) (mul32_bytes (B32.ofNat 0x000d0000) (B32.ofNat 0x0d610000) (B32.ofNat 0x508b06d3) (B32.ofNat 0xf3b9f807) rfl rfl rfl rfl)
  have u_1 := remP_sq1 z16 (v := B32.ofNat 0x33599433) (mul32_bytes (B32.ofNat 0x05ba4ab5) (B32.ofNat 0xc74f1e6e) (B32.ofNat 0x9aea61aa) (B32.ofNat 0x33599433) rfl rfl rfl rfl)
  have u_2 := remP_sq1 u_1 (v := B32.ofNat 0x153dfa23) (mul32_bytes (B32.ofNat 0x1c84126e) (B32.ofNat 0x8be8f445) (B32.ofNat 0x9d1d6955) (B32.ofNat 0x153dfa23) rfl rfl rfl rfl)
  have u_3 := remP_sq1 u_2 (v := B32.ofNat 0x7e10ac80) (mul32_bytes (B32.ofNat 0x16d4ad28) (B32.ofNat 0x933cbdfc) (B32.ofNat 0x8798206d) (B32.ofNat 0x7e10ac80) rfl rfl rfl rfl)
  have u_4 := remP_sq1 u_3 (v := B32.ofNat 0xad062161) (mul32_bytes (B32.ofNat 0x0806471b) (B32.ofNat 0xdf026ebd) (B32.ofNat 0x348e1baa) (B32.ofNat 0xad062161) rfl rfl rfl rfl)
  have u_5 := remP_sq1 u_4 (v := B32.ofNat 0x9c8b20ca) (mul32_bytes (B32.ofNat 0x757935e6) (B32.ofNat 0x6d137113) (B32.ofNat 0xd80fee1e) (B32.ofNat 0x9c8b20ca) rfl rfl rfl rfl)
  have u_6 := remP_sq1 u_5 (v := B32.ofNat 0x00dac446) (mul32_bytes (B32.ofNat 0x2b108118) (B32.ofNat 0xb870dc99) (B32.ofNat 0x3bdc1d2f) (B32.ofNat 0x00dac446) rfl rfl rfl rfl)
  have u_7 := remP_sq1 u_6 (v := B32.ofNat 0xf49c203c) (mul32_bytes (B32.ofNat 0x00000000) (B32.ofNat 0x511cdc5c) (B32.ofNat 0x3832c928) (B32.ofNat 0xf49c203c) rfl rfl rfl rfl)
  have u_8 := remP_sq1 u_7 (v := B32.ofNat 0x74dda0f3) (mul32_bytes (B32.ofNat 0x0e7c55dc) (B32.ofNat 0xd5ede08a) (B32.ofNat 0x08a5d678) (B32.ofNat 0x74dda0f3) rfl rfl rfl rfl)
  have u_9 := remP_sq1 u_8 (v := B32.ofNat 0xf15ee657) (mul32_bytes (B32.ofNat 0x69a41e47) (B32.ofNat 0xaef792c1) (B32.ofNat 0x08614ba8) (B32.ofNat 0xf15ee657) rfl rfl rfl rfl)
  have u_10 := remP_sq1 u_9 (v := B32.ofNat 0x7a8851c2) (mul32_bytes (B32.ofNat 0x58f437eb) (B32.ofNat 0x8b7a1a67) (B32.ofNat 0x92122b62) (B32.ofNat 0x7a8851c2) rfl rfl rfl rfl)
  have u_11 := remP_sq1 u_10 (v := B32.ofNat 0x420424f2) (mul32_bytes (B32.ofNat 0x211dc96f) (B32.ofNat 0xf9fd66dd) (B32.ofNat 0x48d6c61b) (B32.ofNat 0x420424f2) rfl rfl rfl rfl)
  have u_12 := remP_sq1 u_11 (v := B32.ofNat 0xb87711cb) (mul32_bytes (B32.ofNat 0x4910ae14) (B32.ofNat 0x0a301a07) (B32.ofNat 0x75cd2c51) (B32.ofNat 0xb87711cb) rfl rfl rfl rfl)
  have u_13 := remP_sq1 u_12 (v := B32.ofNat 0xda19fc1f) (mul32_bytes (B32.ofNat 0x52e05514) (B32.ofNat 0xfca1d62f) (B32.ofNat 0x092f8f77) (B32.ofNat 0xda19fc1f) rfl rfl rfl rfl)
  have u_14 := remP_sq1 u_13 (v := B32.ofNat 0x3c2d19d4) (mul32_bytes (B32.ofNat 0x33b467c6) (B32.ofNat 0xed149b3f) (B32.ofNat 0x22f858b1) (B32.ofNat 0x3c2d19d4) rfl rfl rfl rfl)
  have u_15 := remP_sq1 u_14 (v := B32.ofNat 0xf30af90b) (mul32_bytes (B32.ofNat 0x416b655b) (B32.ofNat 0xe9f6f1d6) (B32.ofNat 0x0787712c) (B32.ofNat 0xf30af90b) rfl rfl rfl rfl)
  have u_16 := remP_sq1 u_15 (v := B32.ofNat 0xf2e67331) (mul32_bytes (B32.ofNat 0x6c7fbde1) (B32.ofNat 0x82d0cb0f) (B32.ofNat 0xb8fe1e9d) (B32.ofNat 0xf2e67331) rfl rfl rfl rfl)
  exact remP_mul_pow_eq u_16 z16 (w := B32.ofNat 0x053c1431) (mul32_bytes (B32.ofNat 0xf603b2b2) (B32.ofNat 0xa6fb4b01) (B32.ofNat 0x0bd9be61) (B32.ofNat 0x053c1431) rfl rfl rfl rfl) rfl

theorem remP_X_div5 : remP (pPow pX (crcOrder / 5)) = B32.ofNat 0x1e488021 := by
  have y2 := remP_X_3
  have a_1 := remP_sq1 y2 (v := B32.ofNat 0x00000040) (mul32_bytes (B32.ofNat 0x00000000) (B32.ofNat 0x00000000) (B32.ofNat 0x00000000) (B32.ofNat 0x00000040) rfl rfl rfl rfl)
  have a_2 := remP_sq1 a_1 (v := B32.ofNat 0x00001000) (mul32_bytes (B32.ofNat 0x00000000) (B32.ofNat 0x00000000) (B32.ofNat 0x00000000) (B32.ofNat 0x00001000) rfl rfl rfl rfl)
  have a_3 := remP_sq1 a_2 (v := B32.ofNat 0x01000000) (mul32_bytes (B32.ofNat 0x00000000) (B32.ofNat 0x00000000) (B32.ofNat 0x00010000) (B32.ofNat 0x01000000) rfl rfl rfl rfl)
  have a_4 := remP_sq1 a_3 (v := B32.ofNat 0x01d8ac87) (mul32_bytes (B32.ofNat 0x01000000) (B32.ofNat 0x04c11db7) (B32.ofNat 0xd219c1dc) (B32.ofNat 0x01d8ac87) rfl rfl rfl rfl)
  have w8 := remP_mul_pow a_4 y2 (w := B32.ofNat 0x0ec56438) (mul32_bytes (B32.ofNat 0x00000008) (B32.ofNat 0x00000ec0) (B32.ofNat 0x000ec560) (B32.ofNat 0x0ec56438) rfl rfl rfl rfl)
  have b_1 := remP_sq1 w8 (v := B32.ofNat 0x61146f74) (mul32_bytes (B32.ofNat 0x50b47950) (B32.ofNat 0x39d16b03) (B32.ofNat 0x7cf2bc11) (B32.ofNat 0x61146f74) rfl rfl rfl rfl)
  have b_2 := remP_sq1 b_1 (v := B32.ofNat 0x0064c29d) (mul32_bytes (B32.ofNat 0x5997f158) (B32.ofNat 0x46ff199d) (B32.ofNat 0xcfd6726b) (B32.ofNat 0x0064c29d) rfl rfl rfl rfl)
  have b_3 := remP_sq1 b_2 (v := B32.ofNat 0x4960209b) (mul32_bytes (B32.ofNat 0x00000000) (B32.ofNat 0x143bfe94) (B32.ofNat 0x4f735556) (B32.ofNat 0x4960209b) rfl rfl rfl rfl)
  have b_4 := remP_sq1 b_3 (v := B32.ofNat 0xd1925b1b) (mul32_bytes (B32.ofNat 0x1678d9f3) (B32.ofNat 0x3d184073) (B32.ofNat 0xf3727b2c) (B32.ofNat 0xd1925b1b) rfl rfl rfl rfl)
  have b_5 := remP_sq1 b_4 (v := B32.ofNat 0x6aac51cf) (mul32_bytes (B32.ofNat 0x195a175b) (B32.ofNat 0xf8424a32) (B32.ofNat 0x86d1adae) (B32.ofNat 0x6aac51cf) rfl rfl rfl rfl)
  have b_6 := remP_sq1 b_5 (v := B32.ofNat 0x975c44cd) (mul32_bytes (B32.ofNat 0x21b1ca6a) (B32.ofNat 0x2ae16d35) (B32.ofNat 0x44a42bdd) (B32.ofNat 0x975c44cd) rfl rfl rfl rfl)
  have b_7 := remP_sq1 b_6 (v := B32.ofNat 0xbc817d90) (mul32_bytes (B32.ofNat 0x0f3499f3) (B32.ofNat 0xfe396447) (B32.ofNat 0x8056dc92) (B32.ofNat 0xbc817d90) rfl rfl rfl rfl)
  have b_8 := remP_sq1 b_7 (v := B32.ofNat 0x4afc9fac) (mul32_bytes (B32.ofNat 0x2dcba2dc) (B32.ofNat 0xda6a52ae) (B32.ofNat 0x419d4023) (B32.ofNat 0x4afc9fac) rfl rfl rfl rfl)
  have w16 := remP_mul_pow b_8 w8 (w := B32.ofNat 0xef399583) (mul32_bytes (B32.ofNat 0xd7bbc169) (B32.ofNat 0x09f77e27) (B32.ofNat 0x1b65c5e2) (B32.ofNat 0xef399583) rfl rfl rfl rfl)
  have u_1 := remP_sq1 w16 (v := B32.ofNat 0xd182cb68) (mul32_bytes (B32.ofNat 0x2a6e886a) (B32.ofNat 0x046a7651) (B32.ofNat 0x8ac0b6d2) (B32.ofNat 0xd182cb68) rfl rfl rfl rfl)
  have u_2 := remP_sq1 u_1 (v := B32.ofNat 0xf9b58516) (mul32_bytes (B32.ofNat 0x142fa558) (B32.ofNat 0x9cbce1e4) (B32.ofNat 0xa06a4c64) (B32.ofNat 0xf9b58516) rfl rfl rfl rfl)
  have u_3 := remP_sq1 u_2 (v := B32.ofNat 0x2fd6ade9) (mul32_bytes (B32.ofNat 0x410050ea) (B32.ofNat 0xccb41504) (B32.ofNat 0xc1c9b5e9) (B32.ofNat 0x2fd6ade9) rfl rfl rfl rfl)
  have u_4 := remP_sq1 u_3 (v := B32.ofNat 0x89a47440) (mul32_bytes (B32.ofNat 0x5845e52b) (B32.ofNat 0x6885aae3) (B32.ofNat 0xb1ef0923) (B32.ofNat 0x89a47440) rfl rfl rfl rfl)
  have u_5 := remP_sq1 u_4 (v := B32.ofNat 0xfb839b87) (mul32_bytes (B32.ofNat 0x223b8637) (B32.ofNat 0x0cd2388c) (B32.ofNat 0xf08a87fb) (B32.ofNat 0xfb839b87) rfl rfl rfl rfl)
  have u_6 := remP_sq1 u_5 (v := B32.ofNat 0xe1c8132d) (mul32_bytes (B32.ofNat 0x56ab5a0d) (B32.ofNat 0xd1ba023f) (B32.ofNat 0xf5840924) (B32.ofNat 0xe1c8132d) rfl rfl rfl rfl)
  have u_7 := remP_sq1 u_6 (v := B32.ofNat 0x3fbede0d) (mul32_bytes (B32.ofNat 0x2554f696) (B32.ofNat 0x4f9442e9) (B32.ofNat 0x9e1d9ed0) (B32.ofNat 0x3fbede0d) rfl rfl rfl rfl)
  have u_8 := remP_sq1 u_7 (v := B32.ofNat 0x213f702a) (mul32_bytes (B32.ofNat 0x583da050) (B32.ofNat 0xaf8d08af) (B32.ofNat 0xb6bef5fb) (B32.ofNat 0x213f702a) rfl rfl rfl rfl)
  have u_9 := remP_sq1 u_8 (v := B32.ofNat 0x9042c4df) (mul32_bytes (B32.ofNat 0x15d503b6) (B32.ofNat 0x4ace8078) (B32.ofNat 0x92c773cb) (B32.ofNat 0x9042c4df) rfl rfl rfl rfl)
  have u_10 := remP_sq1 u_9 (v := B32.ofNat 0x5e3bb678) (mul32_bytes (B32.ofNat 0x15094fb0) (B32.ofNat 0xed4963ee) (B32.ofNat 0x5df4630b) (B32.ofNat 0x5e3bb678) rfl rfl rfl rfl)
  have u_11 := remP_sq1 u_10 (v := B32.ofNat 0xb6d00291) (mul32_bytes (B32.ofNat 0x10c23997) (B32.ofNat 0x8c7816dc) (B32.ofNat 0x41ba30fa) (B32.ofNat 0xb6d00291) rfl rfl rfl rfl)
  have u_12 := remP_sq1 u_11 (v := B32.ofNat 0xe8694b09) (mul32_bytes (B32.ofNat 0x4aa227ca) (B32.ofNat 0xd9533245) (B32.ofNat 0x0901e673) (B32.ofNat 0xe8694b09) rfl rfl rfl rfl)
  have u_13 := remP_sq1 u_12 (v := B32.ofNat 0x59ae0708) (mul32_bytes (B32.ofNat 0x0b07a273) (B32.ofNat 0x0892bea0) (B32.ofNat 0x342bfc5f) (B32.ofNat 0x59ae0708) rfl rfl rfl rfl)
  have u_14 := remP_sq1 u_13 (v := B32.ofNat 0x336eaa2d) (mul32_bytes (B32.ofNat 0x2d6f4b0f) (B32.ofNat 0xb7d5b07f) (B32.ofNat 0xfe42aaf4) (B32.ofNat 0x336eaa2d) rfl rfl rfl rfl)
  have u_15 := remP_sq1 u_14 (v := B32.ofNat 0xdc80ab19) (mul32_bytes (B32.ofNat 0x1949726c) (B32.ofNat 0x8a8cef78) (B32.ofNat 0x9dde6350) (B32.ofNat 0xdc80ab19) rfl rfl rfl rfl)
  have u_16 := remP_sq1 u_15 (v := B32.ofNat 0x94c8a3fc) (mul32_bytes (B32.ofNat 0x4224b94c) (B32.ofNat 0xc9c3ed04) (B32.ofNat 0x045c085c) (B32.ofNat 0x94c8a3fc) rfl rfl rfl rfl)
  exact remP_mul_pow_eq u_16 w16 (w := B32.ofNat 0x1e488021) (mul32_bytes (B32.ofNat 0x1c8b048d) (B32.ofNat 0xc6b77b5a) (B32.ofNat 0x3d2b45b8) (B32.ofNat 0x1e488021) rfl rfl rfl rfl) rfl

theorem remP_X_div3 : remP (pPow pX crcCubicExp) = B32.ofNat 0x4ad76ce3 := by
  have h1 : remP (pPow pX 1) = B32.ofNat 0x00000002 := by rw [remP_pEq (pPow_one pX), remP_pX]; rfl
  have p_1 := remP_sq1 h1 (v := B32.ofNat 0x00000004) (mul32_bytes (B32.ofNat 0x00000000) (B32.ofNat 0x00000000) (B32.ofNat 0x00000000) (B32.ofNat 0x00000004) rfl rfl rfl rfl)
  have p_2 := remP_sq1 p_1 (v := B32.ofNat 0x00000010) (mul32_bytes (B32.ofNat 0x00000000) (B32.ofNat 0x00000000) (B32.ofNat 0x00000000) (B32.ofNat 0x00000010) rfl rfl rfl rfl)
  have v4 := remP_mul_pow p_2 h1 (w := B32.ofNat 0x00000020) (mul32_bytes (B32.ofNat 0x00000000) (B32.ofNat 0x00000000) (B32.ofNat 0x00000000) (B32.ofNat 0x00000020) rfl rfl rfl rfl)
  have a_1 := remP_sq1 v4 (v := B32.ofNat 0x00000400) (mul32_bytes (B32.ofNat 0x00000000) (B32.ofNat 0x00000000) (B32.ofNat 0x00000000) (B32.ofNat 0x00000400) rfl rfl rfl rfl)
  have a_2 := remP_sq1 a_1 (v := B32.ofNat 0x00100000) (mul32_bytes (B32.ofNat 0x00000000) (B32.ofNat 0x00000000) (B32.ofNat 0x00001000) (B32.ofNat 0x00100000) rfl rfl rfl rfl)
  have a_3 := remP_sq1 a_2 (v := B32.ofNat 0xd219c1dc) (mul32_bytes (B32.ofNat 0x00000000) (B32.ofNat 0x01000000) (B32.ofNat 0x04c11db7) (B32.ofNat 0xd219c1dc) rfl rfl rfl rfl)
  have a_4 := remP_sq1 a_3 (v := B32.ofNat 0x4f576811) (mul32_bytes (B32.ofNat 0x7369b1c8) (B32.ofNat 0xcc46eaa3) (B32.ofNat 0x3fbfddf5) (B32.ofNat 0x4f576811) rfl rfl rfl rfl)
  have v8 := remP_mul_pow a_4 v4 (w := B32.ofNat 0xc824f22f) (mul32_bytes (B32.ofNat 0x000009e0) (B32.ofNat 0x0009eae0) (B32.ofNat 0x09eaed00) (B32.ofNat 0xc824f22f) rfl rfl rfl rfl)
  have b_1 := remP_sq1 v8 (v := B32.ofNat 0x0c1d62ba) (mul32_bytes (B32.ofNat 0x22f5a63f) (B32.ofNat 0x23913274) (B32.ofNat 0x348bb02e) (B32.ofNat 0x0c1d62ba) rfl rfl rfl rfl)
  have b_2 := remP_sq1 b_1 (v := B32.ofNat 0xd1eadb98) (mul32_bytes (B32.ofNat 0x509e9f38) (B32.ofNat 0x7b5d4525) (B32.ofNat 0x03f6f45c) (B32.ofNat 0xd1eadb98) rfl rfl rfl rfl)
  have b_3 := remP_sq1 b_2 (v := B32.ofNat 0x99461adb) (mul32_bytes (B32.ofNat 0x3ccafea8) (B32.ofNat 0x858401c4) (B32.ofNat 0xf4c68ad8) (B32.ofNat 0x99461adb) rfl rfl rfl rfl)
  have b_4 := remP_sq1 b_3 (v := B32.ofNat 0x348de05f) (mul32_bytes (B32.ofNat 0x545d61f3) (B32.ofNat 0xbf061b4a) (B32.ofNat 0xdabbaf79) (B32.ofNat 0x348de05f) rfl rfl rfl rfl)
  have b_5 := remP_sq1 b_4 (v := B32.ofNat 0xd402d56b) (mul32_bytes (B32.ofNat 0x1c90e407) (B32.ofNat 0x8a861b5e) (B32.ofNat 0x7c799d5f) (B32.ofNat 0xd402d56b) rfl rfl rfl rfl)
  have b_6 := remP_sq1 b_5 (v := B32.ofNat 0xa5f58da8) (mul32_bytes (B32.ofNat 0x6daf5aec) (B32.ofNat 0x9ef61b25) (B32.ofNat 0x56253113) (B32.ofNat 0xa5f58da8) rfl rfl rfl rfl)
  have b_7 := remP_sq1 b_6 (v := B32.ofNat 0x7f1f2d0a) (mul32_bytes (B32.ofNat 0x51d6dca3) (B32.ofNat 0x4c07e9aa) (B32.ofNat 0x8e788337) (B32.ofNat 0x7f1f2d0a) rfl rfl rfl rfl)
  have b_8 := remP_sq1 b_7 (v := B32.ofNat 0x838d0dce) (mul32_bytes (B32.ofNat 0x0bac281d) (B32.ofNat 0xe4f0c6cc) (B32.ofNat 0x8fd94a44) (B32.ofNat 0x838d0dce) rfl rfl rfl rfl)
  have v16 := remP_mul_pow b_8 v8 (w := B32.ofNat 0x526405d7) (mul32_bytes (B32.ofNat 0xf174ac0d) (B32.ofNat 0xea588af5) (B32.ofNat 0x0cfcc52f) (B32.ofNat 0x526405d7) rfl rfl rfl rfl)
  have u_1 := remP_sq1 v16 (v := B32.ofNat 0x356e35d7) (mul32_bytes (B32.ofNat 0x5359e5d9) (B32.ofNat 0xc47eea6f) (B32.ofNat 0x2f518679) (B32.ofNat 0x356e35d7) rfl rfl rfl rfl)
  have u_2 := remP_sq1 u_1 (v := B32.ofNat 0x873d8431) (mul32_bytes (B32.ofNat 0x0c366e70) (B32.ofNat 0xceb6e0d8) (B32.ofNat 0xdbd286e3) (B32.ofNat 0x873d8431) rfl rfl rfl rfl)
  have u_3 := remP_sq1 u_2 (v := B32.ofNat 0x6158157a) (mul32_bytes (B32.ofNat 0x3ff4f460) (B32.ofNat 0x5e59bb1a) (B32.ofNat 0xafd17489) (B32.ofNat 0x6158157a) rfl rfl rfl rfl)
  have u_4 := remP_sq1 u_3 (v := B32.ofNat 0x7de6f2dd) (mul32_bytes (B32.ofNat 0x434a4916) (B32.ofNat 0x4714bffd) (B32.ofNat 0xd1809a45) (B32.ofNat 0x7de6f2dd) rfl rfl rfl rfl)
  have u_5 := remP_sq1 u_4 (v := B32.ofNat 0x23d7942d) (mul32_bytes (B32.ofNat 0x2593de6a) (B32.ofNat 0x86191078) (B32.ofNat 0xc3c9d9b9) (B32.ofNat 0x23d7942d) rfl rfl rfl rfl)
  have u_6 := remP_sq1 u_5 (v := B32.ofNat 0xe385d057) (mul32_bytes (B32.ofNat 0x0d8e4f0b) (B32.ofNat 0x10a82e11) (B32.ofNat 0xfc80333d) (B32.ofNat 0xe385d057) rfl rfl rfl rfl)
  have u_7 := remP_sq1 u_6 (v := B32.ofNat 0x04de54f6) (mul32_bytes (B32.ofNat 0x1c3b9982) (B32.ofNat 0x04c85e16) (B32.ofNat 0xea5a7b9e) (B32.ofNat 0x04de54f6) rfl rfl rfl rfl)
  have u_8 := remP_sq1 u_7 (v := B32.ofNat 0xe407763c) (mul32_bytes (B32.ofNat 0x137953d8) (B32.ofNat 0x1c2f5714) (B32.ofNat 0x3b82689b) (B32.ofNat 0xe407763c) rfl rfl rfl rfl)
  have u_9 := remP_sq1 u_8 (v := B32.ofNat 0x09b88cc8) (mul32_bytes (B32.ofNat 0x790653ab) (B32.ofNat 0x71b83f32) (B32.ofNat 0x7ff76b77) (B32.ofNat 0x09b88cc8) rfl rfl rfl rfl)
  have u_10 := remP_sq1 u_9 (v := B32.ofNat 0xd55e2149) (mul32_bytes (B32.ofNat 0x447cea88) (B32.ofNat 0x71b6b200) (B32.ofNat 0xf6a347ec) (B32.ofNat 0xd55e2149) rfl rfl rfl rfl)
  have u_11 := remP_sq1 u_10 (v := B32.ofNat 0x4be2d4e3) (mul32_bytes (B32.ofNat 0x510af08d) (B32.ofNat 0xc0c7466a) (B32.ofNat 0x87cdff56) (B32.ofNat 0x4be2d4e3) rfl rfl rfl rfl)
  have u_12 := remP_sq1 u_11 (v := B32.ofNat 0xd1a2e6d7) (mul32_bytes (B32.ofNat 0x3795398d) (B32.ofNat 0x55b001e9) (B32.ofNat 0x9a9a2b6e) (B32.ofNat 0xd1a2e6d7) rfl rfl rfl rfl)
  have u_13 := remP_sq1 u_12 (v := B32.ofNat 0xb8c0e1ea) (mul32_bytes (B32.ofNat 0x0e10e357) (B32.ofNat 0x87f0b0fa) (B32.ofNat 0xc8211e12) (B32.ofNat 0xb8c0e1ea) rfl rfl rfl rfl)
  have u_14 := remP_sq1 u_13 (v := B32.ofNat 0x02b6c43c) (mul32_bytes (B32.ofNat 0x1126c2ac) (B32.ofNat 0xd76cc3ce) (B32.ofNat 0x28eb2b3a) (B32.ofNat 0x02b6c43c) rfl rfl rfl rfl)
  have u_15 := remP_sq1 u_14 (v := B32.ofNat 0xde1c96d9) (mul32_bytes (B32.ofNat 0x056d8878) (B32.ofNat 0x57ec4c14) (B32.ofNat 0x7255f345) (B32.ofNat 0xde1c96d9) rfl rfl rfl rfl)
  have u_16 := remP_sq1 u_15 (v := B32.ofNat 0x7d334777) (mul32_bytes (B32.ofNat 0x205ec1fe) (B32.ofNat 0x89b52564) (B32.ofNat 0x798cc5b0) (B32.ofNat 0x7d334777) rfl rfl rfl rfl)
  exact remP_mul_pow_eq u_16 v16 (w := B32.ofNat 0x4ad76ce3) (mul32_bytes (B32.ofNat 0x110c98ab) (B32.ofNat 0xe06b3993) (B32.ofNat 0xd3796987) (B32.ofNat 0x4ad76ce3) rfl rfl rfl rfl) rfl

/-- Key cubic non-residue certificate: `(X^64)^((2^32 - 1)/3) ≡ 0x4ad76ce3 ≢ 1 (mod P(X))`. -/
theorem remP_X64_cubic_val :
    remP (pPow (pPow pX 64) crcCubicExp) = B32.ofNat 0x4ad76ce3 := by
  have hexp : 64 * crcCubicExp = crcOrder * 21 + crcCubicExp := rfl
  have h1 : modP (pPow (pPow pX 64) crcCubicExp) (pPow pX crcCubicExp) := by
    have s1 := modP_of_pEq (pEq_symm (pPow_mul pX 64 crcCubicExp))
    rw [hexp] at s1
    have s2 := modP_of_pEq (pPow_add pX (crcOrder * 21) crcCubicExp)
    have s3 : modP (pPow pX (crcOrder * 21)) pOne :=
      modP_trans (modP_of_pEq (pPow_mul pX crcOrder 21))
        (modP_trans (modP_pow modP_X_pow_order 21) (modP_of_pEq (pPow_one_base 21)))
    have s4 := modP_mul s3 (modP_refl (pPow pX crcCubicExp))
    exact modP_trans s1 (modP_trans s2 (modP_trans s4 (modP_of_pEq (pMul_one_left _))))
  rw [remP_of_modP h1, remP_X_div3]

theorem X64_cubic_ne_one : ¬ modP (pPow (pPow pX 64) crcCubicExp) pOne := by
  intro h
  have hr := remP_of_modP h
  rw [remP_X64_cubic_val, remP_pOne] at hr
  have hne : B32.ofNat 0x4ad76ce3 ≠ one32 := by decide
  exact hne hr

/-- **THEOREM I.1 (Universal Cubic Non-Residue Theorem in `GF(2)[X]/(P)`):**
    `X^(-64)` is NOT a cube in `GF(2)[X]/(P)`: for EVERY polynomial `w : F2Poly`,
    `X^64 * w^3 ≢ 1 (mod P(X))`. -/
theorem X64_mul_cube_ne_one (w : F2Poly) :
    ¬ modP (pMul (pPow pX 64) (pPow w 3)) pOne := by
  intro h
  have hM := modP_pow h crcCubicExp
  have hsplit : modP (pMul (pPow (pPow pX 64) crcCubicExp) (pPow w (3 * crcCubicExp))) pOne := by
    have h1 := modP_of_pEq (pEq_symm (pPow_mul_distrib (pPow pX 64) (pPow w 3) crcCubicExp))
    have h2 := modP_mul (modP_refl (pPow (pPow pX 64) crcCubicExp))
      (modP_of_pEq (pEq_symm (pPow_mul w 3 crcCubicExp)))
    exact modP_trans (modP_symm h2) (modP_trans h1 (modP_trans hM (modP_of_pEq (pPow_one_base _))))
  have hmulw := modP_mul hsplit (modP_refl w)
  have hw232 : modP (pMul (pPow w (3 * crcCubicExp)) w) w := by
    have hadd : pEq (pMul (pPow w (3 * crcCubicExp)) w) (pPow w (3 * crcCubicExp + 1)) :=
      pEq_trans (pMul_congr_right (pEq_symm (pPow_one w)))
        (pEq_symm (pPow_add w (3 * crcCubicExp) 1))
    have h3 : 3 * crcCubicExp + 1 = 2 ^ 32 := crcCubicExp_spec
    exact modP_trans (modP_of_pEq hadd) (h3 ▸ frobenius_32 w)
  have hStep : modP (pMul (pPow (pPow pX 64) crcCubicExp) w) w := by
    have hassoc := modP_of_pEq (pMul_assoc (pPow (pPow pX 64) crcCubicExp) (pPow w (3 * crcCubicExp)) w)
    have hL := modP_trans (modP_symm hassoc) (modP_trans hmulw (modP_of_pEq (pMul_one_left w)))
    have hsub := modP_mul (modP_refl (pPow (pPow pX 64) crcCubicExp)) hw232
    exact modP_trans (modP_symm hsub) hL
  let factor := pMul (pPow pX 64) (pPow w 2)
  have hwfactor : pEq (pMul w factor) (pMul (pPow pX 64) (pPow w 3)) := by
    have s1 := pEq_symm (pMul_assoc w (pPow pX 64) (pPow w 2))
    have s2 := pMul_congr_left (b := pPow w 2) (pMul_comm w (pPow pX 64))
    have s3 := pMul_assoc (pPow pX 64) w (pPow w 2)
    exact pEq_trans s1 (pEq_trans s2 s3)
  have hmulF := modP_mul hStep (modP_refl factor)
  have hL2 : modP (pPow (pPow pX 64) crcCubicExp)
      (pMul (pMul (pPow (pPow pX 64) crcCubicExp) w) factor) := by
    have ha := modP_of_pEq (pMul_assoc (pPow (pPow pX 64) crcCubicExp) w factor)
    have hb := modP_mul (modP_refl (pPow (pPow pX 64) crcCubicExp)) (modP_trans (modP_of_pEq hwfactor) h)
    exact modP_trans (modP_of_pEq (pEq_symm (pMul_one_right _)))
      (modP_trans (modP_symm hb) (modP_symm ha))
  have hR2 : modP (pMul w factor) pOne := modP_trans (modP_of_pEq hwfactor) h
  exact X64_cubic_ne_one (modP_trans hL2 (modP_trans hmulF hR2))

/-- Linear multiplier `g_Z(L) = X^64 * (1 + X^(8L) + X^(16L) + X^(24L))` of
    `GzCompiler._build_last_cell` (4 periodic CRC copies spaced by `L` bytes). -/
def gZPoly (L : Nat) : F2Poly :=
  pMul (pPow pX 64)
    (pAdd pOne (pAdd (pPow pX (8 * L))
      (pAdd (pPow pX (16 * L)) (pPow pX (24 * L)))))

theorem gZPoly_eq_X64_cube (L : Nat) :
    pEq (gZPoly L) (pMul (pPow pX 64) (pPow (pAdd pOne (pPow pX (8 * L))) 3)) := by
  apply pMul_congr_right
  have h2 : pEq (pPow (pPow pX (8 * L)) 2) (pPow pX (16 * L)) := by
    have he : 8 * L * 2 = 16 * L := by omega
    exact pEq_trans (pEq_symm (pPow_mul pX (8 * L) 2)) (he ▸ pEq_refl _)
  have h3 : pEq (pPow (pPow pX (8 * L)) 3) (pPow pX (24 * L)) := by
    have he : 8 * L * 3 = 24 * L := by omega
    exact pEq_trans (pEq_symm (pPow_mul pX (8 * L) 3)) (he ▸ pEq_refl _)
  exact pEq_trans
    (pAdd_congr (pEq_refl pOne) (pAdd_congr (pEq_refl _) (pAdd_congr (pEq_symm h2) (pEq_symm h3))))
    (pEq_symm (pCube_one_add (pPow pX (8 * L))))

/-- **THEOREM I.2 (Unconditional Closure of §4.5 `Z`-CRC Non-Singularity):**
    For EVERY natural number `L : Nat`, `g_Z(L) ≢ 1 (mod P(X))`. -/
theorem crc_Z_not_one_universal (L : Nat) : ¬ modP (gZPoly L) pOne := by
  intro h
  exact X64_mul_cube_ne_one (pAdd pOne (pPow pX (8 * L)))
    (modP_trans (modP_of_pEq (pEq_symm (gZPoly_eq_X64_cube L))) h)

/-! ### Exact Primitivity of `X`, Field Completeness, & Unique `Z` `own_crc` Solution -/

theorem modP_X_pow_gcd (a b : Nat)
    (ha : modP (pPow pX a) pOne) (hb : modP (pPow pX b) pOne) :
    modP (pPow pX (Nat.gcd a b)) pOne := by
  have hmain : ∀ a b, modP (pPow pX a) pOne → modP (pPow pX b) pOne →
      modP (pPow pX (Nat.gcd a b)) pOne := by
    refine natStrongInd (fun a => ∀ b, modP (pPow pX a) pOne → modP (pPow pX b) pOne →
      modP (pPow pX (Nat.gcd a b)) pOne) ?_
    intro n ih b hn hb
    cases n with
    | zero => rw [Nat.gcd_zero_left]; exact hb
    | succ n' =>
      rw [Nat.gcd_rec]
      have hlt : b % (n' + 1) < n' + 1 := Nat.mod_lt b (Nat.succ_pos n')
      have hrem : modP (pPow pX (b % (n' + 1))) pOne := by
        have hdiv : b = (n' + 1) * (b / (n' + 1)) + b % (n' + 1) := (Nat.div_add_mod b (n' + 1)).symm
        have hq : modP (pPow pX ((n' + 1) * (b / (n' + 1)))) pOne :=
          modP_trans (modP_of_pEq (pPow_mul pX (n' + 1) (b / (n' + 1))))
            (modP_trans (modP_pow hn (b / (n' + 1))) (modP_of_pEq (pPow_one_base _)))
        have hmul : modP (pMul (pPow pX ((n' + 1) * (b / (n' + 1))))
            (pPow pX (b % (n' + 1)))) pOne := by
          have h1 := pEq_symm (pPow_add pX ((n' + 1) * (b / (n' + 1))) (b % (n' + 1)))
          rw [← hdiv] at h1
          exact modP_trans (modP_of_pEq h1) hb
        have h2 := modP_mul hq (modP_refl (pPow pX (b % (n' + 1))))
        exact modP_trans (modP_of_pEq (pEq_symm (pMul_one_left _)))
          (modP_trans (modP_symm h2) hmul)
      exact ih (b % (n' + 1)) hlt (n' + 1) hrem hn
  exact hmain a b ha hb

/-- Shallow boolean range divisibility checker (avoids deep `Fin` recursion in `decide`). -/
def noDivRange (n lo : Nat) : Nat → Bool
  | 0 => true
  | c + 1 => decide (n % lo ≠ 0) && noDivRange n (lo + 1) c

theorem noDivRange_sound (n lo c : Nat) (h : noDivRange n lo c = true) :
    ∀ d, lo ≤ d → d < lo + c → ¬ d ∣ n := by
  induction c generalizing lo with
  | zero => intro d h1 h2; omega
  | succ k ih =>
    simp only [noDivRange, Bool.and_eq_true] at h
    intro d h1 h2 hdvd
    by_cases hdeq : d = lo
    · subst hdeq
      have hne : n % d ≠ 0 := of_decide_eq_true h.1
      exact hne (Nat.mod_eq_zero_of_dvd hdvd)
    · exact ih (lo + 1) h.2 d (by omega) (by omega) hdvd

theorem prime_check_via_sqrt (p bound : Nat) (hb : p < (bound + 1) * (bound + 1))
    (hno : ∀ s, 2 ≤ s → s ≤ bound → ¬ s ∣ p) :
    ∀ d, 1 < d → d < p → ¬ d ∣ p := by
  intro d hd1 hdp ⟨q, hq⟩
  have hq1 : 1 < q := by
    cases q with
    | zero => simp at hq; omega
    | succ q' => cases q' with | zero => simp at hq; omega | succ _ => omega
  by_cases hdle : d ≤ bound
  · exact hno d (by omega) hdle ⟨q, hq⟩
  · have hqle : q ≤ bound := by
      by_cases hqgt : bound + 1 ≤ q
      · have hmul := Nat.mul_le_mul (show bound + 1 ≤ d by omega) hqgt
        omega
      · omega
    exact hno q (by omega) hqle ⟨d, by rw [Nat.mul_comm]; exact hq⟩

theorem prime_257 : ∀ d, 1 < d → d < 257 → ¬ d ∣ 257 := by
  refine prime_check_via_sqrt 257 16 (by decide) ?_
  intro s hs1 hs2
  exact noDivRange_sound 257 2 15 (by decide) s (by omega) (by omega)

theorem prime_65537 : ∀ d, 1 < d → d < 65537 → ¬ d ∣ 65537 := by
  refine prime_check_via_sqrt 65537 256 (by decide) ?_
  intro s hs1 hs2
  -- Split [2..256] into 16 chunks of length 16 (depth 16 each in kernel decide)
  by_cases h1  : s < 18  ; · exact noDivRange_sound 65537 2   16 (by decide) s (by omega) h1
  by_cases h2  : s < 34  ; · exact noDivRange_sound 65537 18  16 (by decide) s (by omega) h2
  by_cases h3  : s < 50  ; · exact noDivRange_sound 65537 34  16 (by decide) s (by omega) h3
  by_cases h4  : s < 66  ; · exact noDivRange_sound 65537 50  16 (by decide) s (by omega) h4
  by_cases h5  : s < 82  ; · exact noDivRange_sound 65537 66  16 (by decide) s (by omega) h5
  by_cases h6  : s < 98  ; · exact noDivRange_sound 65537 82  16 (by decide) s (by omega) h6
  by_cases h7  : s < 114 ; · exact noDivRange_sound 65537 98  16 (by decide) s (by omega) h7
  by_cases h8  : s < 130 ; · exact noDivRange_sound 65537 114 16 (by decide) s (by omega) h8
  by_cases h9  : s < 146 ; · exact noDivRange_sound 65537 130 16 (by decide) s (by omega) h9
  by_cases h10 : s < 162 ; · exact noDivRange_sound 65537 146 16 (by decide) s (by omega) h10
  by_cases h11 : s < 178 ; · exact noDivRange_sound 65537 162 16 (by decide) s (by omega) h11
  by_cases h12 : s < 194 ; · exact noDivRange_sound 65537 178 16 (by decide) s (by omega) h12
  by_cases h13 : s < 210 ; · exact noDivRange_sound 65537 194 16 (by decide) s (by omega) h13
  by_cases h14 : s < 226 ; · exact noDivRange_sound 65537 210 16 (by decide) s (by omega) h14
  by_cases h15 : s < 242 ; · exact noDivRange_sound 65537 226 16 (by decide) s (by omega) h15
  exact noDivRange_sound 65537 242 15 (by decide) s (by omega) (by omega)

/-- Every proper divisor of `2^32 - 1 = 3 * 5 * 17 * 257 * 65537` divides `(2^32 - 1) / q`
    for at least one Fermat prime factor `q`. -/
theorem proper_dvd_crcOrder (g : Nat) (hdvd : g ∣ crcOrder) (hlt : g < crcOrder) :
    g ∣ crcOrder / 3 ∨ g ∣ crcOrder / 5 ∨ g ∣ crcOrder / 17 ∨
    g ∣ crcOrder / 257 ∨ g ∣ crcOrder / 65537 := by
  obtain ⟨k, hk⟩ := hdvd
  have hk2 : 2 ≤ k := by
    cases k with
    | zero => simp [crcOrder] at hk
    | succ k' =>
      cases k' with
      | zero => simp at hk; omega
      | succ _ => omega
  have hcancel : ∀ q m, q * (g * m) = crcOrder → q * (crcOrder / q) = crcOrder → 0 < q → g ∣ crcOrder / q := by
    intro q m h1 h2 hq
    refine ⟨m, ?_⟩
    have hmul : q * (g * m) = q * (crcOrder / q) := h1.trans h2.symm
    exact (Nat.eq_of_mul_eq_mul_left hq hmul).symm
  by_cases h3 : 3 ∣ k
  · left; obtain ⟨m, rfl⟩ := h3
    exact hcancel 3 m (by rw [← Nat.mul_assoc, Nat.mul_comm 3 g, Nat.mul_assoc]; exact hk.symm) rfl (by decide)
  · by_cases h5 : 5 ∣ k
    · right; left; obtain ⟨m, rfl⟩ := h5
      exact hcancel 5 m (by rw [← Nat.mul_assoc, Nat.mul_comm 5 g, Nat.mul_assoc]; exact hk.symm) rfl (by decide)
    · by_cases h17 : 17 ∣ k
      · right; right; left; obtain ⟨m, rfl⟩ := h17
        exact hcancel 17 m (by rw [← Nat.mul_assoc, Nat.mul_comm 17 g, Nat.mul_assoc]; exact hk.symm) rfl (by decide)
      · by_cases h257 : 257 ∣ k
        · right; right; right; left; obtain ⟨m, rfl⟩ := h257
          exact hcancel 257 m (by rw [← Nat.mul_assoc, Nat.mul_comm 257 g, Nat.mul_assoc]; exact hk.symm) rfl (by decide)
        · by_cases h65537 : 65537 ∣ k
          · right; right; right; right; obtain ⟨m, rfl⟩ := h65537
            exact hcancel 65537 m (by rw [← Nat.mul_assoc, Nat.mul_comm 65537 g, Nat.mul_assoc]; exact hk.symm) rfl (by decide)
          · exfalso
            have hcOf : ∀ p : Nat, 2 ≤ p → (∀ d, 1 < d → d < p → ¬ d ∣ p) → ¬ p ∣ k → Nat.Coprime p k := by
              intro p hp2 hprime hndvd
              unfold Nat.Coprime
              have hgd1 : Nat.gcd p k ∣ p := Nat.gcd_dvd_left p k
              have hgd2 : Nat.gcd p k ∣ k := Nat.gcd_dvd_right p k
              have hle : Nat.gcd p k ≤ p := Nat.le_of_dvd (by omega) hgd1
              have hpos : 0 < Nat.gcd p k := Nat.gcd_pos_of_pos_right p (Nat.lt_of_lt_of_le (by decide) hk2)
              by_cases h1 : Nat.gcd p k = 1
              · exact h1
              · by_cases hp : Nat.gcd p k = p
                · exfalso; rw [hp] at hgd2; exact hndvd hgd2
                · exfalso; exact hprime (Nat.gcd p k) (by omega) (by omega) hgd1
            have hp3 : ∀ d, 1 < d → d < 3 → ¬ d ∣ 3 := fun d h1 h2 hd => by
              have h2eq : d = 2 := by omega
              subst h2eq; exact (show ¬ 2 ∣ 3 by decide) hd
            have hp5 : ∀ d, 1 < d → d < 5 → ¬ d ∣ 5 :=
              prime_check_via_sqrt 5 2 (by decide) (fun s hs1 hs2 => noDivRange_sound 5 2 1 (by decide) s (by omega) (by omega))
            have hp17 : ∀ d, 1 < d → d < 17 → ¬ d ∣ 17 :=
              prime_check_via_sqrt 17 4 (by decide) (fun s hs1 hs2 => noDivRange_sound 17 2 3 (by decide) s (by omega) (by omega))
            have hfact : crcOrder = 3 * (5 * (17 * (257 * 65537))) := rfl
            have hkd : k ∣ 3 * (5 * (17 * (257 * 65537))) := ⟨g, by rw [← hfact, Nat.mul_comm]; exact hk⟩
            have hkd1 := (hcOf 3 (by decide) hp3 h3).symm.dvd_of_dvd_mul_left hkd
            have hkd2 := (hcOf 5 (by decide) hp5 h5).symm.dvd_of_dvd_mul_left hkd1
            have hkd3 := (hcOf 17 (by decide) hp17 h17).symm.dvd_of_dvd_mul_left hkd2
            have hkd4 := (hcOf 257 (by decide) prime_257 h257).symm.dvd_of_dvd_mul_left hkd3
            have hkd5 : k ∣ 1 := (hcOf 65537 (by decide) prime_65537 h65537).symm.dvd_of_dvd_mul_left (by simpa using hkd4)
            have hkle1 := Nat.le_of_dvd (by decide) hkd5
            omega

/-- **THEOREM I.3 (Exact Primitive Order `2^32 - 1` of `X` in `GF(2)[X]/(P)`):**
    For every `k` with `1 ≤ k < 2^32 - 1`, `X^k ≢ 1 (mod P(X))`. -/
theorem crc_X_primitive_order (k : Nat) (h1 : 1 ≤ k) (h2 : k < crcOrder) :
    ¬ modP (pPow pX k) pOne := by
  intro hk
  let g := Nat.gcd k crcOrder
  have hg_pow : modP (pPow pX g) pOne := modP_X_pow_gcd k crcOrder hk modP_X_pow_order
  have hg_dvd : g ∣ crcOrder := Nat.gcd_dvd_right k crcOrder
  have hg_lt : g < crcOrder :=
    Nat.lt_of_le_of_lt (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left k crcOrder)) h2
  have hlift : ∀ m, g ∣ m → modP (pPow pX m) pOne := by
    intro m ⟨t, ht⟩
    rw [ht]
    exact modP_trans (modP_of_pEq (pPow_mul pX g t))
      (modP_trans (modP_pow hg_pow t) (modP_of_pEq (pPow_one_base t)))
  rcases proper_dvd_crcOrder g hg_dvd hg_lt with h3 | h5 | h17 | h257 | h65537
  · have h := remP_of_modP (hlift _ h3); rw [remP_pOne] at h
    have hv : remP (pPow pX (crcOrder / 3)) = B32.ofNat 0x4ad76ce3 := remP_X_div3
    rw [hv] at h; exact (show B32.ofNat 0x4ad76ce3 ≠ one32 by decide) h
  · have h := remP_of_modP (hlift _ h5); rw [remP_X_div5, remP_pOne] at h
    exact (show B32.ofNat 0x1e488021 ≠ one32 by decide) h
  · have h := remP_of_modP (hlift _ h17); rw [remP_X_div17, remP_pOne] at h
    exact (show B32.ofNat 0x053c1431 ≠ one32 by decide) h
  · have h := remP_of_modP (hlift _ h257); rw [remP_X_div257, remP_pOne] at h
    exact (show B32.ofNat 0x934438ac ≠ one32 by decide) h
  · have h := remP_of_modP (hlift _ h65537); rw [remP_X_div65537, remP_pOne] at h
    exact (show B32.ofNat 0xfa3ade3b ≠ one32 by decide) h

theorem modP_X_pow_ne_zero (k : Nat) : ¬ modP (pPow pX k) pZero := by
  intro h
  have hpow : modP (pPow pX (crcOrder * (k / crcOrder + 1))) pOne :=
    modP_trans (modP_of_pEq (pPow_mul pX crcOrder (k / crcOrder + 1)))
      (modP_trans (modP_pow modP_X_pow_order _) (modP_of_pEq (pPow_one_base _)))
  have hge : k ≤ crcOrder * (k / crcOrder + 1) := by
    have := Nat.div_add_mod k crcOrder
    have := Nat.mod_lt k (show 0 < crcOrder by decide)
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hsplit : crcOrder * (k / crcOrder + 1) = k + (crcOrder * (k / crcOrder + 1) - k) := by omega
  have hzero : modP (pPow pX (crcOrder * (k / crcOrder + 1))) pZero := by
    rw [hsplit]
    exact modP_trans (modP_of_pEq (pPow_add pX k _))
      (modP_trans (modP_mul h (modP_refl _)) (modP_of_pEq (pMul_zero_left _)))
  have h10 : modP pOne pZero := modP_trans (modP_symm hpow) hzero
  have hr := remP_of_modP h10
  have hne : remP pOne ≠ remP pZero := by decide
  exact hne hr

/-- **THEOREM I.4 (Field Completeness & Invertibility of `GF(2)[X]/(P)`):**
    Every nonzero polynomial `a` (`¬ modP a pZero`) is congruent to a power `X^k`
    (`k < 2^32 - 1`) and therefore has a multiplicative inverse modulo `P(X)`. -/
theorem crc_field_exists_inv (a : F2Poly) (ha : ¬ modP a pZero) :
    ∃ aInv : F2Poly, modP (pMul a aInv) pOne := by
  let phi : Fin (2 ^ 32) → Fin (2 ^ 32) := fun i =>
    if i.val = 0 then ⟨0, by decide⟩
    else ⟨(remP (pPow pX (i.val - 1))).toNat, (remP (pPow pX (i.val - 1))).toNat_lt⟩
  have hzero_nat : B32.zero.toNat = 0 := by decide
  have hphi_inj : ∀ i j : Fin (2 ^ 32), phi i = phi j → i = j := by
    intro i j hij
    have hv := congrArg Fin.val hij
    dsimp only [phi] at hv
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · exact Fin.ext (by omega)
    · simp only [hi, hj, ↓reduceIte] at hv
      exfalso
      have hz : remP (pPow pX (j.val - 1)) = B32.zero := B32.toNat_inj (hv.symm.trans hzero_nat.symm)
      exact modP_X_pow_ne_zero (j.val - 1) ((modP_iff_remP _ _).mpr hz)
    · simp only [hi, hj, ↓reduceIte] at hv
      exfalso
      have hz : remP (pPow pX (i.val - 1)) = B32.zero := B32.toNat_inj (hv.trans hzero_nat.symm)
      exact modP_X_pow_ne_zero (i.val - 1) ((modP_iff_remP _ _).mpr hz)
    · simp only [hi, hj, ↓reduceIte] at hv
      have hm : modP (pPow pX (i.val - 1)) (pPow pX (j.val - 1)) :=
        (modP_iff_remP _ _).mpr (B32.toNat_inj hv)
      by_cases hlt : i.val < j.val
      · exfalso
        have hd1 : 1 ≤ j.val - i.val := by omega
        have hd2 : j.val - i.val < crcOrder := by have := j.isLt; dsimp [crcOrder]; omega
        let shift := crcOrder - (i.val - 1)
        have hmul := modP_mul hm (modP_refl (pPow pX shift))
        have hL : (i.val - 1) + shift = crcOrder := by have := i.isLt; dsimp [crcOrder, shift]; omega
        have hR : (j.val - 1) + shift = crcOrder + (j.val - i.val) := by have := i.isLt; dsimp [crcOrder, shift]; omega
        have h1 : modP pOne (pPow pX (j.val - i.val)) := by
          have hsL := modP_trans (modP_symm modP_X_pow_order)
            (modP_of_pEq (hL ▸ pPow_add pX (i.val - 1) shift))
          have hsR : modP (pMul (pPow pX (j.val - 1)) (pPow pX shift)) (pPow pX (j.val - i.val)) := by
            have e1 := modP_of_pEq (pEq_symm (pPow_add pX (j.val - 1) shift))
            rw [hR] at e1
            exact modP_trans e1 (modP_trans (modP_of_pEq (pPow_add pX crcOrder (j.val - i.val)))
              (modP_trans (modP_mul modP_X_pow_order (modP_refl _))
                (modP_of_pEq (pMul_one_left _))))
          exact modP_trans hsL (modP_trans hmul hsR)
        exact crc_X_primitive_order (j.val - i.val) hd1 hd2 (modP_symm h1)
      · by_cases hgt : j.val < i.val
        · exfalso
          have hd1 : 1 ≤ i.val - j.val := by omega
          have hd2 : i.val - j.val < crcOrder := by have := i.isLt; dsimp [crcOrder]; omega
          let shift := crcOrder - (j.val - 1)
          have hmul := modP_mul (modP_symm hm) (modP_refl (pPow pX shift))
          have hL : (j.val - 1) + shift = crcOrder := by have := j.isLt; dsimp [crcOrder, shift]; omega
          have hR : (i.val - 1) + shift = crcOrder + (i.val - j.val) := by have := j.isLt; dsimp [crcOrder, shift]; omega
          have h1 : modP pOne (pPow pX (i.val - j.val)) := by
            have hsL := modP_trans (modP_symm modP_X_pow_order)
              (modP_of_pEq (hL ▸ pPow_add pX (j.val - 1) shift))
            have hsR : modP (pMul (pPow pX (i.val - 1)) (pPow pX shift)) (pPow pX (i.val - j.val)) := by
              have e1 := modP_of_pEq (pEq_symm (pPow_add pX (i.val - 1) shift))
              rw [hR] at e1
              exact modP_trans e1 (modP_trans (modP_of_pEq (pPow_add pX crcOrder (i.val - j.val)))
                (modP_trans (modP_mul modP_X_pow_order (modP_refl _))
                  (modP_of_pEq (pMul_one_left _))))
            exact modP_trans hsL (modP_trans hmul hsR)
          exact crc_X_primitive_order (i.val - j.val) hd1 hd2 (modP_symm h1)
        · exact Fin.ext (by omega)
  let target : Fin (2 ^ 32) := ⟨(remP a).toNat, (remP a).toNat_lt⟩
  obtain ⟨idx, hidx⟩ := fin_inj_surj phi hphi_inj target
  have hidx_ne : idx.val ≠ 0 := by
    intro hz
    have hv := congrArg Fin.val hidx
    dsimp only [phi, target] at hv
    simp only [hz, ↓reduceIte] at hv
    exact ha ((modP_iff_remP a pZero).mpr (B32.toNat_inj (hv.symm.trans hzero_nat.symm)))
  have hval := congrArg Fin.val hidx
  dsimp only [phi, target] at hval
  simp only [hidx_ne, ↓reduceIte] at hval
  have haEq : modP a (pPow pX (idx.val - 1)) := (modP_iff_remP _ _).mpr (B32.toNat_inj hval).symm
  let invExp := crcOrder - (idx.val - 1)
  refine ⟨pPow pX invExp, ?_⟩
  have hsum : (idx.val - 1) + invExp = crcOrder := by have := idx.isLt; dsimp [crcOrder, invExp]; omega
  exact modP_trans (modP_mul haEq (modP_refl _))
    (modP_trans (modP_of_pEq (pEq_symm (pPow_add pX (idx.val - 1) invExp)))
      (hsum ▸ modP_X_pow_order))

/-- **THEOREM I.5 (Unconditional Existence & Uniqueness of `Z`'s `own_crc`):**
    For EVERY length `L : Nat` and EVERY constant offset `b : F2Poly`, the fixed-point
    equation `c ≡ g_Z(L) * c + b (mod P(X))` has a UNIQUE solution modulo `P(X)`. -/
theorem crc_Z_unique_solution (L : Nat) (b : F2Poly) :
    ∃ c : F2Poly,
      modP c (pAdd (pMul (gZPoly L) c) b) ∧
      ∀ c' : F2Poly, modP c' (pAdd (pMul (gZPoly L) c') b) → modP c' c := by
  have hnz : ¬ modP (pAdd pOne (gZPoly L)) pZero := by
    intro h0
    have h1 : modP (gZPoly L) pOne := by
      have hre : pEq (pAdd (gZPoly L) pOne) (pAdd (pAdd pOne (gZPoly L)) pZero) :=
        pEq_trans (pAdd_comm _ _) (pEq_symm (pAdd_zero_right _))
      obtain ⟨q, hq⟩ := h0
      exact ⟨q, pEq_trans hre hq⟩
    exact crc_Z_not_one_universal L h1
  obtain ⟨inv, hinv⟩ := crc_field_exists_inv (pAdd pOne (gZPoly L)) hnz
  let c := pMul inv b
  refine ⟨c, ?_, ?_⟩
  · have hmul : modP (pMul (pAdd pOne (gZPoly L)) c) b :=
      modP_trans (modP_of_pEq (pEq_symm (pMul_assoc _ inv b)))
        (modP_trans (modP_mul hinv (modP_refl b)) (modP_of_pEq (pMul_one_left b)))
    have hexp : pEq (pMul (pAdd pOne (gZPoly L)) c) (pAdd c (pMul (gZPoly L) c)) :=
      pEq_trans (pMul_add_left pOne (gZPoly L) c) (pAdd_congr (pMul_one_left c) (pEq_refl _))
    have hsum : modP (pAdd c (pMul (gZPoly L) c)) b :=
      modP_trans (modP_of_pEq (pEq_symm hexp)) hmul
    have hadd := modP_add hsum (modP_refl (pMul (gZPoly L) c))
    have hL : pEq (pAdd (pAdd c (pMul (gZPoly L) c)) (pMul (gZPoly L) c)) c := by
      intro n; simp only [pCoeff_pAdd]
      cases pCoeff c n <;> cases pCoeff (pMul (gZPoly L) c) n <;> rfl
    exact modP_trans (modP_of_pEq (pEq_symm hL))
      (modP_trans hadd (modP_of_pEq (pAdd_comm b (pMul (gZPoly L) c))))
  · intro c' hc'
    have h1 : modP (pAdd c' (pMul (gZPoly L) c')) b := by
      have ha := modP_add hc' (modP_refl (pMul (gZPoly L) c'))
      have hR : pEq (pAdd (pAdd (pMul (gZPoly L) c') b) (pMul (gZPoly L) c')) b := by
        intro n; simp only [pCoeff_pAdd]
        cases pCoeff (pMul (gZPoly L) c') n <;> cases pCoeff b n <;> rfl
      exact modP_trans ha (modP_of_pEq hR)
    have h2 : modP (pMul (pAdd pOne (gZPoly L)) c') b := by
      have hexp : pEq (pMul (pAdd pOne (gZPoly L)) c') (pAdd c' (pMul (gZPoly L) c')) :=
        pEq_trans (pMul_add_left pOne (gZPoly L) c') (pAdd_congr (pMul_one_left c') (pEq_refl _))
      exact modP_trans (modP_of_pEq hexp) h1
    have h3 := modP_mul (modP_refl inv) h2
    have hL : modP c' (pMul inv (pMul (pAdd pOne (gZPoly L)) c')) := by
      have s1 := modP_of_pEq (pEq_symm (pMul_one_left c'))
      have s2 := modP_mul (modP_trans (modP_symm hinv) (modP_of_pEq (pMul_comm _ inv))) (modP_refl c')
      have s3 := modP_of_pEq (pMul_assoc inv (pAdd pOne (gZPoly L)) c')
      exact modP_trans s1 (modP_trans s2 s3)
    exact modP_trans hL h3

/-! ### Universal Sherman-Morrison Reduction (`M = diag(a_i) + 1 * v^T`) over Any Commutative Ring -/

structure CommRing (R : Type u) where
  zero : R
  one  : R
  add  : R → R → R
  neg  : R → R
  mul  : R → R → R
  add_comm  : ∀ x y, add x y = add y x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add  : ∀ x, add zero x = x
  add_neg   : ∀ x, add x (neg x) = zero
  mul_comm  : ∀ x y, mul x y = mul y x
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul   : ∀ x, mul one x = x
  left_distrib : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)

namespace CommRing

def sub {R : Type u} (CR : CommRing R) (x y : R) : R := CR.add x (CR.neg y)

theorem add_zero {R : Type u} (CR : CommRing R) (x : R) : CR.add x CR.zero = x := by
  rw [CR.add_comm, CR.zero_add]

theorem mul_one {R : Type u} (CR : CommRing R) (x : R) : CR.mul x CR.one = x := by
  rw [CR.mul_comm, CR.one_mul]

theorem right_distrib {R : Type u} (CR : CommRing R) (x y z : R) :
    CR.mul (CR.add x y) z = CR.add (CR.mul x z) (CR.mul y z) := by
  rw [CR.mul_comm, CR.left_distrib, CR.mul_comm z x, CR.mul_comm z y]

theorem mul_zero {R : Type u} (CR : CommRing R) (x : R) : CR.mul x CR.zero = CR.zero := by
  have h1 : CR.add (CR.mul x CR.zero) (CR.mul x CR.zero) = CR.mul x CR.zero := by
    rw [← CR.left_distrib, CR.zero_add]
  have h2 := congrArg (fun t => CR.add t (CR.neg (CR.mul x CR.zero))) h1
  rw [CR.add_assoc, CR.add_neg, CR.add_zero] at h2
  exact h2

theorem mul_neg {R : Type u} (CR : CommRing R) (x y : R) :
    CR.mul x (CR.neg y) = CR.neg (CR.mul x y) := by
  have h1 : CR.add (CR.mul x y) (CR.mul x (CR.neg y)) = CR.zero := by
    rw [← CR.left_distrib, CR.add_neg, CR.mul_zero]
  have h2 := congrArg (fun t => CR.add (CR.neg (CR.mul x y)) t) h1
  rw [← CR.add_assoc, CR.add_comm (CR.neg _), CR.add_neg, CR.zero_add, CR.add_zero] at h2
  exact h2

theorem add4_swap {R : Type u} (CR : CommRing R) (a b c d : R) :
    CR.add (CR.add a b) (CR.add c d) = CR.add (CR.add a c) (CR.add b d) := by
  calc CR.add (CR.add a b) (CR.add c d)
      = CR.add a (CR.add b (CR.add c d)) := CR.add_assoc a b (CR.add c d)
  _ = CR.add a (CR.add (CR.add b c) d)   := by rw [← CR.add_assoc b c d]
  _ = CR.add a (CR.add (CR.add c b) d)   := by rw [CR.add_comm b c]
  _ = CR.add a (CR.add c (CR.add b d))   := by rw [CR.add_assoc c b d]
  _ = CR.add (CR.add a c) (CR.add b d)   := (CR.add_assoc a c (CR.add b d)).symm

def sumFin {R : Type u} (CR : CommRing R) : (k : Nat) → (Fin k → R) → R
  | 0, _ => CR.zero
  | k + 1, f => CR.add (sumFin CR k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                       (f ⟨k, Nat.lt_succ_self k⟩)

theorem sumFin_add {R : Type u} (CR : CommRing R) (k : Nat) (f g : Fin k → R) :
    sumFin CR k (fun i => CR.add (f i) (g i)) = CR.add (sumFin CR k f) (sumFin CR k g) := by
  induction k with
  | zero => exact (CR.zero_add CR.zero).symm
  | succ k ih =>
    simp only [sumFin, ih]
    exact CR.add4_swap _ _ _ _

theorem sumFin_mul_left {R : Type u} (CR : CommRing R) (k : Nat) (c : R) (f : Fin k → R) :
    sumFin CR k (fun i => CR.mul c (f i)) = CR.mul c (sumFin CR k f) := by
  induction k with
  | zero => exact (CR.mul_zero c).symm
  | succ k ih => simp only [sumFin, ih, CR.left_distrib]

theorem sumFin_mul_right {R : Type u} (CR : CommRing R) (k : Nat) (f : Fin k → R) (c : R) :
    sumFin CR k (fun i => CR.mul (f i) c) = CR.mul (sumFin CR k f) c := by
  induction k with
  | zero => simp only [sumFin]; rw [CR.mul_comm, CR.mul_zero]
  | succ k ih => simp only [sumFin, ih, CR.right_distrib]

theorem sumFin_neg {R : Type u} (CR : CommRing R) (k : Nat) (f : Fin k → R) :
    sumFin CR k (fun i => CR.neg (f i)) = CR.neg (sumFin CR k f) := by
  induction k with
  | zero =>
    simp only [sumFin]
    have h := CR.add_neg CR.zero
    rw [CR.zero_add] at h
    exact h.symm
  | succ k ih =>
    simp only [sumFin, ih]
    let A := sumFin CR k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let B := f ⟨k, Nat.lt_succ_self k⟩
    have h1 : CR.add (CR.add A B) (CR.add (CR.neg A) (CR.neg B)) = CR.zero := by
      rw [CR.add4_swap, CR.add_neg, CR.add_neg, CR.zero_add]
    have h2 := congrArg (fun t => CR.add (CR.neg (CR.add A B)) t) h1
    rw [← CR.add_assoc, CR.add_comm (CR.neg (CR.add A B)), CR.add_neg, CR.zero_add, CR.add_zero] at h2
    exact h2

theorem sumFin_congr {R : Type u} (CR : CommRing R) (k : Nat) {f g : Fin k → R}
    (h : ∀ i, f i = g i) : sumFin CR k f = sumFin CR k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin, h ⟨k, Nat.lt_succ_self k⟩]
    rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]

/-- Rank-1 diagonal operator `M x = diag(a) x + 1 * (v^T x)`. -/
def smApply {R : Type u} (CR : CommRing R) {k : Nat} (a v x : Fin k → R) (i : Fin k) : R :=
  CR.add (CR.mul (a i) (x i)) (sumFin CR k (fun j => CR.mul (v j) (x j)))

/-- Scalar Sherman-Morrison determinant factor `Δ = 1 + ∑_j v_j * a_j^{-1}`. -/
def smDelta {R : Type u} (CR : CommRing R) {k : Nat} (aInv v : Fin k → R) : R :=
  CR.add CR.one (sumFin CR k (fun j => CR.mul (v j) (aInv j)))

/-- Explicit Sherman-Morrison inverse operator `M^{-1} y`. -/
def smSolve {R : Type u} (CR : CommRing R) {k : Nat}
    (aInv v : Fin k → R) (δInv : R) (y : Fin k → R) (i : Fin k) : R :=
  let s := sumFin CR k (fun j => CR.mul (CR.mul (v j) (aInv j)) (y j))
  CR.mul (aInv i) (CR.sub (y i) (CR.mul δInv s))

/-- **THEOREM I.6 (Sherman-Morrison Right Inverse over Any Commutative Ring):** -/
theorem smApply_smSolve {R : Type u} (CR : CommRing R) {k : Nat}
    (a aInv v : Fin k → R) (δInv : R)
    (ha : ∀ i, CR.mul (a i) (aInv i) = CR.one)
    (hδ : CR.mul (smDelta CR aInv v) δInv = CR.one)
    (y : Fin k → R) (i : Fin k) :
    smApply CR a v (smSolve CR aInv v δInv y) i = y i := by
  let s := sumFin CR k (fun j => CR.mul (CR.mul (v j) (aInv j)) (y j))
  let t := sumFin CR k (fun j => CR.mul (v j) (aInv j))
  have hsum : sumFin CR k (fun j => CR.mul (v j) (smSolve CR aInv v δInv y j)) =
      CR.add s (CR.neg (CR.mul t (CR.mul δInv s))) := by
    have hpt : ∀ j, CR.mul (v j) (smSolve CR aInv v δInv y j) =
        CR.add (CR.mul (CR.mul (v j) (aInv j)) (y j))
               (CR.neg (CR.mul (CR.mul (v j) (aInv j)) (CR.mul δInv s))) := by
      intro j
      dsimp only [smSolve, sub]
      rw [← CR.mul_assoc, CR.left_distrib, CR.mul_neg]
    rw [sumFin_congr CR k hpt, sumFin_add, sumFin_neg, sumFin_mul_right]
  dsimp only [smApply]
  rw [hsum]
  dsimp only [smSolve, sub]
  rw [← CR.mul_assoc, ha i, CR.one_mul]
  have hcomb : CR.add (CR.neg (CR.mul δInv s))
                      (CR.add s (CR.neg (CR.mul t (CR.mul δInv s)))) = CR.zero := by
    have hneg_sum : CR.add (CR.neg (CR.mul δInv s)) (CR.neg (CR.mul t (CR.mul δInv s))) =
        CR.neg s := by
      have hfactor : CR.add (CR.mul CR.one (CR.mul δInv s)) (CR.mul t (CR.mul δInv s)) = s := by
        rw [← CR.right_distrib, ← CR.mul_assoc]
        change CR.mul (CR.mul (smDelta CR aInv v) δInv) s = s
        rw [hδ, CR.one_mul]
      rw [CR.one_mul] at hfactor
      have h1 : CR.add (CR.add (CR.mul δInv s) (CR.mul t (CR.mul δInv s)))
                       (CR.add (CR.neg (CR.mul δInv s)) (CR.neg (CR.mul t (CR.mul δInv s)))) = CR.zero := by
        rw [CR.add4_swap, CR.add_neg, CR.add_neg, CR.zero_add]
      rw [hfactor] at h1
      have h2 := congrArg (fun u => CR.add (CR.neg s) u) h1
      rw [← CR.add_assoc, CR.add_comm (CR.neg s) s, CR.add_neg, CR.zero_add, CR.add_zero] at h2
      exact h2
    rw [CR.add_comm s, ← CR.add_assoc, hneg_sum, CR.add_comm, CR.add_neg]
  rw [CR.add_assoc, hcomb, CR.add_zero]

/-- **THEOREM I.7 (Sherman-Morrison Left Inverse over Any Commutative Ring):** -/
theorem smSolve_smApply {R : Type u} (CR : CommRing R) {k : Nat}
    (a aInv v : Fin k → R) (δInv : R)
    (ha : ∀ i, CR.mul (a i) (aInv i) = CR.one)
    (hδ : CR.mul (smDelta CR aInv v) δInv = CR.one)
    (x : Fin k → R) (i : Fin k) :
    smSolve CR aInv v δInv (smApply CR a v x) i = x i := by
  let vx := sumFin CR k (fun j => CR.mul (v j) (x j))
  have hsum : sumFin CR k (fun j => CR.mul (CR.mul (v j) (aInv j)) (smApply CR a v x j)) =
      CR.mul (smDelta CR aInv v) vx := by
    have hpt : ∀ j, CR.mul (CR.mul (v j) (aInv j)) (smApply CR a v x j) =
        CR.add (CR.mul (v j) (x j)) (CR.mul (CR.mul (v j) (aInv j)) vx) := by
      intro j
      dsimp only [smApply]
      rw [CR.left_distrib]
      have hterm : CR.mul (CR.mul (v j) (aInv j)) (CR.mul (a j) (x j)) = CR.mul (v j) (x j) := by
        rw [CR.mul_assoc, ← CR.mul_assoc (aInv j), CR.mul_comm (aInv j) (a j),
            ha j, CR.one_mul]
      rw [hterm]
    rw [sumFin_congr CR k hpt, sumFin_add, sumFin_mul_right]
    dsimp only [smDelta]
    rw [CR.right_distrib, CR.one_mul]
  dsimp only [smSolve, sub]
  rw [hsum, ← CR.mul_assoc, CR.mul_comm δInv, hδ, CR.one_mul]
  dsimp only [smApply]
  rw [CR.add_assoc, CR.add_neg, CR.add_zero, ← CR.mul_assoc, CR.mul_comm (aInv i), ha i, CR.one_mul]

/-- **THEOREM I.8 (Sherman-Morrison Kernel Witness when `Δ = 0`):** -/
theorem smApply_kernel_of_delta_zero {R : Type u} (CR : CommRing R) {k : Nat}
    (a aInv v : Fin k → R)
    (ha : ∀ i, CR.mul (a i) (aInv i) = CR.one)
    (hδ0 : smDelta CR aInv v = CR.zero) :
    ∀ i : Fin k, smApply CR a v aInv i = CR.zero := by
  intro i; dsimp only [smApply]; rw [ha i]; exact hδ0

theorem smApply_kernel_nontrivial {R : Type u} (CR : CommRing R) {k : Nat}
    (a aInv : Fin k → R) (ha : ∀ i, CR.mul (a i) (aInv i) = CR.one)
    (h10 : CR.one ≠ CR.zero) (i : Fin k) : aInv i ≠ CR.zero := by
  intro h0; have h := ha i; rw [h0, CR.mul_zero] at h; exact h10 h.symm

end CommRing


/-! ==========================================================================
    PART II : UNIVERSAL AFFINE-MOD-5 BIT-ATOM CEILING THEOREM
    ========================================================================== -/

def bXor (u w : Nat → Bool) : Nat → Bool := fun j => xor (u j) (w j)
def bAnd (u w : Nat → Bool) : Nat → Bool := fun j => u j && w j
def bNot (u : Nat → Bool) : Nat → Bool := fun j => !u j

def bitsVal : Nat → (Nat → Bool) → Int
  | 0, _ => 0
  | e + 1, b => bitsVal e b + if b e then ((2 ^ e : Nat) : Int) else 0

def signedBit (v0 : Nat → Bool) (j : Nat) : Int :=
  if v0 j then -((2 ^ j : Nat) : Int) else ((2 ^ j : Nat) : Int)

def signedSum : Nat → (Nat → Bool) → (Nat → Bool) → Int
  | 0, _, _ => 0
  | e + 1, v0, w => signedSum e v0 w + if w e then signedBit v0 e else 0

theorem bitsVal_xor_sub (e : Nat) (v0 w : Nat → Bool) :
    bitsVal e (bXor v0 w) - bitsVal e v0 = signedSum e v0 w := by
  induction e with
  | zero => rfl
  | succ k ih =>
    simp only [bitsVal, signedSum, bXor, signedBit]
    rcases bool_cases (v0 k) with hv | hv <;>
    rcases bool_cases (w k) with hw | hw <;>
    simp [hv, hw] <;> omega

/-- **THEOREM II.1 (Exact XOR-Addition Curvature Identity):** -/
theorem xor_addition_curvature (e : Nat) (v0 w1 w2 : Nat → Bool) :
    bitsVal e (bXor v0 w1) + bitsVal e (bXor v0 w2)
      - bitsVal e v0 - bitsVal e (bXor v0 (bXor w1 w2))
    = 2 * signedSum e v0 (bAnd w1 w2) := by
  induction e with
  | zero => rfl
  | succ k ih =>
    simp only [bitsVal, signedSum, bXor, bAnd, signedBit]
    rcases bool_cases (v0 k) with hv | hv <;>
    rcases bool_cases (w1 k) with h1 | h1 <;>
    rcases bool_cases (w2 k) with h2 | h2 <;>
    simp [hv, h1, h2] <;> omega

theorem signedSum_and_curv (e : Nat) (v0 A u v : Nat → Bool) :
    signedSum e v0 (bAnd A u) + signedSum e v0 (bAnd A v)
      - signedSum e v0 (bAnd A (bXor u v))
    = 2 * signedSum e v0 (bAnd A (bAnd u v)) := by
  induction e with
  | zero => rfl
  | succ k ih =>
    simp only [signedSum, bAnd, bXor]
    rcases bool_cases (A k) with hA | hA <;>
    rcases bool_cases (u k) with hu | hu <;>
    rcases bool_cases (v k) with hv | hv <;>
    simp [hA, hu, hv] <;> omega

theorem signedSum_and_not (e : Nat) (v0 A u : Nat → Bool) :
    signedSum e v0 (bAnd A (bNot u)) =
      signedSum e v0 A - signedSum e v0 (bAnd A u) := by
  induction e with
  | zero => rfl
  | succ k ih =>
    simp only [signedSum, bAnd, bNot]
    rcases bool_cases (A k) with hA | hA <;>
    rcases bool_cases (u k) with hu | hu <;>
    simp [hA, hu] <;> omega

theorem signedSum_congr (e : Nat) (v0 u w : Nat → Bool)
    (h : ∀ j < e, u j = w j) : signedSum e v0 u = signedSum e v0 w := by
  induction e with
  | zero => rfl
  | succ k ih =>
    simp only [signedSum, h k (Nat.lt_succ_self k)]
    rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj))]

theorem signedSum_false (e : Nat) (v0 : Nat → Bool) :
    signedSum e v0 (fun _ => false) = 0 := by
  induction e with
  | zero => rfl
  | succ k ih => simp [signedSum, ih]

theorem int_dvd_add {m x y : Int} (hx : m ∣ x) (hy : m ∣ y) : m ∣ x + y := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy
  exact ⟨a + b, by rw [Int.mul_add]⟩

theorem int_dvd_sub {m x y : Int} (hx : m ∣ x) (hy : m ∣ y) : m ∣ x - y := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy
  exact ⟨a - b, by rw [Int.mul_sub]⟩

/-- For any odd modulus `m` (`m % 2 = 1`), `m ∣ 2 * x → m ∣ x`. -/
theorem odd_dvd_of_two_mul {m x : Int} (hodd : m % 2 = 1) (h : m ∣ 2 * x) : m ∣ x := by
  obtain ⟨q, hq⟩ := h
  have hq_even : q % 2 = 0 := by
    have hm : m = 2 * (m / 2) + 1 := by omega
    have hmul : (2 * (m / 2) + 1) * q = 2 * x := by rw [← hm]; exact hq.symm
    have hexp : 2 * ((m / 2) * q) + q = 2 * x := by
      have : (2 * (m / 2) + 1) * q = 2 * ((m / 2) * q) + q := by
        rw [Int.add_mul, Int.one_mul, Int.mul_assoc]
      rw [← this]; exact hmul
    omega
  refine ⟨q / 2, ?_⟩
  have hq2 : q = 2 * (q / 2) := by omega
  have h2x : 2 * x = 2 * (m * (q / 2)) := by
    calc 2 * x = m * q := hq
    _ = m * (2 * (q / 2)) := by rw [← hq2]
    _ = 2 * (m * (q / 2)) := by rw [← Int.mul_assoc, Int.mul_comm m 2, Int.mul_assoc]
  omega

/-- An odd integer `m ≥ 3` never divides `± 2^j`. -/
theorem odd_ge3_not_dvd_signedBit (m : Int) (hm3 : 3 ≤ m) (hodd : m % 2 = 1)
    (v0 : Nat → Bool) (j : Nat) : ¬ (m ∣ signedBit v0 j) := by
  intro hdvd
  have hpow : m ∣ ((2 ^ j : Nat) : Int) := by
    dsimp only [signedBit] at hdvd
    rcases bool_cases (v0 j) with hv | hv
    · rw [hv] at hdvd; exact hdvd
    · rw [hv] at hdvd
      obtain ⟨k, hk⟩ := hdvd
      refine ⟨-k, ?_⟩
      rw [Int.mul_neg]
      have : -((2 ^ j : Nat) : Int) = m * k := hk
      omega
  clear hdvd
  induction j with
  | zero =>
    obtain ⟨k, hk⟩ := hpow
    have h1 : m * k = 1 := hk.symm
    rcases (show k ≤ 0 ∨ 1 ≤ k by omega) with hle | hge
    · have : m * k ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hle
      omega
    · have : m * 1 ≤ m * k := Int.mul_le_mul_of_nonneg_left hge (by omega)
      rw [Int.mul_one] at this; omega
  | succ k ih =>
    have h2 : ((2 ^ (k + 1) : Nat) : Int) = 2 * ((2 ^ k : Nat) : Int) := by
      have hn : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hn]; omega
    rw [h2] at hpow
    exact ih (odd_dvd_of_two_mul hodd hpow)

def linCombRange (b : Nat → Nat → Bool) (c : Nat → Bool) : Nat → Nat → (Nat → Bool)
  | _, 0 => fun _ => false
  | lo, len + 1 =>
    bXor (linCombRange b c lo len) (if c (lo + len) then b (lo + len) else fun _ => false)

def linComb (d : Nat) (b : Nat → Nat → Bool) (c : Nat → Bool) : Nat → Bool :=
  linCombRange b c 0 d

theorem linCombRange_split (b : Nat → Nat → Bool) (c : Nat → Bool) (lo len : Nat) (j : Nat) :
    linCombRange b c lo (len + 1) j =
      xor (if c lo then b lo j else false) (linCombRange b c (lo + 1) len j) := by
  induction len with
  | zero =>
    simp only [linCombRange, bXor, Nat.add_zero]
    rcases bool_cases (c lo) with h | h <;> simp [h]
  | succ m ih =>
    have hstep : linCombRange b c lo (m + 2) j =
        xor (linCombRange b c lo (m + 1) j) (if c (lo + (m + 1)) then b (lo + (m + 1)) j else false) := by
      simp only [linCombRange, bXor]
      rcases bool_cases (c (lo + (m + 1))) with h | h <;> simp [h]
    have hstep2 : linCombRange b c (lo + 1) (m + 1) j =
        xor (linCombRange b c (lo + 1) m j) (if c (lo + 1 + m) then b (lo + 1 + m) j else false) := by
      simp only [linCombRange, bXor]
      rcases bool_cases (c (lo + 1 + m)) with h | h <;> simp [h]
    rw [hstep, ih, hstep2]
    have hidx : lo + (m + 1) = lo + 1 + m := by omega
    rw [hidx]
    exact Bool.xor_assoc _ _ _

def atomMask : Nat → (Nat → Nat → Bool) → (Nat → Bool) → (Nat → Bool)
  | 0, _, _ => fun _ => true
  | k + 1, b, pat => fun j => atomMask k b pat j && (b k j == pat k)

theorem atomMask_iff (k : Nat) (b : Nat → Nat → Bool) (pat : Nat → Bool) (j : Nat) :
    atomMask k b pat j = true ↔ ∀ i < k, b i j = pat i := by
  induction k with
  | zero => simp [atomMask]
  | succ m ih =>
    simp only [atomMask, Bool.and_eq_true, beq_iff_eq, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      by_cases him : i < m
      · exact h1 i him
      · have heq : i = m := by omega
        subst heq; exact h2
    · intro h
      exact ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h m (Nat.lt_succ_self m)⟩

/-- **THEOREM II.2 (Universal Odd-Modulus Bit-Atom Divisibility):** -/
theorem odd_mod_atom_dvd_aux (m : Int) (hodd : m % 2 = 1) (e d : Nat)
    (v0 : Nat → Bool) (b : Nat → Nat → Bool)
    (haff : ∀ c : Nat → Bool, m ∣ signedSum e v0 (linComb d b c)) :
    ∀ k : Nat, k ≤ d →
      ∀ pat : Nat → Bool,
        (∀ c : Nat → Bool, m ∣ signedSum e v0 (bAnd (atomMask k b pat) (linCombRange b c k (d - k)))) ∧
        ((∃ i < k, pat i = true) → m ∣ signedSum e v0 (atomMask k b pat)) := by
  intro k
  induction k with
  | zero =>
    intro _ pat
    refine ⟨?_, fun ⟨i, hi, _⟩ => by omega⟩
    intro c
    have hEq : signedSum e v0 (bAnd (atomMask 0 b pat) (linCombRange b c 0 (d - 0))) =
        signedSum e v0 (linComb d b c) := by
      apply signedSum_congr; intro j _; simp [bAnd, atomMask, linComb]
    rw [hEq]; exact haff c
  | succ k ih =>
    intro hkd pat
    obtain ⟨ih_comb, ih_atom⟩ := ih (by omega) pat
    have hdk : d - k = (d - (k + 1)) + 1 := by omega
    have h_w : ∀ c : Nat → Bool,
        m ∣ signedSum e v0 (bAnd (atomMask k b pat) (linCombRange b c (k + 1) (d - (k + 1)))) := by
      intro c
      let c' : Nat → Bool := fun i => if i = k then false else c i
      have hsub := ih_comb c'
      have hEq : signedSum e v0 (bAnd (atomMask k b pat) (linCombRange b c' k (d - k))) =
          signedSum e v0 (bAnd (atomMask k b pat) (linCombRange b c (k + 1) (d - (k + 1)))) := by
        apply signedSum_congr; intro j _
        rw [hdk]; simp only [bAnd]; rw [linCombRange_split]
        have hck : c' k = false := by simp [c']
        rw [hck]; simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_xor]
        have hagree : ∀ len, linCombRange b c' (k + 1) len j = linCombRange b c (k + 1) len j := by
          intro len
          induction len with
          | zero => rfl
          | succ m' ihm =>
            simp only [linCombRange, bXor, ihm]
            have hne : k + 1 + m' ≠ k := by omega
            simp [c', hne]
        rw [hagree]
      rw [← hEq]; exact hsub
    have h_bk : m ∣ signedSum e v0 (bAnd (atomMask k b pat) (b k)) := by
      let c0 : Nat → Bool := fun i => decide (i = k)
      have hsub := ih_comb c0
      have hEq : signedSum e v0 (bAnd (atomMask k b pat) (linCombRange b c0 k (d - k))) =
          signedSum e v0 (bAnd (atomMask k b pat) (b k)) := by
        apply signedSum_congr; intro j _
        rw [hdk]; simp only [bAnd]; rw [linCombRange_split]
        have hck : c0 k = true := by simp [c0]
        rw [hck]; simp only [↓reduceIte]
        have hzero : ∀ len, linCombRange b c0 (k + 1) len j = false := by
          intro len
          induction len with
          | zero => rfl
          | succ m' ihm =>
            simp only [linCombRange, bXor, ihm]
            have hne : k + 1 + m' ≠ k := by omega
            simp [c0, hne]
        rw [hzero, Bool.xor_false]
      rw [← hEq]; exact hsub
    have h_bk_xor_w : ∀ c : Nat → Bool,
        m ∣ signedSum e v0 (bAnd (atomMask k b pat) (bXor (b k) (linCombRange b c (k + 1) (d - (k + 1))))) := by
      intro c
      let c1 : Nat → Bool := fun i => if i = k then true else c i
      have hsub := ih_comb c1
      have hEq : signedSum e v0 (bAnd (atomMask k b pat) (linCombRange b c1 k (d - k))) =
          signedSum e v0 (bAnd (atomMask k b pat) (bXor (b k) (linCombRange b c (k + 1) (d - (k + 1))))) := by
        apply signedSum_congr; intro j _
        rw [hdk]; simp only [bAnd, bXor]; rw [linCombRange_split]
        have hck : c1 k = true := by simp [c1]
        rw [hck]; simp only [↓reduceIte]
        have hagree : ∀ len, linCombRange b c1 (k + 1) len j = linCombRange b c (k + 1) len j := by
          intro len
          induction len with
          | zero => rfl
          | succ m' ihm =>
            simp only [linCombRange, bXor, ihm]
            have hne : k + 1 + m' ≠ k := by omega
            simp [c1, hne]
        rw [hagree]
      rw [← hEq]; exact hsub
    have h_bk_and_w : ∀ c : Nat → Bool,
        m ∣ signedSum e v0 (bAnd (bAnd (atomMask k b pat) (b k)) (linCombRange b c (k + 1) (d - (k + 1)))) := by
      intro c
      have hcurv := signedSum_and_curv e v0 (atomMask k b pat) (b k) (linCombRange b c (k + 1) (d - (k + 1)))
      have h2m : m ∣ 2 * signedSum e v0 (bAnd (atomMask k b pat) (bAnd (b k) (linCombRange b c (k + 1) (d - (k + 1))))) := by
        rw [← hcurv]
        exact int_dvd_sub (int_dvd_add h_bk (h_w c)) (h_bk_xor_w c)
      have h1m := odd_dvd_of_two_mul hodd h2m
      have hassoc : signedSum e v0 (bAnd (bAnd (atomMask k b pat) (b k)) (linCombRange b c (k + 1) (d - (k + 1)))) =
          signedSum e v0 (bAnd (atomMask k b pat) (bAnd (b k) (linCombRange b c (k + 1) (d - (k + 1))))) := by
        apply signedSum_congr; intro j _; simp [bAnd, Bool.and_assoc]
      rw [hassoc]; exact h1m
    cases hpk : pat k
    · have hmask : ∀ j, atomMask (k + 1) b pat j = bAnd (atomMask k b pat) (bNot (b k)) j := by
        intro j; simp [atomMask, bAnd, bNot, hpk]
      refine ⟨?_, ?_⟩
      · intro c
        have hEq : signedSum e v0 (bAnd (atomMask (k + 1) b pat) (linCombRange b c (k + 1) (d - (k + 1)))) =
            signedSum e v0 (bAnd (atomMask k b pat) (linCombRange b c (k + 1) (d - (k + 1))))
            - signedSum e v0 (bAnd (bAnd (atomMask k b pat) (b k)) (linCombRange b c (k + 1) (d - (k + 1)))) := by
          have h1 : signedSum e v0 (bAnd (atomMask (k + 1) b pat) (linCombRange b c (k + 1) (d - (k + 1)))) =
              signedSum e v0 (bAnd (bAnd (atomMask k b pat) (linCombRange b c (k + 1) (d - (k + 1)))) (bNot (b k))) := by
            apply signedSum_congr; intro j _
            simp only [bAnd, hmask, bNot]
            cases atomMask k b pat j <;> cases b k j <;>
            cases linCombRange b c (k + 1) (d - (k + 1)) j <;> rfl
          rw [h1, signedSum_and_not]
          have h2 : signedSum e v0 (bAnd (bAnd (atomMask k b pat) (linCombRange b c (k + 1) (d - (k + 1)))) (b k)) =
              signedSum e v0 (bAnd (bAnd (atomMask k b pat) (b k)) (linCombRange b c (k + 1) (d - (k + 1)))) := by
            apply signedSum_congr; intro j _
            simp only [bAnd]
            cases atomMask k b pat j <;> cases b k j <;>
            cases linCombRange b c (k + 1) (d - (k + 1)) j <;> rfl
          rw [h2]
        rw [hEq]
        exact int_dvd_sub (h_w c) (h_bk_and_w c)
      · intro ⟨i, hi, hpi⟩
        have hik : i < k := by
          by_cases he : i = k
          · subst he; rw [hpk] at hpi; cases hpi
          · omega
        have hEq : signedSum e v0 (atomMask (k + 1) b pat) =
            signedSum e v0 (atomMask k b pat) - signedSum e v0 (bAnd (atomMask k b pat) (b k)) := by
          rw [← signedSum_and_not]
          apply signedSum_congr; intro j _; exact hmask j
        rw [hEq]
        exact int_dvd_sub (ih_atom ⟨i, hik, hpi⟩) h_bk
    · have hmask : ∀ j, atomMask (k + 1) b pat j = bAnd (atomMask k b pat) (b k) j := by
        intro j; simp [atomMask, bAnd, hpk]
      refine ⟨?_, ?_⟩
      · intro c
        have hEq : signedSum e v0 (bAnd (atomMask (k + 1) b pat) (linCombRange b c (k + 1) (d - (k + 1)))) =
            signedSum e v0 (bAnd (bAnd (atomMask k b pat) (b k)) (linCombRange b c (k + 1) (d - (k + 1)))) := by
          apply signedSum_congr; intro j _; simp [bAnd, hmask]
        rw [hEq]; exact h_bk_and_w c
      · intro _
        have hEq : signedSum e v0 (atomMask (k + 1) b pat) =
            signedSum e v0 (bAnd (atomMask k b pat) (b k)) := by
          apply signedSum_congr; intro j _; exact hmask j
        rw [hEq]; exact h_bk

theorem odd_mod_atom_dvd (m : Int) (hodd : m % 2 = 1) (e d : Nat)
    (v0 : Nat → Bool) (b : Nat → Nat → Bool)
    (haff : ∀ c : Nat → Bool, m ∣ signedSum e v0 (linComb d b c))
    (pat : Nat → Bool) (hnz : ∃ i < d, pat i = true) :
    m ∣ signedSum e v0 (atomMask d b pat) :=
  (odd_mod_atom_dvd_aux m hodd e d v0 b haff d (Nat.le_refl d) pat).2 hnz

/-! ### Atom Counting, Linear Independence, & Universal Bounds `d ≤ e / 2` and Mod-5 Refinement -/

def patCode : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | d + 1, pat => patCode d pat + if pat d then 2 ^ d else 0

def codePat (n : Nat) : Nat → Bool := fun i => (n / 2 ^ i) % 2 == 1

theorem patCode_lt (d : Nat) (pat : Nat → Bool) : patCode d pat < 2 ^ d := by
  induction d with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    simp only [patCode, Nat.pow_succ]
    rcases bool_cases (pat k) with h | h <;> simp [h] <;> omega

theorem patCode_eq_zero_iff (d : Nat) (pat : Nat → Bool) :
    patCode d pat = 0 ↔ ∀ i < d, pat i = false := by
  induction d with
  | zero => simp [patCode]
  | succ k ih =>
    simp only [patCode]
    have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
    constructor
    · intro h
      have hpk : pat k = false := by
        rcases bool_cases (pat k) with hv | hv
        · exact hv
        · rw [hv] at h; simp at h
      have hlo : patCode k pat = 0 := by rw [hpk] at h; simp at h; exact h
      intro i hi
      by_cases hik : i < k
      · exact ih.mp hlo i hik
      · have he : i = k := by omega
        subst he; exact hpk
    · intro h
      have hlo : patCode k pat = 0 := ih.mpr (fun i hi => h i (Nat.lt_succ_of_lt hi))
      rw [hlo, h k (Nat.lt_succ_self k)]; rfl

theorem patCode_inj (d : Nat) (p1 p2 : Nat → Bool)
    (h : patCode d p1 = patCode d p2) : ∀ i < d, p1 i = p2 i := by
  induction d with
  | zero => intro i hi; omega
  | succ k ih =>
    simp only [patCode] at h
    have h1 := patCode_lt k p1
    have h2 := patCode_lt k p2
    have hpk : p1 k = p2 k := by
      rcases bool_cases (p1 k) with hp1 | hp1 <;>
      rcases bool_cases (p2 k) with hp2 | hp2 <;>
      simp [hp1, hp2] at h ⊢ <;> omega
    have hlo : patCode k p1 = patCode k p2 := by
      rw [hpk] at h
      rcases bool_cases (p2 k) with hp2 | hp2 <;> simp [hp2] at h <;> exact h
    intro i hi
    by_cases hik : i < k
    · exact ih hlo i hik
    · have he : i = k := by omega
      subst he; exact hpk

theorem codePat_patCode (d : Nat) (pat : Nat → Bool) :
    ∀ i < d, codePat (patCode d pat) i = pat i := by
  induction d with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi
    simp only [patCode, codePat]
    by_cases hik : i < k
    · have h2dvd : 2 * 2 ^ i ∣ 2 ^ k := by
        refine ⟨2 ^ (k - i - 1), ?_⟩
        have h1 : 2 * 2 ^ i = 2 ^ (i + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [h1, ← Nat.pow_add]
        have : i + 1 + (k - i - 1) = k := by omega
        rw [this]
      rcases bool_cases (pat k) with hpk | hpk
      · simp only [hpk, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact ih i hik
      · simp only [hpk, ↓reduceIte]
        obtain ⟨t, ht⟩ := h2dvd
        have hpos : 0 < 2 ^ i := Nat.pow_pos (by decide)
        have hdiv : (patCode k pat + 2 ^ k) / 2 ^ i = patCode k pat / 2 ^ i + 2 * t := by
          have : 2 ^ k = (2 * t) * 2 ^ i := by
            rw [ht, Nat.mul_assoc, Nat.mul_comm (2 ^ i) t, ← Nat.mul_assoc]
          rw [this, Nat.add_mul_div_right _ _ hpos]
        rw [hdiv]
        have hmod : (patCode k pat / 2 ^ i + 2 * t) % 2 = (patCode k pat / 2 ^ i) % 2 := by omega
        rw [hmod]
        exact ih i hik
    · have heq : i = k := by omega
      subst heq
      have hlt := patCode_lt i pat
      have hpos : 0 < 2 ^ i := Nat.pow_pos (by decide)
      rcases bool_cases (pat i) with hpi | hpi
      · simp only [hpi, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        rw [Nat.div_eq_of_lt hlt]; rfl
      · simp only [hpi, ↓reduceIte]
        have hdiv : (patCode i pat + 2 ^ i) / 2 ^ i = 1 := by
          have h1 : (patCode i pat + 1 * 2 ^ i) / 2 ^ i = patCode i pat / 2 ^ i + 1 :=
            Nat.add_mul_div_right _ _ hpos
          rw [Nat.one_mul] at h1
          rw [h1, Nat.div_eq_of_lt hlt]
        rw [hdiv]; rfl

theorem patCode_codePat (d n : Nat) (hn : n < 2 ^ d) : patCode d (codePat n) = n := by
  induction d generalizing n with
  | zero =>
    have : 2 ^ 0 = 1 := rfl
    have hn0 : n = 0 := by omega
    rw [hn0]; rfl
  | succ k ih =>
    simp only [patCode]
    have hlt : n % 2 ^ k < 2 ^ k := Nat.mod_lt n (Nat.pow_pos (by decide))
    have hlo : patCode k (codePat n) = patCode k (codePat (n % 2 ^ k)) := by
      have hagree : ∀ i < k, codePat n i = codePat (n % 2 ^ k) i := by
        intro i hi
        simp only [codePat]
        have h2 : 2 * 2 ^ i ∣ 2 ^ k := by
          refine ⟨2 ^ (k - i - 1), ?_⟩
          have h1 : 2 * 2 ^ i = 2 ^ (i + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
          rw [h1, ← Nat.pow_add]
          have : i + 1 + (k - i - 1) = k := by omega
          rw [this]
        obtain ⟨t, ht⟩ := h2
        have hpos : 0 < 2 ^ i := Nat.pow_pos (by decide)
        have hdecomp : n = n % 2 ^ k + (n / 2 ^ k) * 2 ^ k := by
          have := Nat.div_add_mod n (2 ^ k)
          rw [Nat.mul_comm] at this; omega
        let q := n / 2 ^ k
        have hmul : q * 2 ^ k = (2 * (q * t)) * 2 ^ i := by
          rw [ht]
          calc q * (2 * 2 ^ i * t)
              = q * (2 * t * 2 ^ i) := by
                rw [Nat.mul_assoc 2, Nat.mul_comm (2 ^ i) t, ← Nat.mul_assoc 2]
          _ = q * (2 * t) * 2 ^ i := (Nat.mul_assoc _ _ _).symm
          _ = (2 * (q * t)) * 2 ^ i := by
                congr 1; rw [← Nat.mul_assoc, Nat.mul_comm q 2, Nat.mul_assoc]
        have hdiv : n / 2 ^ i = (n % 2 ^ k) / 2 ^ i + 2 * (q * t) := by
          calc n / 2 ^ i
              = (n % 2 ^ k + q * 2 ^ k) / 2 ^ i := by rw [← hdecomp]
          _ = (n % 2 ^ k + (2 * (q * t)) * 2 ^ i) / 2 ^ i := by rw [hmul]
          _ = (n % 2 ^ k) / 2 ^ i + 2 * (q * t) := Nat.add_mul_div_right _ _ hpos
        rw [hdiv]
        have hmod : ((n % 2 ^ k) / 2 ^ i + 2 * (q * t)) % 2 = ((n % 2 ^ k) / 2 ^ i) % 2 := by omega
        rw [hmod]
      have hpc : ∀ m (p1 p2 : Nat → Bool), (∀ i < m, p1 i = p2 i) → patCode m p1 = patCode m p2 := by
        intro m p1 p2 hp
        induction m with
        | zero => rfl
        | succ m' ihm =>
          simp only [patCode, ihm (fun i hi => hp i (Nat.lt_succ_of_lt hi)), hp m' (Nat.lt_succ_self m')]
      exact hpc k _ _ hagree
    rw [hlo, ih (n % 2 ^ k) hlt]
    have hdiv_lt : n / 2 ^ k < 2 := by
      rw [Nat.pow_succ] at hn
      exact Nat.div_lt_of_lt_mul (by omega)
    have hdm := Nat.div_add_mod n (2 ^ k)
    cases hq : n / 2 ^ k with
    | zero =>
      have hcp : codePat n k = false := by simp [codePat, hq]
      rw [hcp]
      rw [hq, Nat.mul_zero, Nat.zero_add] at hdm
      simp; exact hdm
    | succ q' =>
      have hq0 : q' = 0 := by rw [hq] at hdiv_lt; omega
      subst hq0
      have hcp : codePat n k = true := by simp [codePat, hq]
      rw [hcp]
      rw [hq, Nat.mul_one] at hdm
      simp; omega

def bitCode (d : Nat) (b : Nat → Nat → Bool) (j : Nat) : Nat :=
  patCode d (fun i => b i j)

def insertUnique (a : Nat) : List Nat → List Nat
  | [] => [a]
  | x :: xs => if a = x then x :: xs else x :: insertUnique a xs

theorem mem_insertUnique (a y : Nat) (l : List Nat) :
    y ∈ insertUnique a l ↔ y = a ∨ y ∈ l := by
  induction l with
  | nil => simp [insertUnique]
  | cons x xs ih =>
    simp only [insertUnique]
    split
    · rename_i hax
      subst hax
      simp only [List.mem_cons]
      constructor
      · intro h; exact Or.inr h
      · rintro (rfl | h); exact Or.inl rfl; exact h
    · simp only [List.mem_cons, ih]
      constructor
      · rintro (rfl | h | h); exact Or.inr (Or.inl rfl); exact Or.inl h; exact Or.inr (Or.inr h)
      · rintro (rfl | rfl | h); exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr h)

def nodupL : List Nat → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ nodupL xs

theorem nodupL_insertUnique (a : Nat) {l : List Nat} (h : nodupL l) :
    nodupL (insertUnique a l) := by
  induction l with
  | nil => simp [insertUnique, nodupL]
  | cons x xs ih =>
    simp only [insertUnique]
    split
    · exact h
    · rename_i hne
      refine ⟨?_, ih h.2⟩
      intro hmem
      rcases (mem_insertUnique a x xs).mp hmem with rfl | hx
      · exact hne rfl
      · exact h.1 hx

def activeAtoms (d : Nat) (b : Nat → Nat → Bool) : Nat → List Nat
  | 0 => []
  | e + 1 =>
    let prev := activeAtoms d b e
    let code := bitCode d b e
    if code = 0 then prev else insertUnique code prev

theorem activeAtoms_nodup (d : Nat) (b : Nat → Nat → Bool) (e : Nat) :
    nodupL (activeAtoms d b e) := by
  induction e with
  | zero => trivial
  | succ k ih =>
    simp only [activeAtoms]
    split
    · exact ih
    · exact nodupL_insertUnique _ ih

theorem mem_activeAtoms_iff (d : Nat) (b : Nat → Nat → Bool) (e a : Nat) :
    a ∈ activeAtoms d b e ↔ a ≠ 0 ∧ ∃ j < e, bitCode d b j = a := by
  induction e with
  | zero => simp [activeAtoms]
  | succ k ih =>
    simp only [activeAtoms]
    split
    · rename_i hz
      rw [ih]
      constructor
      · rintro ⟨hne, j, hj, hcj⟩; exact ⟨hne, j, Nat.lt_succ_of_lt hj, hcj⟩
      · rintro ⟨hne, j, hj, hcj⟩
        by_cases hjk : j < k
        · exact ⟨hne, j, hjk, hcj⟩
        · have he : j = k := by omega
          subst he; rw [hz] at hcj; exact absurd hcj.symm hne
    · rename_i hne_k
      rw [mem_insertUnique, ih]
      constructor
      · rintro (rfl | ⟨hne, j, hj, hcj⟩)
        · exact ⟨hne_k, k, Nat.lt_succ_self k, rfl⟩
        · exact ⟨hne, j, Nat.lt_succ_of_lt hj, hcj⟩
      · rintro ⟨hne, j, hj, hcj⟩
        by_cases hjk : j < k
        · exact Or.inr ⟨hne, j, hjk, hcj⟩
        · have he : j = k := by omega
          subst he; exact Or.inl hcj.symm

def countBelow : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | e + 1, P => countBelow e P + if P e then 1 else 0

theorem countBelow_le (e : Nat) (P : Nat → Bool) : countBelow e P ≤ e := by
  induction e with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [countBelow]
    rcases bool_cases (P k) with h | h <;> simp [h] <;> omega

theorem countBelow_eq_zero_iff (e : Nat) (P : Nat → Bool) :
    countBelow e P = 0 ↔ ∀ j < e, P j = false := by
  induction e with
  | zero => simp [countBelow]
  | succ k ih =>
    simp only [countBelow]
    constructor
    · intro h j hj
      have hpk : P k = false := by
        rcases bool_cases (P k) with hv | hv
        · exact hv
        · rw [hv] at h; simp at h
      have hlo : countBelow k P = 0 := by rw [hpk] at h; simp at h; exact h
      by_cases hjk : j < k
      · exact ih.mp hlo j hjk
      · have he : j = k := by omega
        subst he; exact hpk
    · intro h
      rw [ih.mpr (fun j hj => h j (Nat.lt_succ_of_lt hj)), h k (Nat.lt_succ_self k)]
      rfl

theorem countBelow_eq_one_unique (e : Nat) (P : Nat → Bool) (h : countBelow e P = 1) :
    ∃ j0 < e, P j0 = true ∧ ∀ j < e, P j = true → j = j0 := by
  induction e with
  | zero => simp [countBelow] at h
  | succ k ih =>
    simp only [countBelow] at h
    rcases bool_cases (P k) with hpk | hpk
    · rw [hpk] at h; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
      obtain ⟨j0, hj0, hp0, huniq⟩ := ih h
      refine ⟨j0, Nat.lt_succ_of_lt hj0, hp0, ?_⟩
      intro j hj hpj
      by_cases hjk : j < k
      · exact huniq j hjk hpj
      · have he : j = k := by omega
        subst he; rw [hpk] at hpj; cases hpj
    · rw [hpk] at h; simp only [↓reduceIte] at h
      have hlo : countBelow k P = 0 := by omega
      have hall := (countBelow_eq_zero_iff k P).mp hlo
      refine ⟨k, Nat.lt_succ_self k, hpk, ?_⟩
      intro j hj hpj
      by_cases hjk : j < k
      · rw [hall j hjk] at hpj; cases hpj
      · omega

theorem signedSum_singleton (e : Nat) (v0 w : Nat → Bool) (j0 : Nat) (hj0 : j0 < e)
    (hw0 : w j0 = true) (huniq : ∀ j < e, w j = true → j = j0) :
    signedSum e v0 w = signedBit v0 j0 := by
  induction e with
  | zero => omega
  | succ k ih =>
    simp only [signedSum]
    by_cases hjk : j0 = k
    · subst hjk
      have hzero : signedSum j0 v0 w = 0 := by
        have hfalse : ∀ j < j0, w j = false := by
          intro j hj
          rcases bool_cases (w j) with hv | hv
          · exact hv
          · exfalso; have := huniq j (Nat.lt_succ_of_lt hj) hv; omega
        rw [signedSum_congr j0 v0 w (fun _ => false) hfalse, signedSum_false]
      rw [hzero, hw0]; simp
    · have hjlt : j0 < k := by omega
      have hwk : w k = false := by
        rcases bool_cases (w k) with hv | hv
        · exact hv
        · exfalso; exact hjk (huniq k (Nat.lt_succ_self k) hv).symm
      rw [hwk, ih hjlt (fun j hj hp => huniq j (Nat.lt_succ_of_lt hj) hp)]
      simp

def sumList (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => f x + sumList f xs

theorem sumList_le_of_disjoint (e : Nat) (code : Nat → Nat) (l : List Nat) (hnd : nodupL l) :
    sumList (fun a => countBelow e (fun j => decide (code j = a))) l
      ≤ countBelow e (fun j => decide (code j ∈ l)) := by
  induction l with
  | nil => simp [sumList]
  | cons x xs ih =>
    simp only [sumList]
    have hsplit : countBelow e (fun j => decide (code j ∈ x :: xs)) =
        countBelow e (fun j => decide (code j = x)) +
        countBelow e (fun j => decide (code j ∈ xs)) := by
      clear ih
      induction e with
      | zero => rfl
      | succ k ihk =>
        simp only [countBelow, ihk]
        by_cases hx : code k = x
        · have h1 : decide (code k ∈ x :: xs) = true := decide_eq_true (by simp [hx])
          have h2 : decide (code k = x) = true := decide_eq_true hx
          have h3 : decide (code k ∈ xs) = false := decide_eq_false (by rw [hx]; exact hnd.1)
          simp only [h1, h2, h3, ↓reduceIte, Bool.false_eq_true, Nat.add_zero]
          omega
        · by_cases hxs : code k ∈ xs
          · have h1 : decide (code k ∈ x :: xs) = true := decide_eq_true (List.mem_cons_of_mem x hxs)
            have h2 : decide (code k = x) = false := decide_eq_false hx
            have h3 : decide (code k ∈ xs) = true := decide_eq_true hxs
            simp only [h1, h2, h3, ↓reduceIte, Bool.false_eq_true, Nat.add_zero]
            omega
          · have h1 : decide (code k ∈ x :: xs) = false := decide_eq_false (by simp [hx, hxs])
            have h2 : decide (code k = x) = false := decide_eq_false hx
            have h3 : decide (code k ∈ xs) = false := decide_eq_false hxs
            simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    rw [hsplit]
    exact Nat.add_le_add_left (ih hnd.2) _

theorem sumList_ge_two_mul (f : Nat → Nat) (l : List Nat) (hge : ∀ a ∈ l, 2 ≤ f a) :
    2 * l.length ≤ sumList f l := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [sumList, List.length_cons]
    have hx := hge x (List.mem_cons_self)
    have hxs := ih (fun a ha => hge a (List.mem_cons_of_mem x ha))
    omega

theorem sumList_eq_two_mul_imp_all_two (f : Nat → Nat) (l : List Nat)
    (hge : ∀ a ∈ l, 2 ≤ f a) (heq : sumList f l = 2 * l.length) :
    ∀ a ∈ l, f a = 2 := by
  induction l with
  | nil => intro _ hm; cases hm
  | cons x xs ih =>
    simp only [sumList, List.length_cons] at heq
    have hx := hge x (List.mem_cons_self)
    have hxs := sumList_ge_two_mul f xs (fun a ha => hge a (List.mem_cons_of_mem x ha))
    have hfx2 : f x = 2 := by omega
    have hsumxs : sumList f xs = 2 * xs.length := by omega
    intro a ha
    rcases List.mem_cons.mp ha with rfl | hmem
    · exact hfx2
    · exact ih (fun y hy => hge y (List.mem_cons_of_mem x hy)) hsumxs a hmem

def LinIndep (e d : Nat) (b : Nat → Nat → Bool) : Prop :=
  ∀ c : Nat → Bool, (∀ j < e, linComb d b c j = false) → ∀ i < d, c i = false

def dotF2 : Nat → (Nat → Bool) → (Nat → Bool) → Bool
  | 0, _, _ => false
  | d + 1, c, pat => xor (dotF2 d c pat) (if c d then pat d else false)

theorem linComb_eq_dotF2 (d : Nat) (b : Nat → Nat → Bool) (c : Nat → Bool) (j : Nat) :
    linComb d b c j = dotF2 d c (fun i => b i j) := by
  dsimp only [linComb]
  induction d with
  | zero => rfl
  | succ k ih =>
    simp only [linCombRange, bXor, Nat.zero_add, dotF2, ih]
    rcases bool_cases (c k) with h | h <;> simp [h]

theorem dotF2_congr_right (d : Nat) (c p1 p2 : Nat → Bool)
    (h : ∀ i < d, p1 i = p2 i) : dotF2 d c p1 = dotF2 d c p2 := by
  induction d with
  | zero => rfl
  | succ k ih =>
    simp only [dotF2, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem dotF2_xor_left (d : Nat) (c1 c2 p : Nat → Bool) :
    dotF2 d (bXor c1 c2) p = xor (dotF2 d c1 p) (dotF2 d c2 p) := by
  induction d with
  | zero => rfl
  | succ k ih =>
    simp only [dotF2, bXor, ih]
    rcases bool_cases (c1 k) with h1 | h1 <;>
    rcases bool_cases (c2 k) with h2 | h2 <;>
    rcases bool_cases (dotF2 k c1 p) with hd1 | hd1 <;>
    rcases bool_cases (dotF2 k c2 p) with hd2 | hd2 <;>
    rcases bool_cases (p k) with hp | hp <;>
    simp [h1, h2, hd1, hd2, hp]

def evalOnList (d : Nat) (c : Nat → Bool) : List Nat → Nat
  | [] => 0
  | a :: as => (if dotF2 d c (codePat a) then 1 else 0) + 2 * evalOnList d c as

theorem evalOnList_lt (d : Nat) (c : Nat → Bool) (l : List Nat) :
    evalOnList d c l < 2 ^ l.length := by
  induction l with
  | nil => exact Nat.zero_lt_one
  | cons a as ih =>
    simp only [evalOnList, List.length_cons, Nat.pow_succ]
    rcases bool_cases (dotF2 d c (codePat a)) with h | h <;> simp [h] <;> omega

theorem evalOnList_eq_imp_dot_eq (d : Nat) (c1 c2 : Nat → Bool) (l : List Nat)
    (h : evalOnList d c1 l = evalOnList d c2 l) :
    ∀ a ∈ l, dotF2 d c1 (codePat a) = dotF2 d c2 (codePat a) := by
  induction l with
  | nil => intro _ hm; cases hm
  | cons x xs ih =>
    simp only [evalOnList] at h
    have hx : dotF2 d c1 (codePat x) = dotF2 d c2 (codePat x) := by
      rcases bool_cases (dotF2 d c1 (codePat x)) with h1 | h1 <;>
      rcases bool_cases (dotF2 d c2 (codePat x)) with h2 | h2 <;>
      simp [h1, h2] at h ⊢ <;> omega
    have htl : evalOnList d c1 xs = evalOnList d c2 xs := by
      rw [hx] at h; omega
    intro a ha
    rcases List.mem_cons.mp ha with rfl | hmem
    · exact hx
    · exact ih htl a hmem

theorem dim_le_activeAtoms (e d : Nat) (b : Nat → Nat → Bool)
    (hind : LinIndep e d b) : d ≤ (activeAtoms d b e).length := by
  let L := activeAtoms d b e
  let f : Fin (2 ^ d) → Fin (2 ^ L.length) := fun x =>
    ⟨evalOnList d (codePat x.val) L, evalOnList_lt d (codePat x.val) L⟩
  have hfinj : ∀ x y : Fin (2 ^ d), f x = f y → x = y := by
    intro x y hxy
    have hev := congrArg Fin.val hxy
    dsimp only [f] at hev
    have hdot := evalOnList_eq_imp_dot_eq d (codePat x.val) (codePat y.val) L hev
    let c := bXor (codePat x.val) (codePat y.val)
    have hzero : ∀ j < e, linComb d b c j = false := by
      intro j hj
      rw [linComb_eq_dotF2, dotF2_xor_left]
      by_cases hcode : bitCode d b j = 0
      · have hall := (patCode_eq_zero_iff d (fun i => b i j)).mp hcode
        have hd0 : ∀ q : Nat → Bool, dotF2 d q (fun i => b i j) = false := by
          intro q
          have h1 := dotF2_congr_right d q (fun i => b i j) (fun _ => false) hall
          rw [h1]
          have h0 : ∀ m, dotF2 m q (fun _ => false) = false := by
            intro m; induction m with | zero => rfl | succ m' ihm => simp [dotF2, ihm]
          exact h0 d
        rw [hd0, hd0]; rfl
      · have hmem : bitCode d b j ∈ L :=
          (mem_activeAtoms_iff d b e (bitCode d b j)).mpr ⟨hcode, j, hj, rfl⟩
        have hagree := codePat_patCode d (fun i => b i j)
        have hd1 := dotF2_congr_right d (codePat x.val) (fun i => b i j) (codePat (bitCode d b j))
          (fun i hi => (hagree i hi).symm)
        have hd2 := dotF2_congr_right d (codePat y.val) (fun i => b i j) (codePat (bitCode d b j))
          (fun i hi => (hagree i hi).symm)
        rw [hd1, hd2, hdot (bitCode d b j) hmem, Bool.xor_self]
    have hc0 := hind c hzero
    have hcp : ∀ i < d, codePat x.val i = codePat y.val i := by
      intro i hi
      have hci := hc0 i hi
      dsimp only [c, bXor] at hci
      rcases bool_cases (codePat x.val i) with hx | hx <;>
      rcases bool_cases (codePat y.val i) with hy | hy <;>
      simp [hx, hy] at hci ⊢
    have hpc : patCode d (codePat x.val) = patCode d (codePat y.val) := by
      have haux : ∀ m (p1 p2 : Nat → Bool), (∀ i < m, p1 i = p2 i) → patCode m p1 = patCode m p2 := by
        intro m p1 p2 hp
        induction m with
        | zero => rfl
        | succ m' ihm =>
          simp only [patCode, ihm (fun i hi => hp i (Nat.lt_succ_of_lt hi)), hp m' (Nat.lt_succ_self m')]
      exact haux d _ _ hcp
    rw [patCode_codePat d x.val x.isLt, patCode_codePat d y.val y.isLt] at hpc
    exact Fin.ext hpc
  have hpow : 2 ^ d ≤ 2 ^ L.length := fin_inj_le f hfinj
  by_cases hle : d ≤ L.length
  · exact hle
  · exfalso
    have hlt : L.length < d := by omega
    have hstrict : 2 ^ L.length < 2 ^ d := Nat.pow_lt_pow_right (by decide) hlt
    omega

theorem activeAtom_count_ge_two (m : Int) (hm3 : 3 ≤ m) (hodd : m % 2 = 1)
    (e d : Nat) (v0 : Nat → Bool) (b : Nat → Nat → Bool)
    (haff : ∀ c : Nat → Bool, m ∣ signedSum e v0 (linComb d b c))
    (a : Nat) (ha : a ∈ activeAtoms d b e) :
    2 ≤ countBelow e (fun j => decide (bitCode d b j = a)) := by
  obtain ⟨hane, j1, hj1, hcj1⟩ := (mem_activeAtoms_iff d b e a).mp ha
  have hpos : 1 ≤ countBelow e (fun j => decide (bitCode d b j = a)) := by
    by_cases hz : countBelow e (fun j => decide (bitCode d b j = a)) = 0
    · exfalso
      have h0 := (countBelow_eq_zero_iff e _).mp hz j1 hj1
      have ht : decide (bitCode d b j1 = a) = true := decide_eq_true hcj1
      rw [ht] at h0; cases h0
    · omega
  by_cases hge2 : 2 ≤ countBelow e (fun j => decide (bitCode d b j = a))
  · exact hge2
  · exfalso
    have h1 : countBelow e (fun j => decide (bitCode d b j = a)) = 1 := by omega
    obtain ⟨j0, hj0, hbj0, huniq⟩ := countBelow_eq_one_unique e _ h1
    have hcj0 : bitCode d b j0 = a := of_decide_eq_true hbj0
    let pat : Nat → Bool := fun i => b i j0
    have hnz : ∃ i < d, pat i = true := by
      cases hf : findFin d (fun i => pat i.val) with
      | some i => exact ⟨i.val, i.isLt, findFin_some hf⟩
      | none =>
        exfalso
        have hall : ∀ i < d, pat i = false := fun i hi => findFin_none hf ⟨i, hi⟩
        have hz : patCode d pat = 0 := (patCode_eq_zero_iff d pat).mpr hall
        exact hane (hcj0.symm.trans hz)
    have hdvd : m ∣ signedSum e v0 (atomMask d b pat) :=
      odd_mod_atom_dvd m hodd e d v0 b haff pat hnz
    have hmask0 : atomMask d b pat j0 = true := (atomMask_iff d b pat j0).mpr (fun _ _ => rfl)
    have hmask_uniq : ∀ j < e, atomMask d b pat j = true → j = j0 := by
      intro j hj hmj
      have hagree := (atomMask_iff d b pat j).mp hmj
      have hcode : bitCode d b j = a := by
        have haux : ∀ k (p1 p2 : Nat → Bool), (∀ i < k, p1 i = p2 i) → patCode k p1 = patCode k p2 := by
          intro k p1 p2 hp
          induction k with
          | zero => rfl
          | succ k' ihk =>
            simp only [patCode, ihk (fun i hi => hp i (Nat.lt_succ_of_lt hi)), hp k' (Nat.lt_succ_self k')]
        exact (haux d (fun i => b i j) pat hagree).trans hcj0
      exact huniq j hj (decide_eq_true hcode)
    rw [signedSum_singleton e v0 (atomMask d b pat) j0 hj0 hmask0 hmask_uniq] at hdvd
    exact odd_ge3_not_dvd_signedBit m hm3 hodd v0 j0 hdvd

/-- **THEOREM II.3 (Universal Odd-Modulus Affine Bit-Atom Ceiling):** -/
theorem affine_dim_le_half_odd (m : Int) (hm3 : 3 ≤ m) (hodd : m % 2 = 1)
    (e d : Nat) (v0 : Nat → Bool) (b : Nat → Nat → Bool)
    (hind : LinIndep e d b)
    (haff : ∀ c : Nat → Bool, m ∣ signedSum e v0 (linComb d b c)) :
    2 * d ≤ e := by
  have hdr := dim_le_activeAtoms e d b hind
  have hge := sumList_ge_two_mul
    (fun a => countBelow e (fun j => decide (bitCode d b j = a)))
    (activeAtoms d b e)
    (fun a ha => activeAtom_count_ge_two m hm3 hodd e d v0 b haff a ha)
  have hsum_le := sumList_le_of_disjoint e (bitCode d b) (activeAtoms d b e) (activeAtoms_nodup d b e)
  have hcnt_le := countBelow_le e (fun j => decide (bitCode d b j ∈ activeAtoms d b e))
  omega

/-! ### Sharp Mod-5 Parity Refinement (`e % 4 = 2 → d ≤ e / 2 - 1`) & Universal Achievability -/

theorem two_pow_mod5_parity (j : Nat) :
    (j % 2 = 0 → (((2 ^ j : Nat) : Int) % 5 = 1 ∨ ((2 ^ j : Nat) : Int) % 5 = 4)) ∧
    (j % 2 = 1 → (((2 ^ j : Nat) : Int) % 5 = 2 ∨ ((2 ^ j : Nat) : Int) % 5 = 3)) := by
  induction j with
  | zero =>
    constructor
    · intro _; left; rfl
    · intro h; omega
  | succ k ih =>
    have hpow : ((2 ^ (k + 1) : Nat) : Int) = 2 * ((2 ^ k : Nat) : Int) := by
      have hn : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hn]; omega
    constructor
    · intro heven
      have hodd : k % 2 = 1 := by omega
      rcases ih.2 hodd with h2 | h3 <;> rw [hpow]
      · right; omega
      · left; omega
    · intro hodd
      have heven : k % 2 = 0 := by omega
      rcases ih.1 heven with h1 | h4 <;> rw [hpow]
      · left; omega
      · right; omega

theorem mod5_pair_same_parity (v0 : Nat → Bool) (j1 j2 : Nat)
    (h5 : (5 : Int) ∣ signedBit v0 j1 + signedBit v0 j2) :
    j1 % 2 = j2 % 2 := by
  have hs : ∀ j, (j % 2 = 0 → (signedBit v0 j % 5 = 1 ∨ signedBit v0 j % 5 = 4)) ∧
                 (j % 2 = 1 → (signedBit v0 j % 5 = 2 ∨ signedBit v0 j % 5 = 3)) := by
    intro j
    have h := two_pow_mod5_parity j
    dsimp only [signedBit]
    constructor
    · intro he
      rcases h.1 he with h1 | h4 <;> rcases bool_cases (v0 j) with hv | hv <;>
        (rw [hv]; simp only [↓reduceIte, Bool.false_eq_true]; omega)
    · intro ho
      rcases h.2 ho with h2 | h3 <;> rcases bool_cases (v0 j) with hv | hv <;>
        (rw [hv]; simp only [↓reduceIte, Bool.false_eq_true]; omega)
  obtain ⟨q, hq⟩ := h5
  have hmod0 : (signedBit v0 j1 + signedBit v0 j2) % 5 = 0 := by omega
  by_cases hp1 : j1 % 2 = 0 <;> by_cases hp2 : j2 % 2 = 0
  · omega
  · exfalso
    have hp2' : j2 % 2 = 1 := by omega
    rcases (hs j1).1 hp1 with a1 | a4 <;> rcases (hs j2).2 hp2' with b2 | b3 <;> omega
  · exfalso
    have hp1' : j1 % 2 = 1 := by omega
    rcases (hs j1).2 hp1' with a2 | a3 <;> rcases (hs j2).1 hp2 with b1 | b4 <;> omega
  · omega

theorem countBelow_eq_two_pair (e : Nat) (P : Nat → Bool) (h : countBelow e P = 2) :
    ∃ j1 j2 : Nat, j1 < j2 ∧ j2 < e ∧ P j1 = true ∧ P j2 = true ∧
      ∀ j < e, P j = true → j = j1 ∨ j = j2 := by
  induction e with
  | zero => simp [countBelow] at h
  | succ k ih =>
    simp only [countBelow] at h
    rcases bool_cases (P k) with hpk | hpk
    · rw [hpk] at h; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
      obtain ⟨j1, j2, h12, h2k, hp1, hp2, huniq⟩ := ih h
      refine ⟨j1, j2, h12, Nat.lt_succ_of_lt h2k, hp1, hp2, ?_⟩
      intro j hj hpj
      by_cases hjk : j < k
      · exact huniq j hjk hpj
      · have he : j = k := by omega
        subst he; rw [hpk] at hpj; cases hpj
    · rw [hpk] at h; simp only [↓reduceIte] at h
      have h1 : countBelow k P = 1 := by omega
      obtain ⟨j1, hj1, hp1, huniq1⟩ := countBelow_eq_one_unique k P h1
      refine ⟨j1, k, hj1, Nat.lt_succ_self k, hp1, hpk, ?_⟩
      intro j hj hpj
      by_cases hjk : j < k
      · exact Or.inl (huniq1 j hjk hpj)
      · exact Or.inr (by omega)

theorem signedSum_pair (e : Nat) (v0 w : Nat → Bool) (j1 j2 : Nat)
    (h12 : j1 < j2) (h2e : j2 < e) (hw1 : w j1 = true) (hw2 : w j2 = true)
    (huniq : ∀ j < e, w j = true → j = j1 ∨ j = j2) :
    signedSum e v0 w = signedBit v0 j1 + signedBit v0 j2 := by
  induction e with
  | zero => omega
  | succ k ih =>
    simp only [signedSum]
    by_cases h2k : j2 = k
    · subst h2k
      rw [hw2]; simp only [↓reduceIte]
      have hlo := signedSum_singleton j2 v0 w j1 h12 hw1 (fun j hj hwj => by
        rcases huniq j (Nat.lt_succ_of_lt hj) hwj with rfl | rfl
        · rfl
        · omega)
      rw [hlo]
    · have h2lt : j2 < k := by omega
      have hwk : w k = false := by
        rcases bool_cases (w k) with hv | hv
        · exact hv
        · exfalso
          rcases huniq k (Nat.lt_succ_self k) hv with h1k | h2k'
          · omega
          · exact h2k h2k'.symm
      rw [hwk, ih h2lt (fun j hj hwj => huniq j (Nat.lt_succ_of_lt hj) hwj)]
      simp

theorem countBelow_even_indices (e : Nat) :
    countBelow e (fun j => decide (j % 2 = 0)) = (e + 1) / 2 := by
  induction e with
  | zero => rfl
  | succ k ih =>
    simp only [countBelow, ih]
    by_cases hk : k % 2 = 0 <;> simp [hk] <;> omega

theorem countBelow_even_partition (e : Nat) (code : Nat → Nat) (l : List Nat) (hnd : nodupL l)
    (hcov : ∀ j < e, code j ∈ l) :
    countBelow e (fun j => decide (j % 2 = 0)) =
      sumList (fun a => countBelow e (fun j => decide (code j = a && j % 2 = 0))) l := by
  have hgen : ∀ (L : List Nat), nodupL L →
      countBelow e (fun j => decide (code j ∈ L ∧ j % 2 = 0)) =
        sumList (fun a => countBelow e (fun j => decide (code j = a && j % 2 = 0))) L := by
    intro L hL
    induction L with
    | nil =>
      simp only [sumList]
      exact (countBelow_eq_zero_iff e _).mpr (fun j _ => by simp)
    | cons x xs ih =>
      simp only [sumList, ← ih hL.2]
      clear ih hcov
      induction e with
      | zero => rfl
      | succ k ihk =>
        simp only [countBelow, ihk]
        by_cases hx : code k = x
        · have hnot : code k ∉ xs := by rw [hx]; exact hL.1
          by_cases he : k % 2 = 0
          · have h1 : decide (code k ∈ x :: xs ∧ k % 2 = 0) = true := decide_eq_true ⟨by simp [hx], he⟩
            have h2 : decide ((decide (code k = x) && decide (k % 2 = 0)) = true) = true := decide_eq_true (by simp [hx, he])
            have h3 : decide (code k ∈ xs ∧ k % 2 = 0) = false := decide_eq_false (fun h => hnot h.1)
            simp only [h1, h2, h3, ↓reduceIte, Bool.false_eq_true, Nat.add_zero]; omega
          · have h1 : decide (code k ∈ x :: xs ∧ k % 2 = 0) = false := decide_eq_false (fun h => he h.2)
            have h2 : decide ((decide (code k = x) && decide (k % 2 = 0)) = true) = false := decide_eq_false (by simp [he])
            have h3 : decide (code k ∈ xs ∧ k % 2 = 0) = false := decide_eq_false (fun h => he h.2)
            simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        · by_cases hxs : code k ∈ xs
          · by_cases he : k % 2 = 0
            · have h1 : decide (code k ∈ x :: xs ∧ k % 2 = 0) = true := decide_eq_true ⟨List.mem_cons_of_mem x hxs, he⟩
              have h2 : decide ((decide (code k = x) && decide (k % 2 = 0)) = true) = false := decide_eq_false (by simp [hx])
              have h3 : decide (code k ∈ xs ∧ k % 2 = 0) = true := decide_eq_true ⟨hxs, he⟩
              simp only [h1, h2, h3, ↓reduceIte, Bool.false_eq_true, Nat.add_zero]; omega
            · have h1 : decide (code k ∈ x :: xs ∧ k % 2 = 0) = false := decide_eq_false (fun h => he h.2)
              have h2 : decide ((decide (code k = x) && decide (k % 2 = 0)) = true) = false := decide_eq_false (by simp [he])
              have h3 : decide (code k ∈ xs ∧ k % 2 = 0) = false := decide_eq_false (fun h => he h.2)
              simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          · have h1 : decide (code k ∈ x :: xs ∧ k % 2 = 0) = false := decide_eq_false (by simp [hx, hxs])
            have h2 : decide ((decide (code k = x) && decide (k % 2 = 0)) = true) = false := decide_eq_false (by simp [hx])
            have h3 : decide (code k ∈ xs ∧ k % 2 = 0) = false := decide_eq_false (fun h => hxs h.1)
            simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  rw [← hgen l hnd]
  clear hgen hnd
  induction e with
  | zero => rfl
  | succ k ih =>
    simp only [countBelow]
    rw [ih (fun j hj => hcov j (Nat.lt_succ_of_lt hj))]
    have hk : code k ∈ l := hcov k (Nat.lt_succ_self k)
    by_cases he : k % 2 = 0 <;> simp [hk, he]

theorem sumList_even_of_all_even (f : Nat → Nat) (l : List Nat)
    (heven : ∀ a ∈ l, f a % 2 = 0) : sumList f l % 2 = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumList]
    have hx := heven x List.mem_cons_self
    have hxs := ih (fun a ha => heven a (List.mem_cons_of_mem x ha))
    omega

/-- **THEOREM II.4 (Sharp Universal Affine-Mod-5 Bit-Atom Ceiling):** -/
theorem affine_dim_le_mod5_sharp (e d : Nat) (v0 : Nat → Bool) (b : Nat → Nat → Bool)
    (hind : LinIndep e d b)
    (haff : ∀ c : Nat → Bool, (5 : Int) ∣ signedSum e v0 (linComb d b c)) :
    d ≤ e / 2 - (if e % 4 = 2 then 1 else 0) := by
  have hhalf := affine_dim_le_half_odd 5 (by omega) (by decide) e d v0 b hind haff
  by_cases hmod : e % 4 = 2
  · simp only [hmod, ↓reduceIte]
    by_cases hle : d ≤ e / 2 - 1
    · exact hle
    · exfalso
      let L := activeAtoms d b e
      have hdr : d ≤ L.length := dim_le_activeAtoms e d b hind
      have hge := sumList_ge_two_mul
        (fun a => countBelow e (fun j => decide (bitCode d b j = a)))
        L (fun a ha => activeAtom_count_ge_two 5 (by omega) (by decide) e d v0 b haff a ha)
      have hsum_le := sumList_le_of_disjoint e (bitCode d b) L (activeAtoms_nodup d b e)
      have hcnt_le := countBelow_le e (fun j => decide (bitCode d b j ∈ L))
      have hLlen : 2 * L.length = e := by omega
      have hsum_eq : sumList (fun a => countBelow e (fun j => decide (bitCode d b j = a))) L = 2 * L.length := by omega
      have hall2 : ∀ a ∈ L, countBelow e (fun j => decide (bitCode d b j = a)) = 2 :=
        sumList_eq_two_mul_imp_all_two _ L
          (fun a ha => activeAtom_count_ge_two 5 (by omega) (by decide) e d v0 b haff a ha) hsum_eq
      have hcnt_eq : countBelow e (fun j => decide (bitCode d b j ∈ L)) = e := by omega
      have hcov : ∀ j < e, bitCode d b j ∈ L := by
        intro j hj
        by_cases hm : bitCode d b j ∈ L
        · exact hm
        · exfalso
          have hlt : ∀ m (P : Nat → Bool), (∃ i, i < m ∧ P i = false) → countBelow m P < m := by
            intro m
            induction m with
            | zero => intro P ⟨i, hi, _⟩; omega
            | succ k ihk =>
              intro P ⟨i, hi, hpi⟩
              simp only [countBelow]
              by_cases hik : i < k
              · have := ihk P ⟨i, hik, hpi⟩
                rcases bool_cases (P k) with hpk | hpk <;> simp [hpk] <;> omega
              · have he : i = k := by omega
                subst he
                have := countBelow_le i P
                rw [hpi]; simp; omega
          have := hlt e (fun j => decide (bitCode d b j ∈ L)) ⟨j, hj, decide_eq_false hm⟩
          omega
      have heven_atom : ∀ a ∈ L,
          countBelow e (fun j => decide (bitCode d b j = a && j % 2 = 0)) % 2 = 0 := by
        intro a ha
        obtain ⟨j1, j2, h12, h2e, hj1, hj2, huniq⟩ :=
          countBelow_eq_two_pair e (fun j => decide (bitCode d b j = a)) (hall2 a ha)
        have hcj1 : bitCode d b j1 = a := of_decide_eq_true hj1
        have hcj2 : bitCode d b j2 = a := of_decide_eq_true hj2
        obtain ⟨hane, _⟩ := (mem_activeAtoms_iff d b e a).mp ha
        let pat : Nat → Bool := fun i => b i j1
        have hnz : ∃ i < d, pat i = true := by
          cases hf : findFin d (fun i => pat i.val) with
          | some i => exact ⟨i.val, i.isLt, findFin_some hf⟩
          | none =>
            exfalso
            have hall : ∀ i < d, pat i = false := fun i hi => findFin_none hf ⟨i, hi⟩
            exact hane (hcj1.symm.trans ((patCode_eq_zero_iff d pat).mpr hall))
        have h5 := odd_mod_atom_dvd 5 (by decide) e d v0 b haff pat hnz
        have hmask1 : atomMask d b pat j1 = true := (atomMask_iff d b pat j1).mpr (fun _ _ => rfl)
        have hmask2 : atomMask d b pat j2 = true := (atomMask_iff d b pat j2).mpr
          (fun i hi => (patCode_inj d (fun k => b k j2) pat (hcj2.trans hcj1.symm)) i hi)
        have hmask_uniq : ∀ j < e, atomMask d b pat j = true → j = j1 ∨ j = j2 := by
          intro j hj hmj
          have hagree := (atomMask_iff d b pat j).mp hmj
          have hcode : bitCode d b j = a := by
            have haux : ∀ k (p1 p2 : Nat → Bool), (∀ i < k, p1 i = p2 i) → patCode k p1 = patCode k p2 := by
              intro k p1 p2 hp
              induction k with
              | zero => rfl
              | succ k' ihk =>
                simp only [patCode, ihk (fun i hi => hp i (Nat.lt_succ_of_lt hi)), hp k' (Nat.lt_succ_self k')]
            exact (haux d (fun i => b i j) pat hagree).trans hcj1
          exact huniq j hj (decide_eq_true hcode)
        rw [signedSum_pair e v0 (atomMask d b pat) j1 j2 h12 h2e hmask1 hmask2 hmask_uniq] at h5
        have hpar : j1 % 2 = j2 % 2 := mod5_pair_same_parity v0 j1 j2 h5
        have hcnt_pair : ∀ m, j2 < m →
            (∀ j < m, decide (bitCode d b j = a) = true → j = j1 ∨ j = j2) →
            countBelow m (fun j => decide (bitCode d b j = a && j % 2 = 0)) =
              (if j1 % 2 = 0 then 1 else 0) + (if j2 % 2 = 0 then 1 else 0) := by
          intro m hm hu
          induction m with
          | zero => omega
          | succ k ihk =>
            simp only [countBelow]
            by_cases h2k : j2 = k
            · subst h2k
              have hlo : countBelow j2 (fun j => decide (bitCode d b j = a && j % 2 = 0)) =
                  if j1 % 2 = 0 then 1 else 0 := by
                have huniq1 : ∀ j < j2, decide (bitCode d b j = a) = true → j = j1 := by
                  intro j hj hc
                  rcases hu j (Nat.lt_succ_of_lt hj) hc with rfl | rfl
                  · rfl
                  · omega
                have hlo_aux : ∀ m, j1 < m →
                    (∀ j < m, decide (bitCode d b j = a) = true → j = j1) →
                    countBelow m (fun j => decide (bitCode d b j = a && j % 2 = 0)) =
                      if j1 % 2 = 0 then 1 else 0 := by
                  intro m
                  induction m with
                  | zero => intro h; omega
                  | succ t iht =>
                    intro h1t hu1
                    simp only [countBelow]
                    by_cases h1eq : j1 = t
                    · subst h1eq
                      have hz : countBelow j1 (fun j => decide (bitCode d b j = a && j % 2 = 0)) = 0 := by
                        apply (countBelow_eq_zero_iff j1 _).mpr
                        intro j hj
                        by_cases hc : bitCode d b j = a
                        · exfalso; have := hu1 j (Nat.lt_succ_of_lt hj) (decide_eq_true hc); omega
                        · simp [hc]
                      rw [hz, Nat.zero_add]
                      by_cases he : j1 % 2 = 0 <;> simp [hcj1, he]
                    · have h1lt : j1 < t := by omega
                      have hne : bitCode d b t ≠ a := by
                        intro hc; exact h1eq (hu1 t (Nat.lt_succ_self t) (decide_eq_true hc)).symm
                      simp only [hne, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
                      exact iht h1lt (fun j hj hc => hu1 j (Nat.lt_succ_of_lt hj) hc)
                exact hlo_aux j2 h12 huniq1
              rw [hlo]
              by_cases he : j2 % 2 = 0 <;> simp [hcj2, he]
            · have h2lt : j2 < k := by omega
              have hne : bitCode d b k ≠ a := by
                intro hc
                rcases hu k (Nat.lt_succ_self k) (decide_eq_true hc) with h1k | h2k'
                · omega
                · exact h2k h2k'.symm
              simp only [hne, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
              exact ihk h2lt (fun j hj hc => hu j (Nat.lt_succ_of_lt hj) hc)
        rw [hcnt_pair e h2e huniq]
        by_cases h1e : j1 % 2 = 0
        · have h2e' : j2 % 2 = 0 := by omega
          simp [h1e, h2e']
        · have h2e' : ¬ (j2 % 2 = 0) := by omega
          simp [h1e, h2e']
      have htot_even : countBelow e (fun j => decide (j % 2 = 0)) % 2 = 0 := by
        rw [countBelow_even_partition e (bitCode d b) L (activeAtoms_nodup d b e) hcov]
        exact sumList_even_of_all_even _ L heven_atom
      rw [countBelow_even_indices] at htot_even
      omega
  · simp only [hmod, ↓reduceIte, Nat.sub_zero]
    omega

def dMaxMod5 (e : Nat) : Nat := e / 2 - (if e % 4 = 2 then 1 else 0)
def mod5PairLo (i : Nat) : Nat := 4 * (i / 2) + (i % 2)
def mod5WitnessBasis (i j : Nat) : Bool :=
  decide (j = mod5PairLo i ∨ j = mod5PairLo i + 2)

theorem mod5PairLo_disjoint {i1 i2 : Nat} (hne : i1 ≠ i2) :
    mod5PairLo i1 ≠ mod5PairLo i2 ∧
    mod5PairLo i1 ≠ mod5PairLo i2 + 2 ∧
    mod5PairLo i1 + 2 ≠ mod5PairLo i2 ∧
    mod5PairLo i1 + 2 ≠ mod5PairLo i2 + 2 := by
  dsimp only [mod5PairLo]; omega

theorem mod5PairLo_hi_lt (e i : Nat) (hi : i < dMaxMod5 e) :
    mod5PairLo i + 2 < e := by
  dsimp only [mod5PairLo, dMaxMod5] at hi ⊢
  by_cases h : e % 4 = 2 <;> simp [h] at hi <;> omega

/-- **THEOREM II.5 (Universal Sharp Achievability of `dMaxMod5 e` for ALL `e : Nat`):** -/
theorem mod5_witness_linIndep (e : Nat) :
    LinIndep e (dMaxMod5 e) mod5WitnessBasis := by
  intro c hzero i hi
  have hjlt : mod5PairLo i < e := by have := mod5PairLo_hi_lt e i hi; omega
  have hj := hzero (mod5PairLo i) hjlt
  rw [linComb_eq_dotF2] at hj
  have hdot : ∀ d, i < d → dotF2 d c (fun k => mod5WitnessBasis k (mod5PairLo i)) = c i := by
    intro d
    induction d with
    | zero => intro h; omega
    | succ m ihm =>
      intro him
      simp only [dotF2]
      by_cases he : i = m
      · subst he
        have hlo : dotF2 i c (fun k => mod5WitnessBasis k (mod5PairLo i)) = false := by
          have h0 : ∀ k < i, mod5WitnessBasis k (mod5PairLo i) = false := by
            intro k hki
            have hd := mod5PairLo_disjoint (show k ≠ i by omega)
            simp [mod5WitnessBasis, hd.1.symm, hd.2.2.1.symm]
          rw [dotF2_congr_right i c _ (fun _ => false) h0]
          have hz0 : ∀ t, dotF2 t c (fun _ => false) = false := by
            intro t; induction t with | zero => rfl | succ t' iht => simp [dotF2, iht]
          exact hz0 i
        have hself : mod5WitnessBasis i (mod5PairLo i) = true := by simp [mod5WitnessBasis]
        rw [hlo, hself]
        rcases bool_cases (c i) with hc | hc <;> simp [hc]
      · have hilt : i < m := by omega
        have hd := mod5PairLo_disjoint (show m ≠ i by omega)
        have hm0 : mod5WitnessBasis m (mod5PairLo i) = false := by
          simp [mod5WitnessBasis, hd.1.symm, hd.2.2.1.symm]
        rw [ihm hilt, hm0]
        rcases bool_cases (c i) with hci | hci <;>
        rcases bool_cases (c m) with hcm | hcm <;> simp [hci, hcm]
  rw [hdot (dMaxMod5 e) hi] at hj
  exact hj

theorem mod5_witness_invariant (e : Nat) (c : Nat → Bool) :
    (5 : Int) ∣ signedSum e (fun _ => false) (linComb (dMaxMod5 e) mod5WitnessBasis c) := by
  suffices h : ∀ d, d ≤ dMaxMod5 e →
      (5 : Int) ∣ signedSum e (fun _ => false) (linComb d mod5WitnessBasis c) by
    exact h (dMaxMod5 e) (Nat.le_refl _)
  intro d hd
  induction d with
  | zero =>
    rw [linComb, linCombRange, signedSum_false]
    exact ⟨0, rfl⟩
  | succ k ih =>
    have hk_lt : k < dMaxMod5 e := by omega
    have hhi_lt : mod5PairLo k + 2 < e := mod5PairLo_hi_lt e k hk_lt
    have hdisj : ∀ j < e, linComb k mod5WitnessBasis c j = true → mod5WitnessBasis k j = false := by
      intro j _ hlj
      by_cases hkj : mod5WitnessBasis k j = true
      · exfalso
        have hfalse : ∀ i < k, mod5WitnessBasis i j = false := by
          intro i hik
          have hdij := mod5PairLo_disjoint (show i ≠ k by omega)
          have hjk : j = mod5PairLo k ∨ j = mod5PairLo k + 2 := of_decide_eq_true hkj
          rcases hjk with rfl | rfl
          · have h1 : mod5PairLo k ≠ mod5PairLo i := hdij.1.symm
            have h2 : mod5PairLo k ≠ mod5PairLo i + 2 := hdij.2.2.1.symm
            simp [mod5WitnessBasis, h1, h2]
          · have h1 : mod5PairLo k + 2 ≠ mod5PairLo i := hdij.2.1.symm
            have h2 : mod5PairLo k ≠ mod5PairLo i := hdij.1.symm
            simp [mod5WitnessBasis, h1, h2]
        rw [linComb_eq_dotF2, dotF2_congr_right k c _ (fun _ => false) hfalse] at hlj
        have h0 : ∀ m, dotF2 m c (fun _ => false) = false := by
          intro m; induction m with | zero => rfl | succ m' ihm' => simp [dotF2, ihm']
        rw [h0] at hlj; cases hlj
      · rcases bool_cases (mod5WitnessBasis k j) with hv | hv
        · exact hv
        · exfalso; exact hkj hv
    rcases bool_cases (c k) with hck | hck
    · have hEq : signedSum e (fun _ => false) (linComb (k + 1) mod5WitnessBasis c) =
          signedSum e (fun _ => false) (linComb k mod5WitnessBasis c) := by
        apply signedSum_congr; intro j _
        simp [linComb, linCombRange, bXor, hck]
      rw [hEq]; exact ih (by omega)
    · have hsplit : signedSum e (fun _ => false) (linComb (k + 1) mod5WitnessBasis c) =
          signedSum e (fun _ => false) (linComb k mod5WitnessBasis c) +
          signedSum e (fun _ => false) (mod5WitnessBasis k) := by
        have haux : ∀ m, (∀ j < m, linComb k mod5WitnessBasis c j = true → mod5WitnessBasis k j = false) →
            signedSum m (fun _ => false) (linComb (k + 1) mod5WitnessBasis c) =
              signedSum m (fun _ => false) (linComb k mod5WitnessBasis c) +
              signedSum m (fun _ => false) (mod5WitnessBasis k) := by
          intro m hm
          induction m with
          | zero => rfl
          | succ t iht =>
            simp only [signedSum, iht (fun j hj => hm j (Nat.lt_succ_of_lt hj))]
            have hstep : linComb (k + 1) mod5WitnessBasis c t =
                xor (linComb k mod5WitnessBasis c t) (mod5WitnessBasis k t) := by
              simp [linComb, linCombRange, bXor, hck]
            rw [hstep]
            rcases bool_cases (linComb k mod5WitnessBasis c t) with hl | hl
            · rw [hl]
              rcases bool_cases (mod5WitnessBasis k t) with hkt | hkt <;> simp [hkt] <;> omega
            · have hkf := hm t (Nat.lt_succ_self t) hl
              rw [hl, hkf]; simp; omega
        exact haux e hdisj
      rw [hsplit]
      have hpair : signedSum e (fun _ => false) (mod5WitnessBasis k) =
          signedBit (fun _ => false) (mod5PairLo k) + signedBit (fun _ => false) (mod5PairLo k + 2) :=
        signedSum_pair e (fun _ => false) (mod5WitnessBasis k) (mod5PairLo k) (mod5PairLo k + 2)
          (by omega) hhi_lt (by simp [mod5WitnessBasis]) (by simp [mod5WitnessBasis])
          (fun j _ h => of_decide_eq_true h)
      have h5pair : (5 : Int) ∣ signedSum e (fun _ => false) (mod5WitnessBasis k) := by
        rw [hpair]
        dsimp only [signedBit]
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨((2 ^ (mod5PairLo k) : Nat) : Int), ?_⟩
        have hpow : 2 ^ (mod5PairLo k + 2) = 4 * 2 ^ (mod5PairLo k) := by
          rw [Nat.pow_succ, Nat.pow_succ]; omega
        rw [hpow]; omega
      exact int_dvd_add (ih (by omega)) h5pair

/-- Explicit exact mod-5 table for `e = 1..8`: `0, 0, 1, 2, 2, 2, 3, 4`. -/
theorem dMaxMod5_e1_to_8 :
    [dMaxMod5 1, dMaxMod5 2, dMaxMod5 3, dMaxMod5 4,
     dMaxMod5 5, dMaxMod5 6, dMaxMod5 7, dMaxMod5 8] = [0, 0, 1, 2, 2, 2, 3, 4] := rfl

/-- **THEOREM II.6 (Carryless Linear Neutral CRC-32 Extra-Bit & Token-Bit Lower Bounds):** -/
theorem carryless_crc32_extra_bits_ge_64 (es : List Nat)
    (h32 : 32 ≤ sumList dMaxMod5 es) : 64 ≤ sumList id es := by
  have hle : ∀ l : List Nat, 2 * sumList dMaxMod5 l ≤ sumList id l := by
    intro l
    induction l with
    | nil => exact Nat.le_refl 0
    | cons x xs ih =>
      simp only [sumList, id]
      have hx : 2 * dMaxMod5 x ≤ x := by
        dsimp only [dMaxMod5]
        by_cases h : x % 4 = 2 <;> simp [h] <;> omega
      omega
  have := hle es
  omega

theorem carryless_crc32_fixed_huffman_bits_ge_136 (es : List Nat)
    (hcap : ∀ e ∈ es, e ≤ 13)
    (h32 : 32 ≤ sumList dMaxMod5 es) :
    6 ≤ es.length ∧ 136 ≤ sumList (fun e => 12 + e) es := by
  have hlen_aux : ∀ l : List Nat, (∀ e ∈ l, e ≤ 13) → sumList dMaxMod5 l ≤ 6 * l.length := by
    intro l
    induction l with
    | nil => intro _; exact Nat.le_refl 0
    | cons x xs ih =>
      intro hc
      simp only [sumList, List.length_cons]
      have hx : x ≤ 13 := hc x List.mem_cons_self
      have hdx : dMaxMod5 x ≤ 6 := by
        dsimp only [dMaxMod5]
        by_cases h : x % 4 = 2 <;> simp [h] <;> omega
      have hxs := ih (fun e he => hc e (List.mem_cons_of_mem x he))
      omega
  have hlen := hlen_aux es hcap
  have h6 : 6 ≤ es.length := by omega
  have h64 : 64 ≤ sumList id es := carryless_crc32_extra_bits_ge_64 es h32
  have hsplit : ∀ l : List Nat, sumList (fun e => 12 + e) l = 12 * l.length + sumList id l := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [sumList, List.length_cons, id, ih]
      omega
  rw [hsplit es]
  omega


/-! ==========================================================================
    PART III : BICYCLIC MONOID `<C, E | E C = 1>` (§11) & INJECTIVE-ORBIT
               PURE-CYCLE THEOREM (LOSSLESS NON-ERASING FACE)
    ========================================================================== -/

inductive CeOp where
  | C : CeOp
  | E : CeOp
  deriving DecidableEq, Repr

structure Bicyclic where
  c : Nat
  e : Nat
  deriving DecidableEq, Repr

def bOne : Bicyclic := ⟨0, 0⟩
def bC   : Bicyclic := ⟨1, 0⟩
def bE   : Bicyclic := ⟨0, 1⟩

def bMul (x y : Bicyclic) : Bicyclic :=
  ⟨x.c + (y.c - x.e), y.e + (x.e - y.c)⟩

theorem bMul_one_left (x : Bicyclic) : bMul bOne x = x := by
  cases x; simp [bMul, bOne]

theorem bMul_one_right (x : Bicyclic) : bMul x bOne = x := by
  cases x; simp [bMul, bOne]

/-- **THEOREM III.1 (Associativity & Defining Relations of `<C, E | E C = 1>`):** -/
theorem bMul_assoc (x y z : Bicyclic) :
    bMul (bMul x y) z = bMul x (bMul y z) := by
  cases x; cases y; cases z
  simp only [bMul]
  congr 1 <;> omega

theorem bMul_E_C : bMul bE bC = bOne := rfl

theorem bMul_C_E_ne_one : bMul bC bE ≠ bOne := by decide

def ofCeOp : CeOp → Bicyclic
  | .C => bC
  | .E => bE

def evalWord : List CeOp → Bicyclic
  | [] => bOne
  | op :: tl => bMul (ofCeOp op) (evalWord tl)

theorem evalWord_append (w1 w2 : List CeOp) :
    evalWord (w1 ++ w2) = bMul (evalWord w1) (evalWord w2) := by
  induction w1 with
  | nil => simp [evalWord, bMul_one_left]
  | cons op tl ih => simp only [List.cons_append, evalWord, ih, bMul_assoc]

def applyWord {α : Type u} (fC fE : α → α) : List CeOp → α → α
  | [], x => x
  | .C :: tl, x => fC (applyWord fC fE tl x)
  | .E :: tl, x => fE (applyWord fC fE tl x)

theorem applyWord_append {α : Type u} (fC fE : α → α) (w1 w2 : List CeOp) (x : α) :
    applyWord fC fE (w1 ++ w2) x = applyWord fC fE w1 (applyWord fC fE w2 x) := by
  induction w1 with
  | nil => rfl
  | cons op tl ih => cases op <;> simp [applyWord, ih]

theorem iterate_E_C_cancel {α : Type u} {fC fE : α → α}
    (hEC : ∀ x, fE (fC x) = x) (b c : Nat) (x : α) :
    iterate fE b (iterate fC c x) = iterate fC (c - b) (iterate fE (b - c) x) := by
  induction b generalizing c x with
  | zero => simp [iterate]
  | succ b' ih =>
    cases c with
    | zero => simp [iterate]
    | succ c' =>
      have hsub1 : c' + 1 - (b' + 1) = c' - b' := by omega
      have hsub2 : b' + 1 - (c' + 1) = b' - c' := by omega
      rw [hsub1, hsub2, iterate_succ_apply fE b', iterate_succ fC c', hEC]
      exact ih c' x

/-- **THEOREM III.2 (Exact Normal-Form Reduction for Any Word over `{C, E}` with `E ∘ C = id`):** -/
theorem bicyclic_normal_form {α : Type u} {fC fE : α → α}
    (hEC : ∀ x, fE (fC x) = x) (w : List CeOp) (x : α) :
    applyWord fC fE w x = iterate fC (evalWord w).c (iterate fE (evalWord w).e x) := by
  induction w with
  | nil => rfl
  | cons op tl ih =>
    cases op
    · simp only [applyWord, evalWord, ofCeOp, bMul, bC, Nat.sub_zero, Nat.zero_sub, Nat.add_zero]
      rw [ih, show 1 + (evalWord tl).c = (evalWord tl).c + 1 by omega, iterate_succ]
    · simp only [applyWord, evalWord, ofCeOp, bMul, bE, Nat.zero_add]
      rw [ih]
      have h1 := iterate_E_C_cancel hEC 1 (evalWord tl).c (iterate fE (evalWord tl).e x)
      simp only [iterate] at h1
      rw [h1, ← iterate_add]
      have hadd : 1 - (evalWord tl).c + (evalWord tl).e = (evalWord tl).e + (1 - (evalWord tl).c) := by omega
      rw [hadd]

def bPow (x : Bicyclic) : Nat → Bicyclic
  | 0 => bOne
  | n + 1 => bMul x (bPow x n)

def repeatWord (w : List CeOp) : Nat → List CeOp
  | 0 => []
  | n + 1 => w ++ repeatWord w n

theorem evalWord_repeatWord (w : List CeOp) (n : Nat) :
    evalWord (repeatWord w n) = bPow (evalWord w) n := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [repeatWord, evalWord_append, ih, bPow]

/-- **THEOREM III.3 (Exact Bicyclic Power Trichotomy, Closing Section 11):** -/
theorem bicyclic_pow_idempotent (c n : Nat) (hn : 1 ≤ n) :
    bPow ⟨c, c⟩ n = ⟨c, c⟩ := by
  cases n with
  | zero => omega
  | succ k =>
    clear hn
    induction k with
    | zero => simp [bPow, bMul_one_right]
    | succ m ih => simp only [bPow] at ih ⊢; rw [ih]; simp [bMul]

theorem bicyclic_pow_net_compress (c e n : Nat) (hgt : e < c) (hn : 1 ≤ n) :
    bPow ⟨c, e⟩ n = ⟨e + n * (c - e), e⟩ := by
  cases n with
  | zero => omega
  | succ k =>
    clear hn
    induction k with
    | zero => simp only [bPow, bMul_one_right]; congr 1; omega
    | succ m ih =>
      simp only [bPow] at ih ⊢
      rw [ih]; simp only [bMul]
      have hmul : (m + 1 + 1) * (c - e) = (m + 1) * (c - e) + (c - e) := Nat.succ_mul (m + 1) (c - e)
      congr 1 <;> omega

theorem bicyclic_pow_net_decompress (c e n : Nat) (hgt : c < e) (hn : 1 ≤ n) :
    bPow ⟨c, e⟩ n = ⟨c, c + n * (e - c)⟩ := by
  cases n with
  | zero => omega
  | succ k =>
    clear hn
    induction k with
    | zero => simp only [bPow, bMul_one_right]; congr 1; omega
    | succ m ih =>
      simp only [bPow] at ih ⊢
      rw [ih]; simp only [bMul]
      have hmul : (m + 1 + 1) * (e - c) = (m + 1) * (e - c) + (e - c) := Nat.succ_mul (m + 1) (e - c)
      congr 1 <;> omega

/-- **THEOREM III.4 (§11 Mixed-Loop Collapse):** -/
theorem bicyclic_section11_collapse {α : Type u} {fC fE : α → α}
    (hEC : ∀ x, fE (fC x) = x) (w : List CeOp)
    (hnet : (evalWord w).c < (evalWord w).e) (n : Nat) (hn : 1 ≤ n) (x : α) :
    applyWord fC fE (repeatWord w n) x =
      iterate fC (evalWord w).c
        (iterate fE ((evalWord w).c + n * ((evalWord w).e - (evalWord w).c)) x) := by
  rw [bicyclic_normal_form hEC, evalWord_repeatWord,
      bicyclic_pow_net_decompress (evalWord w).c (evalWord w).e n hnet hn]

/-- **THEOREM III.5 (Injective-Orbit Pure-Cycle Theorem on the `K = 0` Face):** -/
theorem injective_orbit_pure_cycle {N : Nat} (f : Fin N → Fin N)
    (hinj : ∀ x y, f x = f y → x = y) (x : Fin N) :
    ∃ p : Nat, 1 ≤ p ∧ p ≤ N ∧ iterate f p x = x := by
  let orb : Fin (N + 1) → Fin N := fun k => iterate f k.val x
  obtain ⟨i, j, hij, hEq⟩ := fin_pigeonhole orb
  have hne : i.val ≠ j.val := fun hv => hij (Fin.ext hv)
  by_cases hlt : i.val < j.val
  · refine ⟨j.val - i.val, by omega, by have := j.isLt; omega, ?_⟩
    have hsplit : j.val = i.val + (j.val - i.val) := by omega
    have h1 : iterate f i.val (iterate f (j.val - i.val) x) = iterate f i.val x := by
      rw [← iterate_add, ← hsplit]
      exact hEq.symm
    exact iterate_inj hinj i.val h1
  · refine ⟨i.val - j.val, by omega, by have := i.isLt; omega, ?_⟩
    have hsplit : i.val = j.val + (i.val - j.val) := by omega
    have h1 : iterate f j.val (iterate f (i.val - j.val) x) = iterate f j.val x := by
      rw [← iterate_add, ← hsplit]
      exact hEq
    exact iterate_inj hinj j.val h1

/-- **THEOREM III.6 (Zero Halting Transients on the `K = 0` Face):** -/
theorem injective_no_transient_sink {N : Nat} (f : Fin N → Fin N)
    (hinj : ∀ x y, f x = f y → x = y) (x : Fin N) (k : Nat)
    (hfix : f (iterate f k x) = iterate f k x) : f x = x := by
  have hcomm : f (iterate f k x) = iterate f k (f x) := iterate_succ_apply f k x
  rw [hcomm] at hfix
  exact iterate_inj hinj k hfix

def SameOrbit {N : Nat} (f : Fin N → Fin N) (x y : Fin N) : Prop :=
  ∃ k : Nat, iterate f k x = y

/-- **THEOREM III.7 (Disjoint Pure-Cycle Decomposition on `Fin N`):** -/
theorem sameOrbit_refl {N : Nat} (f : Fin N → Fin N) (x : Fin N) :
    SameOrbit f x x := ⟨0, rfl⟩

theorem sameOrbit_trans {N : Nat} (f : Fin N → Fin N) {x y z : Fin N}
    (hxy : SameOrbit f x y) (hyz : SameOrbit f y z) : SameOrbit f x z := by
  obtain ⟨a, rfl⟩ := hxy
  obtain ⟨b, rfl⟩ := hyz
  exact ⟨b + a, iterate_add f b a x⟩

theorem sameOrbit_symm {N : Nat} (f : Fin N → Fin N)
    (hinj : ∀ u v, f u = f v → u = v) {x y : Fin N}
    (hxy : SameOrbit f x y) : SameOrbit f y x := by
  obtain ⟨k, rfl⟩ := hxy
  obtain ⟨p, hp1, _, hper⟩ := injective_orbit_pure_cycle f hinj x
  have hmul : ∀ m, iterate f (m * p) x = x := by
    intro m
    induction m with
    | zero => rw [Nat.zero_mul]; rfl
    | succ t iht => rw [Nat.succ_mul, iterate_add, hper, iht]
  have hge : k ≤ (k + 1) * p := by
    have : (k + 1) * 1 ≤ (k + 1) * p := Nat.mul_le_mul_left (k + 1) hp1
    omega
  refine ⟨(k + 1) * p - k, ?_⟩
  rw [← iterate_add]
  have hadd : (k + 1) * p - k + k = (k + 1) * p := by omega
  rw [hadd]
  exact hmul (k + 1)

end TuringZipAlgebraCore
