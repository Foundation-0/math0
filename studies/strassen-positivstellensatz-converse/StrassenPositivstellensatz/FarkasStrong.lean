/-
SPDX-License-Identifier: MIT

Constructive rational Farkas strong dichotomy (certified Fourier-Motzkin elimination over
`RatQ`), conic nonnegative Farkas duality, denominator-cleared natural cone duality, and
integer-list Farkas infeasibility (compatible with `CoreInit/Farkas.lean`).

Zero `Classical.choice`, zero `sorry`, pure Lean 4 `Init`.
-/

import StrassenPositivstellensatz.RatQ

namespace StrassenPositivstellensatz

/-! ### Part 1: Integer-list Farkas infeasibility (`CoreInit/Farkas` bridge) -/

/-- Exact dot product of two integer lists (stops at shorter list). -/
def listDot : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + listDot as bs

/-- All entries of an integer list are nonnegative. -/
def ListNonneg : List Int → Prop
  | [] => True
  | x :: xs => 0 ≤ x ∧ ListNonneg xs

theorem listDot_nonneg_of_nonneg : ∀ {xs ys : List Int},
    ListNonneg xs → ListNonneg ys → 0 ≤ listDot xs ys
  | [], _, _, _ => Int.le_refl 0
  | _ :: _, [], _, _ => Int.le_refl 0
  | _ :: _, _ :: _, ⟨hx, hxs⟩, ⟨hy, hys⟩ =>
    Int.add_nonneg (Int.mul_nonneg hx hy) (listDot_nonneg_of_nonneg hxs hys)

theorem listDot_comm : ∀ (xs ys : List Int), listDot xs ys = listDot ys xs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [listDot, Int.mul_comm x y, listDot_comm xs ys]

theorem listDot_add_right : ∀ (xs ys zs : List Int),
    ys.length = zs.length →
    listDot xs (List.zipWith (· + ·) ys zs) = listDot xs ys + listDot xs zs
  | [], _, _, _ => rfl
  | _ :: _, [], [], _ => rfl
  | _ :: _, [], _ :: _, h => Nat.noConfusion h
  | _ :: _, _ :: _, [], h => Nat.noConfusion h
  | x :: xs, y :: ys, z :: zs, h => by
    simp only [List.zipWith, listDot]
    have hlen : ys.length = zs.length := Nat.succ.inj h
    have ih := listDot_add_right xs ys zs hlen
    rw [ih, Int.mul_add]
    omega

/-- Integer-list Farkas soundness (`CoreInit/Farkas` compatible):
if `y` and `r` are entrywise nonnegative integer lists, `listDot y r < 0` is impossible. -/
theorem farkas_infeasible_list {y r : List Int} (hy : ListNonneg y) (hr : ListNonneg r)
    (hneg : listDot y r < 0) : False := by
  have hnn := listDot_nonneg_of_nonneg hy hr
  omega

/-! ### Part 2: Rational Farkas Primal / Dual definitions & Weak Duality -/

/-- Primal feasibility for `A w ≤ b` over `RatQ`. -/
def FarkasPrimal {m n : Nat} (A : Fin m → Fin n → RatQ) (b : Fin m → RatQ) : Prop :=
  ∃ w : Fin n → RatQ, ∀ i : Fin m, RatQ.le (RatQ.dotFin n (A i) w) (b i)

/-- Dual Farkas certificate: `y ≥ 0`, `A^T y = 0`, `y · b < 0`. -/
def FarkasDual {m n : Nat} (A : Fin m → Fin n → RatQ) (b : Fin m → RatQ) : Prop :=
  ∃ y : Fin m → RatQ,
    (∀ i : Fin m, RatQ.le RatQ.zero (y i)) ∧
    (∀ j : Fin n, RatQ.eqv (RatQ.sumFin m (fun i => RatQ.mul (y i) (A i j))) RatQ.zero) ∧
    RatQ.lt (RatQ.dotFin m y b) RatQ.zero

/-- Double-sum interchange for `∑_i y_i (A_i · w) = ∑_j (∑_i y_i A_{ij}) w_j`. -/
theorem sumFin_dot_transpose {m n : Nat} (A : Fin m → Fin n → RatQ)
    (y : Fin m → RatQ) (w : Fin n → RatQ) :
    RatQ.eqv
      (RatQ.sumFin m (fun i => RatQ.mul (y i) (RatQ.dotFin n (A i) w)))
      (RatQ.sumFin n (fun j => RatQ.mul (RatQ.sumFin m (fun i => RatQ.mul (y i) (A i j))) (w j))) := by
  have h1 : RatQ.eqv
      (RatQ.sumFin m (fun i => RatQ.mul (y i) (RatQ.dotFin n (A i) w)))
      (RatQ.sumFin m (fun i => RatQ.sumFin n (fun j => RatQ.mul (y i) (RatQ.mul (A i j) (w j))))) := by
    apply RatQ.sumFin_congr
    intro i
    exact RatQ.eqv_symm (RatQ.sumFin_mul_left (y i) (fun j => RatQ.mul (A i j) (w j)))
  have h2 : RatQ.eqv
      (RatQ.sumFin m (fun i => RatQ.sumFin n (fun j => RatQ.mul (y i) (RatQ.mul (A i j) (w j)))))
      (RatQ.sumFin n (fun j => RatQ.sumFin m (fun i => RatQ.mul (y i) (RatQ.mul (A i j) (w j))))) :=
    RatQ.sumFin_comm _
  have h3 : RatQ.eqv
      (RatQ.sumFin n (fun j => RatQ.sumFin m (fun i => RatQ.mul (y i) (RatQ.mul (A i j) (w j)))))
      (RatQ.sumFin n (fun j => RatQ.sumFin m (fun i => RatQ.mul (RatQ.mul (y i) (A i j)) (w j)))) := by
    apply RatQ.sumFin_congr
    intro j
    apply RatQ.sumFin_congr
    intro i
    exact RatQ.eqv_symm (RatQ.mul_assoc (y i) (A i j) (w j))
  have h4 : RatQ.eqv
      (RatQ.sumFin n (fun j => RatQ.sumFin m (fun i => RatQ.mul (RatQ.mul (y i) (A i j)) (w j))))
      (RatQ.sumFin n (fun j => RatQ.mul (RatQ.sumFin m (fun i => RatQ.mul (y i) (A i j))) (w j))) := by
    apply RatQ.sumFin_congr
    intro j
    exact RatQ.sumFin_mul_right (fun i => RatQ.mul (y i) (A i j)) (w j)
  exact RatQ.eqv_trans h1 (RatQ.eqv_trans h2 (RatQ.eqv_trans h3 h4))

/-- Weak Farkas duality: primal feasibility and dual infeasibility cannot both hold. -/
theorem farkas_weak_duality {m n : Nat} {A : Fin m → Fin n → RatQ} {b : Fin m → RatQ}
    (hP : FarkasPrimal A b) (hD : FarkasDual A b) : False := by
  rcases hP with ⟨w, hw⟩
  rcases hD with ⟨y, hy_nn, hy_zero, hy_neg⟩
  have hsum_zero : RatQ.eqv
      (RatQ.sumFin m (fun i => RatQ.mul (y i) (RatQ.dotFin n (A i) w)))
      RatQ.zero := by
    apply RatQ.eqv_trans (sumFin_dot_transpose A y w)
    apply RatQ.sumFin_zero_fn
    intro j
    exact RatQ.eqv_trans (RatQ.mul_congr (hy_zero j) (RatQ.eqv_refl (w j))) (RatQ.zero_mul (w j))
  have hsum_le : RatQ.le
      (RatQ.sumFin m (fun i => RatQ.mul (y i) (RatQ.dotFin n (A i) w)))
      (RatQ.dotFin m y b) := by
    apply RatQ.sumFin_le_sumFin
    intro i
    exact RatQ.mul_le_mul_of_nonneg_left (hy_nn i) (hw i)
  have hzero_le : RatQ.le RatQ.zero (RatQ.dotFin m y b) :=
    RatQ.le_of_eqv_left hsum_zero hsum_le
  exact RatQ.not_le_of_lt hy_neg hzero_le

/-! ### Part 3: Certified Fourier-Motzkin Elimination over `RatQ` -/

/-- A derived linear inequality `coeffs · w ≤ rhs` backed by nonnegative dual weights `dual`. -/
structure FMRow (m k : Nat) where
  coeffs : Fin k → RatQ
  rhs : RatQ
  dual : Fin m → RatQ

/-- Invariant certifying that `r` is a nonnegative combination of original rows `(A, b)`
whose eliminated coordinates `j ≥ k` have vanished identically. -/
def FMValid {m n k : Nat} (hk : k ≤ n) (A : Fin m → Fin n → RatQ) (b : Fin m → RatQ)
    (r : FMRow m k) : Prop :=
  (∀ i : Fin m, RatQ.le RatQ.zero (r.dual i)) ∧
  (∀ j : Fin k,
    RatQ.eqv
      (RatQ.sumFin m (fun i => RatQ.mul (r.dual i) (A i ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩)))
      (r.coeffs j)) ∧
  (∀ j : Fin n, k ≤ j.val →
    RatQ.eqv (RatQ.sumFin m (fun i => RatQ.mul (r.dual i) (A i j))) RatQ.zero) ∧
  RatQ.eqv (RatQ.dotFin m r.dual b) r.rhs

/-- Constructive enumeration of all elements of `Fin m`. -/
def allFin : (m : Nat) → List (Fin m)
  | 0 => []
  | m + 1 => Fin.last m :: (allFin m).map Fin.castSucc

theorem mem_allFin : ∀ {m : Nat} (i : Fin m), i ∈ allFin m
  | 0, i => Fin.elim0 i
  | m + 1, i => by
    cases i using Fin.lastCases with
    | last => exact List.Mem.head _
    | cast j =>
      exact List.Mem.tail _ (List.mem_map.mpr ⟨j, mem_allFin j, rfl⟩)

/-- Initial FM row corresponding to original constraint `i0 : Fin m`. -/
def initRow {m n : Nat} (A : Fin m → Fin n → RatQ) (b : Fin m → RatQ) (i0 : Fin m) : FMRow m n where
  coeffs := A i0
  rhs := b i0
  dual := fun i => if i = i0 then RatQ.one else RatQ.zero

theorem initRow_valid {m n : Nat} (A : Fin m → Fin n → RatQ) (b : Fin m → RatQ) (i0 : Fin m) :
    FMValid (Nat.le_refl n) A b (initRow A b i0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    show RatQ.le RatQ.zero (if i = i0 then RatQ.one else RatQ.zero)
    if h : i = i0 then
      simp only [h, ite_true]
      exact RatQ.zero_le_one
    else
      simp only [h, ite_false]
      exact RatQ.le_refl RatQ.zero
  · intro j
    have hcongr : RatQ.eqv
        (RatQ.sumFin m (fun i => RatQ.mul (if i = i0 then RatQ.one else RatQ.zero) (A i j)))
        (RatQ.sumFin m (fun i => if i = i0 then A i j else RatQ.zero)) := by
      apply RatQ.sumFin_congr
      intro i
      if h : i = i0 then
        simp only [h, ite_true]
        exact RatQ.one_mul (A i0 j)
      else
        simp only [h, ite_false]
        exact RatQ.zero_mul (A i j)
    exact RatQ.eqv_trans hcongr (RatQ.sumFin_ite_eq i0 (fun i => A i j))
  · intro j hj
    exact absurd hj (by have := j.isLt; omega)
  · have hcongr : RatQ.eqv
        (RatQ.dotFin m (fun i => if i = i0 then RatQ.one else RatQ.zero) b)
        (RatQ.sumFin m (fun i => if i = i0 then b i else RatQ.zero)) := by
      apply RatQ.sumFin_congr
      intro i
      if h : i = i0 then
        simp only [h, ite_true]
        exact RatQ.one_mul (b i0)
      else
        simp only [h, ite_false]
        exact RatQ.zero_mul (b i)
    exact RatQ.eqv_trans hcongr (RatQ.sumFin_ite_eq i0 b)

/-- Drop the last coordinate of a row whose last coefficient is zero. -/
def dropLastRow {m k : Nat} (r : FMRow m (k + 1)) : FMRow m k where
  coeffs := fun j => r.coeffs j.castSucc
  rhs := r.rhs
  dual := r.dual

theorem dropLastRow_valid {m n k : Nat} {hk : k + 1 ≤ n}
    {A : Fin m → Fin n → RatQ} {b : Fin m → RatQ}
    {r : FMRow m (k + 1)} (hr : FMValid hk A b r)
    (hzero : RatQ.eqv (r.coeffs (Fin.last k)) RatQ.zero) :
    FMValid (Nat.le_of_succ_le hk) A b (dropLastRow r) := by
  rcases hr with ⟨hnn, hcoeff, htail, hrhs⟩
  refine ⟨hnn, ?_, ?_, hrhs⟩
  · intro j
    exact hcoeff j.castSucc
  · intro j hj
    if heq : j.val = k then
      have hj_eq : j = ⟨(Fin.last k).val, Nat.lt_of_lt_of_le (Fin.last k).isLt hk⟩ :=
        Fin.ext heq
      rw [hj_eq]
      exact RatQ.eqv_trans (hcoeff (Fin.last k)) hzero
    else
      exact htail j (by omega)

/-- Combine a positive-last-coeff row `ru` (`cu > 0`) and negative-last-coeff row `rl` (`cl < 0`)
via `(-cl) * ru + cu * rl`, eliminating the last coordinate cleanly without division. -/
def combineRow {m k : Nat} (ru rl : FMRow m (k + 1)) : FMRow m k :=
  let cu := ru.coeffs (Fin.last k)
  let pl := RatQ.neg (rl.coeffs (Fin.last k))
  { coeffs := fun j => RatQ.add (RatQ.mul pl (ru.coeffs j.castSucc))
                                (RatQ.mul cu (rl.coeffs j.castSucc))
    rhs := RatQ.add (RatQ.mul pl ru.rhs) (RatQ.mul cu rl.rhs)
    dual := fun i => RatQ.add (RatQ.mul pl (ru.dual i)) (RatQ.mul cu (rl.dual i)) }

private theorem sumFin_lincomb {m : Nat} (p q : RatQ) (f g h : Fin m → RatQ) :
    RatQ.eqv
      (RatQ.sumFin m (fun i => RatQ.mul (RatQ.add (RatQ.mul p (f i)) (RatQ.mul q (g i))) (h i)))
      (RatQ.add (RatQ.mul p (RatQ.sumFin m (fun i => RatQ.mul (f i) (h i))))
                (RatQ.mul q (RatQ.sumFin m (fun i => RatQ.mul (g i) (h i))))) := by
  have h1 : RatQ.eqv
      (RatQ.sumFin m (fun i => RatQ.mul (RatQ.add (RatQ.mul p (f i)) (RatQ.mul q (g i))) (h i)))
      (RatQ.sumFin m (fun i => RatQ.add (RatQ.mul p (RatQ.mul (f i) (h i)))
                                        (RatQ.mul q (RatQ.mul (g i) (h i))))) := by
    apply RatQ.sumFin_congr
    intro i
    exact RatQ.eqv_trans (RatQ.add_mul _ _ (h i))
      (RatQ.add_congr (RatQ.mul_assoc p (f i) (h i)) (RatQ.mul_assoc q (g i) (h i)))
  have h2 := RatQ.sumFin_add
    (fun i => RatQ.mul p (RatQ.mul (f i) (h i)))
    (fun i => RatQ.mul q (RatQ.mul (g i) (h i)))
  have h3 := RatQ.add_congr
    (RatQ.sumFin_mul_left p (fun i => RatQ.mul (f i) (h i)))
    (RatQ.sumFin_mul_left q (fun i => RatQ.mul (g i) (h i)))
  exact RatQ.eqv_trans h1 (RatQ.eqv_trans h2 h3)

theorem combineRow_valid {m n k : Nat} {hk : k + 1 ≤ n}
    {A : Fin m → Fin n → RatQ} {b : Fin m → RatQ}
    {ru rl : FMRow m (k + 1)} (hru : FMValid hk A b ru) (hrl : FMValid hk A b rl)
    (hpos : RatQ.lt RatQ.zero (ru.coeffs (Fin.last k)))
    (hneg : RatQ.lt (rl.coeffs (Fin.last k)) RatQ.zero) :
    FMValid (Nat.le_of_succ_le hk) A b (combineRow ru rl) := by
  rcases hru with ⟨hu_nn, hu_coeff, hu_tail, hu_rhs⟩
  rcases hrl with ⟨hl_nn, hl_coeff, hl_tail, hl_rhs⟩
  let cu := ru.coeffs (Fin.last k)
  let pl := RatQ.neg (rl.coeffs (Fin.last k))
  have hcu_nn : RatQ.le RatQ.zero cu := RatQ.le_of_lt hpos
  have hpl_nn : RatQ.le RatQ.zero pl := RatQ.le_of_lt (RatQ.neg_pos_of_lt_zero hneg)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    exact RatQ.le_of_eqv_left (RatQ.add_zero RatQ.zero)
      (RatQ.add_le_add (RatQ.mul_nonneg hpl_nn (hu_nn i)) (RatQ.mul_nonneg hcu_nn (hl_nn i)))
  · intro j
    have hlin := sumFin_lincomb pl cu ru.dual rl.dual
      (fun i => A i ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hk)⟩)
    exact RatQ.eqv_trans hlin
      (RatQ.add_congr
        (RatQ.mul_congr (RatQ.eqv_refl pl) (hu_coeff j.castSucc))
        (RatQ.mul_congr (RatQ.eqv_refl cu) (hl_coeff j.castSucc)))
  · intro j hj
    have hlin := sumFin_lincomb pl cu ru.dual rl.dual (fun i => A i j)
    if heq : j.val = k then
      have hj_eq : j = ⟨(Fin.last k).val, Nat.lt_of_lt_of_le (Fin.last k).isLt hk⟩ :=
        Fin.ext heq
      rw [hj_eq] at hlin ⊢
      have h1 := RatQ.add_congr
        (RatQ.mul_congr (RatQ.eqv_refl pl) (hu_coeff (Fin.last k)))
        (RatQ.mul_congr (RatQ.eqv_refl cu) (hl_coeff (Fin.last k)))
      have hcancel : RatQ.eqv
          (RatQ.add (RatQ.mul pl cu) (RatQ.mul cu (rl.coeffs (Fin.last k))))
          RatQ.zero := by
        have hm1 : RatQ.eqv (RatQ.mul pl cu) (RatQ.neg (RatQ.mul (rl.coeffs (Fin.last k)) cu)) :=
          RatQ.neg_mul (rl.coeffs (Fin.last k)) cu
        have hm2 : RatQ.eqv (RatQ.mul cu (rl.coeffs (Fin.last k)))
                            (RatQ.mul (rl.coeffs (Fin.last k)) cu) :=
          RatQ.mul_comm cu (rl.coeffs (Fin.last k))
        exact RatQ.eqv_trans (RatQ.add_congr hm1 hm2)
          (RatQ.eqv_trans (RatQ.add_comm _ _) (RatQ.add_neg_cancel _))
      exact RatQ.eqv_trans hlin (RatQ.eqv_trans h1 hcancel)
    else
      have hj' : k + 1 ≤ j.val := by omega
      have h1 := RatQ.add_congr
        (RatQ.eqv_trans (RatQ.mul_congr (RatQ.eqv_refl pl) (hu_tail j hj')) (RatQ.mul_zero pl))
        (RatQ.eqv_trans (RatQ.mul_congr (RatQ.eqv_refl cu) (hl_tail j hj')) (RatQ.mul_zero cu))
      exact RatQ.eqv_trans hlin (RatQ.eqv_trans h1 (RatQ.add_zero RatQ.zero))
  · have hlin := sumFin_lincomb pl cu ru.dual rl.dual b
    exact RatQ.eqv_trans hlin
      (RatQ.add_congr
        (RatQ.mul_congr (RatQ.eqv_refl pl) hu_rhs)
        (RatQ.mul_congr (RatQ.eqv_refl cu) hl_rhs))

/-- Collect rows with zero, positive, and negative last coefficient. -/
def zeroRows {m k : Nat} : List (FMRow m (k + 1)) → List (FMRow m k)
  | [] => []
  | r :: rs =>
    if (r.coeffs (Fin.last k)).num = 0 then
      dropLastRow r :: zeroRows rs
    else
      zeroRows rs

def posRows {m k : Nat} : List (FMRow m (k + 1)) → List (FMRow m (k + 1))
  | [] => []
  | r :: rs =>
    if 0 < (r.coeffs (Fin.last k)).num then r :: posRows rs else posRows rs

def negRows {m k : Nat} : List (FMRow m (k + 1)) → List (FMRow m (k + 1))
  | [] => []
  | r :: rs =>
    if (r.coeffs (Fin.last k)).num < 0 then r :: negRows rs else negRows rs

def combinePairs {m k : Nat} :
    List (FMRow m (k + 1)) → List (FMRow m (k + 1)) → List (FMRow m k)
  | [], _ => []
  | ru :: rus, rls => rls.map (fun rl => combineRow ru rl) ++ combinePairs rus rls

/-- One complete Fourier-Motzkin elimination step from `k + 1` to `k` variables. -/
def fmElimRows {m k : Nat} (rows : List (FMRow m (k + 1))) : List (FMRow m k) :=
  zeroRows rows ++ combinePairs (posRows rows) (negRows rows)

private theorem mem_zeroRows_of {m k : Nat} {rows : List (FMRow m (k + 1))} {r : FMRow m (k + 1)}
    (hr : r ∈ rows) (h0 : (r.coeffs (Fin.last k)).num = 0) :
    dropLastRow r ∈ zeroRows rows := by
  induction rows with
  | nil => cases hr
  | cons x xs ih =>
    unfold zeroRows
    cases hr with
    | head =>
      simp only [h0, ite_true]
      exact List.Mem.head _
    | tail _ hmem =>
      split
      · exact List.Mem.tail _ (ih hmem)
      · exact ih hmem

private theorem zeroRows_spec {m k : Nat} {rows : List (FMRow m (k + 1))} {r' : FMRow m k}
    (hr' : r' ∈ zeroRows rows) :
    ∃ r ∈ rows, (r.coeffs (Fin.last k)).num = 0 ∧ r' = dropLastRow r := by
  induction rows with
  | nil => simp [zeroRows] at hr'
  | cons x xs ih =>
    unfold zeroRows at hr'
    split at hr'
    · rename_i h0
      cases hr' with
      | head => exact ⟨x, List.Mem.head _, h0, rfl⟩
      | tail _ hmem =>
        rcases ih hmem with ⟨r, hr, h0r, heq⟩
        exact ⟨r, List.Mem.tail _ hr, h0r, heq⟩
    · rcases ih hr' with ⟨r, hr, h0r, heq⟩
      exact ⟨r, List.Mem.tail _ hr, h0r, heq⟩

private theorem mem_posRows_iff {m k : Nat} {rows : List (FMRow m (k + 1))} {r : FMRow m (k + 1)} :
    r ∈ posRows rows ↔ r ∈ rows ∧ 0 < (r.coeffs (Fin.last k)).num := by
  induction rows with
  | nil => simp [posRows]
  | cons x xs ih =>
    unfold posRows
    split
    · rename_i hpos
      constructor
      · intro h
        cases h with
        | head => exact ⟨List.Mem.head _, hpos⟩
        | tail _ hmem =>
          rcases ih.mp hmem with ⟨hm, hp⟩
          exact ⟨List.Mem.tail _ hm, hp⟩
      · rintro ⟨h, hp⟩
        cases h with
        | head => exact List.Mem.head _
        | tail _ hmem => exact List.Mem.tail _ (ih.mpr ⟨hmem, hp⟩)
    · rename_i hnpos
      constructor
      · intro h
        rcases ih.mp h with ⟨hm, hp⟩
        exact ⟨List.Mem.tail _ hm, hp⟩
      · rintro ⟨h, hp⟩
        cases h with
        | head => exact absurd hp hnpos
        | tail _ hmem => exact ih.mpr ⟨hmem, hp⟩

private theorem mem_negRows_iff {m k : Nat} {rows : List (FMRow m (k + 1))} {r : FMRow m (k + 1)} :
    r ∈ negRows rows ↔ r ∈ rows ∧ (r.coeffs (Fin.last k)).num < 0 := by
  induction rows with
  | nil => simp [negRows]
  | cons x xs ih =>
    unfold negRows
    split
    · rename_i hneg
      constructor
      · intro h
        cases h with
        | head => exact ⟨List.Mem.head _, hneg⟩
        | tail _ hmem =>
          rcases ih.mp hmem with ⟨hm, hn⟩
          exact ⟨List.Mem.tail _ hm, hn⟩
      · rintro ⟨h, hn⟩
        cases h with
        | head => exact List.Mem.head _
        | tail _ hmem => exact List.Mem.tail _ (ih.mpr ⟨hmem, hn⟩)
    · rename_i hnneg
      constructor
      · intro h
        rcases ih.mp h with ⟨hm, hn⟩
        exact ⟨List.Mem.tail _ hm, hn⟩
      · rintro ⟨h, hn⟩
        cases h with
        | head => exact absurd hn hnneg
        | tail _ hmem => exact ih.mpr ⟨hmem, hn⟩

private theorem mem_combinePairs_of {m k : Nat} {rus rls : List (FMRow m (k + 1))}
    {ru rl : FMRow m (k + 1)} (hru : ru ∈ rus) (hrl : rl ∈ rls) :
    combineRow ru rl ∈ combinePairs rus rls := by
  induction rus with
  | nil => cases hru
  | cons x xs ih =>
    unfold combinePairs
    cases hru with
    | head =>
      exact List.mem_append_left _ (List.mem_map.mpr ⟨rl, hrl, rfl⟩)
    | tail _ hmem =>
      exact List.mem_append_right _ (ih hmem)

private theorem combinePairs_spec {m k : Nat} {rus rls : List (FMRow m (k + 1))} {r' : FMRow m k}
    (hr' : r' ∈ combinePairs rus rls) :
    ∃ ru ∈ rus, ∃ rl ∈ rls, r' = combineRow ru rl := by
  induction rus with
  | nil => simp [combinePairs] at hr'
  | cons x xs ih =>
    unfold combinePairs at hr'
    cases List.mem_append.mp hr' with
    | inl hleft =>
      rcases List.mem_map.mp hleft with ⟨rl, hrl, heq⟩
      exact ⟨x, List.Mem.head _, rl, hrl, heq.symm⟩
    | inr hright =>
      rcases ih hright with ⟨ru, hru, rl, hrl, heq⟩
      exact ⟨ru, List.Mem.tail _ hru, rl, hrl, heq⟩

theorem fmElimRows_valid {m n k : Nat} {hk : k + 1 ≤ n}
    {A : Fin m → Fin n → RatQ} {b : Fin m → RatQ}
    {rows : List (FMRow m (k + 1))} (hrows : ∀ r ∈ rows, FMValid hk A b r) :
    ∀ r' ∈ fmElimRows rows, FMValid (Nat.le_of_succ_le hk) A b r' := by
  intro r' hr'
  cases List.mem_append.mp hr' with
  | inl hz =>
    rcases zeroRows_spec hz with ⟨r, hr, h0, rfl⟩
    exact dropLastRow_valid (hrows r hr) ((RatQ.eqv_zero_iff_num_zero _).mpr h0)
  | inr hc =>
    rcases combinePairs_spec hc with ⟨ru, hru_p, rl, hrl_n, rfl⟩
    rcases mem_posRows_iff.mp hru_p with ⟨hru, hpos⟩
    rcases mem_negRows_iff.mp hrl_n with ⟨hrl, hneg⟩
    exact combineRow_valid (hrows ru hru) (hrows rl hrl)
      ((RatQ.pos_iff_num_pos _).mpr hpos)
      ((RatQ.neg_iff_num_neg _).mpr hneg)

/-! ### Part 4: Lifting a `k`-variable solution to `k + 1` variables -/

private def rowRem {m k : Nat} (w0 : Fin k → RatQ) (r : FMRow m (k + 1)) : RatQ :=
  RatQ.sub r.rhs (RatQ.dotFin k (fun j => r.coeffs j.castSucc) w0)

private def upperBound {m k : Nat} (w0 : Fin k → RatQ) (ru : FMRow m (k + 1)) : RatQ :=
  RatQ.div (rowRem w0 ru) (ru.coeffs (Fin.last k))

private def lowerBound {m k : Nat} (w0 : Fin k → RatQ) (rl : FMRow m (k + 1)) : RatQ :=
  RatQ.div (RatQ.neg (rowRem w0 rl)) (RatQ.neg (rl.coeffs (Fin.last k)))

/-- Key Fourier-Motzkin lifting inequality: if `combineRow ru rl` holds at `w0`,
then `lowerBound w0 rl ≤ upperBound w0 ru`. -/
private theorem lower_le_upper_of_combine {m k : Nat} (w0 : Fin k → RatQ)
    (ru rl : FMRow m (k + 1))
    (hpos : RatQ.lt RatQ.zero (ru.coeffs (Fin.last k)))
    (hneg : RatQ.lt (rl.coeffs (Fin.last k)) RatQ.zero)
    (hcomb : RatQ.le (RatQ.dotFin k (combineRow ru rl).coeffs w0) (combineRow ru rl).rhs) :
    RatQ.le (lowerBound w0 rl) (upperBound w0 ru) := by
  let cu := ru.coeffs (Fin.last k)
  let pl := RatQ.neg (rl.coeffs (Fin.last k))
  let su := RatQ.dotFin k (fun j => ru.coeffs j.castSucc) w0
  let sl := RatQ.dotFin k (fun j => rl.coeffs j.castSucc) w0
  have hpl_pos : RatQ.lt RatQ.zero pl := RatQ.neg_pos_of_lt_zero hneg
  have hcu_ne : ¬ RatQ.eqv cu RatQ.zero := RatQ.ne_zero_of_pos hpos
  have hpl_ne : ¬ RatQ.eqv pl RatQ.zero := RatQ.ne_zero_of_pos hpl_pos
  have hprod_pos : RatQ.lt RatQ.zero (RatQ.mul pl cu) := RatQ.mul_pos hpl_pos hpos
  apply RatQ.le_of_mul_le_mul_right hprod_pos
  -- LHS: lowerBound * (pl * cu) = (neg (rl.rhs - sl)) * cu = cu * sl - cu * rl.rhs
  have hlhs1 : RatQ.eqv
      (RatQ.mul (lowerBound w0 rl) (RatQ.mul pl cu))
      (RatQ.mul (RatQ.neg (rowRem w0 rl)) cu) :=
    RatQ.eqv_trans (RatQ.eqv_symm (RatQ.mul_assoc _ pl cu))
      (RatQ.mul_congr (RatQ.div_mul_cancel hpl_ne) (RatQ.eqv_refl cu))
  have hlhs2 : RatQ.eqv
      (RatQ.mul (RatQ.neg (rowRem w0 rl)) cu)
      (RatQ.sub (RatQ.mul cu sl) (RatQ.mul cu rl.rhs)) := by
    have hneg_rem : RatQ.eqv (RatQ.neg (rowRem w0 rl)) (RatQ.sub sl rl.rhs) := by
      unfold rowRem RatQ.sub
      exact RatQ.eqv_trans (RatQ.neg_add rl.rhs (RatQ.neg sl))
        (RatQ.eqv_trans (RatQ.add_congr (RatQ.eqv_refl _) (RatQ.neg_neg sl))
          (RatQ.add_comm _ _))
    exact RatQ.eqv_trans (RatQ.mul_congr hneg_rem (RatQ.eqv_refl cu))
      (RatQ.eqv_trans (RatQ.mul_comm _ cu) (RatQ.mul_sub cu sl rl.rhs))
  have hlhs := RatQ.eqv_trans hlhs1 hlhs2
  -- RHS: upperBound * (pl * cu) = rem_u * pl = pl * ru.rhs - pl * su
  have hrhs1 : RatQ.eqv
      (RatQ.mul (upperBound w0 ru) (RatQ.mul pl cu))
      (RatQ.mul (rowRem w0 ru) pl) :=
    RatQ.eqv_trans (RatQ.mul_congr (RatQ.eqv_refl _) (RatQ.mul_comm pl cu))
      (RatQ.eqv_trans (RatQ.eqv_symm (RatQ.mul_assoc _ cu pl))
        (RatQ.mul_congr (RatQ.div_mul_cancel hcu_ne) (RatQ.eqv_refl pl)))
  have hrhs2 : RatQ.eqv
      (RatQ.mul (rowRem w0 ru) pl)
      (RatQ.sub (RatQ.mul pl ru.rhs) (RatQ.mul pl su)) :=
    RatQ.eqv_trans (RatQ.mul_comm _ pl) (RatQ.mul_sub pl ru.rhs su)
  have hrhs := RatQ.eqv_trans hrhs1 hrhs2
  -- Expand dotFin k (combineRow ru rl).coeffs w0 = pl * su + cu * sl
  have hdot_eqv : RatQ.eqv
      (RatQ.dotFin k (combineRow ru rl).coeffs w0)
      (RatQ.add (RatQ.mul pl su) (RatQ.mul cu sl)) := by
    have h1 : RatQ.eqv
        (RatQ.dotFin k (combineRow ru rl).coeffs w0)
        (RatQ.sumFin k (fun j => RatQ.add (RatQ.mul pl (RatQ.mul (ru.coeffs j.castSucc) (w0 j)))
                                          (RatQ.mul cu (RatQ.mul (rl.coeffs j.castSucc) (w0 j))))) := by
      apply RatQ.sumFin_congr
      intro j
      exact RatQ.eqv_trans (RatQ.add_mul _ _ (w0 j))
        (RatQ.add_congr (RatQ.mul_assoc pl _ _) (RatQ.mul_assoc cu _ _))
    have h2 := RatQ.sumFin_add
      (fun j => RatQ.mul pl (RatQ.mul (ru.coeffs j.castSucc) (w0 j)))
      (fun j => RatQ.mul cu (RatQ.mul (rl.coeffs j.castSucc) (w0 j)))
    have h3 := RatQ.add_congr
      (RatQ.sumFin_mul_left pl (fun j => RatQ.mul (ru.coeffs j.castSucc) (w0 j)))
      (RatQ.sumFin_mul_left cu (fun j => RatQ.mul (rl.coeffs j.castSucc) (w0 j)))
    exact RatQ.eqv_trans h1 (RatQ.eqv_trans h2 h3)
  have hcomb' : RatQ.le
      (RatQ.add (RatQ.mul pl su) (RatQ.mul cu sl))
      (RatQ.add (RatQ.mul pl ru.rhs) (RatQ.mul cu rl.rhs)) :=
    RatQ.le_of_eqv_left hdot_eqv hcomb
  -- Rearrange: pl*su + cu*sl ≤ pl*ru.rhs + cu*rl.rhs  →  cu*sl - cu*rl.rhs ≤ pl*ru.rhs - pl*su
  have hstep1 := RatQ.add_le_add_right (RatQ.neg (RatQ.mul cu rl.rhs)) hcomb'
  have hstep2 := RatQ.add_le_add_left (RatQ.neg (RatQ.mul pl su)) hstep1
  have hrearrL : RatQ.eqv
      (RatQ.add (RatQ.neg (RatQ.mul pl su))
        (RatQ.add (RatQ.add (RatQ.mul pl su) (RatQ.mul cu sl)) (RatQ.neg (RatQ.mul cu rl.rhs))))
      (RatQ.sub (RatQ.mul cu sl) (RatQ.mul cu rl.rhs)) := by
    let A1 := RatQ.mul pl su
    let B1 := RatQ.mul cu sl
    let C1 := RatQ.neg (RatQ.mul cu rl.rhs)
    have e1 : RatQ.eqv (RatQ.add (RatQ.neg A1) (RatQ.add (RatQ.add A1 B1) C1))
        (RatQ.add (RatQ.add (RatQ.neg A1) (RatQ.add A1 B1)) C1) :=
      RatQ.eqv_symm (RatQ.add_assoc (RatQ.neg A1) (RatQ.add A1 B1) C1)
    have e2 : RatQ.eqv (RatQ.add (RatQ.neg A1) (RatQ.add A1 B1)) B1 :=
      RatQ.eqv_trans (RatQ.eqv_symm (RatQ.add_assoc (RatQ.neg A1) A1 B1))
        (RatQ.eqv_trans (RatQ.add_congr
          (RatQ.eqv_trans (RatQ.add_comm (RatQ.neg A1) A1) (RatQ.add_neg_cancel A1))
          (RatQ.eqv_refl B1)) (RatQ.zero_add B1))
    exact RatQ.eqv_trans e1 (RatQ.add_congr e2 (RatQ.eqv_refl C1))
  have hrearrR : RatQ.eqv
      (RatQ.add (RatQ.neg (RatQ.mul pl su))
        (RatQ.add (RatQ.add (RatQ.mul pl ru.rhs) (RatQ.mul cu rl.rhs))
                  (RatQ.neg (RatQ.mul cu rl.rhs))))
      (RatQ.sub (RatQ.mul pl ru.rhs) (RatQ.mul pl su)) := by
    have e1 := RatQ.add_sub_cancel (RatQ.mul pl ru.rhs) (RatQ.mul cu rl.rhs)
    exact RatQ.eqv_trans (RatQ.add_congr (RatQ.eqv_refl _) e1) (RatQ.add_comm _ _)
  have hfinal : RatQ.le
      (RatQ.sub (RatQ.mul cu sl) (RatQ.mul cu rl.rhs))
      (RatQ.sub (RatQ.mul pl ru.rhs) (RatQ.mul pl su)) :=
    RatQ.le_of_eqv_right hrearrR (RatQ.le_of_eqv_left hrearrL hstep2)
  exact RatQ.le_of_eqv_right (RatQ.eqv_symm hrhs) (RatQ.le_of_eqv_left (RatQ.eqv_symm hlhs) hfinal)

/-- Constructive coordinate lifting from `k` to `k + 1` variables. -/
private theorem lift_solution {m k : Nat} (rows : List (FMRow m (k + 1))) (w0 : Fin k → RatQ)
    (hw0 : ∀ r' ∈ fmElimRows rows, RatQ.le (RatQ.dotFin k r'.coeffs w0) r'.rhs) :
    ∃ w : Fin (k + 1) → RatQ, ∀ r ∈ rows, RatQ.le (RatQ.dotFin (k + 1) r.coeffs w) r.rhs := by
  let lowers := (negRows rows).map (lowerBound w0)
  let uppers := (posRows rows).map (upperBound w0)
  let t : RatQ :=
    match lowers with
    | l :: ls => RatQ.maxOf l ls
    | [] =>
      match uppers with
      | u :: us => RatQ.minOf u us
      | [] => RatQ.zero
  have ht_lowers : ∀ l ∈ lowers, RatQ.le l t := by
    intro l hl
    cases hlow : lowers with
    | nil => rw [hlow] at hl; cases hl
    | cons l0 ls =>
      have ht_eq : t = RatQ.maxOf l0 ls := by dsimp [t]; rw [hlow]
      rw [ht_eq]
      rw [hlow] at hl
      cases hl with
      | head => exact RatQ.le_maxOf_head l ls
      | tail _ hmem => exact RatQ.le_maxOf_mem hmem
  have ht_uppers : ∀ u ∈ uppers, RatQ.le t u := by
    intro u hu
    have hall : ∀ l ∈ lowers, RatQ.le l u := by
      intro l hl
      rcases List.mem_map.mp hl with ⟨rl, hrl_n, rfl⟩
      rcases List.mem_map.mp hu with ⟨ru, hru_p, rfl⟩
      have hcomb_mem : combineRow ru rl ∈ fmElimRows rows :=
        List.mem_append_right _ (mem_combinePairs_of hru_p hrl_n)
      have hpos := (RatQ.pos_iff_num_pos _).mpr (mem_posRows_iff.mp hru_p).2
      have hneg := (RatQ.neg_iff_num_neg _).mpr (mem_negRows_iff.mp hrl_n).2
      exact lower_le_upper_of_combine w0 ru rl hpos hneg (hw0 _ hcomb_mem)
    cases hlow : lowers with
    | cons l0 ls =>
      have ht_eq : t = RatQ.maxOf l0 ls := by dsimp [t]; rw [hlow]
      rw [ht_eq]
      exact RatQ.maxOf_le
        (hall l0 (by rw [hlow]; exact List.Mem.head _))
        (fun z hz => hall z (by rw [hlow]; exact List.Mem.tail _ hz))
    | nil =>
      cases hup : uppers with
      | nil => rw [hup] at hu; cases hu
      | cons u0 us =>
        have ht_eq : t = RatQ.minOf u0 us := by dsimp [t]; rw [hlow, hup]
        rw [ht_eq]
        rw [hup] at hu
        cases hu with
        | head => exact RatQ.minOf_le_head u us
        | tail _ hmem => exact RatQ.minOf_le_mem hmem
  let w : Fin (k + 1) → RatQ := RatQ.finSnoc w0 t
  refine ⟨w, ?_⟩
  intro r hr
  have hdot : RatQ.dotFin (k + 1) r.coeffs w =
      RatQ.add (RatQ.dotFin k (fun j => r.coeffs j.castSucc) w0)
               (RatQ.mul (r.coeffs (Fin.last k)) t) := by
    simp only [RatQ.dotFin, RatQ.sumFin_succ, w, RatQ.finSnoc_last, RatQ.finSnoc_castSucc]
  rw [hdot]
  let s := RatQ.dotFin k (fun j => r.coeffs j.castSucc) w0
  let c := r.coeffs (Fin.last k)
  if hc0 : c.num = 0 then
    have hmem : dropLastRow r ∈ fmElimRows rows :=
      List.mem_append_left _ (mem_zeroRows_of hr hc0)
    have hle : RatQ.le s r.rhs := hw0 (dropLastRow r) hmem
    have hct : RatQ.eqv (RatQ.mul c t) RatQ.zero :=
      RatQ.eqv_trans (RatQ.mul_congr ((RatQ.eqv_zero_iff_num_zero c).mpr hc0) (RatQ.eqv_refl t))
        (RatQ.zero_mul t)
    exact RatQ.le_of_eqv_left (RatQ.eqv_symm (RatQ.eqv_trans (RatQ.add_congr (RatQ.eqv_refl s) hct) (RatQ.add_zero s))) hle
  else if hcpos : 0 < c.num then
    have hru_p : r ∈ posRows rows := mem_posRows_iff.mpr ⟨hr, hcpos⟩
    have hu_mem : upperBound w0 r ∈ uppers := List.mem_map.mpr ⟨r, hru_p, rfl⟩
    have ht_le : RatQ.le t (upperBound w0 r) := ht_uppers _ hu_mem
    have hc_gt : RatQ.lt RatQ.zero c := (RatQ.pos_iff_num_pos c).mpr hcpos
    have hmul_le : RatQ.le (RatQ.mul t c) (rowRem w0 r) :=
      (RatQ.le_div_iff_of_pos hc_gt).mp ht_le
    have hct_le : RatQ.le (RatQ.mul c t) (RatQ.sub r.rhs s) :=
      RatQ.le_of_eqv_left (RatQ.mul_comm t c) hmul_le
    have hadd := RatQ.add_le_add_left s hct_le
    have hrhs_eqv : RatQ.eqv (RatQ.add s (RatQ.sub r.rhs s)) r.rhs :=
      RatQ.eqv_trans (RatQ.add_comm s (RatQ.sub r.rhs s)) (RatQ.sub_add_cancel r.rhs s)
    exact RatQ.le_of_eqv_right hrhs_eqv hadd
  else
    have hcneg : c.num < 0 := by omega
    have hrl_n : r ∈ negRows rows := mem_negRows_iff.mpr ⟨hr, hcneg⟩
    have hl_mem : lowerBound w0 r ∈ lowers := List.mem_map.mpr ⟨r, hrl_n, rfl⟩
    have hl_le : RatQ.le (lowerBound w0 r) t := ht_lowers _ hl_mem
    have hpl_gt : RatQ.lt RatQ.zero (RatQ.neg c) :=
      RatQ.neg_pos_of_lt_zero ((RatQ.neg_iff_num_neg c).mpr hcneg)
    have hneg_le : RatQ.le (RatQ.neg (rowRem w0 r)) (RatQ.mul t (RatQ.neg c)) :=
      (RatQ.div_le_iff_of_pos hpl_gt).mp hl_le
    -- -(r.rhs - s) ≤ t * (-c) = -(c * t)  →  c * t ≤ r.rhs - s
    have h1 : RatQ.le (RatQ.neg (RatQ.sub r.rhs s)) (RatQ.neg (RatQ.mul c t)) :=
      RatQ.le_of_eqv_right
        (RatQ.eqv_trans (RatQ.mul_neg t c) (RatQ.neg_congr (RatQ.mul_comm t c)))
        hneg_le
    have h2 := RatQ.add_le_add_right (RatQ.add (RatQ.sub r.rhs s) (RatQ.mul c t)) h1
    have hl_eqv : RatQ.eqv
        (RatQ.add (RatQ.neg (RatQ.sub r.rhs s)) (RatQ.add (RatQ.sub r.rhs s) (RatQ.mul c t)))
        (RatQ.mul c t) :=
      RatQ.eqv_trans (RatQ.eqv_symm (RatQ.add_assoc _ _ _))
        (RatQ.eqv_trans (RatQ.add_congr
          (RatQ.eqv_trans (RatQ.add_comm _ _) (RatQ.add_neg_cancel _))
          (RatQ.eqv_refl _)) (RatQ.zero_add _))
    have hr_eqv : RatQ.eqv
        (RatQ.add (RatQ.neg (RatQ.mul c t)) (RatQ.add (RatQ.sub r.rhs s) (RatQ.mul c t)))
        (RatQ.sub r.rhs s) :=
      RatQ.eqv_trans (RatQ.add_congr (RatQ.eqv_refl _) (RatQ.add_comm _ _))
        (RatQ.eqv_trans (RatQ.eqv_symm (RatQ.add_assoc _ _ _))
          (RatQ.eqv_trans (RatQ.add_congr
            (RatQ.eqv_trans (RatQ.add_comm _ _) (RatQ.add_neg_cancel _))
            (RatQ.eqv_refl _)) (RatQ.zero_add _)))
    have hct_le : RatQ.le (RatQ.mul c t) (RatQ.sub r.rhs s) :=
      RatQ.le_of_eqv_right hr_eqv (RatQ.le_of_eqv_left hl_eqv h2)
    have hadd := RatQ.add_le_add_left s hct_le
    have hrhs_eqv : RatQ.eqv (RatQ.add s (RatQ.sub r.rhs s)) r.rhs :=
      RatQ.eqv_trans (RatQ.add_comm s (RatQ.sub r.rhs s)) (RatQ.sub_add_cancel r.rhs s)
    exact RatQ.le_of_eqv_right hrhs_eqv hadd

/-- Find a row with negative right-hand side (`rhs < 0`) in a `0`-variable FM system. -/
private def findNegRow {m : Nat} : List (FMRow m 0) → Option (FMRow m 0)
  | [] => none
  | r :: rs => if r.rhs.num < 0 then some r else findNegRow rs

private theorem findNegRow_some {m : Nat} {rows : List (FMRow m 0)} {r : FMRow m 0}
    (h : findNegRow rows = some r) : r ∈ rows ∧ RatQ.lt r.rhs RatQ.zero := by
  induction rows with
  | nil => simp [findNegRow] at h
  | cons x xs ih =>
    unfold findNegRow at h
    split at h
    · rename_i hneg
      injection h with hEq
      subst hEq
      exact ⟨List.Mem.head _, (RatQ.neg_iff_num_neg x.rhs).mpr hneg⟩
    · rcases ih h with ⟨hmem, hlt⟩
      exact ⟨List.Mem.tail _ hmem, hlt⟩

private theorem findNegRow_none {m : Nat} {rows : List (FMRow m 0)}
    (h : findNegRow rows = none) : ∀ r ∈ rows, RatQ.le RatQ.zero r.rhs := by
  induction rows with
  | nil => intro r hr; cases hr
  | cons x xs ih =>
    unfold findNegRow at h
    split at h
    · cases h
    · rename_i hnneg
      intro r hr
      cases hr with
      | head => exact (RatQ.nonneg_iff_num_nonneg x.rhs).mpr (by omega)
      | tail _ hmem => exact ih h r hmem

/-- Recursive certified Fourier-Motzkin solver over `k` remaining variables. -/
private theorem fm_solve {m n : Nat} (A : Fin m → Fin n → RatQ) (b : Fin m → RatQ) :
    ∀ (k : Nat) (hk : k ≤ n) (rows : List (FMRow m k)),
      (∀ r ∈ rows, FMValid hk A b r) →
      (∃ w : Fin k → RatQ, ∀ r ∈ rows, RatQ.le (RatQ.dotFin k r.coeffs w) r.rhs) ∨
      FarkasDual A b
  | 0, hk, rows, hvalid => by
    cases hfind : findNegRow rows with
    | some r =>
      right
      rcases findNegRow_some hfind with ⟨hmem, hlt⟩
      rcases hvalid r hmem with ⟨hnn, _, htail, hrhs⟩
      exact ⟨r.dual, hnn, fun j => htail j (Nat.zero_le _),
             RatQ.lt_of_eqv_left (RatQ.eqv_symm hrhs) hlt⟩
    | none =>
      left
      refine ⟨Fin.elim0, ?_⟩
      intro r hr
      exact findNegRow_none hfind r hr
  | k + 1, hk, rows, hvalid => by
    have ih := fm_solve A b k (Nat.le_of_succ_le hk) (fmElimRows rows) (fmElimRows_valid hvalid)
    cases ih with
    | inr hdual => exact Or.inr hdual
    | inl hsol =>
      rcases hsol with ⟨w0, hw0⟩
      exact Or.inl (lift_solution rows w0 hw0)

/-- **Strong Constructive Rational Farkas Dichotomy** (`0` `Classical.choice`, `0` `sorry`):
For any `m × n` rational system `A w ≤ b`, either a rational solution `w` exists or a
nonnegative dual certificate `y ≥ 0` with `A^T y = 0` and `y · b < 0` exists. -/
theorem farkas_strong_dichotomy {m n : Nat} (A : Fin m → Fin n → RatQ) (b : Fin m → RatQ) :
    FarkasPrimal A b ∨ FarkasDual A b := by
  let rows := (allFin m).map (initRow A b)
  have hvalid : ∀ r ∈ rows, FMValid (Nat.le_refl n) A b r := by
    intro r hr
    rcases List.mem_map.mp hr with ⟨i, _, rfl⟩
    exact initRow_valid A b i
  cases fm_solve A b n (Nat.le_refl n) rows hvalid with
  | inr hdual => exact Or.inr hdual
  | inl hsol =>
    left
    rcases hsol with ⟨w, hw⟩
    refine ⟨w, ?_⟩
    intro i
    exact hw (initRow A b i) (List.mem_map.mpr ⟨i, mem_allFin i, rfl⟩)

/-- Exact logical equivalence form of Farkas' Lemma. -/
theorem farkas_iff_not_dual {m n : Nat} (A : Fin m → Fin n → RatQ) (b : Fin m → RatQ) :
    FarkasPrimal A b ↔ ¬ FarkasDual A b := by
  constructor
  · exact farkas_weak_duality
  · intro hnd
    cases farkas_strong_dichotomy A b with
    | inl hP => exact hP
    | inr hD => exact absurd hD hnd

/-! ### Part 5: Conic Nonnegative Farkas Duality (`w ≥ 0, M w ≤ 0 ⟹ 0 ≤ c · w`) -/

/-- A nonnegative separating functional violating `0 ≤ c · w` while satisfying `M w ≤ 0`. -/
def ConicSeparator {m n : Nat} (M : Fin m → Fin n → RatQ) (c : Fin n → RatQ) : Prop :=
  ∃ w : Fin n → RatQ,
    (∀ j : Fin n, RatQ.le RatQ.zero (w j)) ∧
    (∀ k : Fin m, RatQ.le (RatQ.dotFin n (M k) w) RatQ.zero) ∧
    RatQ.lt (RatQ.dotFin n c w) RatQ.zero

/-- A nonnegative dual combination `t ≥ 0` certifying `∀ j, 0 ≤ (M^T t)_j + c_j`. -/
def ConicCertificate {m n : Nat} (M : Fin m → Fin n → RatQ) (c : Fin n → RatQ) : Prop :=
  ∃ t : Fin m → RatQ,
    (∀ k : Fin m, RatQ.le RatQ.zero (t k)) ∧
    (∀ j : Fin n,
      RatQ.le RatQ.zero
        (RatQ.add (RatQ.sumFin m (fun k => RatQ.mul (t k) (M k j))) (c j)))

/-- Weak conic duality: a nonnegative certificate rules out every separating functional. -/
theorem conic_farkas_weak_duality {m n : Nat}
    {M : Fin m → Fin n → RatQ} {c : Fin n → RatQ}
    (hSep : ConicSeparator M c) (hCert : ConicCertificate M c) : False := by
  rcases hSep with ⟨w, hw_nn, hw_M, hw_neg⟩
  rcases hCert with ⟨t, ht_nn, ht_ge⟩
  have h1 : RatQ.le RatQ.zero
      (RatQ.sumFin n (fun j =>
        RatQ.mul (RatQ.add (RatQ.sumFin m (fun k => RatQ.mul (t k) (M k j))) (c j)) (w j))) := by
    apply RatQ.sumFin_nonneg
    intro j
    exact RatQ.mul_nonneg (ht_ge j) (hw_nn j)
  have hsplit : RatQ.eqv
      (RatQ.sumFin n (fun j =>
        RatQ.mul (RatQ.add (RatQ.sumFin m (fun k => RatQ.mul (t k) (M k j))) (c j)) (w j)))
      (RatQ.add
        (RatQ.sumFin m (fun k => RatQ.mul (t k) (RatQ.dotFin n (M k) w)))
        (RatQ.dotFin n c w)) := by
    have ha : RatQ.eqv
        (RatQ.sumFin n (fun j =>
          RatQ.mul (RatQ.add (RatQ.sumFin m (fun k => RatQ.mul (t k) (M k j))) (c j)) (w j)))
        (RatQ.sumFin n (fun j =>
          RatQ.add (RatQ.mul (RatQ.sumFin m (fun k => RatQ.mul (t k) (M k j))) (w j))
                   (RatQ.mul (c j) (w j)))) := by
      apply RatQ.sumFin_congr
      intro j
      exact RatQ.add_mul _ _ (w j)
    have hb := RatQ.sumFin_add
      (fun j => RatQ.mul (RatQ.sumFin m (fun k => RatQ.mul (t k) (M k j))) (w j))
      (fun j => RatQ.mul (c j) (w j))
    have hc := RatQ.add_congr (RatQ.eqv_symm (sumFin_dot_transpose M t w)) (RatQ.eqv_refl (RatQ.dotFin n c w))
    exact RatQ.eqv_trans ha (RatQ.eqv_trans hb hc)
  have hMt_le : RatQ.le
      (RatQ.sumFin m (fun k => RatQ.mul (t k) (RatQ.dotFin n (M k) w)))
      RatQ.zero := by
    have h0 : RatQ.eqv (RatQ.sumFin m (fun _ => RatQ.zero)) RatQ.zero :=
      RatQ.sumFin_zero_fn (fun _ => RatQ.eqv_refl RatQ.zero)
    apply RatQ.le_of_eqv_right h0
    apply RatQ.sumFin_le_sumFin
    intro k
    exact RatQ.le_of_eqv_right (RatQ.mul_zero (t k))
      (RatQ.mul_le_mul_of_nonneg_left (ht_nn k) (hw_M k))
  have hsum_lt : RatQ.lt
      (RatQ.add (RatQ.sumFin m (fun k => RatQ.mul (t k) (RatQ.dotFin n (M k) w)))
                (RatQ.dotFin n c w))
      RatQ.zero := by
    have hle1 : RatQ.le
        (RatQ.add (RatQ.sumFin m (fun k => RatQ.mul (t k) (RatQ.dotFin n (M k) w)))
                  (RatQ.dotFin n c w))
        (RatQ.add RatQ.zero (RatQ.dotFin n c w)) :=
      RatQ.add_le_add_right _ hMt_le
    exact RatQ.lt_of_le_of_lt (RatQ.le_of_eqv_right (RatQ.zero_add _) hle1) hw_neg
  have h0_le_sum : RatQ.le RatQ.zero
      (RatQ.add (RatQ.sumFin m (fun k => RatQ.mul (t k) (RatQ.dotFin n (M k) w)))
                (RatQ.dotFin n c w)) :=
    RatQ.le_of_eqv_right hsplit h1
  exact RatQ.not_le_of_lt hsum_lt h0_le_sum

/-- Helper: split `sumFin (p + q) f` into `sumFin p` plus `sumFin q`. -/
theorem sumFin_add_split : ∀ {p q : Nat} (f : Fin (p + q) → RatQ),
    RatQ.eqv (RatQ.sumFin (p + q) f)
      (RatQ.add
        (RatQ.sumFin p (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right p q)⟩))
        (RatQ.sumFin q (fun j => f ⟨p + j.val, Nat.add_lt_add_left j.isLt p⟩)))
  | p, 0, f => RatQ.eqv_symm (RatQ.add_zero _)
  | p, q + 1, f => by
    have ih := sumFin_add_split (p := p) (q := q)
      (fun i : Fin (p + q) => f i.castSucc)
    have h1 := RatQ.add_congr ih (RatQ.eqv_refl (f (Fin.last (p + q))))
    exact RatQ.eqv_trans h1 (RatQ.add_assoc _ _ _)

/-- **Strong Constructive Conic Farkas Dichotomy**:
Either there is a separating functional `w ≥ 0` with `M w ≤ 0` and `c · w < 0`,
or there is a nonnegative dual certificate `t ≥ 0` with `(M^T t)_j + c_j ≥ 0` for all `j`. -/
theorem conic_farkas_dichotomy {m n : Nat} (M : Fin m → Fin n → RatQ) (c : Fin n → RatQ) :
    ConicSeparator M c ∨ ConicCertificate M c := by
  -- Build stacked `(m + n + 1) × n` system:
  --   rows `0 .. m-1`     : `M k · w ≤ 0`
  --   rows `m .. m+n-1`   : `-e_j · w ≤ 0` (i.e. `0 ≤ w j`)
  --   row  `m + n`        : `c · w ≤ -1`
  let A : Fin (m + n + 1) → Fin n → RatQ := fun idx j =>
    if h1 : idx.val < m then
      M ⟨idx.val, h1⟩ j
    else if h2 : idx.val < m + n then
      if j.val = idx.val - m then RatQ.neg RatQ.one else RatQ.zero
    else
      c j
  let b : Fin (m + n + 1) → RatQ := fun idx =>
    if idx.val < m + n then RatQ.zero else RatQ.neg RatQ.one
  cases farkas_strong_dichotomy A b with
  | inl hP =>
    left
    rcases hP with ⟨w, hw⟩
    refine ⟨w, ?_, ?_, ?_⟩
    · intro j
      let idx : Fin (m + n + 1) := ⟨m + j.val, by omega⟩
      have hrow := hw idx
      have hA : RatQ.eqv (RatQ.dotFin n (A idx) w) (RatQ.neg (w j)) := by
        have hc : RatQ.eqv
            (RatQ.dotFin n (A idx) w)
            (RatQ.sumFin n (fun j' => if j' = j then RatQ.neg (w j') else RatQ.zero)) := by
          apply RatQ.sumFin_congr
          intro j'
          have hnm : ¬ (idx.val < m) := by dsimp [idx]; omega
          have hmn : idx.val < m + n := by dsimp [idx]; omega
          have hsub : idx.val - m = j.val := by dsimp [idx]; omega
          dsimp only [A]
          simp only [hnm, hmn, hsub, dite_false, dite_true]
          if hj : j' = j then
            have hval : j'.val = j.val := congrArg Fin.val hj
            simp only [hj, ite_true]
            exact RatQ.eqv_trans (RatQ.neg_mul RatQ.one (w j)) (RatQ.neg_congr (RatQ.one_mul (w j)))
          else
            have hval : j'.val ≠ j.val := fun hv => hj (Fin.ext hv)
            simp only [hj, hval, ite_false]
            exact RatQ.zero_mul (w j')
        exact RatQ.eqv_trans hc (RatQ.sumFin_ite_eq j (fun j' => RatQ.neg (w j')))
      have hb : b idx = RatQ.zero := by
        have hmn : idx.val < m + n := by dsimp [idx]; omega
        simp only [b, hmn, ite_true]
      rw [hb] at hrow
      have hneg_le : RatQ.le (RatQ.neg (w j)) RatQ.zero := RatQ.le_of_eqv_left hA hrow
      have hadd := RatQ.add_le_add_left (w j) hneg_le
      exact RatQ.le_of_eqv_left (RatQ.add_neg_cancel (w j))
        (RatQ.le_of_eqv_right (RatQ.add_zero (w j)) hadd)
    · intro k
      let idx : Fin (m + n + 1) := ⟨k.val, by omega⟩
      have hrow := hw idx
      have hk_lt : idx.val < m := k.isLt
      have hk_mn : idx.val < m + n := by dsimp [idx]; omega
      have hA : A idx = M k := by
        funext j
        simp only [A, hk_lt, dite_true]
        rfl
      have hb : b idx = RatQ.zero := by simp only [b, hk_mn, ite_true]
      rw [hA, hb] at hrow
      exact hrow
    · let idx : Fin (m + n + 1) := Fin.last (m + n)
      have hrow := hw idx
      have hnm : ¬ (idx.val < m) := by dsimp [idx]; omega
      have hmn : ¬ (idx.val < m + n) := by dsimp [idx]; omega
      have hA : A idx = c := by
        funext j
        simp only [A, hnm, hmn, dite_false]
      have hb : b idx = RatQ.neg RatQ.one := by simp only [b, hmn, ite_false]
      rw [hA, hb] at hrow
      have hneg1 : RatQ.lt (RatQ.neg RatQ.one) RatQ.zero := by decide
      exact RatQ.lt_of_le_of_lt hrow hneg1
  | inr hD =>
    right
    rcases hD with ⟨y, hy_nn, hy_zero, hy_neg⟩
    let lam : Fin m → RatQ := fun k => y ⟨k.val, by omega⟩
    let mu : Fin n → RatQ := fun j => y ⟨m + j.val, by omega⟩
    let alpha : RatQ := y (Fin.last (m + n))
    -- Evaluate `y · b ≈ -alpha`, proving `0 < alpha`.
    have hdot_b : RatQ.eqv (RatQ.dotFin (m + n + 1) y b) (RatQ.neg alpha) := by
      have hzero_init : RatQ.eqv
          (RatQ.sumFin (m + n) (fun i => RatQ.mul (y i.castSucc) (b i.castSucc)))
          RatQ.zero := by
        apply RatQ.sumFin_zero_fn
        intro i
        have hi : i.castSucc.val < m + n := i.isLt
        have hbi : b i.castSucc = RatQ.zero := by simp only [b, hi, ite_true]
        rw [hbi]
        exact RatQ.mul_zero _
      have hlast : RatQ.eqv (RatQ.mul alpha (b (Fin.last (m + n)))) (RatQ.neg alpha) := by
        have hmn : ¬ ((Fin.last (m + n)).val < m + n) := by simp
        have hbl : b (Fin.last (m + n)) = RatQ.neg RatQ.one := by simp only [b, hmn, ite_false]
        rw [hbl]
        exact RatQ.eqv_trans (RatQ.mul_neg alpha RatQ.one) (RatQ.neg_congr (RatQ.mul_one alpha))
      exact RatQ.eqv_trans (RatQ.add_congr hzero_init hlast) (RatQ.zero_add _)
    have hneg_alpha : RatQ.lt (RatQ.neg alpha) RatQ.zero :=
      RatQ.lt_of_eqv_left hdot_b hy_neg
    have halpha_pos : RatQ.lt RatQ.zero alpha :=
      RatQ.lt_of_eqv_right (RatQ.neg_neg alpha) (RatQ.neg_pos_of_lt_zero hneg_alpha)
    have halpha_ne : ¬ RatQ.eqv alpha RatQ.zero := RatQ.ne_zero_of_pos halpha_pos
    let t : Fin m → RatQ := fun k => RatQ.div (lam k) alpha
    refine ⟨t, ?_, ?_⟩
    · intro k
      exact RatQ.div_nonneg (hy_nn ⟨k.val, by omega⟩) (RatQ.le_of_lt halpha_pos)
    · intro j
      -- Expand `hy_zero j : ∑_i y_i A_{ij} = 0` into `(M^T lam)_j - mu_j + alpha * c_j = 0`.
      have hsplit1 : RatQ.eqv
          (RatQ.sumFin (m + n + 1) (fun i => RatQ.mul (y i) (A i j)))
          (RatQ.add
            (RatQ.add
              (RatQ.sumFin m (fun k => RatQ.mul (lam k) (M k j)))
              (RatQ.neg (mu j)))
            (RatQ.mul alpha (c j))) := by
        -- First peel off `Fin.last (m + n)`
        have hlast_A : A (Fin.last (m + n)) j = c j := by
          have hnm : ¬ ((Fin.last (m + n)).val < m) := by simp
          have hmn : ¬ ((Fin.last (m + n)).val < m + n) := by simp
          simp only [A, hnm, hmn, dite_false]
        have hprefix := sumFin_add_split (p := m) (q := n)
          (fun i : Fin (m + n) => RatQ.mul (y i.castSucc) (A i.castSucc j))
        have hpart1 : RatQ.eqv
            (RatQ.sumFin m (fun k => RatQ.mul (y ⟨k.val, by omega⟩) (A ⟨k.val, by omega⟩ j)))
            (RatQ.sumFin m (fun k => RatQ.mul (lam k) (M k j))) := by
          apply RatQ.sumFin_congr
          intro k
          have hk : k.val < m := k.isLt
          have hAk : A ⟨k.val, by omega⟩ j = M k j := by simp only [A, hk, dite_true]
          rw [hAk]
          exact RatQ.eqv_refl _
        have hpart2 : RatQ.eqv
            (RatQ.sumFin n (fun j' => RatQ.mul (y ⟨m + j'.val, by omega⟩) (A ⟨m + j'.val, by omega⟩ j)))
            (RatQ.neg (mu j)) := by
          have hc : RatQ.eqv
              (RatQ.sumFin n (fun j' => RatQ.mul (y ⟨m + j'.val, by omega⟩) (A ⟨m + j'.val, by omega⟩ j)))
              (RatQ.sumFin n (fun j' => if j' = j then RatQ.neg (mu j') else RatQ.zero)) := by
            apply RatQ.sumFin_congr
            intro j'
            have hnm : ¬ (m + j'.val < m) := by omega
            have hmn : m + j'.val < m + n := by omega
            have hsub : m + j'.val - m = j'.val := by omega
            dsimp only [A]
            simp only [hnm, hmn, hsub, dite_false, dite_true]
            if hjj : j' = j then
              subst hjj
              simp only [ite_true]
              exact RatQ.eqv_trans (RatQ.mul_neg (mu j') RatQ.one) (RatQ.neg_congr (RatQ.mul_one (mu j')))
            else
              have hval : j.val ≠ j'.val := fun hv => hjj (Fin.ext hv.symm)
              simp only [hjj, hval, ite_false]
              exact RatQ.mul_zero _
          exact RatQ.eqv_trans hc (RatQ.sumFin_ite_eq j (fun j' => RatQ.neg (mu j')))
        simp only [RatQ.sumFin_succ, hlast_A]
        exact RatQ.add_congr (RatQ.eqv_trans hprefix (RatQ.add_congr hpart1 hpart2)) (RatQ.eqv_refl _)
      have hzero_comb : RatQ.eqv
          (RatQ.add
            (RatQ.add (RatQ.sumFin m (fun k => RatQ.mul (lam k) (M k j))) (RatQ.neg (mu j)))
            (RatQ.mul alpha (c j)))
          RatQ.zero :=
        RatQ.eqv_trans (RatQ.eqv_symm hsplit1) (hy_zero j)
      -- Deduce `mu j ≈ (M^T lam)_j + alpha * c_j`, so `0 ≤ (M^T lam)_j + alpha * c_j`.
      have hge_scaled : RatQ.le RatQ.zero
          (RatQ.add (RatQ.sumFin m (fun k => RatQ.mul (lam k) (M k j))) (RatQ.mul alpha (c j))) := by
        let S := RatQ.sumFin m (fun k => RatQ.mul (lam k) (M k j))
        let P := RatQ.mul alpha (c j)
        have hmu_eqv : RatQ.eqv (RatQ.add S P) (mu j) := by
          have hadd := RatQ.add_congr hzero_comb (RatQ.eqv_refl (mu j))
          have hl : RatQ.eqv (RatQ.add (RatQ.add (RatQ.add S (RatQ.neg (mu j))) P) (mu j))
              (RatQ.add S P) := by
            have e1 : RatQ.eqv (RatQ.add (RatQ.add S (RatQ.neg (mu j))) P)
                (RatQ.add (RatQ.add S P) (RatQ.neg (mu j))) :=
              RatQ.eqv_trans (RatQ.add_assoc S (RatQ.neg (mu j)) P)
                (RatQ.eqv_trans (RatQ.add_congr (RatQ.eqv_refl S) (RatQ.add_comm _ P))
                  (RatQ.eqv_symm (RatQ.add_assoc S P _)))
            exact RatQ.eqv_trans (RatQ.add_congr e1 (RatQ.eqv_refl (mu j)))
              (RatQ.sub_add_cancel (RatQ.add S P) (mu j))
          exact RatQ.eqv_trans (RatQ.eqv_symm hl) (RatQ.eqv_trans hadd (RatQ.zero_add (mu j)))
        exact RatQ.le_of_eqv_right (RatQ.eqv_symm hmu_eqv) (hy_nn ⟨m + j.val, by omega⟩)
      -- Divide by `alpha > 0`
      apply RatQ.le_of_mul_le_mul_left halpha_pos
      have hl0 : RatQ.eqv (RatQ.mul alpha RatQ.zero) RatQ.zero := RatQ.mul_zero alpha
      have hr : RatQ.eqv
          (RatQ.mul alpha (RatQ.add (RatQ.sumFin m (fun k => RatQ.mul (t k) (M k j))) (c j)))
          (RatQ.add (RatQ.sumFin m (fun k => RatQ.mul (lam k) (M k j))) (RatQ.mul alpha (c j))) := by
        have hsum : RatQ.eqv
            (RatQ.mul alpha (RatQ.sumFin m (fun k => RatQ.mul (t k) (M k j))))
            (RatQ.sumFin m (fun k => RatQ.mul (lam k) (M k j))) := by
          have ha := RatQ.eqv_symm (RatQ.sumFin_mul_left alpha (fun k => RatQ.mul (t k) (M k j)))
          have hb : RatQ.eqv
              (RatQ.sumFin m (fun k => RatQ.mul alpha (RatQ.mul (t k) (M k j))))
              (RatQ.sumFin m (fun k => RatQ.mul (lam k) (M k j))) := by
            apply RatQ.sumFin_congr
            intro k
            have htk : RatQ.eqv (RatQ.mul alpha (t k)) (lam k) :=
              RatQ.eqv_trans (RatQ.mul_comm alpha (t k)) (RatQ.div_mul_cancel halpha_ne)
            exact RatQ.eqv_trans (RatQ.eqv_symm (RatQ.mul_assoc alpha (t k) (M k j)))
              (RatQ.mul_congr htk (RatQ.eqv_refl (M k j)))
          exact RatQ.eqv_trans ha hb
        exact RatQ.eqv_trans (RatQ.mul_add alpha _ (c j))
          (RatQ.add_congr hsum (RatQ.eqv_refl _))
      exact RatQ.le_of_eqv_right (RatQ.eqv_symm hr) (RatQ.le_of_eqv_left (RatQ.eqv_symm hl0) hge_scaled)

/-- Exact logical equivalence for Conic Farkas Duality. -/
theorem conic_farkas_iff {m n : Nat} (M : Fin m → Fin n → RatQ) (c : Fin n → RatQ) :
    (∀ w : Fin n → RatQ,
      (∀ j : Fin n, RatQ.le RatQ.zero (w j)) →
      (∀ k : Fin m, RatQ.le (RatQ.dotFin n (M k) w) RatQ.zero) →
      RatQ.le RatQ.zero (RatQ.dotFin n c w)) ↔
    ConicCertificate M c := by
  constructor
  · intro hall
    cases conic_farkas_dichotomy M c with
    | inr hCert => exact hCert
    | inl hSep =>
      rcases hSep with ⟨w, hw_nn, hw_M, hw_neg⟩
      exact absurd (hall w hw_nn hw_M) (RatQ.not_le_of_lt hw_neg)
  · intro hCert w hw_nn hw_M
    if hle : RatQ.le RatQ.zero (RatQ.dotFin n c w) then
      exact hle
    else
      exact absurd ⟨w, hw_nn, hw_M, RatQ.lt_of_not_le hle⟩
        (fun hSep => conic_farkas_weak_duality hSep hCert)

/-! ### Part 6: Denominator-Cleared Natural Catalytic Cone Duality -/

/-- Exact natural finite sum over `Fin m`. -/
def sumNat : (m : Nat) → (Fin m → Nat) → Nat
  | 0, _ => 0
  | m + 1, f => sumNat m (fun k => f k.castSucc) + f (Fin.last m)

/-- Pairing of a natural vector `x : Fin n → Nat` with rational weights `w : Fin n → RatQ`. -/
def dotNatRat (n : Nat) (x : Fin n → Nat) (w : Fin n → RatQ) : RatQ :=
  RatQ.dotFin n (fun j => RatQ.ofNat (x j)) w

theorem ofNat_sumNat : ∀ {m : Nat} (f : Fin m → Nat),
    RatQ.eqv (RatQ.ofNat (sumNat m f)) (RatQ.sumFin m (fun k => RatQ.ofNat (f k)))
  | 0, _ => RatQ.eqv_refl RatQ.zero
  | _ + 1, f =>
    RatQ.eqv_trans (RatQ.ofNat_add _ _)
      (RatQ.add_congr (ofNat_sumNat (fun k => f k.castSucc)) (RatQ.eqv_refl _))

/-- Exact denominator-cleared natural catalytic cone certificate:
`D * x_j + ∑_k q_k * v_{k,j} ≤ D * y_j + ∑_k q_k * u_{k,j}` for all `j : Fin n`, with `D ≥ 1`. -/
def NatCatalyticCert {m n : Nat} (u v : Fin m → Fin n → Nat) (x y : Fin n → Nat) : Prop :=
  ∃ D : Nat, 0 < D ∧ ∃ q : Fin m → Nat,
    ∀ j : Fin n,
      D * x j + sumNat m (fun k => q k * v k j) ≤
      D * y j + sumNat m (fun k => q k * u k j)

/-- Exact separating nonnegative weight vector refuting catalytic domination `x ⪯ y`
relative to moves `u_k ⪯ v_k`. -/
def NatConeSeparator {m n : Nat} (u v : Fin m → Fin n → Nat) (x y : Fin n → Nat) : Prop :=
  ∃ w : Fin n → RatQ,
    (∀ j : Fin n, RatQ.le RatQ.zero (w j)) ∧
    (∀ k : Fin m, RatQ.le (dotNatRat n (u k) w) (dotNatRat n (v k) w)) ∧
    RatQ.lt (dotNatRat n y w) (dotNatRat n x w)

private theorem dotFin_sub_eqv {n : Nat} (a b w : Fin n → RatQ) :
    RatQ.eqv
      (RatQ.dotFin n (fun j => RatQ.sub (a j) (b j)) w)
      (RatQ.sub (RatQ.dotFin n a w) (RatQ.dotFin n b w)) := by
  induction n with
  | zero => exact RatQ.eqv_symm (RatQ.sub_self RatQ.zero)
  | succ k ih =>
    have ih' := ih (fun j => a j.castSucc) (fun j => b j.castSucc) (fun j => w j.castSucc)
    have hlast := RatQ.sub_mul (a (Fin.last k)) (b (Fin.last k)) (w (Fin.last k))
    have h1 := RatQ.add_congr ih' hlast
    let A1 := RatQ.dotFin k (fun j => a j.castSucc) (fun j => w j.castSucc)
    let B1 := RatQ.dotFin k (fun j => b j.castSucc) (fun j => w j.castSucc)
    let C1 := RatQ.mul (a (Fin.last k)) (w (Fin.last k))
    let D1 := RatQ.mul (b (Fin.last k)) (w (Fin.last k))
    have h2 : RatQ.eqv (RatQ.add (RatQ.sub A1 B1) (RatQ.sub C1 D1))
        (RatQ.sub (RatQ.add A1 C1) (RatQ.add B1 D1)) := by
      unfold RatQ.sub
      have hneg := RatQ.neg_add B1 D1
      have hrearr : RatQ.eqv
          (RatQ.add (RatQ.add A1 (RatQ.neg B1)) (RatQ.add C1 (RatQ.neg D1)))
          (RatQ.add (RatQ.add A1 C1) (RatQ.add (RatQ.neg B1) (RatQ.neg D1))) :=
        RatQ.eqv_trans (RatQ.add_assoc A1 (RatQ.neg B1) (RatQ.add C1 (RatQ.neg D1)))
          (RatQ.eqv_trans (RatQ.add_congr (RatQ.eqv_refl A1)
            (RatQ.eqv_trans (RatQ.eqv_symm (RatQ.add_assoc (RatQ.neg B1) C1 (RatQ.neg D1)))
              (RatQ.eqv_trans (RatQ.add_congr (RatQ.add_comm (RatQ.neg B1) C1) (RatQ.eqv_refl _))
                (RatQ.add_assoc C1 (RatQ.neg B1) (RatQ.neg D1)))))
            (RatQ.eqv_symm (RatQ.add_assoc A1 C1 _)))
      exact RatQ.eqv_trans hrearr (RatQ.add_congr (RatQ.eqv_refl _) (RatQ.eqv_symm hneg))
    exact RatQ.eqv_trans h1 h2

/-- Soundness of a cleared natural catalytic certificate against every nonnegative weight `w`. -/
theorem nat_cone_weak_duality {m n : Nat}
    {u v : Fin m → Fin n → Nat} {x y : Fin n → Nat}
    (hSep : NatConeSeparator u v x y) (hCert : NatCatalyticCert u v x y) : False := by
  rcases hSep with ⟨w, hw_nn, hw_uv, hw_lt⟩
  rcases hCert with ⟨D, hD_pos, q, hq⟩
  -- Dot each coordinate inequality with `w j ≥ 0`
  have hdot_le : RatQ.le
      (RatQ.sumFin n (fun j => RatQ.mul (RatQ.ofNat (D * x j + sumNat m (fun k => q k * v k j))) (w j)))
      (RatQ.sumFin n (fun j => RatQ.mul (RatQ.ofNat (D * y j + sumNat m (fun k => q k * u k j))) (w j))) := by
    apply RatQ.sumFin_le_sumFin
    intro j
    exact RatQ.mul_le_mul_of_nonneg_right (hw_nn j) ((RatQ.ofNat_le_ofNat _ _).mpr (hq j))
  -- Expand both sides into `D * (x·w) + ∑_k q_k * (v_k·w) ≤ D * (y·w) + ∑_k q_k * (u_k·w)`
  have hexpand : ∀ (z : Fin n → Nat) (r : Fin m → Fin n → Nat),
      RatQ.eqv
        (RatQ.sumFin n (fun j => RatQ.mul (RatQ.ofNat (D * z j + sumNat m (fun k => q k * r k j))) (w j)))
        (RatQ.add (RatQ.mul (RatQ.ofNat D) (dotNatRat n z w))
                  (RatQ.sumFin m (fun k => RatQ.mul (RatQ.ofNat (q k)) (dotNatRat n (r k) w)))) := by
    intro z r
    have h1 : RatQ.eqv
        (RatQ.sumFin n (fun j => RatQ.mul (RatQ.ofNat (D * z j + sumNat m (fun k => q k * r k j))) (w j)))
        (RatQ.sumFin n (fun j =>
          RatQ.add (RatQ.mul (RatQ.ofNat D) (RatQ.mul (RatQ.ofNat (z j)) (w j)))
                   (RatQ.mul (RatQ.sumFin m (fun k => RatQ.mul (RatQ.ofNat (q k)) (RatQ.ofNat (r k j)))) (w j)))) := by
      apply RatQ.sumFin_congr
      intro j
      have hsum_eqv : RatQ.eqv
          (RatQ.ofNat (sumNat m (fun k => q k * r k j)))
          (RatQ.sumFin m (fun k => RatQ.mul (RatQ.ofNat (q k)) (RatQ.ofNat (r k j)))) :=
        RatQ.eqv_trans (ofNat_sumNat _)
          (RatQ.sumFin_congr (fun k => RatQ.ofNat_mul (q k) (r k j)))
      have hterm := RatQ.eqv_trans (RatQ.ofNat_add _ _)
        (RatQ.add_congr (RatQ.ofNat_mul D (z j)) hsum_eqv)
      exact RatQ.eqv_trans (RatQ.mul_congr hterm (RatQ.eqv_refl (w j)))
        (RatQ.eqv_trans (RatQ.add_mul _ _ (w j))
          (RatQ.add_congr (RatQ.mul_assoc _ _ _) (RatQ.eqv_refl _)))
    have h2 := RatQ.sumFin_add
      (fun j => RatQ.mul (RatQ.ofNat D) (RatQ.mul (RatQ.ofNat (z j)) (w j)))
      (fun j => RatQ.mul (RatQ.sumFin m (fun k => RatQ.mul (RatQ.ofNat (q k)) (RatQ.ofNat (r k j)))) (w j))
    have h3 := RatQ.add_congr
      (RatQ.sumFin_mul_left (RatQ.ofNat D) (fun j => RatQ.mul (RatQ.ofNat (z j)) (w j)))
      (RatQ.eqv_symm (sumFin_dot_transpose (fun k j => RatQ.ofNat (r k j)) (fun k => RatQ.ofNat (q k)) w))
    exact RatQ.eqv_trans h1 (RatQ.eqv_trans h2 h3)
  have hmain : RatQ.le
      (RatQ.add (RatQ.mul (RatQ.ofNat D) (dotNatRat n x w))
                (RatQ.sumFin m (fun k => RatQ.mul (RatQ.ofNat (q k)) (dotNatRat n (v k) w))))
      (RatQ.add (RatQ.mul (RatQ.ofNat D) (dotNatRat n y w))
                (RatQ.sumFin m (fun k => RatQ.mul (RatQ.ofNat (q k)) (dotNatRat n (u k) w)))) :=
    RatQ.le_of_eqv_right (hexpand y u) (RatQ.le_of_eqv_left (hexpand x v) hdot_le)
  have huv_sum : RatQ.le
      (RatQ.sumFin m (fun k => RatQ.mul (RatQ.ofNat (q k)) (dotNatRat n (u k) w)))
      (RatQ.sumFin m (fun k => RatQ.mul (RatQ.ofNat (q k)) (dotNatRat n (v k) w))) := by
    apply RatQ.sumFin_le_sumFin
    intro k
    exact RatQ.mul_le_mul_of_nonneg_left
      ((RatQ.ofNat_le_ofNat 0 (q k)).mpr (Nat.zero_le _)) (hw_uv k)
  have hcancel : RatQ.le
      (RatQ.mul (RatQ.ofNat D) (dotNatRat n x w))
      (RatQ.mul (RatQ.ofNat D) (dotNatRat n y w)) :=
    RatQ.le_of_add_le_add_right
      (RatQ.le_trans hmain (RatQ.add_le_add_left _ huv_sum))
  have hD_gt : RatQ.lt RatQ.zero (RatQ.ofNat D) := (RatQ.ofNat_lt_ofNat 0 D).mpr hD_pos
  have hxy : RatQ.le (dotNatRat n x w) (dotNatRat n y w) :=
    RatQ.le_of_mul_le_mul_left hD_gt hcancel
  exact RatQ.not_le_of_lt hw_lt hxy

/-- **Constructive Natural Catalytic Cone Dichotomy**:
For any finite family of natural moves `u_k ⪯ v_k` (`k < m`) and target pair `(x, y)` in `ℕ^n`,
constructively either a nonnegative separating functional `w` exists with `u_k · w ≤ v_k · w`
and `y · w < x · w`, OR an exact natural scaling `D ≥ 1` and multipliers `q : Fin m → Nat` exist
with `D * x + ∑ q_k * v_k ≤ D * y + ∑ q_k * u_k` coordinatewise. -/
theorem nat_cone_farkas_dichotomy {m n : Nat}
    (u v : Fin m → Fin n → Nat) (x y : Fin n → Nat) :
    NatConeSeparator u v x y ∨ NatCatalyticCert u v x y := by
  let M : Fin m → Fin n → RatQ := fun k j => RatQ.sub (RatQ.ofNat (u k j)) (RatQ.ofNat (v k j))
  let c : Fin n → RatQ := fun j => RatQ.sub (RatQ.ofNat (y j)) (RatQ.ofNat (x j))
  cases conic_farkas_dichotomy M c with
  | inl hSep =>
    left
    rcases hSep with ⟨w, hw_nn, hw_M, hw_lt⟩
    refine ⟨w, hw_nn, ?_, ?_⟩
    · intro k
      have hsub := dotFin_sub_eqv (fun j => RatQ.ofNat (u k j)) (fun j => RatQ.ofNat (v k j)) w
      have hle0 : RatQ.le (RatQ.sub (dotNatRat n (u k) w) (dotNatRat n (v k) w)) RatQ.zero :=
        RatQ.le_of_eqv_left hsub (hw_M k)
      have hadd := RatQ.add_le_add_right (dotNatRat n (v k) w) hle0
      exact RatQ.le_of_eqv_left (RatQ.sub_add_cancel _ _)
        (RatQ.le_of_eqv_right (RatQ.zero_add _) hadd)
    · have hsub := dotFin_sub_eqv (fun j => RatQ.ofNat (y j)) (fun j => RatQ.ofNat (x j)) w
      have hlt0 : RatQ.lt (RatQ.sub (dotNatRat n y w) (dotNatRat n x w)) RatQ.zero :=
        RatQ.lt_of_eqv_left hsub hw_lt
      have hneg : RatQ.lt RatQ.zero (RatQ.sub (dotNatRat n x w) (dotNatRat n y w)) := by
        have hswap : RatQ.eqv
            (RatQ.neg (RatQ.sub (dotNatRat n y w) (dotNatRat n x w)))
            (RatQ.sub (dotNatRat n x w) (dotNatRat n y w)) := by
          unfold RatQ.sub
          exact RatQ.eqv_trans (RatQ.neg_add _ _)
            (RatQ.eqv_trans (RatQ.add_congr (RatQ.eqv_refl _) (RatQ.neg_neg _)) (RatQ.add_comm _ _))
        exact RatQ.lt_of_eqv_right hswap (RatQ.neg_pos_of_lt_zero hlt0)
      exact (RatQ.sub_pos_iff_lt _ _).mp hneg
  | inr hCert =>
    right
    rcases hCert with ⟨t, ht_nn, ht_ge⟩
    let D : Nat := RatQ.prodDen m t
    let q : Fin m → Nat := fun k => RatQ.clearNat m t k
    have hD_pos : 0 < D := RatQ.prodDen_pos m t
    refine ⟨D, hD_pos, q, ?_⟩
    intro j
    -- Clear denominators in `0 ≤ ∑_k t_k * (u_{kj} - v_{kj}) + (y_j - x_j)` by multiplying by `D > 0`
    have hD_nn : RatQ.le RatQ.zero (RatQ.ofNat D) := (RatQ.ofNat_le_ofNat 0 D).mpr (Nat.zero_le D)
    have hmul : RatQ.le RatQ.zero
        (RatQ.mul (RatQ.ofNat D)
          (RatQ.add (RatQ.sumFin m (fun k => RatQ.mul (t k) (M k j))) (c j))) :=
      RatQ.le_of_eqv_left (RatQ.mul_zero (RatQ.ofNat D))
        (RatQ.mul_le_mul_of_nonneg_left hD_nn (ht_ge j))
    -- Express RHS as `ofNat (D * y j + ∑ q_k * u_k j) - ofNat (D * x j + ∑ q_k * v_k j)`
    have hsum_clear : RatQ.eqv
        (RatQ.mul (RatQ.ofNat D) (RatQ.sumFin m (fun k => RatQ.mul (t k) (M k j))))
        (RatQ.sub
          (RatQ.ofNat (sumNat m (fun k => q k * u k j)))
          (RatQ.ofNat (sumNat m (fun k => q k * v k j)))) := by
      have ha := RatQ.eqv_symm (RatQ.sumFin_mul_left (RatQ.ofNat D) (fun k => RatQ.mul (t k) (M k j)))
      have hb : RatQ.eqv
          (RatQ.sumFin m (fun k => RatQ.mul (RatQ.ofNat D) (RatQ.mul (t k) (M k j))))
          (RatQ.sumFin m (fun k => RatQ.sub (RatQ.ofNat (q k * u k j)) (RatQ.ofNat (q k * v k j)))) := by
        apply RatQ.sumFin_congr
        intro k
        have hclr := RatQ.eqv_symm (RatQ.clearNat_eqv t ht_nn k)
        have hstep1 : RatQ.eqv (RatQ.mul (RatQ.ofNat D) (RatQ.mul (t k) (M k j)))
            (RatQ.mul (RatQ.ofNat (q k)) (M k j)) :=
          RatQ.eqv_trans (RatQ.eqv_symm (RatQ.mul_assoc _ _ _))
            (RatQ.mul_congr hclr (RatQ.eqv_refl _))
        have hstep2 : RatQ.eqv (RatQ.mul (RatQ.ofNat (q k)) (M k j))
            (RatQ.sub (RatQ.ofNat (q k * u k j)) (RatQ.ofNat (q k * v k j))) :=
          RatQ.eqv_trans (RatQ.mul_sub _ _ _)
            (RatQ.sub_congr (RatQ.eqv_symm (RatQ.ofNat_mul _ _)) (RatQ.eqv_symm (RatQ.ofNat_mul _ _)))
        exact RatQ.eqv_trans hstep1 hstep2
      have hsub_sum : RatQ.eqv
          (RatQ.sumFin m (fun k => RatQ.sub (RatQ.ofNat (q k * u k j)) (RatQ.ofNat (q k * v k j))))
          (RatQ.sub (RatQ.sumFin m (fun k => RatQ.ofNat (q k * u k j)))
                    (RatQ.sumFin m (fun k => RatQ.ofNat (q k * v k j)))) := by
        have hmul1 : RatQ.eqv
            (RatQ.sumFin m (fun k => RatQ.sub (RatQ.ofNat (q k * u k j)) (RatQ.ofNat (q k * v k j))))
            (RatQ.dotFin m (fun k => RatQ.sub (RatQ.ofNat (q k * u k j)) (RatQ.ofNat (q k * v k j)))
                           (fun _ => RatQ.one)) := by
          apply RatQ.sumFin_congr; intro k; exact RatQ.eqv_symm (RatQ.mul_one _)
        have hdot := dotFin_sub_eqv
          (fun k => RatQ.ofNat (q k * u k j))
          (fun k => RatQ.ofNat (q k * v k j))
          (fun _ => RatQ.one)
        have hdrop := RatQ.sub_congr
          (RatQ.sumFin_congr (fun k => RatQ.mul_one (RatQ.ofNat (q k * u k j))))
          (RatQ.sumFin_congr (fun k => RatQ.mul_one (RatQ.ofNat (q k * v k j))))
        exact RatQ.eqv_trans hmul1 (RatQ.eqv_trans hdot hdrop)
      have hnat := RatQ.sub_congr
        (RatQ.eqv_symm (ofNat_sumNat (fun k => q k * u k j)))
        (RatQ.eqv_symm (ofNat_sumNat (fun k => q k * v k j)))
      exact RatQ.eqv_trans ha (RatQ.eqv_trans hb (RatQ.eqv_trans hsub_sum hnat))
    have hc_clear : RatQ.eqv (RatQ.mul (RatQ.ofNat D) (c j))
        (RatQ.sub (RatQ.ofNat (D * y j)) (RatQ.ofNat (D * x j))) :=
      RatQ.eqv_trans (RatQ.mul_sub _ _ _)
        (RatQ.sub_congr (RatQ.eqv_symm (RatQ.ofNat_mul D (y j)))
                        (RatQ.eqv_symm (RatQ.ofNat_mul D (x j))))
    have htotal : RatQ.eqv
        (RatQ.mul (RatQ.ofNat D)
          (RatQ.add (RatQ.sumFin m (fun k => RatQ.mul (t k) (M k j))) (c j)))
        (RatQ.sub
          (RatQ.ofNat (D * y j + sumNat m (fun k => q k * u k j)))
          (RatQ.ofNat (D * x j + sumNat m (fun k => q k * v k j)))) := by
      have hd := RatQ.eqv_trans (RatQ.mul_add (RatQ.ofNat D) _ _)
        (RatQ.add_congr hsum_clear hc_clear)
      let A1 := RatQ.ofNat (sumNat m (fun k => q k * u k j))
      let B1 := RatQ.ofNat (sumNat m (fun k => q k * v k j))
      let C1 := RatQ.ofNat (D * y j)
      let D1 := RatQ.ofNat (D * x j)
      have hrearr : RatQ.eqv
          (RatQ.add (RatQ.sub A1 B1) (RatQ.sub C1 D1))
          (RatQ.sub (RatQ.add C1 A1) (RatQ.add D1 B1)) := by
        unfold RatQ.sub
        have e1 : RatQ.eqv
            (RatQ.add (RatQ.add A1 (RatQ.neg B1)) (RatQ.add C1 (RatQ.neg D1)))
            (RatQ.add (RatQ.add C1 A1) (RatQ.add (RatQ.neg D1) (RatQ.neg B1))) :=
          RatQ.eqv_trans (RatQ.add_comm _ _)
            (RatQ.eqv_trans (RatQ.add_assoc C1 (RatQ.neg D1) (RatQ.add A1 (RatQ.neg B1)))
              (RatQ.eqv_trans (RatQ.add_congr (RatQ.eqv_refl C1)
                (RatQ.eqv_trans (RatQ.eqv_symm (RatQ.add_assoc (RatQ.neg D1) A1 (RatQ.neg B1)))
                  (RatQ.eqv_trans (RatQ.add_congr (RatQ.add_comm (RatQ.neg D1) A1) (RatQ.eqv_refl _))
                    (RatQ.add_assoc A1 (RatQ.neg D1) (RatQ.neg B1)))))
                (RatQ.eqv_symm (RatQ.add_assoc C1 A1 _))))
        exact RatQ.eqv_trans e1 (RatQ.add_congr (RatQ.eqv_refl _) (RatQ.eqv_symm (RatQ.neg_add D1 B1)))
      have hjoin := RatQ.sub_congr
        (RatQ.eqv_symm (RatQ.ofNat_add (D * y j) (sumNat m (fun k => q k * u k j))))
        (RatQ.eqv_symm (RatQ.ofNat_add (D * x j) (sumNat m (fun k => q k * v k j))))
      exact RatQ.eqv_trans hd (RatQ.eqv_trans hrearr hjoin)
    have hnonneg : RatQ.le RatQ.zero
        (RatQ.sub
          (RatQ.ofNat (D * y j + sumNat m (fun k => q k * u k j)))
          (RatQ.ofNat (D * x j + sumNat m (fun k => q k * v k j)))) :=
      RatQ.le_of_eqv_right htotal hmul
    exact (RatQ.ofNat_le_ofNat _ _).mp ((RatQ.sub_nonneg_iff_le _ _).mp hnonneg)

/-- Exact equivalence for natural catalytic cones: universal dominance across all
move-respecting nonnegative linear functionals holds iff an exact natural scaled catalytic
certificate `(D ≥ 1, q)` exists. -/
theorem nat_cone_farkas_iff {m n : Nat}
    (u v : Fin m → Fin n → Nat) (x y : Fin n → Nat) :
    (∀ w : Fin n → RatQ,
      (∀ j : Fin n, RatQ.le RatQ.zero (w j)) →
      (∀ k : Fin m, RatQ.le (dotNatRat n (u k) w) (dotNatRat n (v k) w)) →
      RatQ.le (dotNatRat n x w) (dotNatRat n y w)) ↔
    NatCatalyticCert u v x y := by
  constructor
  · intro hall
    cases nat_cone_farkas_dichotomy u v x y with
    | inr hCert => exact hCert
    | inl hSep =>
      rcases hSep with ⟨w, hw_nn, hw_uv, hw_lt⟩
      exact absurd (hall w hw_nn hw_uv) (RatQ.not_le_of_lt hw_lt)
  · intro hCert w hw_nn hw_uv
    if hle : RatQ.le (dotNatRat n x w) (dotNatRat n y w) then
      exact hle
    else
      exact absurd ⟨w, hw_nn, hw_uv, RatQ.lt_of_not_le hle⟩
        (fun hSep => nat_cone_weak_duality hSep hCert)

end StrassenPositivstellensatz
