import QldpcKunneth.Euclid

/-!
# The ring of binary polynomials modulo `t ^ L - 1`

An element is its list of `L` coefficients, and multiplication is cyclic convolution. The map
`ofPoly` from polynomials is a surjective ring homomorphism whose kernel is the set of multiples of
`t ^ L - 1`. Circulant matrices are the matrices of multiplication, and transposing one applies
the involution that sends `t` to its inverse.
-/

namespace QldpcKunneth

/-! ## Subtraction of indices modulo `L` -/

section Index
variable {L : Nat}

theorem sub_rel (i j : Fin L) : (i - j).val + j.val = i.val ∨ (i - j).val + j.val = i.val + L := by
  have hv : (i - j).val = (L - j.val + i.val) % L := rfl
  have hj : L - j.val + j.val = L := Nat.sub_add_cancel (Nat.le_of_lt j.isLt)
  by_cases h : j.val ≤ i.val
  · obtain ⟨d, hd⟩ := Nat.le.dest h
    have e : L - j.val + i.val = d + L := by
      rw [← hd, ← Nat.add_assoc, hj, Nat.add_comm]
    have hlt : d < L := Nat.lt_of_le_of_lt (by rw [← hd]; exact Nat.le_add_left _ _) i.isLt
    rw [hv, e, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    exact Or.inl (by rw [← hd, Nat.add_comm])
  · have hlt : L - j.val + i.val < L := by
      have := Nat.add_lt_add_left (Nat.lt_of_not_le h) (L - j.val)
      rwa [hj] at this
    rw [hv, Nat.mod_eq_of_lt hlt]
    exact Or.inr (by rw [Nat.add_right_comm, hj, Nat.add_comm])

theorem no_wrap {a b : Nat} (h : a < L) : a ≠ b + L := fun e =>
  Nat.not_lt_of_le (Nat.le_add_left L b) (e ▸ h)

theorem sub_unique {i j k : Fin L} (h : k.val + j.val = i.val ∨ k.val + j.val = i.val + L) :
    k = i - j := by
  refine Fin.ext (Nat.add_right_cancel (m := j.val) ?_)
  rcases h with h | h <;> rcases sub_rel i j with g | g
  · rw [h, g]
  · refine absurd (Nat.add_right_cancel (m := j.val) ?_) (no_wrap (b := k.val) (i - j).isLt)
    rw [g, ← h, Nat.add_right_comm]
  · refine absurd (Nat.add_right_cancel (m := j.val) ?_) (no_wrap (b := (i - j).val) k.isLt)
    rw [h, ← g, Nat.add_right_comm]
  · rw [h, g]

/-- The index before `i`, cyclically. -/
def prev : {L : Nat} → Fin L → Fin L
  | _ + 1, ⟨0, _⟩ => Fin.last _
  | _ + 1, ⟨i + 1, h⟩ => ⟨i, Nat.lt_of_succ_lt h⟩

theorem prev_rel : ∀ {L : Nat} (i : Fin L),
    (prev i).val + 1 = i.val ∨ (prev i).val + 1 = i.val + L
  | n + 1, ⟨0, _⟩ => Or.inr (Nat.zero_add (n + 1)).symm
  | _ + 1, ⟨_ + 1, _⟩ => Or.inl rfl

theorem prev_sub (i j : Fin L) : prev (i - j) = prev i - j := by
  refine sub_unique ?_
  have hk := (prev (i - j)).isLt
  have hp := (prev i).isLt
  have hj := j.isLt
  have key : ∀ {a b : Nat}, (prev (i - j)).val + 1 + j.val = a → (prev i).val + 1 = b → a = b →
      (prev (i - j)).val + j.val = (prev i).val := fun h1 h2 h3 => by
    refine Nat.add_right_cancel (m := 1) ?_
    rw [Nat.add_right_comm, h1, h2, h3]
  rcases prev_rel (i - j) with h1 | h1 <;> rcases sub_rel i j with h2 | h2 <;>
    rcases prev_rel i with h3 | h3
  · exact Or.inl (key (by rw [h1, h2]) h3 rfl)
  · exfalso
    have e : (prev i).val + 1 = (prev (i - j)).val + 1 + j.val + L := by rw [h1, h2, h3]
    have : (prev i).val = (prev (i - j)).val + j.val + L :=
      Nat.add_right_cancel (m := 1) (by rw [e, Nat.add_right_comm _ 1 j.val, Nat.add_right_comm _ 1 L])
    exact no_wrap hp this
  · refine Or.inr (Nat.add_right_cancel (m := 1) ?_)
    rw [Nat.add_right_comm, h1, h2, ← h3, Nat.add_right_comm]
  · exact Or.inl (key (by rw [h1, h2]) h3 rfl)
  · refine Or.inr (Nat.add_right_cancel (m := 1) ?_)
    rw [Nat.add_right_comm, h1, Nat.add_right_comm, h2, ← h3, Nat.add_right_comm]
  · refine Or.inl (Nat.add_right_cancel (m := 1) ?_)
    rw [Nat.add_right_comm, h1, Nat.add_right_comm, h2, h3]
  · exfalso
    have e : (prev (i - j)).val + 1 + j.val = (prev i).val + 1 + L + L := by
      rw [h1, Nat.add_right_comm, h2, h3]
    have h4 : (prev (i - j)).val + 1 + j.val < L + L := Nat.add_lt_add_of_le_of_lt hk hj
    rw [e, Nat.add_assoc] at h4
    exact Nat.not_lt_of_le (Nat.le_add_left (L + L) _) h4
  · refine Or.inr (Nat.add_right_cancel (m := 1) ?_)
    rw [Nat.add_right_comm, h1, Nat.add_right_comm, h2, Nat.add_right_comm _ L 1, h3]

theorem sub_val_eq_zero {i j : Fin L} : (i - j).val = 0 ↔ i = j := by
  constructor
  · intro h
    rcases sub_rel i j with g | g <;> rw [h, Nat.zero_add] at g
    · exact Fin.ext g.symm
    · exact absurd g (no_wrap j.isLt)
  · rintro rfl
    have := sub_unique (i := i) (j := i) (k := ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩)
      (Or.inl (Nat.zero_add _))
    rw [← this]

/-- The index opposite to `i`, cyclically. -/
def opp (i : Fin L) : Fin L := i - i - i

theorem opp_rel (i : Fin L) : (opp i).val + i.val = 0 ∨ (opp i).val + i.val = L := by
  have h := sub_rel (i - i) i
  rw [sub_val_eq_zero.mpr rfl, Nat.zero_add] at h
  exact h

theorem opp_unique {i k : Fin L} (h : k.val + i.val = 0 ∨ k.val + i.val = L) : k = opp i :=
  sub_unique (by rw [sub_val_eq_zero.mpr rfl, Nat.zero_add]; exact h)

theorem opp_opp (i : Fin L) : opp (opp i) = i :=
  (opp_unique (by rw [Nat.add_comm]; exact opp_rel i)).symm

theorem opp_sub (i j : Fin L) : opp (i - j) = j - i := by
  refine sub_unique ?_
  have hi := i.isLt
  have e : ∀ {a b : Nat}, (opp (i - j)).val + (i - j).val = a → (i - j).val + j.val = b →
      (opp (i - j)).val + b = a + j.val := fun h1 h2 => by rw [← h1, ← h2, Nat.add_assoc]
  rcases opp_rel (i - j) with h1 | h1 <;> rcases sub_rel i j with h2 | h2
  · exact Or.inl (by rw [e h1 h2, Nat.zero_add])
  · have := e h1 h2
    rw [Nat.zero_add, ← Nat.add_assoc] at this
    exact absurd this.symm (no_wrap j.isLt)
  · exact Or.inr (by rw [e h1 h2, Nat.add_comm])
  · have := e h1 h2
    rw [← Nat.add_assoc, Nat.add_comm L] at this
    exact Or.inl (Nat.add_right_cancel this)

end Index

/-! ## The ring -/

/-- The ring of binary polynomials modulo `t ^ L - 1`, as coefficient vectors. -/
abbrev Cyc (L : Nat) : Type := Fin L → Bool

namespace Cyc
open Poly
variable {L : Nat}

/-- The circulant matrix with first column `x`. -/
def circulant (x : Cyc L) : Matrix (Fin L) (Fin L) Bool := fun i j => x (i - j)

/-- Cyclic convolution. -/
instance : Mul (Cyc L) := ⟨fun x y => mulVec (circulant x) y⟩

theorem mul_def (x y : Cyc L) : x * y = mulVec (circulant x) y := rfl

instance : One (Cyc L) := ⟨fun i => decide (i.val = 0)⟩

/-- The polynomial with the given coefficients. -/
def build : (n : Nat) → (Fin n → Bool) → Poly
  | 0, _ => 0
  | n + 1, f => cons (f 0) (build n fun i => f i.succ)

/-- The representative of degree below `L`. -/
def toPoly (x : Cyc L) : Poly := build L x

theorem size_build : ∀ (n : Nat) (f : Fin n → Bool), size (build n f) ≤ n
  | 0, _ => Nat.le_refl 0
  | n + 1, _ => Nat.le_trans (size_cons_le _ _) (Nat.succ_le_succ (size_build n _))

theorem coeff_build : ∀ (n : Nat) (f : Fin n → Bool) (i : Fin n), coeff (build n f) i.val = f i
  | _ + 1, _, ⟨0, _⟩ => coeff_cons_zero _ _
  | n + 1, _, ⟨i + 1, h⟩ => (coeff_cons_succ _ _ _).trans
      (coeff_build n _ ⟨i, Nat.lt_of_succ_lt_succ h⟩)

theorem size_toPoly (x : Cyc L) : size (toPoly x) ≤ L := size_build L x
theorem coeff_toPoly (x : Cyc L) (i : Fin L) : coeff (toPoly x) i.val = x i := coeff_build L x i

/-- The class of a polynomial: its remainder modulo `t ^ L - 1`. -/
def ofPoly (L : Nat) (p : Poly) : Cyc L := fun i => coeff (rem p (modulus L)) i.val

/-- Two polynomials below the size bound agree when their first `L` coefficients agree. -/
theorem ext_of_size {p q : Poly} (hp : size p ≤ L) (hq : size q ≤ L)
    (h : ∀ i : Fin L, coeff p i.val = coeff q i.val) : p = q := Poly.ext fun n => by
  by_cases hn : n < L
  · exact h ⟨n, hn⟩
  · rw [(size_le_iff p L).mp hp n (Nat.le_of_not_lt hn),
      (size_le_iff q L).mp hq n (Nat.le_of_not_lt hn)]

theorem toPoly_isAdd : IsAdd (toPoly (L := L)) := IsAdd.of_add fun x y =>
  ext_of_size (size_toPoly _) (size_add_le (size_toPoly x) (size_toPoly y)) fun i => by
    rw [coeff_add, coeff_toPoly, coeff_toPoly, coeff_toPoly]; rfl

section Positive
variable (hL : 0 < L)
include hL

theorem toPoly_ofPoly (p : Poly) : toPoly (ofPoly L p) = rem p (modulus L) := by
  have hs := (quo_rem p (modulus_ne_zero hL)).2
  rw [size_modulus hL] at hs
  exact ext_of_size (size_toPoly _) (Nat.le_of_lt_succ hs) fun i => coeff_toPoly _ i

theorem dvd_toPoly_ofPoly (p : Poly) : modulus L ∣ p + toPoly (ofPoly L p) := by
  obtain ⟨h, _⟩ := quo_rem p (modulus_ne_zero hL)
  rw [toPoly_ofPoly hL]
  refine ⟨quo p (modulus L), ?_⟩
  refine (congrArg (· + rem p (modulus L)) h).trans ?_
  show quo p _ * _ + rem p _ + rem p _ = _
  rw [add_self_right, mul_comm]

theorem ofPoly_eq {p : Poly} {x : Cyc L} (h : modulus L ∣ p + toPoly x) : ofPoly L p = x :=
  funext fun i => by
    show coeff (rem p (modulus L)) i.val = x i
    rw [rem_unique (modulus_ne_zero hL) h, coeff_toPoly]
    rw [size_modulus hL]; exact Nat.lt_succ_of_le (size_toPoly x)

theorem ofPoly_toPoly (x : Cyc L) : ofPoly L (toPoly x) = x :=
  ofPoly_eq hL (by rw [add_self]; exact dvd_zero _)

/-- The kernel of `ofPoly` consists of the multiples of `t ^ L - 1`. -/
theorem ofPoly_eq_iff {p q : Poly} : ofPoly L p = ofPoly L q ↔ modulus L ∣ p + q := by
  have hq := dvd_toPoly_ofPoly hL q
  constructor
  · intro h
    have hp := dvd_toPoly_ofPoly hL p
    rw [h] at hp
    have := dvd_add hp hq
    rwa [add_swap, add_self, add_zero] at this
  · intro h
    refine ofPoly_eq hL ?_
    have := dvd_add h hq
    rwa [add_assoc, add_self_left] at this

theorem ofPoly_add (p q : Poly) : ofPoly L (p + q) = ofPoly L p + ofPoly L q := by
  refine ofPoly_eq hL ?_
  rw [toPoly_isAdd.map_add, add_swap]
  exact dvd_add (dvd_toPoly_ofPoly hL p) (dvd_toPoly_ofPoly hL q)

theorem ofPoly_isAdd : IsAdd (ofPoly L) := IsAdd.of_add (ofPoly_add hL)

omit hL in
theorem coeff_modulus (m : Nat) : coeff (modulus L) m = (decide (L = m) != decide (0 = m)) := by
  have h1 : (1 : Poly) = X 0 := rfl
  rw [modulus, coeff_add, h1, coeff_X, coeff_X]; rfl

/-- Multiplying by `t` moves every coefficient up by one place, cyclically. -/
theorem ofPoly_shift (p : Poly) : ofPoly L (cons false p) = fun i => ofPoly L p (prev i) := by
  have hX : ∀ q : Poly, cons false q = X 1 * q := fun q => (X_mul 0 q).symm
  refine ofPoly_eq hL ?_
  have h1 := dvd_mul_left (X 1) (dvd_toPoly_ofPoly hL p)
  rw [mul_add, ← hX, ← hX] at h1
  generalize ofPoly L p = v at h1
  suffices h2 : modulus L ∣ cons false (toPoly v) + toPoly (L := L) fun i => v (prev i) by
    have := dvd_add h1 h2
    rwa [add_assoc, add_self_left] at this
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, (Nat.succ_pred_eq_of_pos hL).symm⟩
  have hw := size_toPoly (L := n + 1) fun i => v (prev i)
  have hv := size_toPoly v
  have e : cons false (toPoly v) + toPoly (L := n + 1) (fun i => v (prev i)) =
      smul (v (Fin.last n)) (modulus (n + 1)) := Poly.ext fun m => by
    have hs : ∀ (b : Bool) (q : Poly) (m : Nat), coeff (smul b q) m = (b && coeff q m) :=
      fun b q m => by cases b <;> rfl
    rw [coeff_add, hs, coeff_modulus]
    cases m with
    | zero =>
      rw [coeff_cons_zero, coeff_toPoly (L := n + 1) _ ⟨0, hL⟩]
      show (false ^^ v (Fin.last n)) = (v (Fin.last n) && true)
      cases v (Fin.last n) <;> rfl
    | succ m =>
      rw [coeff_cons_succ]
      by_cases h : m + 1 < n + 1
      · rw [coeff_toPoly (L := n + 1) _ ⟨m + 1, h⟩, coeff_toPoly v ⟨m, Nat.lt_of_succ_lt h⟩]
        have e1 : decide (n + 1 = m + 1) = false := decide_eq_false (Nat.ne_of_gt h)
        rw [e1]
        show (v ⟨m, _⟩ ^^ v ⟨m, _⟩) = (_ && (false != false))
        cases v ⟨m, _⟩ <;> cases v (Fin.last n) <;> rfl
      · rw [(size_le_iff _ _).mp hw (m + 1) (Nat.le_of_not_lt h)]
        by_cases h2 : n = m
        · subst h2
          have e1 : decide (n + 1 = n + 1) = true := decide_eq_true rfl
          rw [e1, show coeff (toPoly v) n = v (Fin.last n) from coeff_toPoly v (Fin.last n)]
          show (v (Fin.last n) ^^ false) = (_ && true)
          cases v (Fin.last n) <;> rfl
        · have h3 : n + 1 ≤ m :=
            Nat.lt_of_le_of_ne (Nat.le_of_succ_le_succ (Nat.le_of_not_lt h)) h2
          rw [(size_le_iff _ _).mp hv m h3]
          have e1 : decide (n + 1 = m + 1) = false := decide_eq_false fun e => h2 (Nat.succ.inj e)
          rw [e1]
          show (false ^^ false) = (_ && (false != false))
          cases v (Fin.last n) <;> rfl
  rw [e]
  cases v (Fin.last n)
  · exact dvd_zero _
  · exact dvd_refl _

omit hL in
theorem one_mul_cyc (y : Cyc L) : 1 * y = y := funext fun i => by
  have e : circulant (1 : Cyc L) = delta := funext fun i => funext fun j => by
    show decide ((i - j).val = 0) = _
    by_cases h : i = j
    · rw [h, delta_self]; exact decide_eq_true (sub_val_eq_zero.mpr rfl)
    · rw [delta_ne h]; exact decide_eq_false fun h' => h (sub_val_eq_zero.mp h')
  rw [mul_def, e]
  exact sum_delta_mul i y

omit hL in
theorem shift_mul_cyc (x y : Cyc L) :
    (fun i => x (prev i) : Cyc L) * y = fun i => (x * y) (prev i) := funext fun i =>
  sum_congr fun j => by
    show x (prev (i - j)) * y j = x (prev i - j) * y j
    rw [prev_sub]

omit hL in
theorem add_mul_cyc (x y z : Cyc L) : (x + y) * z = x * z + y * z := funext fun i => by
  show sum (fun j => (x (i - j) + y (i - j)) * z j) = _
  simp only [QldpcKunneth.add_mul, sum_add]; rfl

omit hL in
theorem zero_mul_cyc (z : Cyc L) : 0 * z = 0 := funext fun i => by
  show sum (fun j => 0 * z j) = _
  simp only [QldpcKunneth.zero_mul, sum_zero]; rfl

theorem ofPoly_one : ofPoly L 1 = 1 := by
  refine ofPoly_eq hL ?_
  have e : toPoly (1 : Cyc L) = 1 := by
    refine ext_of_size (size_toPoly _) hL fun i => ?_
    rw [coeff_toPoly, show (1 : Poly) = X 0 from rfl, coeff_X]
    exact decide_eq_decide.mpr eq_comm
  rw [e, add_self]; exact dvd_zero _

/-- The map from polynomials preserves products. -/
theorem ofPoly_mul (p q : Poly) : ofPoly L (p * q) = ofPoly L p * ofPoly L q := by
  induction p using cons_induction with
  | h0 => rw [(ofPoly_isAdd hL).map_zero, zero_mul_cyc]; exact (ofPoly_isAdd hL).map_zero
  | h b p ih =>
    rw [cons_mul, ofPoly_add hL, ofPoly_shift hL, ih, cons_split b p, ofPoly_add hL,
      ofPoly_shift hL, add_mul_cyc, shift_mul_cyc]
    congr 1
    cases b
    · show ofPoly L 0 = ofPoly L 0 * _
      rw [(ofPoly_isAdd hL).map_zero, zero_mul_cyc]
    · show ofPoly L q = ofPoly L 1 * _
      rw [ofPoly_one hL, one_mul_cyc]

end Positive

/-! ### Ring laws and the involution -/

/-- The involution that sends `t` to its inverse. -/
def flip (x : Cyc L) : Cyc L := fun i => x (opp i)

theorem eq_of_zero (h : L = 0) (x y : Cyc L) : x = y := by
  subst h; exact funext fun i => i.elim0

theorem mul_comm_cyc (x y : Cyc L) : x * y = y * x := by
  rcases Nat.eq_zero_or_pos L with hL | hL
  · exact eq_of_zero hL _ _
  · rw [← ofPoly_toPoly hL x, ← ofPoly_toPoly hL y, ← ofPoly_mul hL, ← ofPoly_mul hL,
      QldpcKunneth.mul_comm]

theorem mul_assoc_cyc (x y z : Cyc L) : x * y * z = x * (y * z) := by
  rcases Nat.eq_zero_or_pos L with hL | hL
  · exact eq_of_zero hL _ _
  · rw [← ofPoly_toPoly hL x, ← ofPoly_toPoly hL y, ← ofPoly_toPoly hL z, ← ofPoly_mul hL,
      ← ofPoly_mul hL, ← ofPoly_mul hL, ← ofPoly_mul hL, QldpcKunneth.mul_assoc]

/-- The transpose of a circulant matrix is the circulant matrix of the flipped element. -/
theorem circulant_transpose (x : Cyc L) : transpose (circulant x) = circulant (flip x) :=
  funext fun i => funext fun j => by
    show x (j - i) = x (opp (i - j))
    rw [opp_sub]

/-- The column of a circulant matrix is a product with a unit vector. -/
theorem circulant_col (x : Cyc L) (k : Fin L) : (fun i => circulant x i k) = x * (unit k : Cyc L) :=
  (mulVec_unit (circulant x) k).symm

/-- Circulant matrices multiply as ring elements do. -/
theorem circulant_mul (x y : Cyc L) : mulMat (circulant x) (circulant y) = circulant (x * y) :=
  funext fun i => funext fun k => by
    have h : (x * (y * (unit k : Cyc L))) i = (x * y * (unit k : Cyc L)) i := by rw [mul_assoc_cyc]
    rw [← circulant_col, ← circulant_col] at h
    exact h

theorem circulant_add (x y : Cyc L) (i j : Fin L) :
    circulant (x + y) i j = circulant x i j + circulant y i j := rfl

theorem circulant_injective {x y : Cyc L} (h : circulant x = circulant y) : x = y :=
  funext fun i => by
    have h0 : 0 < L := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    have e : i = i - ⟨0, h0⟩ := sub_unique (Or.inl rfl)
    have := congrFun (congrFun h i) ⟨0, h0⟩
    rw [e]; exact this

theorem flip_flip (x : Cyc L) : flip (flip x) = x := funext fun i => congrArg x (opp_opp i)

theorem flip_mul (x y : Cyc L) : flip (x * y) = flip x * flip y := by
  refine circulant_injective ?_
  rw [mul_comm_cyc (flip x), ← circulant_mul, ← circulant_transpose, ← circulant_transpose,
    ← circulant_transpose, ← circulant_mul]
  exact funext fun i => funext fun j => sum_congr fun k => QldpcKunneth.mul_comm _ _

instance : StarCommRing (Cyc L) where
  neg := id
  add_neg := add_self
  mul_assoc := mul_assoc_cyc
  mul_comm := mul_comm_cyc
  one_mul := one_mul_cyc
  mul_add x y z := by
    rw [mul_comm_cyc, add_mul_cyc, mul_comm_cyc y, mul_comm_cyc z]
  star := flip
  star_star := flip_flip
  star_add _ _ := rfl
  star_mul := flip_mul

theorem star_def (x : Cyc L) (i : Fin L) : star x i = x (opp i) := rfl

theorem star_unit_mul_unit (k : Fin L) : star (unit k : Cyc L) * (unit k : Cyc L) = 1 := by
  rw [← circulant_col]
  refine funext fun i => ?_
  show delta (opp (i - k)) k = decide (i.val = 0)
  rw [opp_sub]
  by_cases h : i.val = 0
  · have e : k - i = k := (sub_unique (Or.inl (by rw [h]; rfl))).symm
    rw [e, delta_self]; exact (decide_eq_true h).symm
  · rw [delta_ne, decide_eq_false h]
    · rfl
    · intro e
      have hk := sub_rel k i
      rw [e] at hk
      rcases hk with hk | hk
      · exact h (Nat.add_left_cancel (n := k.val) hk)
      · exact absurd (Nat.add_left_cancel hk) (Nat.ne_of_lt i.isLt)

theorem ofPoly_X_one : ∀ {L : Nat}, 0 < L → ∃ k : Fin L, ofPoly L (X 1) = unit k
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | 1, h => ⟨0, by
      rw [show X 1 = cons false 1 from rfl, ofPoly_shift h, ofPoly_one h]
      exact funext fun i => by revert i; decide⟩
  | n + 2, h => ⟨⟨1, Nat.succ_lt_succ (Nat.succ_pos n)⟩, by
      rw [show X 1 = cons false 1 from rfl, ofPoly_shift h, ofPoly_one h]
      refine funext fun i => ?_
      match i with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
      | ⟨i + 2, hi⟩ =>
        show (0 : Bool) = delta _ _
        exact (delta_ne fun e =>
          Nat.succ_ne_zero i (Nat.succ.inj (congrArg Fin.val e))).symm⟩

/-- The involution inverts the class of every power of `t`. As a ring homomorphism it is
determined by this property. -/
theorem star_X_mul_X (hL : 0 < L) : ∀ n, star (ofPoly L (X n)) * ofPoly L (X n) = 1
  | 0 => by
    show star (ofPoly L 1) * ofPoly L 1 = 1
    rw [ofPoly_one hL, star_one, one_mul]
  | n + 1 => by
    obtain ⟨k, hk⟩ := ofPoly_X_one hL
    have e : star (ofPoly L (X 1)) * ofPoly L (X 1) = 1 := by rw [hk]; exact star_unit_mul_unit k
    rw [X_add, ofPoly_mul hL, star_mul, mul_assoc, mul_left_comm (star (ofPoly L (X 1))), e,
      mul_one, star_X_mul_X hL n]

end Cyc

end QldpcKunneth
