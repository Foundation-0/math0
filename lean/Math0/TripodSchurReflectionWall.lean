prelude
import Init.Data.List.FinRange
import Init.Data.List.Perm
import Init.Data.List.Nat.Pairwise
import Init.Grind
import Init.Omega
import Init.RCases

/-!
# A star, reflections and the size of an edit

The star and edit bounds use rational coordinates and squared norms.
The permutation lift uses integers. Quadratic integer pairs encode the
silver ratio and the unit quaternions.
-/
set_option autoImplicit false
set_option warningAsError true

namespace Math0.TripodSchurReflectionWall

private theorem square (x : Rat) : 0 ≤ x * x := by
  rcases Rat.nonneg_total x with h | h
  · exact Rat.mul_nonneg h h
  · simpa only [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] using Rat.mul_nonneg h h

private theorem cancel {x y z : Rat} (h : 0 < x) (e : x * y = x * z) : y = z :=
  Rat.le_antisymm (Rat.le_of_mul_le_mul_left (by rw [e]; exact Rat.le_refl) h)
    (Rat.le_of_mul_le_mul_left (by rw [e]; exact Rat.le_refl) h)

def total {α : Type} (f : α → Rat) : List α → Rat
  | [] => 0
  | x :: xs => f x + total f xs

private theorem total_linear {α : Type} (l : List α) (f g : α → Rat) (b : Rat) :
    total (fun i => f i - b * g i) l = total f l - b * total g l := by
  induction l <;> simp only [total] <;> grind

private theorem total_nonneg {α : Type} (l : List α) (f : α → Rat)
    (h : ∀ x ∈ l, 0 ≤ f x) :
    0 ≤ total f l ∧ (total f l = 0 ↔ ∀ x ∈ l, f x = 0) := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    simp only [List.forall_mem_cons, total] at *
    obtain ⟨hl, he⟩ := ih h.2
    exact ⟨Rat.add_nonneg h.1 hl, by rw [← he]; grind⟩

/-! ## Pairwise wire length and the Schur complement -/

def pairs (f : Rat → Rat → Rat) : List Rat → Rat
  | [] => 0
  | a :: l => total (f a) l + pairs f l

def gap (a b : Rat) : Rat := (a - b) * (a - b) / (a * b)
def arms (l : List Rat) : Rat := total id l
def conductance (l : List Rat) : Rat := total (fun a => a⁻¹) l
def price (l : List Rat) : Rat := arms l - (conductance l)⁻¹
def wire := pairs (fun a b => a + b)
def Positive (l : List Rat) := ∀ a ∈ l, 0 < a

/-- Eliminate the second coordinate of [[s,t],[t,r]] by completing the square. -/
def schur (s t r : Rat) := s - t * r⁻¹ * t

theorem tripod_schur (l : List Rat) (h : 0 < conductance l) (z : Rat) :
    price l = schur (arms l) 1 (conductance l) ∧
    conductance l * price l = arms l * conductance l - 1 ∧
    arms l - 2*z + conductance l*z*z =
      price l + conductance l * ((z - (conductance l)⁻¹) * (z - (conductance l)⁻¹)) := by
  have := Rat.mul_inv_cancel (conductance l) (by grind)
  unfold price schur
  grind

private theorem row_gap (a : Rat) (l : List Rat) (ha : 0 < a) (hl : Positive l) :
    total (gap a) l = a * conductance l + a⁻¹ * arms l - 2 * l.length := by
  induction l with
  | nil => simp [arms, conductance, total]; grind
  | cons b l ih =>
    simp only [Positive, List.forall_mem_cons] at hl
    have e : gap a b = a * b⁻¹ + a⁻¹ * b - 2 := by
      have := Rat.mul_inv_cancel a (by grind)
      have := Rat.mul_inv_cancel b (by grind)
      rw [gap, Rat.div_def, Rat.inv_mul_rev]
      grind
    rw [total, e, ih hl.2, List.length_cons, Rat.natCast_add]
    simp only [conductance, arms, total, id]
    grind

theorem lagrange (l : List Rat) (hl : Positive l) :
    arms l * conductance l - (l.length : Rat)^2 = pairs gap l := by
  induction l with
  | nil => decide +kernel
  | cons a l ih =>
    simp only [Positive, List.forall_mem_cons] at hl
    rw [pairs, row_gap a l hl.1 hl.2, ← ih hl.2, List.length_cons, Rat.natCast_add]
    have := Rat.mul_inv_cancel a (by grind)
    simp only [conductance, arms, total, id]
    grind

theorem gap_zero (l : List Rat) (hl : Positive l) :
    0 ≤ pairs gap l ∧ (pairs gap l = 0 ↔ l.Pairwise Eq) := by
  induction l with
  | nil => simp [pairs]
  | cons a l ih =>
    simp only [Positive, List.forall_mem_cons] at hl
    have pos (b) (hb : b ∈ l) : 0 < (a*b)⁻¹ := Rat.inv_pos.mpr (Rat.mul_pos hl.1 (hl.2 b hb))
    obtain ⟨hr, er⟩ := total_nonneg l (gap a) (fun b hb => by
      rw [gap, Rat.div_def]
      exact Rat.mul_nonneg (square _) (Rat.le_of_lt (pos b hb)))
    have zero (b) (hb : b ∈ l) : gap a b = 0 ↔ a = b := by
      have := pos b hb
      rw [gap, Rat.div_def, Rat.mul_eq_zero, Rat.mul_eq_zero]
      clear pos; grind
    obtain ⟨ht, et⟩ := ih hl.2
    rw [pairs, List.pairwise_cons]
    refine ⟨Rat.add_nonneg hr ht, ?_⟩
    have ez : total (gap a) l = 0 ↔ ∀ b ∈ l, a = b :=
      er.trans (forall_congr' fun b => forall_congr' fun hb => zero b hb)
    rw [← et, ← ez]
    grind

theorem wire_count (l : List Rat) : wire l = (l.length - (1 : Rat)) * arms l := by
  have row (a : Rat) (xs : List Rat) :
      total (fun b => a + b) xs = xs.length * a + arms xs := by
    unfold arms
    induction xs <;> simp only [total, List.length_cons, List.length_nil, Rat.natCast_add, id] <;> grind
  unfold wire arms at *
  induction l with
  | nil => simp [pairs, total]
  | cons a l ih =>
    rw [pairs, row, ih, List.length_cons, Rat.natCast_add]
    simp only [total, id]
    grind

private theorem conductance_pos (l : List Rat) (hl : Positive l) (hn : 2 ≤ l.length) :
    0 < conductance l := by
  cases l with
  | nil => contradiction
  | cons a l =>
    simp only [Positive, List.forall_mem_cons] at hl
    have h := (total_nonneg l (fun b => b⁻¹)
      (fun b hb => Rat.le_of_lt (Rat.inv_pos.mpr (hl.2 b hb)))).1
    have := Rat.inv_pos.mpr hl.1
    rw [conductance, total]
    grind

theorem schur_minimum (l : List Rat) (hl : Positive l) (hn : 2 ≤ l.length) (z : Rat) :
    price l ≤ arms l - 2*z + conductance l*z*z ∧
    (price l = arms l - 2*z + conductance l*z*z ↔ z = (conductance l)⁻¹) := by
  have h := conductance_pos l hl hn
  rw [(tripod_schur l h z).2.2]
  have hp := Rat.mul_nonneg (Rat.le_of_lt h) (square (z - (conductance l)⁻¹))
  have hz := Rat.mul_eq_zero (a := conductance l)
    (b := (z - (conductance l)⁻¹) * (z - (conductance l)⁻¹))
  rw [Rat.mul_eq_zero] at hz
  grind

/-- The exact excess over the proposed lower bound after clearing denominators. -/
theorem price_gap (l : List Rat) (hl : Positive l) (hn : 2 ≤ l.length) :
    conductance l * ((l.length : Rat)^2 * price l -
      ((l.length : Rat)^2 - 1) * arms l) = pairs gap l := by
  have := (tripod_schur l (conductance_pos l hl hn) 0).2.1
  rw [← lagrange l hl]
  grind

def Sharp (l : List Rat) (k : Rat) : Prop :=
  (k^2 - 1) * arms l ≤ k^2 * price l ∧
  ((k^2 - 1) * arms l = k^2 * price l ↔ l.Pairwise Eq)

theorem price_bound (l : List Rat) (hl : Positive l) (hn : 2 ≤ l.length) :
    Sharp l l.length := by
  have hc := conductance_pos l hl hn
  have hg := price_gap l hl hn
  obtain ⟨hp, he⟩ := gap_zero l hl
  unfold Sharp
  constructor
  · apply Rat.le_of_mul_le_mul_left _ hc
    grind
  · rw [← he, ← hg, Rat.mul_eq_zero]
    grind

theorem price_two (a b : Rat) (h : Positive [a,b]) : Sharp [a,b] 2 :=
  price_bound _ h (by simp)
theorem price_three (a b c : Rat) (h : Positive [a,b,c]) : Sharp [a,b,c] 3 :=
  price_bound _ h (by simp)
theorem price_four (a b c d : Rat) (h : Positive [a,b,c,d]) : Sharp [a,b,c,d] 4 :=
  price_bound _ h (by simp)

private theorem repeated (n : Nat) (a : Rat) (f : Rat → Rat) :
    total f (List.replicate n a) = n * f a := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [List.replicate_succ, total, ih, Rat.natCast_add]; grind

def equalStar (n : Nat) := List.replicate n ((n : Rat) / ((n : Rat)^2 - 1))

private theorem sizes {n : Nat} (hn : 2 ≤ n) :
    1 < (n : Rat) ∧ 0 < (n : Rat)^2 - 1 := by
  have hk : ((1 : Nat) : Rat) < n := Rat.natCast_lt_natCast.mpr hn
  have h : 1 < (n : Rat) := hk
  have := Rat.mul_pos (a := (n : Rat) - 1) (b := (n : Rat) + 1) (by grind) (by grind)
  grind

theorem symmetric_optimum (n : Nat) (hn : 2 ≤ n) :
    Positive (equalStar n) ∧ price (equalStar n) = 1 ∧
    ((n : Rat)^2 - 1) * arms (equalStar n) = (n : Rat)^2 ∧
    ((n : Rat) + 1) * wire (equalStar n) = (n : Rat)^2 := by
  obtain ⟨hk, hd⟩ := sizes hn
  have he : Positive (equalStar n) := by
    intro x hx
    rw [equalStar, List.mem_replicate] at hx
    rw [hx.2, Rat.div_def]
    exact Rat.mul_pos (by grind) (Rat.inv_pos.mpr hd)
  have hl : (equalStar n).length = n := List.length_replicate
  have ha : ((n : Rat)^2 - 1) * arms (equalStar n) = (n : Rat)^2 := by
    rw [arms, equalStar, repeated, id]
    have := Rat.div_mul_cancel (a := (n : Rat)) (b := (n : Rat)^2 - 1) (by grind)
    grind
  have eq := (price_bound _ he (hl.symm ▸ hn : 2 ≤ (equalStar n).length)).2.mpr
    (List.pairwise_replicate.mpr (Or.inr rfl))
  rw [hl, ha] at eq
  refine ⟨he, cancel (x := (n : Rat)^2) (by grind) (by grind), ha, ?_⟩
  rw [wire_count, hl]
  grind

/-- Under unit price, equality in the pairwise wire bound fixes every arm. -/
theorem unit_wire (l : List Rat) (hl : Positive l) (hn : 2 ≤ l.length) (h : price l ≤ 1) :
    (l.length + (1 : Rat)) * wire l ≤ (l.length : Rat)^2 ∧
    ((l.length + (1 : Rat)) * wire l = (l.length : Rat)^2 ↔ l = equalStar l.length) := by
  obtain ⟨hk, hd⟩ := sizes hn
  obtain ⟨hb, he⟩ := price_bound l hl hn
  have hu := Rat.mul_le_mul_of_nonneg_left (c := (l.length : Rat)^2) h (by grind)
  have hw := wire_count l
  refine ⟨by rw [hw]; grind, ?_, fun e => ?_⟩
  · intro e
    have hp := he.mp (by grind)
    have ha : ((l.length : Rat)^2 - 1) * arms l = (l.length : Rat)^2 := by grind
    have hs := (symmetric_optimum _ hn).2.2.1
    have same := cancel hd (ha.trans hs.symm)
    cases l with
    | nil => contradiction
    | cons a l =>
      have rep : a :: l = List.replicate (a :: l).length a := by
        have all := (List.pairwise_cons.mp hp).1
        exact List.eq_replicate_iff.mpr ⟨rfl, by simp; grind⟩
      have er := congrArg arms rep
      rw [arms, arms, repeated, id] at er
      rw [arms, arms, equalStar, repeated, id, er] at same
      have := cancel (by grind) same
      unfold equalStar
      exact rep.trans (congrArg (List.replicate _) this)
  · exact (congrArg (fun s => (l.length + (1 : Rat)) * wire s) e).trans
      (symmetric_optimum _ hn).2.2.2

theorem unit_arm_sum (l : List Rat) (hl : Positive l) (hn : 2 ≤ l.length) (h : price l ≤ 1) :
    ((l.length : Rat)^2 - 1) * arms l ≤ (l.length : Rat)^2 := by
  have hw := (unit_wire l hl hn h).1
  rw [wire_count] at hw
  grind

theorem gw_coincidence (n : Nat) (hn : 2 ≤ n) :
    4 * wire (equalStar n) = (n : Rat)^2 ↔ n = 3 := by
  have hw := (symmetric_optimum n hn).2.2.2
  have hd := (sizes hn).2
  constructor
  · intro e
    have h : 0 < wire (equalStar n) := by grind
    have hh : (n : Rat) = 3 := cancel h (by grind)
    exact Rat.natCast_inj.mp hh
  · rintro rfl
    decide +kernel

/-- Side 3/4, midpoint at the hub. The flat price divides perimeter by 9/8. -/
theorem apollonius :
    (3/8 : Rat)^2 - ((1/2)*((3/4)^2 + (3/4)^2) - (1/4)*(3/4)^2) = -9/32 ∧
    (-9/32 : Rat) < 0 ∧ wire (equalStar 3) = 9/4 ∧
    wire (equalStar 3) / (9/8) = 2 ∧ 2 < wire (equalStar 3) := by decide +kernel

/-! ## Rational vectors and rank one maps -/

abbrev Vec (n : Nat) := Fin n → Rat
abbrev Mat (m n : Nat) := Fin m → Vec n
variable {n m : Nat}

def dot (u x : Vec n) := total (fun i => u i * x i) (List.finRange n)
def mv (A : Mat m n) (x : Vec n) : Vec m := fun i => dot (A i) x
def basis (i : Fin n) : Vec n := fun j => if i = j then 1 else 0
def step (b : Rat) (u x : Vec n) : Vec n := fun i => x i - b * dot u x * u i

theorem dot_comm (x y : Vec n) : dot x y = dot y x := by
  unfold dot
  simp only [Rat.mul_comm]

theorem dot_sub (x y z : Vec n) (b : Rat) :
    dot x (fun i => y i - b * z i) = dot x y - b * dot x z := by
  unfold dot
  rw [← total_linear]
  congr 1
  funext i
  grind

theorem dot_scale (x y : Vec n) (b : Rat) :
    dot x (fun i => b * y i) = b * dot x y := by
  unfold dot
  generalize List.finRange n = l
  induction l <;> simp only [total] <;> grind

theorem dot_zero (x : Vec n) : dot x (fun _ => 0) = 0 := by
  simpa using dot_scale x x 0

theorem dot_nonneg (x : Vec n) : 0 ≤ dot x x :=
  (total_nonneg _ (fun i => x i * x i) (fun _ _ => square _)).1

theorem dot_eq_zero (x : Vec n) (h : dot x x = 0) : x = fun _ => 0 := by
  funext i
  have e := (total_nonneg _ (fun j => x j * x j) (fun _ _ => square _)).2.mp
    h i (List.mem_finRange i)
  exact (Rat.mul_eq_zero.mp e).elim id id

private theorem select (i : Fin n) (x : Vec n) (l : List (Fin n)) (h : l.Nodup) :
    total (fun j => basis i j * x j) l = if i ∈ l then x i else 0 := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    rw [List.nodup_cons] at h
    rw [total, ih h.2, basis]
    by_cases ha : i = a
    · subst a; simp [h.1, Rat.add_zero]
    · simp [ha, Rat.zero_add]

theorem dot_basis (i : Fin n) (x : Vec n) : dot (basis i) x = x i := by
  rw [dot, select _ _ _ (List.nodup_finRange _), if_pos (List.mem_finRange i)]

/-- A map is orthogonal when its column Gram matrix is the identity.
The stronger dot product condition includes all pairs of basis vectors. -/
def Isometry (Q : Vec n → Vec n) := ∀ x y, dot (Q x) (Q y) = dot x y

theorem transpose_mul (Q : Vec n → Vec n) (h : Isometry Q) (i j : Fin n) :
    dot (Q (basis i)) (Q (basis j)) = if i = j then 1 else 0 := by
  rw [h, dot_comm, dot_basis, basis]

theorem reflection (u : Vec n) (b : Rat) (hb : b * dot u u = 2) :
    Isometry (step b u) := by
  intro x y
  unfold step
  rw [dot_sub, dot_comm, dot_sub, dot_comm (fun i => x i - _ * u i) u, dot_sub, dot_comm y x, dot_comm y u]
  grind

theorem householder_norm (u x : Vec n) (h : dot u u = 1) :
    dot (step 2 u x) (step 2 u x) = dot x x :=
  reflection u 2 (by grind) x x

theorem cauchy (x y : Vec n) : dot x y * dot x y ≤ dot x x * dot y y := by
  by_cases hz : dot y y = 0
  · rw [dot_eq_zero y hz, dot_zero, dot_zero]; grind
  have h := Rat.lt_of_le_of_ne (dot_nonneg y) (Ne.symm hz)
  have t := dot_nonneg (fun i => dot y y * x i - dot x y * y i)
  rw [dot_sub, dot_scale, dot_comm (fun i => _ - _ * y i) x, dot_sub, dot_scale,
      dot_comm (fun i => _ - _ * y i) y, dot_sub, dot_scale, dot_comm y x] at t
  apply Rat.le_of_mul_le_mul_left _ h
  grind

/-! ## Determinants by Laplace expansion

`expand u f` adds row u to a minor f. Passing an index to the next
column changes the sign and keeps that index for the smaller minor.
-/

section Expansion
variable {R : Type} [Zero R] [Mul R] [Sub R]

def expand (u : Fin n → R) (f : List (Fin n) → R) : List (Fin n) → R
  | [] => 0
  | i :: js => u i * f js - expand u (fun l => f (i :: l)) js

def minor [OfNat R 1] : List (Fin n → R) → List (Fin n) → R
  | [] => fun l => if l.isEmpty then 1 else 0
  | x :: xs => expand x (minor xs)

def det [OfNat R 1] (A : Fin n → Fin n → R) : R :=
  minor ((List.finRange n).map A) (List.finRange n)
end Expansion

abbrev Form (n : Nat) := List (Fin n) → Rat

private theorem expand_linear (u : Vec n) (f g : Form n) (b : Rat) (l : List (Fin n)) :
    expand u (fun js => f js - b * g js) l = expand u f l - b * expand u g l := by
  induction l generalizing f g with
  | nil => simp [expand]; grind
  | cons i l ih => rw [expand, expand, expand, ih (fun js => f (i::js)) (fun js => g (i::js))]; grind

private theorem expand_row (u v : Vec n) (f : Form n) (b : Rat) (l : List (Fin n)) :
    expand (fun i => u i - b * v i) f l = expand u f l - b * expand v f l := by
  induction l generalizing f with
  | nil => simp [expand]; grind
  | cons i l ih => rw [expand, expand, expand, ih]; grind

private theorem expand_neg (u : Vec n) (f : Form n) (l : List (Fin n)) :
    expand u (fun js => - f js) l = - expand u f l := by
  induction l generalizing f with
  | nil => rw [expand, expand]; grind
  | cons i l ih => rw [expand, expand, ih (fun js => f (i::js))]; grind

private theorem expand_comb (u : Vec n) (f g : Form n) (a : Rat) (l : List (Fin n)) :
    expand u (fun r => a * f r - g r) l = a * expand u f l - expand u g l := by
  induction l generalizing f g with
  | nil => simp [expand]; grind
  | cons j l ih => rw [expand, expand, expand, ih (fun r => f (j::r)) (fun r => g (j::r))]; grind

private theorem expand_swap (u v : Vec n) (f : Form n) (l : List (Fin n)) :
    expand u (expand v f) l = - expand v (expand u f) l := by
  induction l generalizing f with
  | nil => rw [expand, expand]; grind
  | cons i l ih =>
    simp only [expand]
    rw [expand_comb, expand_comb, ih]
    grind

private def Alternating (f : Form n) :=
  ∀ (p : List (Fin n)) i j l, f (p ++ i :: j :: l) = - f (p ++ j :: i :: l)

private theorem expand_alt (u : Vec n) (f : Form n) (h : Alternating f) :
    Alternating (expand u f) := by
  intro p i j l
  induction p generalizing f with
  | nil =>
    have e : (fun r => f (i :: j :: r)) = fun r => - f (j :: i :: r) :=
      funext (h [] i j)
    simp only [List.nil_append, expand, e, expand_neg]
    grind
  | cons a p ih =>
    simp only [List.cons_append, expand]
    rw [h, ih (fun r => f (a::r)) (fun q => h (a::q))]
    grind

private theorem minor_alt (rows : List (Vec n)) : Alternating (minor rows) := by
  induction rows with
  | nil => intro p i j l; simp [minor]
  | cons x xs ih => exact expand_alt x _ ih

private theorem duplicate (f : Form n) (h : Alternating f) (p : List (Fin n)) (i : Fin n)
    (l : List (Fin n)) (hi : i ∈ l) : f (p ++ i :: l) = 0 := by
  induction l generalizing p with
  | nil => contradiction
  | cons j l ih =>
    rcases List.mem_cons.mp hi with rfl | hmem
    · have := h p i i l
      grind
    · rw [h]
      have e := ih (p ++ [j]) hmem
      simp only [List.append_assoc, List.cons_append, List.nil_append] at e
      grind

private theorem expand_vanish (u : Vec n) (f : Form n) (l : List (Fin n))
    (h : ∀ j ∈ l, u j = 0) : expand u f l = 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih =>
    rw [List.forall_mem_cons] at h
    rw [expand, h.1, ih _ h.2]
    grind

theorem det_identity (l : List (Fin n)) (h : l.Nodup) : minor (l.map basis) l = 1 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons, minor, expand, ih h.2, expand_vanish _ _ _ (by
      intro j hj
      exact if_neg (show i ≠ j from fun e => h.1 (e.symm ▸ hj)))]
    rw [basis, if_pos rfl]
    grind

/-- Insert a row direction into the first column argument by linearity. -/
private def contract (v : Vec n) (f : Form n) : Form n :=
  fun l => total (fun i => v i * f (i :: l)) (List.finRange n)

private theorem expand_sum (u v : Vec n) (f : Form n) (l is : List (Fin n)) :
    expand u (fun r => total (fun i => v i * f (i :: r)) is) l =
    total (fun i => v i * expand u (fun r => f (i :: r)) l) is := by
  induction is with
  | nil =>
    simp only [total]
    induction l <;> simp only [expand] <;> grind
  | cons a is ih =>
    simp only [total]
    rw [← ih]
    clear ih
    have lin (s t : Form n) :
        expand u (fun r => v a * s r + t r) l = v a * expand u s l + expand u t l := by
      induction l generalizing s t with
      | nil => simp [expand]; grind
      | cons j l ih => rw [expand, expand, expand, ih (fun r => s (j::r)) (fun r => t (j::r))]; grind
    exact lin (fun r => f (a::r)) (fun r => total (fun i => v i * f (i::r)) is)

private theorem contraction (u v : Vec n) (f : Form n) (l : List (Fin n)) :
    contract v (expand u f) l = dot v u * f l - expand u (contract v f) l := by
  unfold contract dot
  rw [expand_sum]
  generalize List.finRange n = is
  simp only [expand]
  induction is <;> simp only [total] <;> grind

private theorem expand_twice (u : Vec n) (f : Form n) : expand u (expand u f) = fun _ => 0 := by
  funext l
  have := expand_swap u u f l
  grind

private theorem minor_step (b : Rat) (u : Vec n) (rows : List (Vec n)) :
    minor (rows.map (step b u)) = fun l =>
      minor rows l - b * expand u (contract u (minor rows)) l := by
  induction rows with
  | nil =>
    funext l
    rw [List.map_nil]
    have e : contract u (minor []) = fun _ => 0 := by
      funext r
      unfold contract
      generalize List.finRange n = is
      induction is <;> simp_all [total, minor, Rat.zero_add]
    rw [e]
    have z : expand u (fun _ => 0) l = 0 := by
      induction l <;> simp only [expand] <;> grind
    rw [z]
    grind
  | cons x rows ih =>
    funext l
    rw [List.map_cons, minor, ih, minor]
    unfold step
    rw [expand_row, expand_linear, expand_linear,
      expand_twice, expand_swap x u]
    have e : contract u (expand x (minor rows)) = fun r =>
        dot u x * minor rows r - expand x (contract u (minor rows)) r :=
      funext (contraction x u _)
    rw [e]
    rw [expand_comb]
    grind

/-- Right multiplication by I - b uuᵀ, with no nonsingularity assumption on A. -/
theorem det_step (b : Rat) (u : Vec n) (A : Mat n n) :
    det (fun i => step b u (A i)) = (1 - b * dot u u) * det A := by
  let l := List.finRange n
  let f := minor (l.map A)
  have hz : contract u (expand u f) l = 0 := by
    have h : Alternating (expand u f) := expand_alt u f (minor_alt _)
    have e : (fun i => u i * expand u f (i::l)) = fun _ => 0 := by
      funext i
      have he : expand u f (i::l) = 0 := duplicate _ h [] i l (List.mem_finRange i)
      simp [he]
    rw [contract, e]
    generalize List.finRange n = is
    induction is <;> simp_all only [total, Rat.zero_add]
  rw [contraction] at hz
  change minor (l.map (step b u ∘ A)) l = (1 - b * dot u u) * f l
  rw [← List.map_map, minor_step]
  change f l - b * expand u (contract u f) l = _
  grind

def rankOne (b : Rat) (u : Vec n) : Mat n n := fun i => step b u (basis i)

theorem rankOne_apply (b : Rat) (u x : Vec n) : mv (rankOne b u) x = step b u x := by
  funext i
  unfold mv rankOne step
  rw [dot_comm, dot_sub, dot_comm _ (basis i), dot_basis,
      dot_comm _ (basis i), dot_basis, dot_comm x u]
  grind

theorem rankOne_det (b : Rat) (u : Vec n) : det (rankOne b u) = 1 - b * dot u u := by
  unfold rankOne
  rw [det_step]
  have h : det (@basis n) = 1 := det_identity _ (List.nodup_finRange n)
  rw [h, Rat.mul_one]

theorem householder_det (u : Vec n) (h : dot u u = 1) : det (rankOne 2 u) = -1 := by
  rw [rankOne_det, h]
  decide +kernel

theorem positive_gate (u : Vec n) (h : dot u u = 1) (b : Rat) (hb : b < 1) :
    0 < det (rankOne b u) := by rw [rankOne_det, h]; grind

/-- Apply the left projection to every column, then the right one to every row. -/
def twoSided (v : Vec n) (A : Mat n n) (k : Vec n) : Mat n n :=
  fun i => step 1 k (fun j => step 1 v (fun r => A r j) i)

theorem rank_collapse (v k : Vec n) (A : Mat n n) (hk : dot k k = 1) :
    det (twoSided v A k) = 0 ∧ k ≠ (fun _ => 0) ∧
    mv (twoSided v A k) k = mv (twoSided v A k) (fun _ => 0) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold twoSided
    rw [det_step 1 k (fun i j => step 1 v (fun r => A r j) i), hk]
    grind
  · intro e
    rw [e, dot_zero] at hk
    contradiction
  · funext i
    simp only [mv, dot_zero, twoSided]
    unfold step
    rw [dot_comm, dot_sub, hk]
    grind

/-! ## The integral lift and permutations of five letters -/

abbrev Index := Fin 5
abbrev Z5 := Index → Int
abbrev M5 := Index → Z5
def eye (i j : Index) : Int := if i = j then 1 else 0
def lift5 (i j : Index) : Int := 5 * eye i j - 2
def sum5 (x : Z5) := ((List.finRange 5).map x).sum
def act5 (A : M5) (x : Z5) : Z5 := fun i => sum5 (fun j => A i j * x j)
def mul5 (A B : M5) : M5 := fun i j => sum5 (fun k => A i k * B k j)

theorem lift_square : ∀ i j, mul5 lift5 lift5 i j = 25 * eye i j ∧
    lift5 i j = lift5 j i := by decide +kernel

theorem lift_determinant : det lift5 = -(5^5 : Int) ∧ det lift5 = -3125 := by
  decide +kernel

def H₁ : Mat 5 5 := fun i j => (lift5 i j : Rat) / 5

theorem lift_normalized : H₁ = rankOne (2/5) (fun _ => 1) ∧ det H₁ = -1 := by
  have e : H₁ = rankOne (2/5) (fun _ => 1) := by
    funext i j
    unfold H₁ rankOne step
    rw [dot_comm, dot_basis]
    unfold lift5 basis eye
    split <;> dsimp only <;> decide +kernel
  rw [e, rankOne_det]
  exact ⟨rfl, by decide +kernel⟩

private theorem sum5_delta :
    ∀ (i : Index), ∀ x : Z5, sum5 (fun j => eye i j * x j) = x i := by
  intro i x
  have aux (l : List Index) (h : l.Nodup) :
      (l.map (fun j => eye i j * x j)).sum = if i ∈ l then x i else 0 := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.nodup_cons] at h
      rw [List.map_cons, List.sum_cons, ih h.2, eye]
      by_cases ha : i = a
      · subst a; simp [h.1]
      · simp [ha]
  rw [sum5, aux _ (List.nodup_finRange _), if_pos (List.mem_finRange i)]

theorem lift_action (x : Z5) (i : Index) : act5 lift5 x i = 5 * x i - 2 * sum5 x := by
  have eq : List.finRange 5 = [0,1,2,3,4] := by decide
  have h := sum5_delta i x
  simp only [act5, lift5, sum5, eq, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil] at *
  grind

theorem lift_standard (x : Z5) (h : sum5 x = 0) : act5 lift5 x = fun i => 5 * x i := by
  funext i
  rw [lift_action, h]
  omega

theorem lift_ones : ∀ i, act5 lift5 (fun _ => 1) i = -5 := by decide +kernel

structure Perm5 where
  p : Index → Index
  perm : ((List.finRange 5).map p).Perm (List.finRange 5)

def permutation (σ : Perm5) : M5 := fun i => eye (σ.p i)
def signedPermutation (σ : Perm5) (flip : Index → Bool) : M5 :=
  fun i j => if flip i then -permutation σ i j else permutation σ i j

private theorem perm_sum {l r : List Int} (h : l.Perm r) : l.sum = r.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons, ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih jh => exact ih.trans jh

theorem commute (σ : Perm5) : mul5 lift5 (permutation σ) = mul5 (permutation σ) lift5 := by
  funext i j
  have col : sum5 (fun k => permutation σ k j) = 1 := by
    have h := perm_sum (σ.perm.map (fun r => eye r j))
    rw [List.map_map] at h
    exact h.trans ((show ∀ t, ((List.finRange 5).map (fun r => eye r t)).sum = 1 by
      decide +kernel) j)
  change act5 lift5 (fun k => permutation σ k j) i =
    sum5 (fun k => eye (σ.p i) k * lift5 k j)
  rw [lift_action, col, sum5_delta (σ.p i) (fun k => lift5 k j)]
  unfold permutation lift5
  grind

/-- Parity by adjacent swaps. Cons keeps the sign and composition multiplies it. -/
inductive Reorder : List Index → List Index → Int → Prop
  | nil : Reorder [] [] 1
  | cons {l r s} (x) : Reorder l r s → Reorder (x::l) (x::r) s
  | swap (x y l) : Reorder (y::x::l) (x::y::l) (-1)
  | trans {l r t a b} : Reorder l r a → Reorder r t b → Reorder l t (a*b)

def Odd (σ : Perm5) := Reorder ((List.finRange 5).map σ.p) (List.finRange 5) (-1)

private theorem parity {l r : List Index} (h : l.Perm r) : ∃ s, Reorder l r s := by
  induction h with
  | nil => exact ⟨_, .nil⟩
  | cons x _ ih => obtain ⟨_, hs⟩ := ih; exact ⟨_, .cons x hs⟩
  | swap => exact ⟨_, .swap ..⟩
  | trans _ _ ih jh =>
    obtain ⟨_, hs⟩ := ih
    obtain ⟨_, ht⟩ := jh
    exact ⟨_, .trans hs ht⟩

private theorem reorder_sign {l r s} (h : Reorder l r s) : s = 1 ∨ s = -1 := by
  induction h <;> grind

private theorem reorder_map (p : Index → Index) {l r s} (h : Reorder l r s) :
    Reorder (l.map p) (r.map p) s := by
  induction h with
  | nil => exact .nil
  | cons _ _ ih => exact .cons _ ih
  | swap => exact .swap ..
  | trans _ _ ih jh => exact .trans ih jh

private theorem zcomb (u : Z5) (f g : List Index → Int) (a b : Int) (l : List Index) :
    expand u (fun r => a * f r - b * g r) l = a * expand u f l - b * expand u g l := by
  induction l generalizing f g with
  | nil => simp [expand]
  | cons j l ih => rw [expand, expand, expand, ih (fun r => f (j::r)) (fun r => g (j::r))]; grind

private theorem zscale (u : Z5) (f : List Index → Int) (a b : Int) (l : List Index) :
    expand (fun i => a * u i) (fun r => b * f r) l = (a*b) * expand u f l := by
  induction l generalizing f with
  | nil => simp [expand]
  | cons j l ih => rw [expand, expand, ih (fun r => f (j::r))]; grind

private theorem zswap (u v : Z5) (f : List Index → Int) (l : List Index) :
    expand u (expand v f) l = - expand v (expand u f) l := by
  induction l generalizing f with
  | nil => simp [expand]
  | cons i l ih =>
    simp only [expand]
    have h (x y : Z5) := zcomb x f (expand y (fun r => f (i::r))) (y i) 1 l
    simp only [Int.one_mul] at h
    rw [h, h, ih]
    grind

private theorem signed_rows {l r s} (h : Reorder l r s) (cols : List Index) :
    minor (l.map eye) cols = s * minor (r.map eye) cols := by
  induction h generalizing cols with
  | nil => simp
  | cons x _ ih =>
    simp only [List.map_cons, minor, funext ih]
    simpa only [Int.one_mul] using zscale (eye x) _ 1 _ cols
  | swap => simp only [List.map_cons, minor]; rw [zswap]; grind
  | trans _ _ ih jh => rw [ih, jh, Int.mul_assoc]

theorem permutation_sign (σ : Perm5) {s : Int}
    (h : Reorder ((List.finRange 5).map σ.p) (List.finRange 5) s) :
    det (permutation σ) = s := by
  have e := signed_rows h (List.finRange 5)
  rw [List.map_map, show minor ((List.finRange 5).map eye) (List.finRange 5) = 1 by
    decide +kernel, Int.mul_one] at e
  exact e

theorem odd_det (σ : Perm5) (h : Odd σ) : det (permutation σ) = -1 :=
  permutation_sign σ h

def swap01 : Perm5 where
  p i := if i = 0 then 1 else if i = 1 then 0 else i
  perm := List.Perm.swap 0 1 [2,3,4]

theorem swap01_odd : Odd swap01 := Reorder.swap 0 1 [2,3,4]

/-- A positive determinant cannot be the sign character, even without
assuming that the assignment respects multiplication. -/
theorem sign_obstruction {G : Type} (D : G → Rat) (pos : ∀ g, 0 < D g) (ρ : Perm5 → G) :
    ¬ ∀ σ, D (ρ σ) = ((det (permutation σ) : Int) : Rat) := by
  intro he
  have h := pos (ρ swap01)
  rw [he, odd_det _ swap01_odd] at h
  revert h
  decide +kernel

/-- Multiplication acts on row selectors in reverse order. -/
def product (σ τ : Perm5) : Perm5 where
  p := τ.p ∘ σ.p
  perm := by rw [← List.map_map]; exact (σ.perm.map τ.p).trans τ.perm

private theorem sign_product (σ τ : Perm5) :
    det (permutation (product σ τ)) = det (permutation σ) * det (permutation τ) := by
  obtain ⟨s, hs⟩ := parity σ.perm
  obtain ⟨t, ht⟩ := parity τ.perm
  rw [permutation_sign σ hs, permutation_sign τ ht]
  apply permutation_sign
  have := (reorder_map τ.p hs).trans ht
  rw [List.map_map] at this
  exact this

/-- The sign twist is a faithful positive-determinant representation in odd dimension. -/
def twist (σ : Perm5) : M5 := fun i j => det (permutation σ) * permutation σ i j

private theorem det_scale (A : M5) (s : Int) :
    det (fun i j => s * A i j) = s^5 * det A := by
  have aux (l : List Index) (cols : List Index) :
      minor (l.map (fun i j => s * A i j)) cols = s^l.length * minor (l.map A) cols := by
    induction l generalizing cols with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, minor, funext ih, List.length_cons, Int.pow_succ]
      rw [zscale, Int.mul_comm s]
  exact aux _ _

theorem twist_positive (σ : Perm5) : det (twist σ) = 1 := by
  obtain ⟨s, hs⟩ := parity σ.perm
  unfold twist
  rw [det_scale, permutation_sign _ hs]
  rcases reorder_sign hs with rfl | rfl <;> decide

theorem twist_product (σ τ : Perm5) : twist (product σ τ) = mul5 (twist σ) (twist τ) := by
  funext i j
  unfold twist mul5
  rw [sign_product]
  have e (s t : Int) (x : Z5) (k : Index) :
      sum5 (fun r => s * eye k r * (t * x r)) = s * t * x k := by
    have eq : List.finRange 5 = [0,1,2,3,4] := by decide
    have h := sum5_delta k x
    simp only [sum5, eq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at *
    rw [← h]
    grind
  exact (e _ _ (fun r => permutation τ r j) (σ.p i)).symm

theorem twist_readout (σ : Perm5) (i : Index) : sum5 (twist σ i) = det (permutation σ) := by
  have h := sum5_delta (σ.p i) (fun _ => det (permutation σ))
  rw [← h]
  apply congrArg sum5
  funext j
  exact Int.mul_comm _ _

theorem twist_faithful (σ τ : Perm5) (h : twist σ = twist τ) : σ = τ := by
  have same : σ.p = τ.p := by
    funext i
    have e := congrFun (congrFun h i) (σ.p i)
    unfold twist permutation eye at e
    obtain ⟨s, hs⟩ := parity σ.perm
    have ne := reorder_sign hs
    have he := permutation_sign σ hs
    unfold permutation eye at he
    grind
  cases σ; cases τ
  congr

/-! ## Block Householder products

K stores the keys as rows. In each block M = I + strict_tril(B K Kᵀ).
The two-sided inverses below compute T y = M⁻¹ (B y) by forward substitution.
The sequential identity holds for arbitrary gates. Orthogonality uses
βᵢ ⟨kᵢ,kᵢ⟩ = 2 at each step.
-/

abbrev Pair := Rat × Rat
abbrev Triple := Rat × Rat × Rat

def lower2 (a : Rat) (x : Pair) : Pair := (x.1, a*x.1 + x.2)
def solve2 (a : Rat) (x : Pair) : Pair := (x.1, x.2 - a*x.1)
def lower3 (a b c : Rat) (x : Triple) : Triple :=
  (x.1, a*x.1 + x.2.1, b*x.1 + c*x.2.1 + x.2.2)
def solve3 (a b c : Rat) (x : Triple) : Triple :=
  (x.1, x.2.1 - a*x.1, x.2.2 - b*x.1 - c*(x.2.1 - a*x.1))

theorem inverse2 (a : Rat) (x : Pair) :
    lower2 a (solve2 a x) = x ∧ solve2 a (lower2 a x) = x := by
  cases x; simp [lower2, solve2]; grind

theorem inverse3 (a b c : Rat) (x : Triple) :
    lower3 a b c (solve3 a b c x) = x ∧ solve3 a b c (lower3 a b c x) = x := by
  rcases x with ⟨_,_,_⟩
  simp [lower3, solve3]
  grind

def T2 (u v : Vec n) (p q : Rat) (y : Pair) :=
  solve2 (q * dot v u) (p*y.1, q*y.2)

def T3 (u v w : Vec n) (p q r : Rat) (y : Triple) :=
  solve3 (q * dot v u) (r * dot w u) (r * dot w v) (p*y.1, q*y.2.1, r*y.2.2)

def wy2 (u v : Vec n) (p q : Rat) (x : Vec n) : Vec n :=
  let t := T2 u v p q (dot u x, dot v x)
  fun i => x i - (t.1 * u i + t.2 * v i)

def wy3 (u v w : Vec n) (p q r : Rat) (x : Vec n) : Vec n :=
  let t := T3 u v w p q r (dot u x, dot v x, dot w x)
  fun i => x i - (t.1 * u i + t.2.1 * v i + t.2.2 * w i)

theorem wy2_product (u v : Vec n) (p q : Rat) (x : Vec n) :
    wy2 u v p q x = step q v (step p u x) := by
  funext i
  simp only [wy2, T2, solve2]
  unfold step
  simp only [dot_sub]
  grind

theorem wy3_product (u v w : Vec n) (p q r : Rat) (x : Vec n) :
    wy3 u v w p q r x = step r w (step q v (step p u x)) := by
  funext i
  simp only [wy3, T3, solve3]
  unfold step
  simp only [dot_sub]
  grind

theorem wy2_orthogonal (u v : Vec n) (p q : Rat)
    (hp : p * dot u u = 2) (hq : q * dot v v = 2) : Isometry (wy2 u v p q) := by
  intro x y
  rw [wy2_product, wy2_product, reflection v q hq, reflection u p hp]

theorem wy3_orthogonal (u v w : Vec n) (p q r : Rat)
    (hp : p * dot u u = 2) (hq : q * dot v v = 2) (hr : r * dot w w = 2) :
    Isometry (wy3 u v w p q r) := by
  intro x y
  rw [wy3_product, wy3_product, reflection w r hr, reflection v q hq, reflection u p hp]

/-! ## Woodbury in both multiplication orders

For the columns u (or u,v) of X, gram applies λI + XXᵀ. The numerator
of the inverse of I + XXᵀ/λ is d I - X adj(λI + XᵀX) Xᵀ, where d is
the small determinant. No division occurs in either product check.
-/

theorem dot_add (x y z : Vec n) : dot x (fun i => y i + z i) = dot x y + dot x z := by
  unfold dot
  generalize List.finRange n = l
  induction l <;> simp only [total] <;> grind

def gram1 (s : Rat) (u x : Vec n) : Vec n := fun i => s * x i + dot u x * u i
def wood1 (s : Rat) (u x : Vec n) : Vec n :=
  fun i => (s + dot u u) * x i - dot u x * u i

theorem woodbury_one (s : Rat) (u x : Vec n) :
    gram1 s u (wood1 s u x) = (fun i => s * (s + dot u u) * x i) ∧
    wood1 s u (gram1 s u x) = (fun i => s * (s + dot u u) * x i) := by
  constructor <;> funext i <;> unfold gram1 wood1 <;>
    simp only [dot_sub, dot_add, dot_scale] <;> grind

theorem wood1_positive (s : Rat) (hs : 0 < s) (u : Vec n) : 0 < s + dot u u := by
  have := dot_nonneg u
  grind

def gram2 (s : Rat) (u v x : Vec n) : Vec n :=
  fun i => s * x i + dot u x * u i + dot v x * v i

def smallDet (s : Rat) (u v : Vec n) :=
  (s + dot u u) * (s + dot v v) - dot u v * dot u v

def adj2 (a b c : Rat) (x : Pair) : Pair := (c*x.1 - b*x.2, a*x.2 - b*x.1)

def wood2 (s : Rat) (u v x : Vec n) : Vec n :=
  let t := adj2 (s + dot u u) (dot u v) (s + dot v v) (dot u x, dot v x)
  fun i => smallDet s u v * x i - t.1 * u i - t.2 * v i

theorem woodbury_two (s : Rat) (u v x : Vec n) :
    gram2 s u v (wood2 s u v x) = (fun i => s * smallDet s u v * x i) ∧
    wood2 s u v (gram2 s u v x) = (fun i => s * smallDet s u v * x i) := by
  constructor <;> funext i <;> unfold gram2 wood2 <;>
    simp only [adj2, smallDet, dot_sub, dot_add, dot_scale, dot_comm v u] <;> grind

theorem wood2_positive (s : Rat) (hs : 0 < s) (u v : Vec n) : 0 < smallDet s u v := by
  have := cauchy u v
  have hp := Rat.mul_pos hs hs
  have hu := Rat.mul_nonneg (Rat.le_of_lt hs) (dot_nonneg u)
  have hv := Rat.mul_nonneg (Rat.le_of_lt hs) (dot_nonneg v)
  unfold smallDet
  grind

/-! ## Squared Frobenius edit floor -/

def frob (A : Mat m n) := total (fun i => dot (A i) (A i)) (List.finRange m)

theorem edit_floor (A : Mat m n) (x : Vec n) (r : Vec m) (h : mv A x = r) :
    dot r r ≤ frob A * dot x x := by
  subst r
  unfold frob mv
  unfold dot
  generalize List.finRange m = l
  have row (i : Fin m) := cauchy (A i) x
  unfold dot at row
  induction l with
  | nil => simp [total]
  | cons i l ih =>
    have := row i
    simp only [total]
    grind

namespace Edit

def key : Vec 3 := fun i => if i = 1 then 0 else 1
def target : Vec 3 := basis 2
def projected (s : Rat) (x : Vec 3) : Vec 3 := fun i =>
  wood2 s (basis 0) (basis 1) x i / smallDet s (basis (0 : Fin 3)) (basis 1)

/-- The edit r yᵀ/(xᵀ y), where y is the chosen projection of the key. -/
def update (y : Vec 3) : Mat 3 3 := fun i j => target i * y j / dot key y
def freeEdit := update key
def ridge := update (projected (1/2) key)
def hard := update (projected 0 key)

theorem projection_diagonal (x : Vec 3) :
    projected (1/2) x = (fun i => if i = 2 then x i else x i / 3) ∧
    projected 0 x = (fun i => if i = 2 then x i else 0) := by
  have expandP (s : Rat) (i : Fin 3) :
      projected s x i = ((s+1)*(s+1)*x i - (s+1)*x 0*basis 0 i - (s+1)*x 1*basis 1 i) /
        ((s+1)*(s+1)) := by
    simp only [projected, wood2, smallDet, adj2, dot_basis]
    have e : basis (1 : Fin 3) 0 = 0 := by decide +kernel
    have d (j : Fin 3) : basis j j = 1 := if_pos rfl
    rw [e, d, d]
    congr 1 <;> grind
  constructor <;> funext i <;> rw [expandP] <;>
    simp only [basis, Rat.div_def] <;> split <;> split <;> split <;> first | omega | grind

theorem clamp_obstruction (A : Mat 3 3) (h : mv A key = target) :
    1/2 ≤ frob A ∧ ¬ frob A ≤ (1/2)^2 ∧ ¬ frob A ≤ (3/20)^2 := by
  have e := edit_floor A key target h
  rw [show dot key key = 2 by decide +kernel, show dot target target = 1 by decide +kernel] at e
  grind

theorem edit_witness :
    (∀ i, mv freeEdit key i = target i ∧ mv ridge key i = target i ∧
      mv hard key i = target i) ∧
    frob freeEdit = 1/2 ∧ frob ridge = 5/8 ∧ frob hard = 1 ∧
    dot (mv ridge (basis 0)) (mv ridge (basis 0)) = 1/16 ∧
    (∀ i, mv hard (basis 0) i = 0 ∧ mv hard (basis 1) i = 0) := by
  decide +kernel

/-- For a ridge operator, the reciprocal projected norm need not be a lower bound. -/
theorem ridge_counterexample :
    frob ridge = 5/8 ∧
    1 / dot (projected (1/2) key) (projected (1/2) key) = 9/10 ∧
    frob ridge < 1 / dot (projected (1/2) key) (projected (1/2) key) := by
  decide +kernel

theorem hard_minimum (A : Mat 3 3) (h : mv A key = target)
    (h0 : mv A (basis 0) = fun _ => 0) : frob hard ≤ frob A := by
  have diff : mv A (basis 2) = target := by
    have e : key = fun i => basis 0 i + basis 2 i :=
      funext (show ∀ i, key i = basis 0 i + basis 2 i by decide +kernel)
    funext i
    have hx := congrFun h i
    have hz := congrFun h0 i
    rw [e, mv, dot_add] at hx
    unfold mv at *
    grind
  have he := edit_floor A _ _ diff
  rw [show dot target target = 1 by decide +kernel,
      show dot (basis (2 : Fin 3)) (basis 2) = 1 by decide +kernel] at he
  rw [show frob hard = 1 by decide +kernel]
  grind

/-- The ridge metric charges three times as much on the preserved plane.
It differs from the ordinary squared Frobenius norm. -/
def cost (A : Mat 3 3) := total (fun i =>
  3*A i 0*A i 0 + 3*A i 1*A i 1 + A i 2*A i 2) (List.finRange 3)

theorem ridge_minimum (A : Mat 3 3) (h : mv A key = target) : cost ridge ≤ cost A := by
  have eq : List.finRange 3 = [0,1,2] := by decide
  have hx : A 2 0 + A 2 2 = 1 := by
    have hx := congrFun h 2
    change dot (A 2) key = 1 at hx
    rw [dot, eq, total, total, total, total, show key 0 = 1 by rfl,
        show key 1 = 0 by rfl, show key 2 = 1 by rfl] at hx
    grind
  have nn (i : Fin 3) : 0 ≤ 3*A i 0*A i 0 + 3*A i 1*A i 1 + A i 2*A i 2 := by
    have := square (A i 0)
    have := square (A i 1)
    have := square (A i 2)
    grind
  have last : 3/4 ≤ 3*A 2 0*A 2 0 + 3*A 2 1*A 2 1 + A 2 2*A 2 2 := by
    have := square (A 2 1)
    have := square (4 * A 2 0 - 1)
    rw [show A 2 2 = 1 - A 2 0 by grind]
    grind
  rw [show cost ridge = 3/4 by decide +kernel, cost, eq, total, total, total, total]
  have := nn 0
  have := nn 1
  grind

end Edit

/-! ## Rounding and order of operations -/

namespace Packing

def A : List Int := [10,2,2,6]
def B : List Int := [10,-10,-10,-10]

/-- Nearest integer at scale 10/127. None of these entries is a tie. -/
def pack (x : Int) := (127*x + 5) / 10
def product4 (b a : List Int) := (List.zipWith (· * ·) b a).sum
def reconstructed : Rat :=
  (1/2) * (10/127) * (10/127) * ((product4 (B.map pack) (A.map pack) : Int) : Rat)

theorem cap_break :
    product4 B A = 0 ∧ A.map pack = [127,25,25,76] ∧
    B.map pack = [127,-127,-127,-127] ∧ product4 (B.map pack) (A.map pack) = 127 ∧
    reconstructed = 50/127 ∧ 3/20 < reconstructed := by decide +kernel

end Packing

namespace Greedy

abbrev Point := Int × Int
def start : Point := (1,0)
def rotate (p : Point) : Point := (-p.2,p.1)
def shift (p : Point) : Point := (p.1+2,p.2)
def J (p : Point) := p.1^2 + (p.2-3)^2

theorem myopia :
    J start = 10 ∧ J (rotate start) = 4 ∧ J (shift start) = 18 ∧
    4 ≤ J (rotate (rotate start)) ∧ 4 ≤ J (shift (rotate start)) ∧
    J (rotate (shift start)) = 0 ∧ rotate (shift start) ≠ shift (rotate start) := by
  decide +kernel

end Greedy

/-! ## Part E. Star geometry and the number of pairwise distances -/

def schoenberg (k : Nat) (r : Rat) : Mat k k :=
  fun i j => r^2 * (2 * basis i j - 1)

theorem schoenberg_ones (k : Nat) (r : Rat) :
    mv (schoenberg k r) (fun _ => 1) = fun _ => (2 - (k : Rat)) * r^2 := by
  have count (l : List (Fin k)) : total (fun _ => 1 * (1 : Rat)) l = l.length := by
    induction l <;> simp only [total, List.length_cons, List.length_nil, Rat.natCast_add] <;> grind
  have ones : dot (n := k) (fun _ => 1) (fun _ => 1) = k := by
    rw [dot, count, List.length_finRange]
  funext i
  change dot (schoenberg k r i) (fun _ => 1) = _
  unfold schoenberg
  rw [dot_comm, dot_scale]
  simp only [show (fun j => 2 * basis i j - 1) =
    (fun j => 2 * basis i j - 1 * 1) by simp, dot_sub, dot_scale, ones,
    dot_comm (fun _ => 1) (basis i), dot_basis]
  grind

theorem schoenberg_negative {k : Nat} (hk : 3 ≤ k) {r : Rat} (hr : r ≠ 0) :
    (2 - (k : Rat)) * r^2 < 0 ∧ -2 * r^2 < 0 := by
  have h := Rat.natCast_lt_natCast.mpr (show 2 < k by omega)
  have s := Rat.lt_of_le_of_ne (square r) (Ne.symm (fun e => hr ((Rat.mul_eq_zero.mp e).elim id id)))
  have := Rat.mul_pos (show 0 < (k : Rat) - 2 by grind) s
  grind

theorem tripod_defect :
    (2 - 3 : Rat) * (3/8)^2 = -9/64 ∧
    (3/8 : Rat)^2 - ((3/4)^2 - (3/4)^2 / 4) = -2 * (3/8)^2 ∧
    -2 * (3/8 : Rat)^2 = -9/32 ∧ (-9/32 : Rat) < 0 := by decide +kernel

theorem buneman_excess (k : Nat) (hk : 4 ≤ k) :
    k * (k - 1) / 2 = k + k * (k - 3) / 2 ∧ 0 < k * (k - 3) / 2 := by
  have e : k * (k - 1) = k * (k - 3) + k * 2 := by
    rw [← Nat.mul_add, show k - 3 + 2 = k - 1 by omega]
  have := Nat.mul_le_mul hk (show 1 ≤ k - 3 by omega)
  omega

theorem buneman_unique (k : Nat) (hk : 1 ≤ k) :
    k * (k - 1) / 2 = k ↔ k = 3 := by
  by_cases h : 4 ≤ k
  · have := buneman_excess k h
    omega
  · have : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl <;> decide

/-! ## The shift equation and complementary powers -/

section
variable {R : Type} [Lean.Grind.CommRing R]

/-- Use an explicit inverse so the statement works even in rings with zero divisors. -/
theorem complementary_powers (x y : R) (a : Nat) (unit : x * y = 1)
    (shift : x^(a+1) = x + 1) : y^a + y^(a+1) = 1 := by
  have cancelPow (j : Nat) : x^j * y^j = 1 := by
    induction j with
    | zero => grind
    | succ j ih =>
      rw [Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_succ]
      calc
        _ = (x^j * y^j) * (x * y) := by grind
        _ = 1 := by rw [ih, unit]; grind
  have e := cancelPow (a+1)
  rw [shift, Lean.Grind.Semiring.pow_succ] at e
  rw [Lean.Grind.Semiring.pow_succ]
  grind

theorem golden_shift (x : R) : x^2 - x - 1 = 0 ↔ x + 1 = x^2 := by grind

theorem plastic_shift (x : R) (h : x^3 - x - 1 = 0) :
    x + 1 = x^3 ∧ x^7 - 2*x^5 + 1 = 0 := by
  have e : x^7 - 2*x^5 + 1 = (x^4 - x^2 + x - 1) * (x^3 - x - 1) := by grind
  rw [e, h]
  grind

theorem golden_reflection (x y : R) (unit : x*y = 1) (h : x^2 - x - 1 = 0) :
    y + y^2 = 1 := by
  have := complementary_powers x y 1 unit ((golden_shift x).mp h).symm
  grind

theorem plastic_reflection (x y : R) (unit : x*y = 1) (h : x^3 - x - 1 = 0) :
    y^2 + y^3 = 1 ∧ x^2 + y^5 = 2 := by
  obtain ⟨shift, carry⟩ := plastic_shift x h
  refine ⟨complementary_powers x y 2 unit shift.symm, ?_⟩
  have e : x^5 * y^5 = 1 := by
    calc
      _ = (x*y)^5 := by grind
      _ = 1 := by rw [unit]; grind
  calc
    _ = (x^7 - 2*x^5 + 1) * y^5 + 2 := by
      have := congrArg (fun a => x^2*a) e
      grind
    _ = 2 := by rw [carry]; grind
end

namespace Silver

abbrev Quad := Int × Int
def mul (x y : Quad) : Quad := (x.1*y.1 + 2*x.2*y.2, x.1*y.2 + x.2*y.1)
def add (x y : Quad) : Quad := (x.1+y.1, x.2+y.2)
def delta : Quad := (1,1)
def inv : Quad := (-1,1)

theorem obstruction :
    mul delta inv = (1,0) ∧ add inv (mul inv inv) = (2,-1) ∧
    add inv (mul inv inv) ≠ (1,0) := by decide +kernel

end Silver

/-! ## Exact recall with a cap on interference -/

namespace Edit

theorem zero_residual (A : Mat m n) (key : Vec n) (r : Vec m)
    (hit : dot (fun i => mv A key i - r i) (fun i => mv A key i - r i) = 0) :
    mv A key = r := by
  funext i
  have h := congrFun (dot_eq_zero _ hit) i
  change mv A key i - r i = 0 at h
  grind

/-- R ≤ (√P + √Q)², clearing the radicals only when R - P - Q is positive. -/
def WithinBudget (R P Q : Rat) : Prop :=
  R ≤ P + Q ∨ (R - P - Q)^2 ≤ 4 * P * Q

private theorem triangle (x y : Vec m) (P Q : Rat)
    (hx : dot x x ≤ P) (hy : dot y y ≤ Q) :
    WithinBudget (dot (fun i => x i + y i) (fun i => x i + y i)) P Q := by
  have p := Rat.le_trans (dot_nonneg x) hx
  have c := Rat.le_trans (cauchy x y) (Rat.le_trans
    (Rat.mul_le_mul_of_nonneg_right hx (dot_nonneg y))
    (Rat.mul_le_mul_of_nonneg_left hy p))
  rw [dot_add, dot_comm _ x, dot_comm _ y, dot_add, dot_add, dot_comm y x]
  unfold WithinBudget
  apply Classical.or_iff_not_imp_left.mpr
  intro h
  let a := dot x x + dot x y + (dot x y + dot y y) - P - Q
  have ha : 0 ≤ a := by unfold a; grind
  have hb : a ≤ 2 * dot x y := by unfold a; grind
  have := Rat.mul_le_mul_of_nonneg_right hb ha
  have := Rat.mul_le_mul_of_nonneg_left hb (Rat.le_trans ha hb)
  change a^2 ≤ _
  grind

/-- x is the protected component, y the perpendicular component. The estimate
also works for an oblique split because only linearity enters the proof. -/
theorem conservation (A : Mat m n) (key x y : Vec n) (r : Vec m) (τ ε : Rat)
    (splitKey : key = fun i => x i + y i)
    (cap : frob A ≤ τ^2) (drift : dot (mv A x) (mv A x) ≤ ε^2)
    (hit : mv A key = r) :
    WithinBudget (dot r r) (τ^2 * dot y y) (ε^2) := by
  have bound := Rat.le_trans (edit_floor A y _ rfl)
    (Rat.mul_le_mul_of_nonneg_right cap (dot_nonneg y))
  have sum : r = fun i => mv A y i + mv A x i := by
    rw [← hit, splitKey]
    funext i
    exact (dot_add (A i) x y).trans (Rat.add_comm _ _)
  rw [sum]
  exact triangle _ _ _ _ bound drift

theorem squared_recall (A : Mat m n) (key x y : Vec n) (r : Vec m) (τ ε d : Rat)
    (splitKey : key = fun i => x i + y i) (orth : dot x y = 0)
    (len : dot key key - dot x x = d^2) (ht : 0 ≤ τ) (he : 0 ≤ ε) (hd : 0 ≤ d)
    (cap : frob A ≤ τ^2) (drift : dot (mv A x) (mv A x) ≤ ε^2)
    (hit : dot (fun i => mv A key i - r i) (fun i => mv A key i - r i) = 0) :
    dot r r ≤ (τ*d + ε)^2 := by
  have e := conservation A key x y r τ ε splitKey cap drift (zero_residual A key r hit)
  rw [splitKey, dot_add, dot_comm _ x, dot_comm _ y, dot_add, dot_add, dot_comm y x] at len
  rw [show dot y y = d^2 by grind] at e
  have pos := Rat.mul_nonneg (Rat.mul_nonneg ht hd) he
  rcases e with h | h
  · grind
  · apply Classical.byContradiction
    intro bad
    have := Rat.mul_pos (show 0 < dot r r - τ^2*d^2 - ε^2 - 2*τ*d*ε by grind)
      (show 0 < dot r r - τ^2*d^2 - ε^2 + 2*τ*d*ε by grind)
    grind

theorem clamp_witnesses :
    (1/2 : Rat)^2 * 2 = 1/2 ∧ (3/20 : Rat)^2 * 2 = 9/200 ∧
    ¬ WithinBudget 1 (1/2) 0 ∧ ¬ WithinBudget 1 (9/200) 0 := by
  unfold WithinBudget
  decide +kernel

theorem zero_drift_obstruction (A : Mat m n) (key x y : Vec n) (r : Vec m)
    (splitKey : key = fun i => x i + y i) (len : dot y y = 2) (unit : dot r r = 1)
    (drift : dot (mv A x) (mv A x) = 0)
    (cap : frob A ≤ (1/2)^2 ∨ frob A ≤ (3/20)^2) : mv A key ≠ r := by
  intro hit
  obtain ⟨half, small, h, s⟩ := clamp_witnesses
  have bound (t : Rat) (ht : frob A ≤ t^2) : WithinBudget 1 (t^2 * 2) 0 := by
    have b := conservation A key x y r t 0 splitKey ht (by grind) hit
    rwa [unit, len, show (0 : Rat)^2 = 0 by decide +kernel] at b
  rcases cap with a | a
  · exact h (half ▸ bound (1/2) a)
  · exact s (small ▸ bound (3/20) a)

end Edit

/-! ## Involutions on five letters -/

namespace Five

/-- Choose each successive image from the unused letters. -/
def orders : Nat → List Index → List (List Index)
  | 0, _ => [[]]
  | n+1, xs => xs.flatMap fun i => (orders n (xs.erase i)).map (i :: ·)

private theorem orders_spec (xs ys : List Index) (n : Nat) (h : xs.length = n) :
    ys ∈ orders n xs ↔ ys.Perm xs := by
  induction n generalizing xs ys with
  | zero =>
    have := List.eq_nil_of_length_eq_zero h
    simp [this, orders]
  | succ n ih =>
    simp only [orders, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨a, ha, l, hl, rfl⟩
      have len : (xs.erase a).length = n := by rw [List.length_erase_of_mem ha, h, Nat.add_sub_cancel]
      exact (List.Perm.cons a ((ih _ _ len).mp hl)).trans (List.perm_cons_erase ha).symm
    · intro p
      cases ys with
      | nil => have := p.length_eq; simp [h] at this
      | cons a l =>
        have ha := p.mem_iff.mp List.mem_cons_self
        have len : (xs.erase a).length = n := by rw [List.length_erase_of_mem ha, h, Nat.add_sub_cancel]
        exact ⟨a, ha, l, (ih _ _ len).mpr (p.trans (List.perm_cons_erase ha)).cons_inv, rfl⟩

def letters := List.finRange 5
def symmetric := orders 5 letters

theorem exhaustive (xs : List Index) : xs ∈ symmetric ↔ xs.Perm letters :=
  orders_spec _ _ _ List.length_finRange

def involution (p : List Index) : Bool :=
  p != letters && p.map (fun i => p[i.val]?) == letters.map some

def moved (p : List Index) : Nat := (p.zip letters).countP fun (i,j) => i != j

set_option maxHeartbeats 4000000 in
theorem counts :
    symmetric.Nodup ∧ symmetric.length = 120 ∧
    (symmetric.filter involution).length = 25 ∧
    (symmetric.filter involution).countP (fun p => moved p == 2) = 10 ∧
    (symmetric.filter involution).countP (fun p => moved p == 4) = 15 := by
  decide +kernel

end Five

/-! ## Unit quaternions and inverse squared distances -/

namespace Shells

set_option synthInstance.maxSize 512

/-- Pairs denote a + b√5. All four coordinates are scaled by 4. -/
abbrev Z5Pair := Int × Int
abbrev Point := Z5Pair × Z5Pair × Z5Pair × Z5Pair

def add (x y : Z5Pair) : Z5Pair := (x.1+y.1, x.2+y.2)
def mul (x y : Z5Pair) : Z5Pair := (x.1*y.1 + 5*x.2*y.2, x.1*y.2 + x.2*y.1)
def neg (x : Z5Pair) : Z5Pair := (-x.1, -x.2)
def inner : Point → Point → Z5Pair
  | (a,b,c,d), (w,x,y,z) => add (add (mul a w) (mul b x)) (add (mul c y) (mul d z))

def z : Z5Pair := (0,0)
def one : Point := ((4,0),z,z,z)
def minusOne : Point := ((-4,0),z,z,z)
def signs : List Int := [1,-1]

def oct : List Point := signs.flatMap fun s =>
  let a := (4*s, (0 : Int))
  [(z,a,z,z), (z,z,a,z), (z,z,z,a)]

def tetra : List Point := [one,minusOne] ++ oct ++
  signs.flatMap fun i => signs.flatMap fun j => signs.flatMap fun k =>
    signs.map fun l => ((2*i,0),(2*j,0),(2*k,0),(2*l,0))

/-- The twelve even permutations, grouped by first coordinate. -/
def evenOrders (a b c d : Z5Pair) : List Point :=
  [(a,b,c,d), (a,c,d,b), (a,d,b,c), (b,a,d,c), (b,d,c,a), (b,c,a,d),
   (c,d,a,b), (c,a,b,d), (c,b,d,a), (d,c,b,a), (d,b,a,c), (d,a,c,b)]

/-- Add the signed even permutations of (0,1,φ,φ⁻¹)/2. -/
def icosa : List Point := tetra ++
  signs.flatMap fun i => signs.flatMap fun j => signs.flatMap fun k =>
    evenOrders z (2*i,0) (j,j) (-k,k)

/-- For q = (a,v), q² = (2a² - ‖q‖², 2av). The output scale is 16. -/
def sq (q : Point) : Point :=
  let (a,b,c,d) := q
  let t := add a a
  (add (mul t a) (neg (inner q q)), mul t b, mul t c, mul t d)

def squaresToOne (q : Point) := sq q == ((16,0),z,z,z)

set_option maxHeartbeats 4000000 in
theorem unit_involutions :
    icosa.Nodup ∧ icosa.length = 120 ∧ icosa.all (fun q => inner q q == (16,0)) = true ∧
    icosa.filter squaresToOne = [one,minusOne] ∧
    icosa.filter (fun q => q != one && squaresToOne q) = [minusOne] := by
  decide +kernel

/-- A shell gives 8 times squared distance, multiplicity and 60 times the
reciprocal squared distance. The last column is checked by multiplication. -/
abbrev Shell := Z5Pair × Nat × Z5Pair

def octShells : List Shell := [((32,0),1,(15,0)), ((16,0),4,(30,0))]
def tetraShells : List Shell :=
  [((32,0),1,(15,0)), ((16,0),6,(30,0)), ((8,0),8,(60,0)), ((24,0),8,(20,0))]
def icosaShells : List Shell :=
  [((32,0),1,(15,0)), ((16,0),30,(30,0)), ((8,0),20,(60,0)), ((24,0),20,(20,0)),
   ((12,-4),12,(90,30)), ((12,4),12,(90,-30)),
   ((20,-4),12,(30,6)), ((20,4),12,(30,-6))]

def distances (p : Point) (ps : List Point) :=
  ps.map fun q => add (16,0) (neg (inner p q))

def matchesShells (ps : List Point) (ss : List Shell) : Bool :=
  ps.all fun p =>
    let ds := distances p ps
    ss.all fun (d,n,_) => ds.count d == n

def valid (ps : List Point) (ss : List Shell) : Prop :=
  ps.Nodup ∧ ps.all (fun q => inner q q == (16,0)) = true ∧
  (ss.map Prod.fst).Nodup ∧ (ss.map (fun s => s.2.1)).sum + 1 = ps.length ∧
  ss.all (fun (d,_,w) => mul d w == (480,0)) = true

def perVertex (ss : List Shell) : Z5Pair :=
  ss.foldl (fun acc (_,n,w) => add acc (mul (n,0) w)) z

/-- Sum over both orientations, with reciprocal distances scaled by 60. -/
def energy120 (ps : List Point) (ss : List Shell) : Z5Pair :=
  mul (ps.length,0) (perVertex ss)

set_option maxHeartbeats 4000000 in
theorem shell_data :
    oct.length = 6 ∧ tetra.length = 24 ∧ icosa.length = 120 ∧
    valid oct octShells ∧ valid tetra tetraShells ∧ valid icosa icosaShells := by
  unfold valid
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem multiplicities :
    matchesShells oct octShells = true ∧ matchesShells tetra tetraShells = true ∧
    matchesShells icosa icosaShells = true := by
  decide +kernel

def unscale (a : Z5Pair) (scale : Rat) : Rat × Rat :=
  ((a.1 : Rat) / scale, (a.2 : Rat) / scale)

/-- Check the shells from every vertex, then count each unordered pair once. -/
def certificate (ps : List Point) (ss : List Shell) (row energy : Rat) : Prop :=
  valid ps ss ∧ matchesShells ps ss = true ∧
  unscale (perVertex ss) 60 = (row,0) ∧ unscale (energy120 ps ss) 120 = (energy,0)

theorem riesz :
    certificate oct octShells (9/4) (27/4) ∧
    certificate tetra tetraShells (167/12) 167 ∧
    certificate icosa icosaShells (1079/12) 5395 := by
  obtain ⟨_, _, _, vo, vt, vi⟩ := shell_data
  obtain ⟨mo, mt, mi⟩ := multiplicities
  exact ⟨⟨vo, mo, by decide +kernel⟩, ⟨vt, mt, by decide +kernel⟩, ⟨vi, mi, by decide +kernel⟩⟩

end Shells
end Math0.TripodSchurReflectionWall
