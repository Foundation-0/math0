/-!
# Erdos problem 23: end-to-end finite graph theorems

This file has no imports. It proves, for simple graphs given by a Boolean adjacency function on `Fin N`:

* `erdos_odd_girth_7_bipartization` (Theorem A): no `K_3`, no `C_5` implies `49 * monoEdges <= N ^ 2`
  for some two-colouring;
* `c7_blowup_sharp`: the balanced blow-ups of `C_7` attain this bound exactly;
* `erdos23_low_c5_bipartization` (Theorem B): no `K_3` and at most `N ^ 5 / 60000` five-cycle
  subgraphs implies `25 * monoEdges <= N ^ 2` for some two-colouring.

`monoEdges` counts unordered edges once (`orderedMonoPairs_eq` gives the factor 2 for ordered pairs).
`countC5` counts five-cycle subgraphs once (`orderedC5_eq` gives the factor 10 for labelled directed ones).

The finite certificates are packed into natural numbers and checked with `decide +kernel`.
Theorem B is a partial result. The conjecture for all triangle-free graphs is not proved here.
-/

namespace Erdos23E2E

/-! ## The counting definitions used in the final statements -/

/-- Unordered edges `{u, v}` (counted once, with `u < v`) whose ends lie on the same side of `S`. -/
def monoEdges (N : Nat) (adj : Fin N → Fin N → Bool) (S : Fin N → Bool) : Nat :=
  ((List.finRange N).map fun u =>
    (List.finRange N).countP fun v => decide (u.val < v.val) && (adj u v && (S u == S v))).sum

/-- Ordered pairs `(u, v)` that are edges with both ends on the same side of `S`. -/
def orderedMonoPairs (N : Nat) (adj : Fin N → Fin N → Bool) (S : Fin N → Bool) : Nat :=
  ((List.finRange N).map fun u =>
    (List.finRange N).countP fun v => adj u v && (S u == S v)).sum

/-! ## Finite integer sums over a list -/

section Sums
variable {α β : Type}

def lsum (l : List α) (f : α → Int) : Int :=
  match l with
  | [] => 0
  | a :: l => f a + lsum l f

theorem lsum_congr (l : List α) (f g : α → Int) (h : ∀ a, a ∈ l → f a = g a) :
    lsum l f = lsum l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [lsum]
    rw [h a (by simp), ih fun b hb => h b (by simp [hb])]

theorem lsum_ext (l : List α) (f g : α → Int) (h : ∀ a, f a = g a) : lsum l f = lsum l g :=
  lsum_congr l f g fun a _ => h a

theorem lsum_zero (l : List α) : lsum l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [lsum, ih]; rfl

theorem lsum_add (l : List α) (f g : α → Int) :
    lsum l (fun a => f a + g a) = lsum l f + lsum l g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [lsum, ih]; omega

theorem lsum_mul (l : List α) (c : Int) (f : α → Int) :
    lsum l (fun a => c * f a) = c * lsum l f := by
  induction l with
  | nil => simp [lsum]
  | cons a l ih => simp only [lsum, ih, Int.mul_add]

theorem lsum_const (l : List α) (c : Int) : lsum l (fun _ => c) = (l.length : Int) * c := by
  induction l with
  | nil => simp [lsum]
  | cons a l ih =>
    simp only [lsum, ih, List.length_cons, Int.natCast_add, Int.add_mul]
    omega

theorem lsum_swap (l : List α) (m : List β) (f : α → β → Int) :
    lsum l (fun a => lsum m (f a)) = lsum m (fun b => lsum l (fun a => f a b)) := by
  induction l with
  | nil => simp only [lsum]; exact (lsum_zero m).symm
  | cons a l ih => simp only [lsum, ih]; rw [← lsum_add]

theorem lsum_nonneg (l : List α) (f : α → Int) (h : ∀ a, 0 ≤ f a) : 0 ≤ lsum l f := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons a l ih => simp only [lsum]; have := h a; omega

theorem lsum_le (l : List α) (f g : α → Int) (h : ∀ a, f a ≤ g a) : lsum l f ≤ lsum l g := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons a l ih => simp only [lsum]; have := h a; omega

theorem lsum_ge_mem (l : List α) (f : α → Int) (h : ∀ a, 0 ≤ f a) (v : α) (hv : v ∈ l) :
    f v ≤ lsum l f := by
  induction l with
  | nil => cases hv
  | cons a l ih =>
    simp only [lsum]
    have h1 := h a
    have h2 := lsum_nonneg l f h
    rcases List.mem_cons.mp hv with e | e
    · rw [e]; omega
    · have := ih e; omega

theorem lsum_append (l m : List α) (f : α → Int) : lsum (l ++ m) f = lsum l f + lsum m f := by
  induction l with
  | nil => simp [lsum]
  | cons a l ih => simp only [List.cons_append, lsum, ih]; omega

theorem lsum_map (l : List β) (g : β → α) (f : α → Int) :
    lsum (l.map g) f = lsum l (fun b => f (g b)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, lsum, ih]

/-- All ordered pairs from a list. -/
def pairs (l m : List α) : List (α × α) :=
  match l with
  | [] => []
  | a :: l => m.map (fun b => (a, b)) ++ pairs l m

theorem lsum_pairs (l m : List α) (f : α × α → Int) :
    lsum (pairs l m) f = lsum l fun a => lsum m fun b => f (a, b) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [pairs, lsum_append, lsum_map, lsum, ih]

theorem lsum_mul_lsum (l : List α) (f : α → Int) :
    lsum l (fun a => lsum l fun b => f a * f b) = lsum l f * lsum l f := by
  have h : ∀ a, lsum l (fun b => f a * f b) = lsum l f * f a := fun a => by
    rw [lsum_mul, Int.mul_comm]
  rw [lsum_ext l _ _ h, lsum_mul]

theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with q | q
  · exact Int.mul_nonneg q q
  · exact Int.mul_nonneg_of_nonpos_of_nonpos q q

theorem sum_countP (l : List α) (m : List β) (p : α → β → Bool) :
    (((l.map fun a => m.countP (p a)).sum : Nat) : Int)
      = lsum l fun a => lsum m fun b => if p a b then 1 else 0 := by
  have h : ∀ (m : List β) (q : β → Bool), ((m.countP q : Nat) : Int) = lsum m fun b => if q b then 1 else 0 := by
    intro m q
    induction m with
    | nil => rfl
    | cons b m ih =>
      simp only [lsum, List.countP_cons, Int.natCast_add, ih]
      cases q b <;> simp <;> omega
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, lsum, Int.natCast_add, ih, h]

end Sums

/-! ## Five-fold sums and symmetrization over the 120 orderings -/

section Five
variable {α : Type}

def S5 (l : List α) (f : α → α → α → α → α → Int) : Int :=
  lsum l fun a => lsum l fun b => lsum l fun c => lsum l fun d => lsum l fun e => f a b c d e

theorem S5_add (l : List α) (f g : α → α → α → α → α → Int) :
    S5 l (fun a b c d e => f a b c d e + g a b c d e) = S5 l f + S5 l g := by
  simp only [S5, lsum_add]

theorem S5_mul (l : List α) (k : Int) (f : α → α → α → α → α → Int) :
    S5 l (fun a b c d e => k * f a b c d e) = k * S5 l f := by
  simp only [S5, lsum_mul]

theorem S5_le (l : List α) (f g : α → α → α → α → α → Int) (h : ∀ a b c d e, f a b c d e ≤ g a b c d e) :
    S5 l f ≤ S5 l g :=
  lsum_le _ _ _ fun a => lsum_le _ _ _ fun b => lsum_le _ _ _ fun c => lsum_le _ _ _ fun d =>
    lsum_le _ _ _ fun e => h a b c d e

theorem S5_const (l : List α) (k : Int) :
    S5 l (fun _ _ _ _ _ => k) = ((l.length ^ 5 : Nat) : Int) * k := by
  simp only [S5, lsum_const, Int.natCast_pow]
  grind

theorem S5_sw1 (l : List α) (f : α → α → α → α → α → Int) :
    S5 l (fun a b c d e => f b a c d e) = S5 l f := by
  simp only [S5]; exact lsum_swap _ _ _

theorem S5_sw2 (l : List α) (f : α → α → α → α → α → Int) :
    S5 l (fun a b c d e => f a c b d e) = S5 l f := by
  simp only [S5]; exact lsum_ext _ _ _ fun _ => lsum_swap _ _ _

theorem S5_sw3 (l : List α) (f : α → α → α → α → α → Int) :
    S5 l (fun a b c d e => f a b d c e) = S5 l f := by
  simp only [S5]; exact lsum_ext _ _ _ fun _ => lsum_ext _ _ _ fun _ => lsum_swap _ _ _

theorem S5_sw4 (l : List α) (f : α → α → α → α → α → Int) :
    S5 l (fun a b c d e => f a b c e d) = S5 l f := by
  simp only [S5]
  exact lsum_ext _ _ _ fun _ => lsum_ext _ _ _ fun _ => lsum_ext _ _ _ fun _ => lsum_swap _ _ _

def J2 (f : α → α → α → α → α → Nat) (a b c d e : α) : Nat :=
  Nat.add (f a b c d e) (f a b c e d)
def J3 (f : α → α → α → α → α → Nat) (a b c d e : α) : Nat :=
  Nat.add (f a b c d e) (Nat.add (f a b d c e) (f a b e c d))
def J4 (f : α → α → α → α → α → Nat) (a b c d e : α) : Nat :=
  Nat.add (f a b c d e) (Nat.add (f a c b d e) (Nat.add (f a d b c e) (f a e b c d)))
def J5 (f : α → α → α → α → α → Nat) (a b c d e : α) : Nat :=
  Nat.add (f a b c d e) (Nat.add (f b a c d e) (Nat.add (f c a b d e) (Nat.add (f d a b c e) (f e a b c d))))
/-- The sum of `f` over all 120 orderings of its five arguments. -/
def Sym (f : α → α → α → α → α → Nat) : α → α → α → α → α → Nat := J5 (J4 (J3 (J2 f)))

/-- Integer-valued version of a natural-valued function of five points. -/
def toI (f : α → α → α → α → α → Nat) : α → α → α → α → α → Int := fun a b c d e => (f a b c d e : Int)

theorem S5_Sym (l : List α) (f : α → α → α → α → α → Nat) :
    S5 l (toI (Sym f)) = 120 * S5 l (toI f) := by
  have h2 : ∀ f : α → α → α → α → α → Nat, S5 l (toI (J2 f)) = 2 * S5 l (toI f) := by
    intro f
    have u : toI (J2 f) = fun a b c d e => toI f a b c d e + toI f a b c e d := by
      funext a b c d e; simp only [toI, J2, Nat.add_eq, Int.natCast_add]
    rw [u, S5_add, S5_sw4 l (toI f)]
    omega
  have h3 : ∀ f : α → α → α → α → α → Nat, S5 l (toI (J3 f)) = 3 * S5 l (toI f) := by
    intro f
    have u : toI (J3 f) = fun a b c d e => toI f a b c d e + (toI f a b d c e + toI f a b e c d) := by
      funext a b c d e; simp only [toI, J3, Nat.add_eq, Int.natCast_add]
    rw [u, S5_add, S5_add, S5_sw4 l (fun a b c d e => toI f a b d c e), S5_sw3 l (toI f)]
    omega
  have h4 : ∀ f : α → α → α → α → α → Nat, S5 l (toI (J4 f)) = 4 * S5 l (toI f) := by
    intro f
    have u : toI (J4 f) = fun a b c d e =>
        toI f a b c d e + (toI f a c b d e + (toI f a d b c e + toI f a e b c d)) := by
      funext a b c d e; simp only [toI, J4, Nat.add_eq, Int.natCast_add]
    rw [u, S5_add, S5_add, S5_add, S5_sw4 l (fun a b c d e => toI f a d b c e),
      S5_sw3 l (fun a b c d e => toI f a c b d e), S5_sw2 l (toI f)]
    omega
  have h5 : ∀ f : α → α → α → α → α → Nat, S5 l (toI (J5 f)) = 5 * S5 l (toI f) := by
    intro f
    have u : toI (J5 f) = fun a b c d e =>
        toI f a b c d e + (toI f b a c d e + (toI f c a b d e + (toI f d a b c e + toI f e a b c d))) := by
      funext a b c d e; simp only [toI, J5, Nat.add_eq, Int.natCast_add]
    rw [u, S5_add, S5_add, S5_add, S5_add, S5_sw4 l (fun a b c d e => toI f d a b c e),
      S5_sw3 l (fun a b c d e => toI f c a b d e), S5_sw2 l (fun a b c d e => toI f b a c d e),
      S5_sw1 l (toI f)]
    omega
  unfold Sym
  rw [h5, h4, h3, h2]
  omega

theorem J3_symm {f : α → α → α → α → α → Nat} (h : ∀ a b c d e, f a b c e d = f a b c d e) :
    (∀ a b c d e, J3 f a b c e d = J3 f a b c d e) ∧ (∀ a b c d e, J3 f a b d c e = J3 f a b c d e) := by
  constructor <;> intro a b c d e <;> simp only [J3, Nat.add_eq]
  · have := h a b c d e; omega
  · have := h a b e c d; omega

theorem J4_symm {f : α → α → α → α → α → Nat} (h : ∀ a b c d e, f a b c e d = f a b c d e)
    (h' : ∀ a b c d e, f a b d c e = f a b c d e) :
    (∀ a b c d e, J4 f a b c e d = J4 f a b c d e) ∧ (∀ a b c d e, J4 f a b d c e = J4 f a b c d e) ∧
      (∀ a b c d e, J4 f a c b d e = J4 f a b c d e) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro a b c d e <;> simp only [J4, Nat.add_eq]
  · have := h a b c d e; have := h a c b d e; omega
  · have := h' a b c d e; have := h a e b c d; omega
  · have := h' a d b c e; have := h' a e b c d; omega

theorem J5_symm {f : α → α → α → α → α → Nat} (h : ∀ a b c d e, f a b c e d = f a b c d e)
    (h' : ∀ a b c d e, f a b d c e = f a b c d e) (h'' : ∀ a b c d e, f a c b d e = f a b c d e) :
    (∀ a b c d e, J5 f a b c e d = J5 f a b c d e) ∧ (∀ a b c d e, J5 f a b d c e = J5 f a b c d e) ∧
      (∀ a b c d e, J5 f a c b d e = J5 f a b c d e) ∧ (∀ a b c d e, J5 f b a c d e = J5 f a b c d e) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro a b c d e <;> simp only [J5, Nat.add_eq]
  · have := h a b c d e; have := h b a c d e; have := h c a b d e; omega
  · have := h' a b c d e; have := h' b a c d e; have := h e a b c d; omega
  · have := h'' a b c d e; have := h' d a b c e; have := h' e a b c d; omega
  · have := h'' c a b d e; have := h'' d a b c e; have := h'' e a b c d; omega

theorem Sym_symm (f : α → α → α → α → α → Nat) :
    (∀ a b c d e, Sym f a b c e d = Sym f a b c d e) ∧ (∀ a b c d e, Sym f a b d c e = Sym f a b c d e) ∧
      (∀ a b c d e, Sym f a c b d e = Sym f a b c d e) ∧ (∀ a b c d e, Sym f b a c d e = Sym f a b c d e) := by
  have s2 : ∀ a b c d e, J2 f a b c e d = J2 f a b c d e := fun a b c d e => Nat.add_comm _ _
  have s3 := J3_symm s2
  have s4 := J4_symm s3.1 s3.2
  exact J5_symm s4.1 s4.2.1 s4.2.2

/-- A property of five points that is invariant under adjacent swaps holds everywhere
as soon as it holds when the points are sorted by some key. -/
theorem sorted_suffices (K : α → Nat) (R : α → α → α → α → α → Prop)
    (h4 : ∀ a b c d e, R a b c d e → R a b c e d) (h3 : ∀ a b c d e, R a b c d e → R a b d c e)
    (h2 : ∀ a b c d e, R a b c d e → R a c b d e) (h1 : ∀ a b c d e, R a b c d e → R b a c d e)
    (hs : ∀ a b c d e, K b ≤ K a → K c ≤ K b → K d ≤ K c → K e ≤ K d → R a b c d e) :
    ∀ a b c d e, R a b c d e := by
  have t1 : ∀ a b c d e, K c ≤ K b → K d ≤ K c → K e ≤ K d → R a b c d e := by
    intro a b c d e i1 i2 i3
    by_cases j1 : K b ≤ K a
    · exact hs _ _ _ _ _ j1 i1 i2 i3
    · by_cases j2 : K c ≤ K a
      · exact h1 _ _ _ _ _ (hs _ _ _ _ _ (by omega) j2 i2 i3)
      · by_cases j3 : K d ≤ K a
        · exact h1 _ _ _ _ _ (h2 _ _ _ _ _ (hs _ _ _ _ _ i1 (by omega) j3 i3))
        · by_cases j4 : K e ≤ K a
          · exact h1 _ _ _ _ _ (h2 _ _ _ _ _ (h3 _ _ _ _ _ (hs _ _ _ _ _ i1 i2 (by omega) j4)))
          · exact h1 _ _ _ _ _ (h2 _ _ _ _ _ (h3 _ _ _ _ _ (h4 _ _ _ _ _ (hs _ _ _ _ _ i1 i2 i3 (by omega)))))
  have t2 : ∀ a b c d e, K d ≤ K c → K e ≤ K d → R a b c d e := by
    intro a b c d e i2 i3
    by_cases j2 : K c ≤ K b
    · exact t1 _ _ _ _ _ j2 i2 i3
    · by_cases j3 : K d ≤ K b
      · exact h2 _ _ _ _ _ (t1 _ _ _ _ _ (by omega) j3 i3)
      · by_cases j4 : K e ≤ K b
        · exact h2 _ _ _ _ _ (h3 _ _ _ _ _ (t1 _ _ _ _ _ i2 (by omega) j4))
        · exact h2 _ _ _ _ _ (h3 _ _ _ _ _ (h4 _ _ _ _ _ (t1 _ _ _ _ _ i2 i3 (by omega))))
  have t3 : ∀ a b c d e, K e ≤ K d → R a b c d e := by
    intro a b c d e i3
    by_cases j3 : K d ≤ K c
    · exact t2 _ _ _ _ _ j3 i3
    · by_cases j4 : K e ≤ K c
      · exact h3 _ _ _ _ _ (t2 _ _ _ _ _ (by omega) j4)
      · exact h3 _ _ _ _ _ (h4 _ _ _ _ _ (t2 _ _ _ _ _ i3 (by omega)))
  intro a b c d e
  by_cases j4 : K e ≤ K d
  · exact t3 _ _ _ _ _ j4
  · exact h4 _ _ _ _ _ (t3 _ _ _ _ _ (by omega))

end Five

/-! ## Packed tables and the row evaluator

Tables are single natural numbers cut into fixed-width fields, so that the kernel evaluates
every lookup with its built-in natural number arithmetic. -/

/-- Field number `k` of width `w`. -/
def fld (w T k : Nat) : Nat := Nat.mod (Nat.shiftRight T (Nat.mul w k)) (Nat.pow 2 w)
/-- Base three code of three colours. -/
def c3 (a b c : Nat) : Nat := Nat.add a (Nat.mul 3 (Nat.add b (Nat.mul 3 c)))

/-- The tables of one certificate. Rooted values are stored with the offset `2 ^ 41`. -/
structure Tables where
  row : Nat
  col : Nat
  val : Nat
  oneIdx : Nat
  oneVal : Nat
  oneW : Nat

def OFF : Nat := 2199023255552
def rowAt (t i : Nat) (T : Tables) : Nat := fld 16 T.row (Nat.add t (Nat.mul 27 i))
def colAt (t j : Nat) (T : Tables) : Nat := fld 5 T.col (Nat.add t (Nat.mul 27 j))
/-- Three-root row: root type `t`, colour patterns `i`, `j` of the two free points, edge bit `e`. -/
def hr (T : Tables) (t i j e : Nat) : Nat :=
  fld 42 T.val (Nat.add (rowAt t i T) (Nat.add (Nat.mul 2 (colAt t j T)) e))
/-- One-root row, for two flags given by their base three codes. -/
def ho (T : Tables) (p q : Nat) : Nat :=
  fld 42 T.oneVal (Nat.add (Nat.mul T.oneW (fld 5 T.oneIdx p)) (fld 5 T.oneIdx q))

/-- The complete row at the ordered sample `(a, b, c, x, y)`, for a colouring `C`. -/
def hrow {α : Type} (T : Tables) (C : α → α → Nat) (a b c x y : α) : Nat :=
  Nat.add (hr T (c3 (C a b) (C a c) (C b c)) (c3 (C x a) (C x b) (C x c)) (c3 (C y a) (C y b) (C y c))
      (Nat.mod (C x y) 2))
    (ho T (c3 (C a b) (C a c) (C b c)) (c3 (C a x) (C a y) (C x y)))

/-- One if the five points in this order form a closed walk along edges, else zero. -/
def walk {α : Type} (C : α → α → Nat) (a b c d e : α) : Nat :=
  Nat.mul (Nat.mod (C a b) 2) (Nat.mul (Nat.mod (C b c) 2) (Nat.mul (Nat.mod (C c d) 2)
    (Nat.mul (Nat.mod (C d e) 2) (Nat.mod (C e a) 2))))

/-! ## Exhaustive enumeration of admissible colourings, with pruning -/

def all3 (p : Nat → Bool) : Bool := and (p 0) (and (p 1) (p 2))
theorem all3_spec {p : Nat → Bool} (h : all3 p = true) {c : Nat} (hc : c ≤ 2) : p c = true := by
  simp only [all3, Bool.and_eq_true] at h
  have : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  rcases this with e | e | e <;> rw [e]
  · exact h.1
  · exact h.2.1
  · exact h.2.2
def imp (a b : Bool) : Bool := cond a b true
theorem imp_spec {a b : Bool} (h : imp a b = true) (ha : a = true) : b = true := by
  rw [ha] at h; exact h
/-- The mask bit says whether the colour triple is allowed on a triangle. -/
def ok3 (mask a b c : Nat) : Bool := Nat.beq (fld 1 mask (c3 a b c)) 1

/-- Checks `leaf` on every colouring of the ten pairs all of whose ten triangles are allowed. -/
def enum (mask : Nat) (leaf : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) : Bool :=
  all3 fun c01 => all3 fun c02 => all3 fun c12 => imp (ok3 mask c01 c02 c12) <|
  all3 fun c03 => all3 fun c13 => imp (ok3 mask c01 c03 c13) <|
  all3 fun c23 => imp (ok3 mask c02 c03 c23) <| imp (ok3 mask c12 c13 c23) <|
  all3 fun c04 => all3 fun c14 => imp (ok3 mask c01 c04 c14) <|
  all3 fun c24 => imp (ok3 mask c02 c04 c24) <| imp (ok3 mask c12 c14 c24) <|
  all3 fun c34 => imp (ok3 mask c03 c04 c34) <| imp (ok3 mask c13 c14 c34) <| imp (ok3 mask c23 c24 c34) <|
  leaf c01 c02 c03 c04 c12 c13 c14 c23 c24 c34

theorem enum_spec {mask : Nat} {leaf : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool}
    (h : enum mask leaf = true) {α : Type} (C : α → α → Nat) (hC : ∀ x y, C x y ≤ 2)
    (hok : ∀ x y z, ok3 mask (C x y) (C x z) (C y z) = true) (a b c d e : α) :
    leaf (C a b) (C a c) (C a d) (C a e) (C b c) (C b d) (C b e) (C c d) (C c e) (C d e) = true := by
  have h1 := imp_spec (all3_spec (all3_spec (all3_spec h (hC a b)) (hC a c)) (hC b c)) (hok a b c)
  have h2 := imp_spec (all3_spec (all3_spec h1 (hC a d)) (hC b d)) (hok a b d)
  have h3 := imp_spec (imp_spec (all3_spec h2 (hC c d)) (hok a c d)) (hok b c d)
  have h4 := imp_spec (all3_spec (all3_spec h3 (hC a e)) (hC b e)) (hok a b e)
  have h5 := imp_spec (imp_spec (all3_spec h4 (hC c e)) (hok a c e)) (hok b c e)
  exact imp_spec (imp_spec (imp_spec (all3_spec h5 (hC d e)) (hok a d e)) (hok b d e)) (hok c d e)

/-! Five abstract points whose mutual colours are given numbers. -/
structure Row5 where
  v0 : Nat
  v1 : Nat
  v2 : Nat
  v3 : Nat
  v4 : Nat
structure Pt where
  row : Row5
  sel : Row5 → Nat
def Cpt (p q : Pt) : Nat := q.sel p.row

/-- Evaluate a five-point functional of a colouring on explicitly given colours. -/
def ev (F : (Pt → Pt → Nat) → Pt → Pt → Pt → Pt → Pt → Nat)
    (c01 c02 c03 c04 c12 c13 c14 c23 c24 c34 : Nat) : Nat :=
  F Cpt ⟨⟨2, c01, c02, c03, c04⟩, Row5.v0⟩ ⟨⟨c01, 2, c12, c13, c14⟩, Row5.v1⟩
    ⟨⟨c02, c12, 2, c23, c24⟩, Row5.v2⟩ ⟨⟨c03, c13, c23, 2, c34⟩, Row5.v3⟩ ⟨⟨c04, c14, c24, c34, 2⟩, Row5.v4⟩

def cube (c : Nat) : Nat := Nat.mul c (Nat.mul c c)
def key (a b c d : Nat) : Nat := Nat.add (cube a) (Nat.add (cube b) (Nat.add (cube c) (cube d)))
/-- Restrict a leaf check to colourings whose points are sorted by `key`. -/
def sortedLeaf (body : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool)
    (c01 c02 c03 c04 c12 c13 c14 c23 c24 c34 : Nat) : Bool :=
  imp (Nat.ble (key c01 c12 c13 c14) (key c01 c02 c03 c04)) <|
  imp (Nat.ble (key c02 c12 c23 c24) (key c01 c12 c13 c14)) <|
  imp (Nat.ble (key c03 c13 c23 c34) (key c02 c12 c23 c24)) <|
  imp (Nat.ble (key c04 c14 c24 c34) (key c03 c13 c23 c34)) <|
  body c01 c02 c03 c04 c12 c13 c14 c23 c24 c34

/-- The enumeration over sorted admissible colourings settles every five-tuple of points. -/
theorem pointwise {mask : Nat} {body : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool}
    (h : enum mask (sortedLeaf body) = true) {α : Type} (C : α → α → Nat) (hC : ∀ x y, C x y ≤ 2)
    (hsym : ∀ x y, C x y = C y x) (hdiag : ∀ x, C x x = 2)
    (hok : ∀ x y z, ok3 mask (C x y) (C x z) (C y z) = true) (P : α → α → α → α → α → Prop)
    (h4 : ∀ a b c d e, P a b c d e → P a b c e d) (h3 : ∀ a b c d e, P a b c d e → P a b d c e)
    (h2 : ∀ a b c d e, P a b c d e → P a c b d e) (h1 : ∀ a b c d e, P a b c d e → P b a c d e)
    (hP : ∀ a b c d e, body (C a b) (C a c) (C a d) (C a e) (C b c) (C b d) (C b e) (C c d) (C c e)
      (C d e) = true → P a b c d e) : ∀ a b c d e, P a b c d e := by
  intro a b c d e
  let K : α → Nat := fun x => cube (C x a) + cube (C x b) + cube (C x c) + cube (C x d) + cube (C x e)
  let R : α → α → α → α → α → Prop := fun a b c d e =>
    (∀ x, K x = cube (C x a) + cube (C x b) + cube (C x c) + cube (C x d) + cube (C x e)) → P a b c d e
  have key : ∀ a b c d e, R a b c d e := by
    apply sorted_suffices K R
    · intro a b c d e r k; exact h4 _ _ _ _ _ (r fun x => by have := k x; omega)
    · intro a b c d e r k; exact h3 _ _ _ _ _ (r fun x => by have := k x; omega)
    · intro a b c d e r k; exact h2 _ _ _ _ _ (r fun x => by have := k x; omega)
    · intro a b c d e r k; exact h1 _ _ _ _ _ (r fun x => by have := k x; omega)
    · intro a b c d e i1 i2 i3 i4 k
      apply hP
      have q := enum_spec h C hC hok a b c d e
      rw [k a, k b, hdiag, hdiag, hsym b a] at i1
      rw [k b, k c, hdiag, hdiag, hsym b a, hsym c a, hsym c b] at i2
      rw [k c, k d, hdiag, hdiag, hsym c a, hsym c b, hsym d a, hsym d b, hsym d c] at i3
      rw [k d, k e, hdiag, hdiag, hsym d a, hsym d b, hsym d c, hsym e a, hsym e b, hsym e c, hsym e d] at i4
      refine imp_spec (imp_spec (imp_spec (imp_spec q ?_) ?_) ?_) ?_ <;>
        (apply Nat.ble_eq.mpr; simp only [Erdos23E2E.key, Nat.add_eq]; omega)
  exact key a b c d e fun x => rfl

theorem ev_Sym_hrow (T : Tables) {α : Type} (C : α → α → Nat) (hsym : ∀ x y, C x y = C y x) (a b c d e : α) :
    ev (fun C => Sym (hrow T C)) (C a b) (C a c) (C a d) (C a e) (C b c) (C b d) (C b e) (C c d) (C c e) (C d e)
      = Sym (hrow T C) a b c d e := by
  have h : ∀ q10 q20 q30 q40 q21 q31 q41 q32 q42 q43, q10 = C b a → q20 = C c a → q30 = C d a → q40 = C e a →
      q21 = C c b → q31 = C d b → q41 = C e b → q32 = C d c → q42 = C e c → q43 = C e d →
      Sym (hrow T Cpt) ⟨⟨2, C a b, C a c, C a d, C a e⟩, Row5.v0⟩ ⟨⟨q10, 2, C b c, C b d, C b e⟩, Row5.v1⟩
        ⟨⟨q20, q21, 2, C c d, C c e⟩, Row5.v2⟩ ⟨⟨q30, q31, q32, 2, C d e⟩, Row5.v3⟩
        ⟨⟨q40, q41, q42, q43, 2⟩, Row5.v4⟩ = Sym (hrow T C) a b c d e := by
    intros; subst_vars; rfl
  exact h _ _ _ _ _ _ _ _ _ _ (hsym _ _) (hsym _ _) (hsym _ _) (hsym _ _) (hsym _ _) (hsym _ _) (hsym _ _)
    (hsym _ _) (hsym _ _) (hsym _ _)

theorem ev_Sym_walk {α : Type} (C : α → α → Nat) (hsym : ∀ x y, C x y = C y x) (a b c d e : α) :
    ev (fun C => Sym (walk C)) (C a b) (C a c) (C a d) (C a e) (C b c) (C b d) (C b e) (C c d) (C c e) (C d e)
      = Sym (walk C) a b c d e := by
  have h : ∀ q10 q20 q30 q40 q21 q31 q41 q32 q42 q43, q10 = C b a → q20 = C c a → q30 = C d a → q40 = C e a →
      q21 = C c b → q31 = C d b → q41 = C e b → q32 = C d c → q42 = C e c → q43 = C e d →
      Sym (walk Cpt) ⟨⟨2, C a b, C a c, C a d, C a e⟩, Row5.v0⟩ ⟨⟨q10, 2, C b c, C b d, C b e⟩, Row5.v1⟩
        ⟨⟨q20, q21, 2, C c d, C c e⟩, Row5.v2⟩ ⟨⟨q30, q31, q32, 2, C d e⟩, Row5.v3⟩
        ⟨⟨q40, q41, q42, q43, 2⟩, Row5.v4⟩ = Sym (walk C) a b c d e := by
    intros; subst_vars; rfl
  exact h _ _ _ _ _ _ _ _ _ _ (hsym _ _) (hsym _ _) (hsym _ _) (hsym _ _) (hsym _ _) (hsym _ _) (hsym _ _)
    (hsym _ _) (hsym _ _) (hsym _ _)

/-! ## Checked certificate blocks -/

/-- One root type: its code, the start of its table, its table width, the scale `c`, a weighted
Gram list `(D, b, L)` (fields of `L` have width `b` and offset `2 ^ (b - 1)`) and its rooted cuts
`(weight, states)`, where states 0, 1, 2 mean side probabilities 0, 1/2, 1. -/
structure Blk where
  t : Nat
  base : Nat
  w : Nat
  c : Nat
  gram : List (Nat × Nat × Nat)
  cuts : List (Nat × Nat)

/-- Four times the probability that independent points in states `a`, `b` are on the same side. -/
def qn (a b : Nat) : Nat := Nat.add (Nat.mul a b) (Nat.mul (Nat.sub 2 a) (Nat.sub 2 b))
def st (s i : Nat) : Nat := fld 2 s i
def cutK (cuts : List (Nat × Nat)) (i j : Nat) : Nat :=
  match cuts with
  | [] => 0
  | (lam, s) :: r => Nat.add (Nat.mul lam (qn (st s i) (st s j))) (cutK r i j)
def lamSum (cuts : List (Nat × Nat)) : Nat :=
  match cuts with
  | [] => 0
  | (lam, _) :: r => Nat.add lam (lamSum r)
def off (b : Nat) : Nat := Nat.pow 2 (Nat.pred b)
def gX (G : List (Nat × Nat × Nat)) (i j : Nat) : Nat :=
  match G with
  | [] => 0
  | (D, b, L) :: r => Nat.add (Nat.mul D (Nat.mul (off b) (Nat.add (fld b L i) (fld b L j)))) (gX r i j)
def gY (G : List (Nat × Nat × Nat)) (i j : Nat) : Nat :=
  match G with
  | [] => 0
  | (D, b, L) :: r =>
    Nat.add (Nat.mul D (Nat.add (Nat.mul (fld b L i) (fld b L j)) (Nat.mul (off b) (off b)))) (gY r i j)
/-- The Gram form `Σ D (L_i - o) (L_j - o)`. -/
def gP (G : List (Nat × Nat × Nat)) (i j : Nat) : Int :=
  match G with
  | [] => 0
  | (D, b, L) :: r =>
    (D : Int) * (((fld b L i : Nat) - (off b : Nat) : Int) * ((fld b L j : Nat) - (off b : Nat) : Int)) + gP r i j

theorem gP_eq (G : List (Nat × Nat × Nat)) (i j : Nat) : gP G i j = (gY G i j : Int) - (gX G i j : Int) := by
  induction G with
  | nil => rfl
  | cons g r ih =>
    obtain ⟨D, b, L⟩ := g
    simp only [gP, gX, gY, Nat.add_eq, Nat.mul_eq, Int.natCast_add, Int.natCast_mul, ih]
    grind

theorem gP_sum {β : Type} (G : List (Nat × Nat × Nat)) (l : List β) (ι : β → Nat) :
    0 ≤ lsum l fun x => lsum l fun y => gP G (ι x) (ι y) := by
  induction G with
  | nil => simp only [gP, lsum_zero]; exact Int.le_refl 0
  | cons g r ih =>
    obtain ⟨D, b, L⟩ := g
    simp only [gP, lsum_add, lsum_mul]
    have sq := lsum_mul_lsum l fun x => ((fld b L (ι x) : Nat) - (off b : Nat) : Int)
    simp only [lsum_mul] at sq
    rw [sq]
    exact Int.add_nonneg (Int.mul_nonneg (Int.natCast_nonneg D) (sq_nonneg _)) ih

def allB : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, p => and (p n) (allB n p)
theorem allB_spec {n : Nat} {p : Nat → Bool} (h : allB n p = true) : ∀ i, i < n → p i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    simp only [allB, Bool.and_eq_true] at h
    by_cases e : i = n
    · rw [e]; exact h.1
    · exact ih h.2 i (by omega)

/-- `c * (v - OFF + 8 * lam) = gP G i j`, written in natural numbers. -/
def gramOk (c lam v : Nat) (G : List (Nat × Nat × Nat)) (i j : Nat) : Bool :=
  Nat.beq (Nat.add (Nat.mul c (Nat.add v (Nat.mul 8 lam))) (gX G i j)) (Nat.add (Nat.mul c OFF) (gY G i j))

theorem gramOk_spec {c lam v : Nat} {G : List (Nat × Nat × Nat)} {i j : Nat} (h : gramOk c lam v G i j = true) :
    (c : Int) * ((v : Int) - OFF + 8 * lam) = gP G i j := by
  unfold gramOk at h
  generalize OFF = o at h ⊢
  have h1 := Nat.eq_of_beq_eq_true h
  simp only [Nat.add_eq, Nat.mul_eq] at h1
  have h2 : ((c * (v + 8 * lam) + gX G i j : Nat) : Int) = ((c * o + gY G i j : Nat) : Int) := by rw [h1]
  simp only [Int.natCast_add, Int.natCast_mul] at h2
  rw [gP_eq]
  grind

/-- Everything that is checked about a root type. -/
def blkOk (T : Tables) (kap : Nat) (B : Blk) : Bool :=
  and (Nat.blt 0 B.c) <|
  and (allB 27 fun i => and (Nat.blt (colAt B.t i T) B.w)
    (Nat.beq (rowAt B.t i T) (Nat.add B.base (Nat.mul 2 (Nat.mul B.w (colAt B.t i T)))))) <|
  and (allB B.w fun i => (B.cuts.all fun s => Nat.ble (st s.2 i) 2)) <|
  allB B.w fun i => allB B.w fun j =>
    and (gramOk B.c (lamSum B.cuts) (fld 42 T.val (Nat.add B.base (Nat.mul 2 (Nat.add (Nat.mul B.w i) j)))) B.gram i j)
      (Nat.beq (fld 42 T.val (Nat.succ (Nat.add B.base (Nat.mul 2 (Nat.add (Nat.mul B.w i) j)))))
        (Nat.add (fld 42 T.val (Nat.add B.base (Nat.mul 2 (Nat.add (Nat.mul B.w i) j))))
          (Nat.mul kap (cutK B.cuts i j))))

theorem blk_value {T : Tables} {kap : Nat} {B : Blk} (h : blkOk T kap B = true) {i j e : Nat}
    (hi : i < 27) (hj : j < 27) (he : e ≤ 1) :
    ∃ v : Int, (B.c : Int) * v = gP B.gram (colAt B.t i T) (colAt B.t j T) ∧
      (hr T B.t i j e : Int) - OFF
        = v - 8 * lamSum B.cuts + e * (kap * cutK B.cuts (colAt B.t i T) (colAt B.t j T) : Nat) := by
  simp only [blkOk, Bool.and_eq_true] at h
  obtain ⟨_, h1, _, h3⟩ := h
  have a1 := allB_spec h1 i hi
  have a2 := allB_spec h1 j hj
  simp only [Bool.and_eq_true] at a1 a2
  have b1 : colAt B.t i T < B.w := Nat.le_of_ble_eq_true a1.1
  have b2 : colAt B.t j T < B.w := Nat.le_of_ble_eq_true a2.1
  have b3 := Nat.eq_of_beq_eq_true a1.2
  have c1 := allB_spec (allB_spec h3 _ b1) _ b2
  simp only [Bool.and_eq_true] at c1
  have d1 := gramOk_spec c1.1
  have d2 := Nat.eq_of_beq_eq_true c1.2
  refine ⟨_, d1, ?_⟩
  unfold hr
  rw [b3]
  simp only [Nat.add_eq, Nat.mul_eq, Nat.succ_eq_add_one] at d2 ⊢
  have e01 : e = 0 ∨ e = 1 := by omega
  rcases e01 with e0 | e0
  · subst e0
    have : B.base + 2 * (B.w * colAt B.t i T) + (2 * colAt B.t j T + 0)
        = B.base + 2 * (B.w * colAt B.t i T + colAt B.t j T) := by omega
    rw [this]; simp
  · subst e0
    have : B.base + 2 * (B.w * colAt B.t i T) + (2 * colAt B.t j T + 1)
        = B.base + 2 * (B.w * colAt B.t i T + colAt B.t j T) + 1 := by omega
    rw [this, d2]
    generalize kap * cutK B.cuts (colAt B.t i T) (colAt B.t j T) = z
    simp only [Int.natCast_add]
    omega

section Blocks
variable {α : Type}

/-- The hypothesis delivered by the rounding argument: every assignment of states has large cost. -/
def Costly (l : List α) (C : α → α → Nat) (kap : Nat) : Prop :=
  ∀ s : α → Nat, (∀ x, s x ≤ 2) →
    8 * ((l.length : Int) * l.length) + 1 ≤
      kap * lsum l fun x => lsum l fun y => ((C x y % 2 * qn (s x) (s y) : Nat) : Int)

theorem cuts_sum {l : List α} {C : α → α → Nat} {kap : Nat} (H : Costly l C kap) (ι : α → Nat)
    (cuts : List (Nat × Nat)) (h : ∀ p, p ∈ cuts → ∀ x, st p.2 (ι x) ≤ 2) :
    (lamSum cuts : Int) * (8 * ((l.length : Int) * l.length) + 1) ≤
      kap * lsum l fun x => lsum l fun y => ((C x y % 2 * cutK cuts (ι x) (ι y) : Nat) : Int) := by
  induction cuts with
  | nil => simp [cutK, lamSum, lsum_zero]
  | cons p r ih =>
    obtain ⟨lam, s⟩ := p
    have h1 := H (fun x => st s (ι x)) (h (lam, s) (by simp))
    have h2 := ih fun p hp => h p (by simp [hp])
    have h3 := Int.mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg lam)
    have e : (lsum l fun x => lsum l fun y => ((C x y % 2 * cutK ((lam, s) :: r) (ι x) (ι y) : Nat) : Int))
        = lam * (lsum l fun x => lsum l fun y => ((C x y % 2 * qn (st s (ι x)) (st s (ι y)) : Nat) : Int))
          + lsum l fun x => lsum l fun y => ((C x y % 2 * cutK r (ι x) (ι y) : Nat) : Int) := by
      rw [← lsum_mul, ← lsum_add]
      apply lsum_ext; intro x
      rw [← lsum_mul, ← lsum_add]
      apply lsum_ext; intro y
      simp only [cutK, Nat.add_eq, Nat.mul_eq, Int.natCast_mul, Int.natCast_add]
      grind
    rw [e]
    simp only [lamSum, Nat.add_eq, Int.natCast_add, Int.add_mul, Int.mul_add] at *
    have e2 : ∀ X : Int, (kap : Int) * (lam * X) = lam * (kap * X) := fun X => by grind
    rw [e2]
    omega

theorem c3_lt {a b c : Nat} (ha : a ≤ 2) (hb : b ≤ 2) (hc : c ≤ 2) : c3 a b c < 27 := by
  simp only [c3, Nat.add_eq, Nat.mul_eq]; omega

/-- The rooted part of the row, summed over the two free points, is at least the cut weight. -/
theorem rooted_sum {T : Tables} {kap : Nat} {B : Blk} (hB : blkOk T kap B = true)
    {l : List α} {C : α → α → Nat} (hC : ∀ x y, C x y ≤ 2) (H : Costly l C kap) (a b c : α) :
    (lamSum B.cuts : Int) ≤ lsum l fun x => lsum l fun y =>
      (hr T B.t (c3 (C x a) (C x b) (C x c)) (c3 (C y a) (C y b) (C y c)) (Nat.mod (C x y) 2) : Int) - OFF := by
  let ι : α → Nat := fun x => colAt B.t (c3 (C x a) (C x b) (C x c)) T
  have hlt : ∀ x, c3 (C x a) (C x b) (C x c) < 27 := fun x => c3_lt (hC _ _) (hC _ _) (hC _ _)
  have hb := hB
  simp only [blkOk, Bool.and_eq_true] at hb
  obtain ⟨hc, h1, h2, _⟩ := hb
  have hc0 : (0 : Int) < B.c := by
    have : 0 < B.c := Nat.le_of_ble_eq_true hc
    omega
  have hι : ∀ x, ι x < B.w := fun x => by
    have := allB_spec h1 _ (hlt x)
    simp only [Bool.and_eq_true] at this
    exact Nat.le_of_ble_eq_true this.1
  have hs : ∀ p, p ∈ B.cuts → ∀ x, st p.2 (ι x) ≤ 2 := fun p hp x =>
    Nat.le_of_ble_eq_true (List.all_eq_true.mp (allB_spec h2 _ (hι x)) p hp)
  have hcut := cuts_sum H ι B.cuts hs
  let V : α → α → Int := fun x y =>
    (hr T B.t (c3 (C x a) (C x b) (C x c)) (c3 (C y a) (C y b) (C y c)) (Nat.mod (C x y) 2) : Int) - OFF
      + 8 * lamSum B.cuts - kap * ((C x y % 2 * cutK B.cuts (ι x) (ι y) : Nat) : Int)
  have hV : ∀ x y, (B.c : Int) * V x y = gP B.gram (ι x) (ι y) := by
    intro x y
    obtain ⟨v, v1, v2⟩ := blk_value hB (e := Nat.mod (C x y) 2) (hlt x) (hlt y)
      (by have := Nat.mod_lt (C x y) (show 0 < 2 by omega); show C x y % 2 ≤ 1; omega)
    have : V x y = v := by
      show (_ : Int) - OFF + 8 * lamSum B.cuts - _ = v
      rw [v2]
      have : (Nat.mod (C x y) 2) = C x y % 2 := rfl
      rw [this]
      simp only [Int.natCast_mul]
      grind
    rw [this]; exact v1
  have hpos : 0 ≤ lsum l fun x => lsum l fun y => V x y := by
    have h3 : 0 ≤ (B.c : Int) * lsum l fun x => lsum l fun y => V x y := by
      rw [← lsum_mul, lsum_ext l _ (fun x => lsum l fun y => gP B.gram (ι x) (ι y)) fun x => by
        rw [← lsum_mul]; exact lsum_ext _ _ _ fun y => hV x y]
      exact gP_sum _ _ _
    exact Int.nonneg_of_mul_nonneg_right h3 hc0
  have e : (lsum l fun x => lsum l fun y =>
      (hr T B.t (c3 (C x a) (C x b) (C x c)) (c3 (C y a) (C y b) (C y c)) (Nat.mod (C x y) 2) : Int) - OFF)
      = (lsum l fun x => lsum l fun y => V x y)
        + (kap * (lsum l fun x => lsum l fun y => ((C x y % 2 * cutK B.cuts (ι x) (ι y) : Nat) : Int))
          + (l.length : Int) * ((l.length : Int) * (-(8 * lamSum B.cuts)))) := by
    rw [← lsum_const l ((l.length : Int) * (-(8 * lamSum B.cuts))), ← lsum_mul, ← lsum_add, ← lsum_add]
    apply lsum_ext; intro x
    rw [← lsum_const l (-(8 * (lamSum B.cuts : Int))), ← lsum_mul, ← lsum_add, ← lsum_add]
    apply lsum_ext; intro y
    show _ = (_ : Int) - OFF + 8 * lamSum B.cuts - _ + _
    omega
  rw [e]
  have e2 : (l.length : Int) * ((l.length : Int) * (-(8 * lamSum B.cuts)))
      = -(lamSum B.cuts * (8 * ((l.length : Int) * l.length))) := by grind
  rw [e2]
  rw [Int.mul_add, Int.mul_one] at hcut
  omega

/-- Root types without a block must have constant rows. -/
def restOk (T : Tables) (blocks : List Blk) : Bool :=
  and (and (Nat.beq (fld 42 T.val 0) OFF) (Nat.beq (fld 42 T.val 1) OFF)) <|
  allB 27 fun t => or (blocks.any fun B => Nat.beq B.t t)
    (allB 27 fun i => and (Nat.beq (rowAt t i T) 0) (Nat.beq (colAt t i T) 0))

theorem rooted_nonneg {T : Tables} {kap : Nat} {blocks : List Blk} (hB : ∀ B, B ∈ blocks → blkOk T kap B = true)
    (hr0 : restOk T blocks = true) {l : List α} {C : α → α → Nat} (hC : ∀ x y, C x y ≤ 2)
    (H : Costly l C kap) (a b c : α) :
    0 ≤ lsum l fun x => lsum l fun y => (hr T (c3 (C a b) (C a c) (C b c))
      (c3 (C x a) (C x b) (C x c)) (c3 (C y a) (C y b) (C y c)) (Nat.mod (C x y) 2) : Int) - OFF := by
  simp only [restOk, Bool.and_eq_true] at hr0
  obtain ⟨⟨z0, z1⟩, h1⟩ := hr0
  have h2 := allB_spec h1 _ (c3_lt (hC a b) (hC a c) (hC b c))
  rcases (Bool.or_eq_true _ _).mp h2 with h3 | h3
  · obtain ⟨B, m1, m2⟩ := List.any_eq_true.mp h3
    have m3 := Nat.eq_of_beq_eq_true m2
    have := rooted_sum (hB B m1) hC H a b c
    rw [m3] at this
    omega
  · have hlt : ∀ x, c3 (C x a) (C x b) (C x c) < 27 := fun x => c3_lt (hC _ _) (hC _ _) (hC _ _)
    apply Int.le_of_eq
    symm
    rw [lsum_ext l _ (fun _ => 0), lsum_zero]
    intro x
    rw [lsum_ext l _ (fun _ => 0), lsum_zero]
    intro y
    have k1 := allB_spec h3 _ (hlt x)
    have k2 := allB_spec h3 _ (hlt y)
    simp only [Bool.and_eq_true] at k1 k2
    unfold hr
    rw [Nat.eq_of_beq_eq_true k1.1, Nat.eq_of_beq_eq_true k2.2]
    have : (Nat.mod (C x y) 2) = 0 ∨ (Nat.mod (C x y) 2) = 1 := by
      show C x y % 2 = 0 ∨ C x y % 2 = 1
      omega
    rcases this with e | e <;> rw [e]
    · show ((fld 42 T.val 0 : Nat) : Int) - OFF = 0
      rw [Nat.eq_of_beq_eq_true z0]; omega
    · show ((fld 42 T.val 1 : Nat) : Int) - OFF = 0
      rw [Nat.eq_of_beq_eq_true z1]; omega

/-- The one-root block. -/
def oneOk (T : Tables) (B : Blk) : Bool :=
  and (Nat.blt 0 B.c) <| and (Nat.beq B.w T.oneW) <|
  and (allB 27 fun i => Nat.blt (fld 5 T.oneIdx i) B.w) <|
  allB B.w fun i => allB B.w fun j =>
    gramOk B.c 0 (fld 42 T.oneVal (Nat.add (Nat.mul B.w i) j)) B.gram i j

theorem one_nonneg {T : Tables} {B : Blk} (hB : oneOk T B = true) {l : List α} {C : α → α → Nat}
    (hC : ∀ x y, C x y ≤ 2) (a : α) :
    0 ≤ lsum l fun b => lsum l fun c => lsum l fun x => lsum l fun y =>
      (ho T (c3 (C a b) (C a c) (C b c)) (c3 (C a x) (C a y) (C x y)) : Int) - OFF := by
  simp only [oneOk, Bool.and_eq_true] at hB
  obtain ⟨hc, hw, h1, h2⟩ := hB
  have hc0 : (0 : Int) < B.c := by
    have : 0 < B.c := Nat.le_of_ble_eq_true hc
    omega
  let ι : α × α → Nat := fun p => fld 5 T.oneIdx (c3 (C a p.1) (C a p.2) (C p.1 p.2))
  have hι : ∀ p, ι p < B.w := fun p =>
    Nat.le_of_ble_eq_true (allB_spec h1 _ (c3_lt (hC _ _) (hC _ _) (hC _ _)))
  let V : α × α → α × α → Int := fun p q =>
    (ho T (c3 (C a p.1) (C a p.2) (C p.1 p.2)) (c3 (C a q.1) (C a q.2) (C q.1 q.2)) : Int) - OFF
  have hV : ∀ p q, (B.c : Int) * V p q = gP B.gram (ι p) (ι q) := by
    intro p q
    have k := gramOk_spec (allB_spec (allB_spec h2 _ (hι p)) _ (hι q))
    rw [← k]
    show (B.c : Int) * ((ho T _ _ : Int) - OFF) = _
    unfold ho
    rw [← Nat.eq_of_beq_eq_true hw]
    simp [ι]
  have e : (lsum l fun b => lsum l fun c => lsum l fun x => lsum l fun y =>
      (ho T (c3 (C a b) (C a c) (C b c)) (c3 (C a x) (C a y) (C x y)) : Int) - OFF)
      = lsum (pairs l l) fun p => lsum (pairs l l) fun q => V p q := by
    rw [lsum_pairs]
    apply lsum_ext; intro b
    apply lsum_ext; intro c
    rw [lsum_pairs]
  rw [e]
  have h3 : 0 ≤ (B.c : Int) * lsum (pairs l l) fun p => lsum (pairs l l) fun q => V p q := by
    rw [← lsum_mul, lsum_ext _ _ (fun x => lsum (pairs l l) fun y => gP B.gram (ι x) (ι y)) fun x => by
      rw [← lsum_mul]; exact lsum_ext _ _ _ fun y => hV x y]
    exact gP_sum _ _ _
  exact Int.nonneg_of_mul_nonneg_right h3 hc0

end Blocks

/-! ## Certificate data for Theorem A -/

def blkA000 : Blk := ⟨0, 2, 21, 0xe0aa9104ef8a3f60902260a4d09fb65340ed900955f5c4bdbcdc1c33d11e9c9f450ee1c97f4e8c5bd1dfe57740bd163522ab908dacf6e51e105f3774ff3d2662e003ef9ec9d2f9c5872c1b8710e2710ac8982898110502f4204cc815e5801d280930976d64fabd61aec3bc0c2d6df3af72e0b861fa80124ac5671c118c9ba75047e5525f99e76a0365d7db962b22042d3d7e837680361cb716c823629f930166780c16563327a44fce949a2db5d8e5328bd5f205006f12792f43c867d7649df31271c8d71331e498ab68ba71b773c935c1ce9ede8f7c74a12ff8f95fb94868ba4f537eb533825a55e3334e7baac4ecf258775ec652ebb7567b7d24a41f71d302a923c60023c9c55119a689deb02717b35a1aa56ab5f88d7e68fb0ddfa225b6da388724598c15e0259b7eb7acb16a2ebf9e328cd3ef3b9e19534cc9c580b0db4fe6412c2805a0b315fe52f4db6716992348d5c2f404aa4498ed05a67cf2d010f4531ba01a9f,
   [(0xeb82342239c5683f7c5c0b2850525c702151ae1fccbe3db9ca8aa2b1437047ef0fb5bfd53e3e6c0c173ad18a8f7cc24b9dddd97eb95add27f9cd0319878cff94cbfa3e0c5b76a7086a5ab659eb83454dde5479ebda6ed3ffd52f9dda4dcbdb2ce35f3024cd964d5f489b7693fd9ade0d0cacf8170a089c58dcb4dd6787a363d6a9dbcc4729c13d2ff68d11033f1c1871e9c17e3397189a185a5ef0018d4b1b26741b58a1a4370856a748233a9f9fe64ccbca0841be1d6d4a6535c1fa97a93123f0e44b74f5a596738faa81b37abf02178e4947ab3ab022cda7c485855d11469f36071b9f525f7647e998fe2f6bf417747e9457aafb33245e8cae02eb16b44425d4b7f4eb4197fb63ea11c9344f873f67c5b4c0de13e2edb94c47304fe1e7972b48f54ab7de8b966df489eca3f49abc1fa575287a20e3d1faf336101557a7a56d966483a546115b106412f90955139213c4138467f25231e4f78feb3f37495f6b301bc2b6, 21, 0x1000003e4895e2156e0a057885567ea95c14099faa510cb4bc42ab3f5499faa4b9759b828133f54a21968cfd525cbacc432d172eb32ebe8),
    (0x4fec22e79c5e0e9cce941c197bb1c771d8a0b22117712cd653867fa3f6cf4c2d234507d112fda91e7515cada268514966dfe8298ff066847a112c00cd175d437fe9312f543b7243fd1683bb7d2af8c38bde0d161edee45a3fe36d5421c9c11c99f742cc7737b4bd11578029aa6369a748a4c042f45116c89db20fdf37863e51dc6ec55e6edb282bdbd4b6ca6f36cbb187b60b3c3996cba2866d0d1d13019ae70950a80475c717352c34ac0a63f2e43d9fa9c40bff6a8968c55406fb3d5845cdf462f9e2d3319bfd6f67d474da24cf33b7f37d16fc05c5aeada139fd0f00967a498056168935c94b8a37d4d8da9270b2ea33933d5dfae022ded6081205ab672e496aad98a158fbd84b9def4efae40e4b6f6e8739816d8a275122086f282a1439f9aa2e743fd10eadf7c552d0e1bf42e99a1f28f0dea83d1d30f7f57b909be8e3f472b856317e335b2589def671ba974e8aca844242feb4d53f206b046ae4a3a, 43, 0x400000000007e6fa650b5d2688ef2c28ddef7b637ff3c6f74567c3a8b817dcc5d0922899825a8bee148e0341cfd9f652c78dee8acf8751702fb98b8ceb046c8ef28ec67159d7849144cc12d45f70a4701a0e7ecfb29619d608d91de51d8ce2b3aeecb90f71873792dfa576bc0000000000),
    (0x98579809b1cfce4fa7fc9e293a9493eff657daa791088b095f9106a1d12fb0cb2f7b343255cc41c6c636bfa449faa9848b78cbead07b63db4d0bc3759b52e15301b96f7cae2bbd3500a5eac029aecd38db9d3a0f7baa89b9b927c03ebdb20d8a0568fc7ecf510ff3a710f39004b7039d83ad008454960931bd8d1d3a95b5c961da7bc9389f0c676b82e2fd67d3d73ed633ea22273f08d9809ce19fa7b46ac0d1d913ea4e3021ce2a1961c7bbe0467f17644655c6d8a28308e22124274bafa7fe03dd5ba975538dc8cedb195e8d8ed6915bf43af670c2b2e516727417a598241274ee5f2dd5ca11193d1b4a12c48fa73187c7186d948a4ddff77483d2c3bf3683a5a34833fe88e158c2ea9c7da08cf99dd9e1c4bfe38ce9764c4d4ad4def9a6cd3e88cac97b978c5cb5051157cf278cff6ded1ca4811e5f5a14dbb415e422244dfb961c4c23d6473f928c2b5aee1b5f6d45df16c22fd4175cbd0, 63, 0x4000000000000000a0e9bdaf11bf27ba98c97572ee5cb18d2407587452a37ee3172902ffa48e281dac004919fa3e4c91a39409ac8c71b11a706770225738483fab9147e0fbd73062e5205ff491c503b58009233f47c991312db128f041057372c929ebab022e68d1ca04d64638d88d3833b8112b9c241fd5c8a3f07deb982625b6251e0820ae6e59253d756045cd6217ab38452037760000000000000004000000000000000),
    (0x257f55566be2c6719491bf8b7b7324dc44792a064e2f00d77b4a1aa989be4bec6dc743803591d03b54071be9016eaf49753c3a431a9c30022a6073707e16050f1ff9dab87aa382f54bb5a48d68ea0bdeab38de95f2a165f80445da38fc4992ad703bca5218a3f41653d5698e04f43c4f3c6f9b41f56d6bd56c24952a08c7ace2c94ae2a875296fdac4be9c576869a32dec69fb47cf34625ba1f309f9cd92df0e4e62a6d5e645fd106ac775579cb32f02eb0efe3683f44b76f20c615720ff1d66497b9778910a096fb3c6beda79dcb417626505c415bbae294363004b44cf47c53527719bb15483c3fd65075d724ec7d7771daff2d30153238caedec9dc290b1075a120886f62edfbd86c03221b33c1b5753be2ccdba3a83adee79005f16bd294ca4c7778233b5e4941976c38e39c6049a23aa54b12965244eb4449ee41af3d1fcf8164a8a1828743b4c7751e9058b1a3245251a74c, 83, 0x4000000000000000000007d5261d1de232a3fbd60d03dccf94e844edd76edb9fb4b0c3d77209d58316fccb2fe86935efd7f2660adf95bd0e941c9636dd2aeecc2b54902e99b0c265878115dc3e41147d925820c484b24c99d6239e7d8206d1569f5236272b50b03c496f4547ea3a2939584da0ed1f94a5c8da463e21305f77f617f07a6a049b548be96b7123d802b9ed770378bd949af25572a7dffdcb16563e53ba121ff9b33d0987293eb83b71e9405f7b7a6d85ce91cf8272e900000000000000000000200000000000000000000400000000000000000000),
    (0xa14fd402ea94cca7c816630745ca14ddcf1a21ac0869147c861cba8080c5e627471f0346088aaa5e49d43f094612ef4e96bdb86b12a10a2c9b4f4f9f5c4ea51debdff5a5ba23a7d6cc831214d20ea228e43e0656f647fe1c6b673e337c0b97988748ae1849d6f9446d37063f5767134088927831978c913766c1958a7fd0901f9a618262c5acaef536194737badec14edbe9ee528a48ae7e4d0fc9ed017664dfb08f7a02a3eaaf1b10c25a744a08528ef2cebf675d8992dbdaabc64f505c49c088d108bb7f058019e47b94302a56bb9ce271dd968e3e245e88845e9fddf145e0e98764e2e1376cb19fb4c7d3fbc2f73f9f4e96dc998fe2d48cd18d159dd07c9b8473be7501519df99af58df49b832c35bc414a2589d9c0939f3e43938839089246d62d54925170adacf97e63a8efbaaecc141b60106bee627a6dc0de790fad89750795e1c13938f1f092f2c85de74, 107, 0x40000000000000000000000000097e57c80a9f873f0d724d752554a969cd9df68f18303c58463cc199afd2d78862a18c79c213c81eebcbef223ba9dfe5b24c50195216906a3d455a2c6118eaa1fdbcbfb501f2e55e7847afc70bd73a370d10c5150b05849be5dbdb6e1909cec89b379b867412958bd3113a05989f85d0649c98ed5a0a349a74db8f44c9f286526fca84fc2d559769e57adc4df1a61352391c9113c1c34c5d524b96fe20f7812904452360aede4b40a9a7a43b048f9551a9f66d64d57104b2820d4835c12717044a24b505b7323d426d7a5f6f50e3ca868cb217eb0c28b80000000000000000000000000100000000000000000000000000200000000000000000000000000400000000000000000000000000),
    (0x708c7a8ff37c50d652b331231b117a2c115639d524e37626ef49165f7841219bf3b9f3c05c9ab6dbead1629520e48afea21d1b6164a306c4c7e55711438a7c97fa311e3c8358296748d06b651b356b183158ec2de3499c7d481b2db62cdede0b205fdb1d3af936f087f2a296414e177323bac80cab78d1480199454b308ff6d6335d0ecc16bcdb9d55da4d7864075a1978a77cd48636bce49bab2aa84e1151a60da210b23080cb0f5026f4bf4ec66e39a84aaf3bed29ff2a76c56632a0046e1de5613faa97cf54e3b087b56d9d4886f253f6dc99173782706095a6228e1bbe58e07c17295e575d7c995d94a51dba53f4a76173a4ffc1bbe12a08a2c175686e0193fa0244b8049ff7635e4f84f5056bfa5ebebc71c586ec1eba7767e25028bd80e3e1a3ed63731def89ce31f1d3987b2989450217e3682bc2a0f7d7a9020e49684069206d9f59fa36b50, 127, 0x40000000000000000000000000000000b434b92b8963926ff24fc0596230a80a96757d3a0603b88745fc6969bc8f549600b61e2f634bce34a3c3da845c81e4f1e34d901a325a58ec96a3736d48527c183da661a8edc90e0af69cc40e1b6a63c9b5455f713a0047d4a38922281b868ab9dcb245ea2886d4e78510fcba6025ad46a51a7a4ba2fb28d17d61f5ee0823b8467c932cb1a1915fd976a2a96742b2d67cd76707b6fcc6f7d0c1c3b8fba582933590d54ff3f2d7ab8e86e1bd0cd86f627d3052b88d1a7a9ad692ea2817d22047a8fa05b40cf111fcd97c7b31b67b6ac9d68b62bf26087fea24b66291cbf3b22d67ba3bd931d1d25dc2c37a45bee04cc00000000000000000000000000000008000000000000000000000000000000100000000000000000000000000000002000000000000000000000000000000040000000000000000000000000000000),
    (0x34a8b817dbf1bc653206fce19f1b2c29f4c27d34c597fbd7a2884c1db431a03adf14f65701845e3777efd649b97f46f75f697dbbb95b51ddd2f3c5ddc8a26221ba89c3de076dbc0c1e803e523df39d1b1b7d4ed40cdd125af502e940c198da15bbb991e5eb6bdccf18ae361512ad5902f0997300ecd16c5d3fa354b21a774cbf81c62023d854485b0822844ff817ef82084909d29b368deaf8eeec22a24bcd36b0d92b986fd1c54ca994e8426e197b82558247d6d1de39bef1a84fab8eda27612907f333587d5860e10d417437056c8142cf30ee5d73cd891f9e073dc872a7c208a2b0d4d766e7276b51461675c99559b4c6302469dcb4ca5fc27b31d62b1a4b996e434a09ca1be92761ac35ecb828426599114d9a2ea02e1e645b27171d9fee69d57b797279930762a0bfea30d0d8877ade338a1c311cff7c92763b6a6a463099f5a9e018, 146, 0x2000000000000000000000000000000000000995161c6e7800ca501dc99edaf6433a1e52e9d698489f27d61b3ff55df245d840729cc2209ab2934f50c4516b6dc69994fc2f00ee092f54d994a8f75c91b9ce30d67a622095dafa4a8634fb8b2327e57a58d936c6d2b35eff065dcd957f34f9f0d97be395a16580eca4c0a4438f94f7ea93ae13c7a70a446fde82ef94bdbabd65675c6cae575680673446fb2050ddc2f04a45c44ebb19f28c617cef0e294cde6360156395f6f6af0844f67862a9d7702f4ec4c2170943628a09c0d13fe3b036e4d6d8fe18679d1871dc74a601ad0d1efbc0e711e9364dd1691d92958f2982ca82d53a464f7f86fbd0619f84fe237648449cd3d0af4526800127ff666484a48e800000000000000000000000000000000000200000000000000000000000000000000000080000000000000000000000000000000000020000000000000000000000000000000000008000000000000000000000000000000000002000000000000000000000000000000000000),
    (0x2d63cbdc05438b0acc34af4454b388a73c46c3f54f2d7679e870125e84d73f3e23688cf3eed94b0f74dde80c32463b252f02f7ea6e63c2ca3ec14b38ad80a86d23f91917a8af656aa093d24865922a2a3b4e5e2eff342e772055a9c2e51f287b0b1298aa339f553cab860326558f7fb7b49638cda73c3444b482eacb475c723ff0209e476404d418ac9597c4b828afaa92d28d40ca71d02c0c4d3dab03a7b026a1802fe2b574967f4bfc2734cac8b66228263fe8aa4b904197ee8b83e2e055773ed6917109c9576baa8e5ce9300d0e7149ec7d2402b0a2010aa603be3fc1dcf19635cb64bbe14ebbd1276b2d5f77a881cb59a82173d250c7973ed8ecd163c2ef4627c1e4634c602fbd6d3ca42d7aa4c5a3a5c0e66d215c253719e54bdedd61b497148a9b2bc486da9df87a9967e886ca0d5c4c78b310f5f93b6d1fa3dbf18e90bbf65182742bcf3cce95d5f97821aa30, 101, 0x1000000000000000000000000075b74fd910f3f9c7be1b6b216baaffcac002514132ea957a245eb393fa7b8498891e5fbc22b6eabff2b00094504cbaa55e89120e5a00c395bbe4363e4a56a53d6727f4f70931123cbf78456c83968030e56ef90d8f9295a9521c0e2881ed327743cb19f3d4c0438072e1dae20c97cd1b7f45bd0a08d9890c34294f062a84ede85046cc4861a14a78315426da5d9aabe13f62a5237d2ef4ddf7a9de3430108987294794dcc00000000000000000000000020000000000000000000000001000000000000000000000000080000000000000000000000004000000000000000000000000200000000000000000000000010000000000000000000000000),
    (0x4983ea7a5dbe97d7213fa767be4a031e4e0a1be8953d0b6f858f790ed129e5b76a50a416a7ef9337aeaa74ea46a16f2e82f91e50311a2a0e788073ca155246b1b4fb272fc27c35e6a3daa077fce7de294b0437b2ef9f93a6fab05fdcca08e2c66cba2c91211bc6fcb813b911e0f443804e1bf5348f7708f31fa2f2c92210c27f68ceb8817ab035ee318f00cc9316da235a11a1b880f929b458fb675cf6d15f57e9d79246be234c9e0066f43e3666b61efd6594da0524032c8934646c4e5ff074f9386abdf6ce35f7d6282d92f6f131005a6ad22c6f2587e26e7da0cbc617842475a8d57335459b932152dfbb7feaffefeb57d815e80bdf2de69e3c7ca827cec7eac41c124b1d007c5bb8f362256cec908c4e24c951b4c5fc9ccd1f3bee6c37372ab95133641119545431d4ada3ab6516d9197351df4595e8407ca7bee59e768c6f9c20cf864bff049fd3f8, 120, 0x800000000000000000000000000000811cb09ce4e89c7cdc6b5d20022680454c97de134d07b7f0be3fee6d5e223ded32e48e52d7bf7e59ee61f8c5f3454c97de134d07b7f0be3fee6d5e2272129198b6c49eb700acb109d27a153ded32e48e52d7bf7e59ee61f8c5f372129198b6c49eb700acb109d27a15383296e4cca3997adac99f33e0b290b2ed35dbf6807766a75d15e0ca37c3dc24c7ce0e82a5d84c34365307a211dc24c7ce0e82a5d84c34365307a211e4602c723e5ac188532de8026faf19800000000000000000000000000000800000000000000000000000000000800000000000000000000000000000800000000000000000000000000000800000000000000000000000000000800000000000000000000000000000800000000000000000000000000000800000000000000000000000000000),
    (0x324a04d2e72ff81596011d997b58f803d458a4b3aebf59c23b92f8936a26b44b3bf4ea58c165a6c72b4f8432dda3f93d03361acd42c1952509f9a13178199d0f45f663414f72ae2e3f33ebf2c071e5f10df6f96f610f5eb5ecff91338356bb309009ef7f7d15cafc868c77273c97800e60d1425694579e79a48fe737bfb0adde303a0b0e41c69d6a6313a72af1bf2687753ceaebb964ef657972c6674899bf0e5e591810bef672e6d7ebe155b1237fdc11340440d15833ef50c46209bf1405cd7a3812e7efea4b8d0e5c662efcb8f3c65b73d1afc56b6d2804caf6775530412d94d563a7efdc2c135a6ee2e417746eec7ebab3d11b9ee92a6bdb039908a16ea04f7643af0d9ba6bb767d860620f7246832e262b2b93c85b4b2726ff693a863173591257cf112f0319f40280502df65eed74df9894fc642, 202, 0x200000000000000000000000000000000000000000000000000988d1b0b33ce7f48f592da94b558ca0a9c17f471013fa8ee2895b16adbe4a1e7670abe6856958ffc23b23fd311a6cfa537ad367d02a99a73499e0517a65ca4f5ca4a289fb01f6107b259aff5a1b7aacba5b57baa4c14b1244071805ab74e8787b99b7d31d27956b4fad4e9040ef0aff6c1e00e52975f11d1a6e64e71e3b9965ccea9e58a84da55b9d27cd65cf35c0eb3316262683271fac87f47a7131632c12c35d9a26bb693e065aa717bcc92dbd1304dfda4a3f49e3d9c1971dcbb1f0fed5f5678637d5c222a41839e6544866ff63b8b409c5a82bc32e6ea45b553b128b3465ee90ae64824929f7c12f3bf00d3cbacdf4f6c3ed6a8b6caa047cf33dc1ada38770a8696680bbf1cccb1c925c8a87e03ddbadec874620000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000),
    (0x26d6f7485f93ab132bda6ac25fbe267371f973b43b3d082f141e7c90145a957e1b8ee20558db713c853287f59d797717119dcb85f08523fe8b804cdabf6b073142e790f22dda2bc8c3bd65daf690bd4d5c581c8e4c78fcce32684a6f9f55378cc2677f3b7a8bd6d59e6bb8d3b5968d36600c7fe24688abff0845c86ae1a95becf9a6308dabc5d56045a205ce84da2d38e5de9886cc9e2ce2c5dbb67f2481695719599b2af72ba0d478a1d42822b1954306be2be9caba454a42817d9ad8980006ca649a9abf48fd65af7453eff268341f30bc9c9def08bd039bcb569221bcbfa62364f16b8524163e62b5515f2a68a825531e3185236660b9aa09c66a1b88b68219f26ae19a50b065e2e14005c530213e5a48dd3a733a655c755b90a599ecce4e90edb7fa7075bac34183f44cbcae580bfc9e, 222, 0x2000000000000000000000000000000000000000000000000000000092ab3720967e5ee0da03c09677fcd2b61db4c1b1843443c179e99579d9960c3432f15b004dc8b6968143ea0fadbdab8e1e227842f4400f55beb41545bca3126c29e54345aaf0725586c4fe4ce4cc7ef4268712d6152697101c326c12db5318e86c1a886d70a8f74d3563cdbecd8d668cef978203bfd7070a25e6e9201f2f22a52c2e64e52e1c9c323147c9d180d473325870cde3ae0791c00cf31f1821ff7546c0ba4e8410f0c740c3e16f32c154c819cc4357d2e399866d4e81488c8aeabe33ce855fe353410d8029cba5c6f898bdd0112843b98860be3f762c853c1e626bac32e748762875e4bc9570ed1a275a3b5de860f4d2b2c0f8bd43571431fbe227cb0d49ea8f05ef5889e1206d919c81fd98bd687a17aab800000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000),
    (0x4707f01839b2169a4a1151eec631fa7bbbde3a61a18e1daaf7d7e3cc226539a89d8774de2e54dd2eaaa8339cb3933a04bcd3d22d13dca4bc2adaf41036a980c735344e446c20e2c4026d4a9d91a445d9e81ae91513c41c24177bdd79da302c76d411fb6295dcf2c07f92343591e95d7b3d70a567dfcebd1386580b2ee714eeabe1636814d003819fe8522ccdd0d31f51f22e4da1f6a8fd5fff5a0e2fcf3dbfcca3f14b7a44da45f86c46f7e6dd1589c99c3b1bd3e4bbb21616ef0db5558618e8203d6c6e1e7a9a5f4b94dc94eea4c3b1473a5fcfc88fd5a5bbf2a55c77d3206645a56af894d474b24049d9da086bd1fa3574b2ffe8cc2d233488f2223b8143f4588f676beefdfa3d5f85e3857a6fd5943c19b036aaa04e23fdb02103ae5f1ee4a132e32c5b422a2b468ec7c756b5e51985d954fc6f639a390af94164c6ab591fc3c6, 157, 0x10000000000000000000000000000000000000005cd6ddbb5fa9f73c0eb51e4f511b2d852af04b3c89369ad2a470ad4b9138fa7302b50916c97f8621ed85061f9ba93dad27bd797e62e76940a2b269224da6b4a91c2b52e44e3e9cc0ad4245b25fe185d6f02f3a1d5eef9f1f6239affc127e2ea7576bc3db0a0c3f37527b5a4f7af2fcc5ced2814564d175bc0bce8757bbe7c7d88e6bff049f8ba9d5daef29afc8f691c2744723e256466b1fbb88c256c9de4e3034e3b6a2d76b8872dda8565e8d5f501e4400000000000000000000000000000000000000200000000000000000000000000000000000000100000000000000000000000000000000000000080000000000000000000000000000000000000040000000000000000000000000000000000000020000000000000000000000000000000000000010000000000000000000000000000000000000008000000000000000000000000000000000000004000000000000000000000000000000000000002000000000000000000000000000000000000001000000000000000000000000000000000000000),
    (0x6b8f05e736be1c8281ead21b87886126b9ff1c979ea9ebdbe7eed0e3cd4bea24e70c0bef1aa43c1388e068d59dd814d7e1f3c5d2a36ece3d58ac0d624487dca500057db98826ac09ac84d3fdd8bfad4205a1b895a23926ca2259322fc1b77265df52ae2a07ee4b366662dc703de972c2150fd730376d98844b911fce9c6662acc6396e831e283840d8f20aad8e59ad13c7dc516fb8733d8158450a7ac982da3d78b0ff47c9849d6efe4be605bbeec6b0ac880d2f4c38abf13ff21fac6bce5568a0189bb3a8a0b0453d9db7f08d8f8e8b64a68365da2fc845b3ba33d15a93f994a69c5be6ecd2d596dab6554a86d7432dfd61dcfc4d3ee38b4f97da1409929ffb907cdd1b8587706677466cd01c74629c8c7a3bf29ceff83a0521ff9334e378ac2d925aaacfb50e1d491f3213a599ca4938893698b5b978afff834d7ca, 177, 0x1000000000000000000000000000000000000000000005cca71eec462cc1a4d5d47dd850ae0a520d7f9a6d48cdb39717573825369a84997fc55edca9da0f78735d1c81d9b303ec70aab84b7947b7eb6c49910b5769523d19596ce5c5d5ce094da6a1265ff157b72a7683de1cd7472019ec7d5cf908d3144bfc64dcb5850baad084e15572f0bb36607d8e1557096f28f6fd6d8932216aed2a47a32b067b1f573e4234c512ff19372d6142eab42138555cbc3aafa2f65f29d628984d8486d80c74496a2432f94c3c7800000000000000000000000000000000000000000004000000000000000000000000000000000000000000020000000000000000000000000000000000000000000100000000000000000000000000000000000000000000800000000000000000000000000000000000000000004000000000000000000000000000000000000000000020000000000000000000000000000000000000000000100000000000000000000000000000000000000000000800000000000000000000000000000000000000000004000000000000000000000000000000000000000000020000000000000000000000000000000000000000000100000000000000000000000000000000000000000000),
    (0x6fb93142fed3bffdb4437ea68cbf83f353e70743365e0286e54281d2016fd236e962fc3a90ad6886fab9550bc58c19e8d983673551bdd157dcccc1f71d7de2247d26d4a27e813a6e654f44612d296cf80005204505508feb7497d5697633b0c8823b94a8861d46e2a5d5b67ca4c108fce55eb4b881c8276c959aebe829c5bd12aca615c400f5f0d71f90c56b9b43810b4be73636f1ed01444688fb08b522e9860d74fcf52becdf8d1fe0011f28ae196145e6f0dfec12d53ebed9868b45b803834072914105655866afbcbe0500d1f1989042efef0f21c340086edc99beff1a58e486effd5a39c2f7eecbbe267cba71f0a92cf1a32cfef1970bd554be81b05a82fb30713fb3c03a8cd6adfb0f9fc81de2d5a99aec316d44e17de30e01869ad11edb773288, 276, 0x8000000000000000000000000000000000000000000000000000000000000000000008c3b3280fee2e06229cc253ce649fc512efdb4a3dc68ea4c0284342e85dc8f73bf08759f0598cb4acdfeda6deb582d4c21d409e8424e6420c7457396563431439f9c324798958107cd1ef90058f9f9de5e3cda5dea1733ac1a1fa09540756129df3463143c5c4c5698aa605bdde656cc454a2bab59cb89e1b7e3759dc1e18882b9628ded421a3577808e587eeabb586623b654946f027e692cb04cf79f8f0d4c47e4b2d5c2dab9a524adadb9443be191665b361273b5dd4026214c7f79b5926b12f00ff32de8de91216720ee40e511f7638466c50c3c06bc9765a83da4a36581d9b02801f882e12dd6f9d1bf7644307095e800000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000),
    (0x3d48deb1265c10e6d368580c1061f0d8c3a64ef4ed21e6c0911eecb31d705b25ccf6dd6e403e27e04bf56735e6a024020d41ec3a0968ea79cfca2213772988e30e99e0094ac484457c5d3f0fb276725ed4fdc8f792cd86a22232b83cb1f1226d15bf7a871f2f2c5151eed20c4be1f406942c8a369d24806d9e5ad26066967dd17451928ebc82099d8736944f5e56f8a39d56d2d496b256184fdf8e7aad43e30ac8668b4fe69914b82da22756702cc6661e8f852e6c673b04a91ac94f8d5feecdd4bade40e03bc59075f5462074e43682bad315702583f0fa4ecb378e5b06dd806cdbf485654e4b6a2bdbcfb76ccf323eb28ff37b66aaa222ff5a86ee3ad7b69d96963ac5da7454b7cc0513a3862a9d2ba693e4325980ad2ffc6476c92ed08, 298, 0x2000000000000000000000000000000000000000000000000000000000000000000000000007e4d03ac6a0d0cdb3c2c12603437fe922af76ccc5649cbea8d0692d4c24c1e2aa4ed5c3c93d6e446ede78cba7ce318c6859e1a1504f36d7fbfeb51a4f1a8048c93f731c543eec04bdb0927b4833e534b22433d28d7459705c430519f808bb4bb3aac21fa8c0dee85e2a07f78729d8d9e3d815070a626d1e46db242ed999cb2db42711b3344489b04fe24fb6499749cf505ef45ec4283c2836e7cbd57afb247ec4ce8219d343e41d4635bba7c814a6e35b373ba362a69c2ffc6b0b6a84af1516faf8867ec982fc381641794312962c1f91cca656fe4dd057b08da968ae019d9180000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000),
    (0x60dcb74927068cef2b5632ff9575d9da64556b2d1643c028fcd33a3464f7c9af8176f3bb6899053e68b513ecd749298613846cd68989a31f21bd241fd3563a6a09ee8669b48b9f50a2db549233614c3105e1c23fc5dde09e43524d177fb5ab2d66f7fdf74862a39c08146214c493a8fda3d45a5262f9b31965cbffa580ee3b5a0b09b00a1f447a26a42ce24bce04c13769cdae3dec21cf8902c13c2b951ecb73f2a45bd7098c9b19441b065f5889fadfcece55f824ed5fbcb119f6d46933d345e0841cbca392f5bdbfbcac7ce0a9fe3c4db86aac8e7ebb773a13ac4a16f08b9922c400ab64a160c6fd0efed05e2bb479fb0dcb567fc5df0804a89ac865e31d3d0eb4ab9fe8407f9e4d24fa442d6fb31bbe138fddeab877ffd6f4b19c23518, 298, 0x2000000000000000000000000000000000000000000000000000000000000000000000000009290b678d96b606ff9a7df1697083223bcf9496b83bc8775db43ca19e3bdf95146eff018c79633f3a886e60380a22dce2b0002d5d599ff73018d0a4457c53a623daf6486ef0fd9019a02843981b1ba672fa166138e803d4696977365007f6d12032b9b7cd66796c33c08c749998b4e352fa16b9e861e4d8b04c30a61675d208d6154122c1bd4e594f29e2d85bc2dc93587792b8c9bf8f60e0baacd3e6af231cc3f456cd61eeb44e2180716e8a0fa65b13804780533c14db3b4bd20000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000),
    (0x59b2a7577cf166ee6972e6001bd709383b332a950dc1551e034b58dfbdb9524914b6b1ef70f8bf208bb8eb894de27b256340d2cb6908324ba6e1dc37e53037f37b012095b8fc5ed97c6685dce25de2e787f8f735b806cbb43ec5c2120e84896eb9c18679a49d4fa799472c44663b986715ddbde7e9a05a8d792351388aaa858c8aaeea22995031af448d6fa9767ef25db99e3bb57d070236e3dd99a67ae92700b26009cb8cc07eedf917fab9503921f35b23c739ea8275adda8187759ab207ece4046f09f30422753885061ba7679295c280c53cfecdd70fe8048ce13b919272237d78585a92ac7d479a56ea589cc848e9d218da71632f6e02fe27a22a00d4b65831bf0d6898f697126f41b181393b96dec3fb34f96d431ab50299008ac743aaf0ab226a037ab991cbf40d65b6bfb94450c5cea0c0987f708, 194, 0x20000000000000000000000000000000000000000000000005e76826416af02c0a604d677d5fd928a34de1b510976ed8e9aa2570578f347133b07124725d40cc3bc5ab28d4bc62aca46d3c49360ce6a9073a7cf1babc9af54becf73c136e287323fc9842f66e88d27a575c5f4b36b3809b1ea5205ae778c6b3780000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000),
    (0x508f85dca55f208f31b3a722a615d129e4cc45d98a68308932dececa9ddec07484b1b80127cc5b1c460a25fc49be6bc20f17bb074ad2afab79182591a98098a1816fb317c8ce7e1ade2ca1139453f00bb13a4eb15a48f04f0c4de2bc8a6759f40239122dde4035afc27c67202b1de36feb83ec77b08add7db6b4e045bd1f7228f0747a7b3deb2341a968e73b013a428c76ef4568e62d7f55d04fc833c50403b228ff1c7f305cc8e4c400534bd129ec51a07c9a806006115a28d3ce8093f127eda607ad2df85a23bc87d8f2aa51ac950af2364a88f76d73ce6bdffd223f66da556e7a83cf24eae474caf3cab89df0de7e952e090704441389158e0c28ff6c497525cdf110a4d76b860b92a546bad9ac641d926c17a2e9c3685ee5c2ab11df13647518ce3b89f755f35090bd0ed55788c77a4418b8, 212, 0x8000000000000000000000000000000000000000000000000000074b87fe2cbc77cdeb607ece63c98932167f488d39f9aeb1d63c018874b31999e0ceebcd555f2b63235033e72216afe6cc971b25b4bcc7637767898912a09f6690900fac580e625b724f40d627e72abe8000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000),
    (0x3da7e573abcad7e39e52412d3899d3a8070fb8bcf03f4f6ba96d738f89b5bb98f63ba1233fccd5b0901fe18344ca3dda8cdefc039613ac00b0a7a7b4274fe73c434bc7a1cc978cfa91fe1f79168f77165b5aff13507613a0cb6841ecb68ab2f376babd8320044c9bdb53b83c050a36af318ffdedbbf01d731dc2bfc34f2f68892564cd0559a33e984b1ac3db510c1c36f4a2f304c3c63dfc7080c8da420f7e3e546b69ecacb170767b02d0696941f042fa7031fccd45a2ad3531b85a9cb7c65a3caaf2c1d1e02cb31869f6f5ab6920bbbee68c61b3a32d00014061df64a6f3240e5b3cce1f0870087301b2b906214053fe46856fd5fffb53cf0b6904cdc71fea4fbf986c058c2437a9459fd65ae44c8d73b25aa8c08c54ac7b6a2666065b7379d5122837949da983d2a503046adaf36184f5b8eae0fceb120234ab538a32bec07687beb9fa9c9c2634e715bcdd48, 109, 0x100000000000000000000000000066d8f1093958e4b6f6bf765b35ae0e7c26205f8c6a22724f697ce760000000000000000000000000010000000000000000000000000008000000000000000000000000004000000000000000000000000002000000000000000000000000001000000000000000000000000000800000000000000000000000000400000000000000000000000000200000000000000000000000000100000000000000000000000000080000000000000000000000000040000000000000000000000000020000000000000000000000000010000000000000000000000000008000000000000000000000000004000000000000000000000000002000000000000000000000000001000000000000000000000000000),
    (0x4b628eb4540db179a7c1bf298ad37d53d68b0e7d5ea44af5fe637546ea3ed3f272847fe3179961d42fbd02aa3c874f966cb2fb49731dac597b19e08fad028ff0a54b1d0919e1923b2f59b28ebc0b06f72b4471287f96c861408491cb1a1ed8ec3df50d05a8ddcdc2ec60f4b63b023e6b60d1ed40fa9eaafb16975103ada3050fccd836b24903c2efc6f4afc7f4ca71d935c30948806037420d23fc75b9f4ec20e75054af02338a8018d6500cee743fe30e87aae4164a5029451adceff08fb5d3c708a8bc27bcffa904a6b3101a852d16662c438dee921e469c8562ce32b2f37fe8d65f5ac760a331405772ab8a807ac15b227fb843bbd9c32524ad51f67461f78a2d4b01a9da5bd18d97ef2b5afb99f0e21409c0609d739d966cffec4d6c4ba37e494fc2e69461f1dfab720c4a6a480251356f37dcfb432d8992d8a7428bad715e2645525720ef67e5f905dbe8ea3abca45aad338b5af31c58c209c5f45fed8e93ded097562e105a0, 2, 0x2eaaaaaaaaa)],
   [(54245744, 0x8000aa8a20), (22956304, 0x2288aa2289)]⟩
def blkA010 : Blk := ⟨3, 884, 14, 0x259b1eb94813ddf51160a5229135b2f15e6bd0b63c9e99da04d2d6dc672dd21d67c450ac8fc42b165efc69ce6f9e881a3fdf5ad1d1b015b396b960f53abd41350a7c1845f2c8cd629c0851da68f3a317f7496ebf77ebe2ea12eb0374e802968a48dfc40e2cf36d207a2a01b154d4f7ff28c13805bd8249e66f8df8da5012b7e017aa77ed7db8a9f816abee662ee405865798f30dfb223d64a6ad6cadf0e6da4de40cd7cdee58baba0c39,
   [(0x4507153e526d30e97052700b0208683fb2b24effba000b1d971cfb9267e918685d6c40a578d2c0a04efdf3e9af36457bef36b95a91dcc292e46152c63006491c60eb72a5ad09e252ae603f22fa7c2b2e7541f4e55d4d9c16201a17aa032ceb010384ad334049d2119406d74d56b563cc426427dc5ecd012e51434674996ff76b801f8567b0c28b462817024ef8d5df8ea426ee49bd1a830561cb9da714af69231a78325107e05d010, 25, 0x2000000deb8f590ef5bcb2ea05da81ad0929416f637dbb4f6924399f70e8a84965e489e4f3c21245d11ab1e9),
    (0x1008888c26f08dc24f7aa3aee012ef660b715ca597f8d90f0f712f60acf23a2d09e59f73f0dac3597d1a615699a79c46f265e76ec4cd47d621f357fd180f97ab14b0b7ceee99f7dad793fa9896acb10a907ed3d5fe919a0406150e730d651578ecb3815b5e99d5d0709a3ee3b864a3c4a869eaa71ff394776aa2c13ac8c9cbb5173d1a599f5c2816afcd4c9a0dc0514a6e9a9fc59374bd9210bc0742624c027bbb36048, 44, 0x80000000000f9bcc1621fc30924a1163aa85442797cde1be21a8c7a4023da5cb2400f2c51785c1a3a30d49d5cfca30abfc57f26198b17e61ddcb0460e829da1dff6cc4e25832e7280000000000),
    (0x3bb71a2872cdeea36e1f4575a1a47a7cd3e6f8df0cda2d8b4d7c8b6287a61400fade33db43df50e541bf678edfb4af75d964e64e25cbb384727b19633d0ae61adb04a5bcc7d5949f16ad3c903912be8423b11bf60d5434c7ad7c881a8eee7618aa473491f394c7a1a22948a7e2ff3a60bf96210f000405347c1b4801065eae16d3a9b95f991a1491aa8f4e09c0162683e0636a536310e558c8acee7a19ea3c, 60, 0x8000000000000007f81ef9b7a4a96f79e498ea43e06fc90c6c93c21d8a366323f988f9b1e2e8f27a431de849b79bdc011675c068b79f447f95be765d6796815ab8daa7e5d9f9f4ea28f0b199236540f5f4094e458554992e16e4800000000000000800000000000000),
    (0xae0215af1714f1fa6545c292e270a660fea56c4aa8e2f1c1f38ce71772d2506a82ed1701d14412e14dfe9c6a8935a530ad8dafbfc3eee5d49ef914fde519827991b1fb36634d6cb3fd5ad96e7f99f6045e7da6963fa56399c17efba658a15056db6bfd878915c5a32675453faa2f7faaeb62b6a1fd3ad4e927497c339f907744e0e790126c6f8a3891c94e6a1975e3f86039007a10a824296, 87, 0x2000000000000000000000497ac17f93242110994830c3cbb1b7e07a3a037968681e6d3dddcabb38df5dea51c9b11d75d0675d7f08461c127287dde26fe45922c3c646c0cd6b46f553fd6ae4516eb7ca449af2e6b1203a4f99667baa6b038466adda400276c1a787e13782de04fb80de0857e99b2af6fcd500000000000000000000020000000000000000000004000000000000000000000),
    (0xd92a9031fab295fdcba5eab8b1d58adafb8640595c367a8238ff7fa5d259906c939cdc9274093fa7b73efc3f5fbee03ae90d0a6b8f1bf00cbc82f01361fb9e807560e5463164ee3cc772356e57f2b126dd64b2863531fed9f11e8e8a6f0a8c491848805a22b44fc680b9a1c409fa9a69803a8afb66947a7ecd913b5ff820876d81f4c1de9fc764b1c21385216c39acc221a8ec, 106, 0x8000000000000000000000000019f0d2fce6961c9d0d833abeceb7a8d7a1bd4e02e22a5fda7ad6620fb965677dbdd0d3a0f7485192715d60204ec7612a1c4dc58ef1603dfd5158115a9c29880a042c76a012f491283bb1fd41d0e7b19dca55ef778c7c68fc78b666d2787b3a786068ab1c5a2e26239287b19693dad07378b374c7354c6df8000000000000000000000000020000000000000000000000000080000000000000000000000000200000000000000000000000000),
    (0x17fdf4216084de7dd47f7a592e45d9b016649ed91c58542a8eceefa9cbcbe4435e285a7c3538c5816ec66d87120fa422026adaf1cb77fa203ab1ae18afd744bf99d38f3e851666398d331e94f86aa0bbbff45caa32cda62a4db7116ec3143e4fc0898dd04a1ca5ad92ed4ceebeded7f9f9cc559085a772d755cc6cacc4882f488b9cdd395176d22dbb3e5eba00928, 127, 0x200000000000000000000000000000002080cdde978151c195d24e55a6f21d1c6b717fbc0871c058267cbd9d680d55058ff5422e9c27e04d2ac169e788f9f4756b5916cbbf6590f87d64557a32c9715423e35f4905f9876b0b1db0e3b1d96ae8784ba913b1b0b63c4d72c9f7e44d87d295185ceafe9f968b594d8c5c54f2d7f1779e17b5332d2f8073ab43f81df515c00000000000000000000000000000008000000000000000000000000000000100000000000000000000000000000002000000000000000000000000000000040000000000000000000000000000000),
    (0x13d77d808ac58953f92e547931493cceafbae6e78d6a2774358b62b21b2ad528537997f9d8e2ce4854f07bc566a99224ac90f38ad5dab854179598913c09b0c9d909702940cf166d3fcd8717d90dfaea1fba9cab45202489e0cc1182f1bcbce3a98419ca2c2eb0112c7c694a2e75dc2820177a5fd07a9c1394a474d2d5cd58b262749e2708306597e, 152, 0x80000000000000000000000000000000000000555d739d0cd6a0349c780d0ae9466c848babba79e88474ed056fefa3bc3558431981a80f8c447a796839d60452c295f9bb00c77b9c2b970eb02d0f1a94472e73914fe4bab9d836ba378a6815816d76c21df2e9281e0363d3a94551bc86da2eae088f0b3aba3562d672dd2c2c7c95b04ebafcd5117a899b3c6414a736a00e4a8aa768042285800000000000000000000000000000000000008000000000000000000000000000000000000080000000000000000000000000000000000000800000000000000000000000000000000000008000000000000000000000000000000000000080000000000000000000000000000000000000),
    (0xef566d88c3dbbbea109a7d99e486dc139cb0a1f7150280e894230ed542b40025c9927dce586cf68eb806bb789b2afbfd88d247667ffc37f782d4cb02195ca29623b65994885eeaea72317f5c78105c558e6e3348db7b7653753c6f09efa847312fe9f1ce8999499e6953efe59b4712be8d38b499dddb986a8170c4b7e625cbaafa2514, 171, 0x2000000000000000000000000000000000000000000186ddb7a358c0375c4a367b23449d7fb4bea3d5be178487d54fbe1256b31be2ab96d7cef84da109095750cd1a8db0517eeecc2075fbf3651b5c8a4f6265aea0c9c9dc592a096be23697d1a90a9c3c5399e0d15d7006c4c0235ac31e42abe8558926c196f2bafadb9d92f8ff3d8c53e86958a25cd14e6bdc78256d074e4007735500000000000000000000000000000000000000000020000000000000000000000000000000000000000004000000000000000000000000000000000000000000800000000000000000000000000000000000000000100000000000000000000000000000000000000000020000000000000000000000000000000000000000004000000000000000000000000000000000000000000),
    (0x2879ff36add9f4505c8b9935035a537d1ca0d7405f751698a56ddddedef5064e371e164399a308c68ec5ef039b4e7128216479562c678fc228ef1e95b10e5df0939f4df65e0c29d63e932c23b0e4d3f493e34c768f1f4813d51df3b154c260550193dff9de52ba0c94eca304783368b01f0f82799364347a1865b3b882fc, 192, 0x800000000000000000000000000000000000000000000000319f3c91ccfe8507a7bb4d741b0ad579bec01bfb6e8d85b1861fd035024d09d5ca9e25f4f1f6f9f7a81aa960efe789b6f2eb7a86da3f6c837945bf24e961af780f7c0c70db003baa5b7548e758c20e74defef366fb937b0e31c3d793b6723ea5bc5c69a27e4af30633b8fad5433a5f5b94098675c782437d800000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000),
    (0x156769db22fc607f5de7445ca728744a74c5d41e9c3e7cb75d0449c56fc207be675c8def8e3f30a7c59e7ec181aedcc2e0c10d0e47ba02fae6004391abb0f6470c5a32976bab9d2820a4af33974ba29f35383c5b9b6665b8c287a79b1e17cab898edcb474b34cd3a7ea9927b685c5942c2ea04f1b84c29a0a20, 209, 0x200000000000000000000000000000000000000000000000000004ebc1dc4266e8584ec8e49f00c759d5a142e90f77ccc4835e5a0267f628de242c6152e54cb6db4f63dd607fe685f0751676d03a42f7649b84a928fd60fffe81a916f772636701d102b0a9d80e4dc7e6d576b55e8e7645a6e42b4b5b990c1a2421f58fae12838d0ddf00000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000),
    (0x1465389f1ac61d13cc9b52b4c375debb88e5cc1cf136f71c253cf965287d235ee69af6b43c5ea18e2cab907068622229bff457fff5adef06cfd300ef4a9c385458a6a9fdc5cf5adf4ad2798d5899885d90ad00e8e7ec8e73c2ad5ab325ef62557b2a8823ccccdbd12ddbab1b9e74cf8c94787ad73370, 225, 0x2000000000000000000000000000000000000000000000000000000005fa7e00dc52952a14d7625c8e2dadfe20255de6c2b54e8535390093578ce07889971c1d2a508792ace09798b95bc9780e7d46fd89765ec59681607fc8eb5ab57aca2768dc74948077f6a8864f52ac5eb2b1bfdb2e0000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000),
    (0x331af963d3772b6edc96a3a74b96e62b6c45e216ab00afdd3f0dc69b5af3d6e0c469611e2c5919f86dc07bd02c84624be878de6435193bb058645f986e4925051097241be17cb62e3f3e803ab084d405bc1b706d34438daaeb746535518e729a872c854df30fd50c57d15e838128dad5a106d037a253a6ede39192b3e6ae7cc9fe97fe73264380d40c3f7e44cd3617ba3508bd5bcfac92bc94dd021d5210400629125d9e61efa39db7ecc529ac0, 2, 0xaeaaaaa)],
   [(246817180, 0x20a0aa), (247020059, 0xaa89)]⟩
def blkA020 : Blk := ⟨6, 1276, 19, 0x43fd339c3a9923cabd99d2e0706c9fc764e55609933c6e03887e3574e2b5a4bf8f234cd61a627cf1960f655cc65b3893e632fde8096e5ed8562f4b101f2041f0898d673fe91eda4f03bb0ce16fbb5f6a21325789ea8c94064ee74b70816dac40c7f0b3198e23e4f5bce4844d609af8970a22c8bd9a4242c4f182ca8448fda5803141e118e3a9e2dc2b708bae8d5600d1c7dfff2ec7a25575157e1025ef0b639322afeee73c54f934cfc6627fd31bc6cefea19cdb61b34e65a789b31395333cda026bf3a5a419a5695db22236f629d67f648016898718b38a8935c90e9a089315e48c4c5c754eb88d8f5b923999100a38dbffb6d16fad36c3ce0763aa583468150758c42b52fe801ffce50467c2024f12d9d24631c30da7985fe0712aafb4590796499dfd632ff82418da57f3e3af9ed726,
   [(0x7acff4e6772f4e28bc93dba1bd0e4ae7c009580c8a642bfc562d1f0ee27a1639e1eb3e67f33d4c364f35d9c0e56c86eaa27f9e6f6cb1d22a3cba0cb197b081a749ede66a5e0bf6bbb19053cc594c86bb7eface932fb1c93c8570c9f673f73e5dbf2f94473f7d4f30ca85f30b5e22718c539d3ccdffc205dc04ff1302c257708b2dc43c9d6075fb4701fcd44300bfebf39158d2d35c45013c7c1bd148b5e53abc4c92e043c6e36ed04d86553d07b88f0e7deac1fd3bbc97fd7ee7a81b2719f40e1e22268ef7460b2ab800b87d0c5abe64161516b99900095881d8e08886ccbdbac007c3a4510c7ec2fb8de2cb8c60a36a5a660cace3a95e3aa87531d4a703e1b78310f923e34a5ec1528e6915ffc9300af967e2d2a0afcf1fbaea28c0290c986541fec3c24e92e9df98b2c93d75e1f61, 23, 0x1000003762032dc40c43d770e24af50f5dc4225bfa631a0fabd705ac5fe70ef75b8818fabd72f5ff93892bda066130896ff3877bdb2060),
    (0x6637f9232ba1aba13b62b6dc66bdb5c600f80ee97d1c8bbdd72f07f71836c839f4ee7eb4401f953cb0d3ddc0ea5069bfeb3c20feb25fdf575d94063fa34b953d3235d4597066d4d03f36a7a1dfe56bee9a7ba590adb7454b35da1a087d84452e89e6fe7afcf88ca217774dbbd85b9ca332621969ef1e49e2b18e971ebdbff0a3b2ef0923746fb75757f556e38c21d51cf89582953a76333f0e43277bac26d99934127643fb72c0ddb12014726aa8892fd890bdb5973d51f2f8e1f0f86949de5c3d009c489e0ce08c0e59e639aa86ecfcea9f77e9a315982c32b48a2f4187485b5b1ab71be57d36f7df1b1d563254aed770dfa4e8a42ea1e3cbeeb91b054f11c3a99be304a2937ee351f333c8f7db333079561da9473c7de66e1c845a87af35c91f668eb5e0c44263b4af7, 44, 0x800000000006484b73085e8105f41e95c6fd734838b889a96cfd0016fd734838b86be4a4e31eb8a1c2c4729077dac9f5b2c8f5140c36eb8f8194bf08358352ba3c1c8fe603a5b6c7b2fd47771a442bd6fa6c1a72f9e4659d51b89f317abe01e0b6240380000000000),
    (0x3b5afe14138f1b939c94deed615f4de65e643be34ccc62866606e093df4b837d620338c505afac018c8c023a76f04a8afca5331e28753e58b1aa9a77f34df6fbad893aafd72a44170b2fd7725c77fe984b77e1c3620cd593426daa390e45ba1a39420e47d20619340c1da9e109d4e7569a89bdae586014737867ed09f6bd310a84e23c3fadfbb2bde8c7e1e6a3592615c114fd86f0da9186cc44c763213d51b3363005f347bc1eb0ce0d1c9c8864ce55ff5ff1b0dbeac3f6692c610baed4126ee4065e20ef09e6747ceb4b9c5ff7add58f8c599b4b60244542be3b1419695f11e655b32f6f3e131cd966137e200a1620b9ee29c0abfbbdfc5258b0ed472d03cd732007613dceae9ffaddc8e832f2b8eefa957a5bb32146afec6521045cbb313a82fe259ba0, 67, 0x100000000000000002273b2a33dc3e35c73ac4accdc91a2f03984f65c5d0b27d7c5b82621b859ffd4ec5213d971742c9f5f16c13591178874dc84e811b6b9a716f8d932fa004c3624a3200f9f0bf5e23864cd5763200c07845ee1b8c676d97e1437584a9ad0cd7b9d52ced212060ed3f703735a903cb3d79cb8c873300c16b443bd4c2c75c035255f5fb9f7a64d556000000000000000040000000000000000),
    (0xd50613e700cd7b92edf7f014d8c64596fdef3f61c4b8adcffe5b2fb9750c458097da17cc72a6ea7cfa8afc57c4dad5603064c100560b18e594e4193ca395cdb92483a94220ab0449755b771234d68eb41d14d0efb9e1e3dcfae20757afa452907e6a5097393d91b65c5b2ba027fa9f509efa52285e6b8a0e16a8323c421a5fe48704ffa063c97cee23ff906ff8c31d985bb869b940cbdeb3674c35b7c2c9b334ff5c133b85c6f15f06956109bbbef4b5cb66a2e2af57ed171e3746ac0a31664aab036d8679f5fe82f6d307f5993b64e3eabcf6a6d6a601aec4687fa76fea3484ab0aed9a8aecdffb844f1d4880b2b0fa4d8a384ed955791a4f9676fccbcabea56e7c4017d9994a434a2dd13ab6b6d8d6f79a84534f7808732e05691a556d8, 91, 0x100000000000000000000001b63bea1d3fc247f26b83c8e2198aab63080b23401107a72cde784f21e3a11c6232aa60b5d34faa6253523e55279cb379e13c878e847188caaabbe1c14af9695f896a01506a2ce705756754d874d7f30e3867cc8042011cb7b2ac5a0687fc7f19e6820dddf2435446d31692501a55ed5b6b0e96fbd2d750e2e5014b4524cda4d6749fa2f4d4742f139ad4bbea58f021e7a735fa28666e612cb0a3969aa93bb6d5b360a02c317ce54fac4c500000000000000000000002000000000000000000000040000000000000000000000),
    (0x2927a1725b13c3c1e956dd4a34d1b6b44a85acfd5e4d15e56319f2cd3bbdb90dec30742ee5c539d51a164b0f3664abcd5b6be83e23f93165b361660bb9e99a3438631a911b37dd2ebdec617201bb7147cd80bed17f9359fd358233441df33f0f0b6b8595e46bdd3ed67e79eee23702eb434bfe74d59bb93d6baadb30de2f803d2eb705258bcceddf89a4d3387e8c2bfcb06fcd95238b441a38c5c4424124bc348a57b36542dc6aa3bf2d3d00baca5cb00024ee395af094c38b4f6cd548c43d0032ea5a8ee49953f2fded57d8274c71e5f54a626224e666599c0af6e33125d7ce2fdbb07569e53bc3526469f898268177db9509556e22b5e06eda009e4b5b3abd25e6b3e9f7c701161aa36b3ecf62357e7d5a04618b38ed5658, 114, 0x200000000000000000000000000007a04b29b2f38610bab1ffcb789164c94f4d9a1014c96ffc7e743810f27aaf06e49bb85f6c66a1ab19d96ddb51f9cc736313ac343df2740dd7c7aaf06e49bb85f6c66a1ab19d96dda453485c9797e583210ba0c7fafc9103cb24e408b9eccb12ea97e621a575338a24077bdfe5c8df0f404f0868a84e24c782ea84dc7190ac2842dea0833660490824de8e1b94152045fcd20a086f797a8d482b49cf441e2eb9d7166469d764926af67af78790eef9468d5f7866ec2a9721b68fe39d928f7fd48b67dc2f7513d0b2800000000000000000000000000020000000000000000000000000000800000000000000000000000000020000000000000000000000000000),
    (0x3bc265627c84d2b947425c09306f97c76ed1c5f18a44e3b60ab0287af1c4067e5d081af274b0eb8aa84a691d36a96d63a4b294ef8070e2f47e0b33c0e7a41a91cff22434f2d222b48be35d411615a295753ec84e5dfc279432412ebfdaceae06247ca9118831b91d0a27dc3d54f7c4af1b27e576e8150e1cebe04ad531ba57cb9225c084b1a0c36b95fbf2b6cf49c22cbb393b7c1e8d2208ac8e2a7b27d2b65fdf319921ed94ffd52edb631bf7f1a9671c8e6c8e579c9330180020ad70572b528216d5fda90d11f205eb664f14344df5854993dd6eb3afcaba5374e2f7471d91a49130f1f982d9e7187f58cb30c13fa46e03b9ddd3357df7b0261d03259a62a378092f24762fd794a1f2e1c69a1a727bd917310, 135, 0x10000000000000000000000000000000000f6f1801cc6cf8a5d9bb7fd69db9e98f822dff82feac2f4a3d8ffecc27362bb759c07e1854d2f4cb10207569412522573c387a992e9bd37f471596979e20a0e15e49be6df861534bd32c4081d5a50494895cf0e1eb2691767e2d97ed88ea708b0d4a8d9e5a89a4287d3cdfc892677422fd180f30f898d3b7394bb872eb18dd5518bd2d543185535c32d47682e246bb2cadbff86ebef7dd78d9d1bb442f91f388798a78d69192bee05478c84d296f070fcf034371d5e9d05cd4d3154b3b07da1b5d4ffb9286790eb4188e4eec1472942cc1645211193aa021ebc9465c000000000000000000000000000000000800000000000000000000000000000000100000000000000000000000000000000020000000000000000000000000000000004000000000000000000000000000000000),
    (0x302e10552468983737438d99cb97846da44e8b9bcfb64923a99a99d3dffc4367f0187b5a2ea6748d7f96076fa60f7c16a9ad6cca982be50576b92dcadfac4e5d08379e8e98bf9acaf0f6b3fd12822bc1a2cc1e27724ca4373d6fb690d28c858a010dd84c1a50523d23f98118d3fe1dd50d4cf70326624ef8c169fc18f6c740ea5b97510b1d85ac8c92da3a418b60a063ab04b93211ca6f166f77c1a42073fd4ef3a0d290067b7a8d8aa7f71a436633d671342654fb83a1c86a62d1665e3e86010005a57cc3bbb9e24a3f3d797ed8547ec9e6d38da57f86cc061c8b248d9f262c24be4f8b581f4d69e1c9715f9c0fbe68036562a48633aafd4e172df3931614842a0e6a8b5d197d334db5c1fd48770, 155, 0x1000000000000000000000000000000000000001b58f78f2d74c67dffa02ed5c63feeb1bdb8f599fdc166fc28ca747af8aa2db69d0bcacf0817f27ef6cd9cfeb05c1a965464284a85037cbe7e119c1f59b0452df62d77c1950fbaf408ba68506d3dfbdb3673fac1706a595190a12a140df2f9f8463d122b6e6713f053648822054cc1ee502aadfb4903ca9211d6defd67c623853e2012f8d0d49c0505c853a64648415961b316a3ab6ef7e09c4dac611c775a0bd78f7f161d11011bfd43ac9fb5919c04ba248d63dac8f9d4fc7861babc72ffa250e4553416e447be0e45e79164d1f217a643ad4027f4afb1458b66dc12123a6377121c4b9cf48b8dfe0000000000000000000000000000000000000040000000000000000000000000000000000000080000000000000000000000000000000000000100000000000000000000000000000000000000200000000000000000000000000000000000000400000000000000000000000000000000000000),
    (0x6336542039dd7aecd4ed576096f4b243bd03a6baf6c3af402af9b1e23145237d54e5d85f574b8272f360a0d5a1c0b3d5cb9fde4a53f224a0003dc6ddff3435c9a21514f04c2adf1396b0ecf43cb98de17a503164a63509a788d6e9b4def18e075df84edb3fc2cb1351ea61a47d2b18bf9b0adfa60eaab3c78a4f886b43d67f5b8e8b116474f1888d52bc649c54c7b125313fd7f56c7f039597e67d0a37df96090c814fc43b9af89c453cb9d870fbeb9995fffda52d536a6df1b6b92a7ef349ea048e1afcb48b2d9441d707158c7f30c15d72c45b43825b605a988339713a41f3fb4001e33983c0ba93ef84a70bb5d1daf9c65d07efca541389d1c9a8f9d3fda09178c4b69a7dfcd78e0, 175, 0x100000000000000000000000000000000000000000002466d463540751f7bb72cd98159e17729888d937dc926623e5e05ad50be9c57bed82526cdc7c70506c51c0c682311e0ac24beb1f931e4209e77155f0ba9f850815aa533864dceb61897a3c4d6748802c1ff88dddee7ec77608c4782b092fac7e4c7908279dc557c2ea7e142056acdba1de8365e4aec52f239049f0cb763ced8665a841d6d429a0d518c1d61213b67b7828e240a82d04a6580ace3ac3da493e89a04f22435315ba82c4e5958c3dfdb6df2ff613f66fb12032af37751605b492697351aab86e250b45ebd9e0110491836ad4fa356e811818085d22b2b952b9b9029b1ce8fe6b0e1bdce7b96da211f4b81977000000000000000000000000000000000000000000020000000000000000000000000000000000000000000400000000000000000000000000000000000000000008000000000000000000000000000000000000000000100000000000000000000000000000000000000000002000000000000000000000000000000000000000000040000000000000000000000000000000000000000000),
    (0xac347a71dc53813d4b02945c20eecf5354f9dbf62bbbbc818ff62f9050f7b73a1c2666aaa65cb6dbcb1432aadde868a4d0688dd2188176fb2a01323ad37d98606fcead4ba59da691a2b5e11817fa7cc1b8168d5a8ccb2e36b139a304cefeb327eb8f152e6697ecbd8b1692b047ad6a0e06828a43c664cb1d8a7d647f111572bf389827c45564a6859f4aa788b1feb5e739f09c3abab933bc8ffbd80e1cc6928f603cc0dc79d1966ad456fd37c9a5405868a1684e0a25fe87ba5f14c6cf4cd72f137bea56b7f92b910f2b9881a892ad41c7e9812248669cb37d8fc1cdb6b9e355c2a6fce223ebc272d7c46e01766a124bf050468cff3bc58e428ddf6f40d4f8d693e5e00450, 193, 0x4000000000000000000000000000000000000000000000001e0845f45d90d901062440b4d615f299d2eccc81af50a73be70013df3405bc2b219bdd6dc68b9ae67627bfcccdf4bdc3c72d5d82f6fd43df9d56d36d21fa5bd7f26e9971ba4b1f75bbc3c5af23b8e0ab09b61808d4079f4144beec362b8b78ec99cb5760bdbf50f7e755b4db487e96f5fc9ba65c6e92c7dd6e9c17be9c7c2037225bd4c8998a9176521b0878917b9efb908cc28ed48de3ed94afd44b8312dfadb5f79de8950e5afff1ca84bd098edb3a0b10e36cc0da59a8f17e8ff4da2d522bc6a55c2a3ec70c0c9ce3301101555f43391bb6edcb3abf9d1a1c264c100556d397ae977a8c812848927b3a74e403b060c3480000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000),
    (0xf72a6d5bb230d9596b0fd7a2a5766bd451970d812ef964882e9b53934f57ca6d286659a4caf755f7e20efcf095e8f413d565cee8d7ced7be7e595f0d343cb6369bb4daf000d307061f4e2eb23bb40bb628596a0a1d81f3033e1f2c9457b553543ec7051258877f64b90ba7326e30ddc550c9e1e088a6d0d5dc1f5ad050a9ba2c8be4a7931a06984739cb3e2fcc43a2739e78c28e4980b46e3d8fc7280afef5a8522c76b8d5d05649c7a2d20375d97b67d67031bc83eae7c4b35e8a6220f3549e28a66798e317f97d8d9634aa64eca8b3f3bc444347d9ab1951f6eb9b5771756fc8d4559a987e4135ede36e0fbca64c2bc13347f505e3a27881c5c6b2d4f47e0, 212, 0x80000000000000000000000000000000000000000000000000000319862f05f994793ac5374f86343965d1ccbed69c6b70328d8365b17b9dc13fcdc25d1c74cb3c491a040fef8a4f0d48c90ac150c696c9083f658e02cb421a41f26bfe1e9462d0bd1c21c9cce920de782c9b98265519e8ae6dc11cc3bed752d404c0e7e1ba018d6f6ef896c9083f658e02cb421a41f26bfe1e9462d0bd1c21c9cce920de7862db002826faac88fd1684d89b953ceeca37b2b2368698f169f88770d335460958c873d96221949a7421f0b3f41166e7dfc4ce00a2b0e55ad588eeff1cc94ae2a1462a4e629e0fdf4ece968ce1e6e9cfe3961ce8e10d27cd2ce2aa0d35154f77ddd2dfb919163662bf09800000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000),
    (0x3f93a5fe7ab87699728d273eb7428aefacfa3c8f924b7fd1f45c11bfbf4e3cbcd6fd771a2d1c063366bb9f81a35156d6329f2817e568ed21b1b32a9c0179c1d72808cabe764d8d8eabfb29ff9d4459b183939545a1a5bb0b4cc2f06835c230c90011069f308f73c131ed7400e6e84da02dfab5b1716a1272e716893e9cfd2849b1302fb46f770a398efd8eaba0ad8ff3f0ab72045c1213cedf08a84d41897f4332b4c8ef23f81b580043960b80820776e5aceb9210a02999d16ea4c0229a0ac73fbafb37bf2fd51f01f2de64bb879f4bf8a163d6b09e14b1341b803ff7a46d67bcae7e37dbdbbb72bf8f8bcd2b2568f908bba3281623eb29aa300d0, 229, 0x400000000000000000000000000000000000000000000000000000000211128addaa9a8720b634499dbb5e1460ad5156b1d894395b20a0d08faf9ee50378234b571f703ef3e808161519e867d9bc98d98dd4d7027f92780e0ed68bf62b6b647cdc202abfef5b138fe5463fbc4af1597905beda722989fb09cd3575dac046778483f1c292b67d6fd8ff60138d4db93d1e0383b5a2fd8adad91f37080aaffbd6c4e3f9518fef12bc565e416fb6c0e7217f353275c5592ba81c6d7852366e497ec7f321a28dc1f4bb84e8b9f3f9b7d6d0761097935583ba89c31ad8bdfc70a625bc684e5c05e6f5234d2dd2210afa00b8d48855ac4788aee788f28c5ba85b81b963537200000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000),
    (0x6e0892c342400955afb8eab5dcde6867825361a73cef741e185322c73edf226972cf4bef48ca018d795410e6bf58133012607f099b173f7807ae247e737f362be1009c2a845479763e10a08bfd89471bb57be046f106d968cced124f44e13dff22f725158e93fe19261ff9ff6cd986bdcc0644321d925142d88f90874a0e085710ec651e53511f3c5be4c9f5fff87b90c9cfc4ab960efda1fca7e2c1ac928aaaf529ccc36aea17aba74a3c5223e4e44969f8ebc1039b0d3de052a541b0a1a61ce2d28afecf0a4357c34eb2b3a9a9b007718d921e7ebfd9bb5492c1ac716619a8f3fddebff45f5a55e29982f1a0deb5d7527a7e42b4186ddfc, 241, 0x4000000000000000000000000000000000000000000000000000000000000e5d2520aaf1af112eb15c1e5481c0a3b36266741c8fbc1d62328eb3dffcc844b5d898a2b548cd39db97c353d6f58180ea95e35dd2a75a801e2ae856e8239a42a6632ad26a53b2b18c7e541402377e98532dcdc25e80aa71c5bc7e6a91a95272609a644d96d0df37a035a3e95effcfc3211d6ca60f5e7dbada08e690a998cab49a94ecac631f9505008ddfa614cb737097a02a9c716f1ee24427b1a0db76135de3f631790826576ff8be87211a258baaaced88bcb0c218232887d3e96dfac439551e2e7af0eb8693252807573ea72076f7c87e400000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000),
    (0x13307de09cc9eb3db900217aa6e911a8af99182518d74cea93a1ad5feccef78fb013dfae357018576f898a6e95cf7d6357a90310ec584ca2b9054c41618573f7098399f37c87a6e16f008c9ca571244ecc7234e3618e70e0cc468cc9e67dd7bb4d01c2fcd8a25fb7c746a5a1795ad0e52ae6806ce14c97530332a56d99c7acf1f2812148ae5e01df997701313119950a624a932fcfa52bec1d167d888196a524e3bab6902eb4cd674e015d97d2c7d8fed05aa244a8b492a803016288a5d2b9a07bba342c03cabb4c1bf2ed52c8500fa39a9a32f1c6f5b38b82cbef17809e0fd88834f9b99d05df32e9548450ed7c7584c8e833c8, 260, 0x80000000000000000000000000000000000000000000000000000000000000000ac9250e0dc7712f11ab4b045f410e3532eb8ad21299d6531cbcbe3983b400c24a9ecf186a152ec4eaf4825e43a6ffa962394aa8c4929c48b3dc3ac5a7fb4493fee69b6d78f91c4768772a5a7dd05f78e5668a3a96f6b314d671a1a0e33e25ff9edb50c2f58037fd67d3af6c5e07593149bb3591c9a403f5cf6ec923ba98d7b830a6869b6d78f91c4768772a5a7dd05f78e5668a3a96f6b314d671a1a0e33e25ff9edbdcbfdc0676dc34c70561e829e32dc22310725cab21ab7c95147ad69d94831be48800000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000),
    (0xa47ff42220aaee8906f0d48abe029074e784dd96056c62dab0b885fb8cf661258ea2de521f03abee102b7f03d2a57213f3f94a494a863f9c36a854cd7957af9fefa31128423fe19e39a4d0acb58dc2b6be82e9e7bf14181d5c2a7c62134a967710a956e6a517325ae1ae57e7204e6c678b11a051d1bb50844c75bf36b0c22a3a259195990c9a097ed1e653605f78b6890a993b7272c1cee202e57c0f73c77bf3b0f17ff584d2a9e6c12c224f6b6985346000351a5a9f446da4ca17a6646c01df4049f11796ecfaaccdef6a80ea5349936fa4eb0df4da174a072cb1df28e52e076fbac53e3a2bd085a128494f61b9cdc, 276, 0x800000000000000000000000000000000000000000000000000000000000000000000103415f9978ef7560d10f44b5fb2e1d6e79047af37798d02302ab5287f7485d9c13663b72b1fe13936ee1ee57f32c679e5b95010a662f32f6a36e6c83fc922c95c5ae79ce2b7e5f50334388454f97785da50268f148c37dc286443397ee7eaa56bc045bd131f64d8bd7eaf7c449c9a27f2b65bc0a04947b565a22bef7fa697fcfa63f85e9333e780a4b6b7e5f50334388454f97785da50268f148c37dc286443397ee7eaa56bc045bd131f64d800000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000),
    (0x64c2272bff3a6d32871063f3af112c470de96377055911b614b1ebb0d5cc86c2eef1f0c6061164c5dfb0b7e4ac4633e56bfc50b9608a5e71322ae963c6b25b4a743e7b6b1d126416a0e618c50b4fd9d75f71d1f4adc89e5d9dfbeecc3bdbcad8be8a5752a263c555711e62e0f3c576c92b00a52bebfcc57b168d07f01eed059ca8b47559a3b3c408554a67f50c8b112748d2a43b239253dd2eab9151e33460e5884fe37d0d773497a43fd67e8a3140c9c262ba2f981ae5c0537bb3ab14b764a8a2f357421bc26954f205c6d78f2a686e388e40639b5d37bf0686bb94dc93e2f4b67d4e606b3b9860c88dea0, 294, 0x2000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000f8c16233c8c697caf84545c86aa3933528fa8e6a556b79b9cb64c1732dfe533c27ded002c80000000000000000000000000000000000000000000000000000000000000000000000003c645d54d5d25404f64650db793ee147eff9b8b61697c945a2f71f0356fb2ff2fd7d091139800000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000),
    (0x44727a2ec0e9ba49191243077a94feb9a6a1b2959bcdac29283cc8c7a616b98ddd5ff83d08e9e25faf5508bae62854118732c41197a9acfd5ac17ee660f34be2f86e6f9a8931a586aee459e05e0b2da2db4b66b61db2fb1b1d9bb4d375c00b9c57a5ac1472b3b33a1ed44dd308053b65fee78309b810627f8b05895fbb9849ed743ed4c59f07d77023be46c65dfc754e7ca31829596438b5f4c56108607a96e53e61a3dcf8733c9f81f2710b42c118c77861c56daf6eea40cf6ae0c1249db40c0828fd688f4a344fd8e71f295003004f6ead0073590dd47a82ab09cbb40e40c589b0d0834a0ddad260cfa13bdbd7131360f71ed35276f2cd6223494b896870dbe21a54ad120de0888bc0775669b78d3d9784c4c4042c7d678885fe0d4a627b86b26eceb4ad2f96e026906b904e98d776d2d67e100, 2, 0x2baaaaaaaa)],
   [(155514730, 0xa00aaa809)]⟩
def blkA022 : Blk := ⟨24, 1998, 16, 0x14f41db914d2b646fe9b10def7a9db517c41950af1f6b01eba4415db21598747f0b2340e5c2f4cfdb5b63b410c8069734626e70b5e8adc98ce6e6fc1bb82c9f15a7dd88f2e4301418b4e51adc1903a6f741e0ff1f40e9ecbc1739d411c9ee89551fa38dea94f4fd98e6107e77966c4bf2112eec3834aa061ec41cd78c7a802683a19a75a23fc906dc5e0bc410c57d7329ad3185e15964615ce2acba1de3d84a71672bdcf4bdd5661f61fc6a500e0cbc9771025519c832b91161d8a64335d95c9dbf73c41cba10777f2713728af2c52c2a24d57b5337e92be1a6f6f3bd3a276be7a48adb8cd16a57fca171d42f3aecd7f0a1f1351ba54f353cc03,
   [(0x5b965332f65b782a54bc47f329b5b67643fa9d31bdc76ffcd03d49ae804563ff7507f7f74c82dcdac3e9619772cdcd1f4c2f0e1b944edf7045bc5d4e343d0c551be4efb617e46b2af49d850d5ca407d22fb79530b09d94486ec628930b42bcc9a70db54f537c67365f7ff8e418d828bbf99fe944c016960a6417d52769b37b25969c665a46b627f726f407e8db31d670e0b4a0fcca987be1368e47475e955b5a586dd8206eccfa0a1979340dd0ffd300a25ba0ef20b34e70a59609c347e298494b91ba71f6f7b6630d976bdd5995f48a05d2ec76fcb093c425ae764ef26ce2cc5c40d7ae95f71319bc3b19072af37c79145488efdab3eabf8, 22, 0x800001dc7f4b4d2f2d361e770705739695c2c6cc5653a6d425cd9167427a5caf9894bcc5d3e1d944b76b35da),
    (0x7feaf8da29904bdfa4aab45343802d6a1e693d033a6067d64823295a8d36f2557425b2f55df266c187f0b189ede8626b21533572f3a839c742fd0163fb8dd622afcdf70295f5dc0b6f0b1492402e4746be581f407243655dfb5c64f1d39c7dc261d5ea34dd411c17b84b3b86fba83d8b4407f3c647c7f968c3d19f036325e13677f7dd5fde9fb0cf19a807877c32f65092eb7a47cfb099f60569ac692845ea1343c9478bbeaff8635ab8b464494cb4312c9a13582f1c7c47bc2c2712cca1f918e33c0883e41ca03c305befc352432a6d95dededd39ec114a1ccd418c0125562215dff784d3ce397cad40914476704035e0d758, 45, 0x80000000000391c5df02159c168317e52d1bbb7e7662488ca49eb694c11024b8faa5cfcc4aece730cdca73288d6e29615517ea64176a8a542f6fb30f559399f25e0cfbe3883538bed19181cbff464f6e9585cc57b00000000000),
    (0x57301380d692d55bcefae09f76145a17a36f7fa62ea2bdbc4decb93c00407efff55e62c927b977b4cdaae000a892ec6fea527441bf207c60082f33496986e5dfcb37849b4276dcafd1228430aaf67b23919206b630d78468e0db4cfc00623ef3fff016d51572ea110d2b3cbfa1b3a85f3d648e73ceb165ab64ee82082cf34364390b7a0d6d36c7d4a9a32e2568cc7d91af0ebfc3033630fe6fb54f744ddd9caa26583fef6258f95f20ce7a2e9bd4a8258c5c6931cf8a72d153aabb4b62f452ffb4ad9890f1dce95e0c59eb2d6c623cd3c96e525fbd8efb0b75f16173e24845cb1323fe09fa8173a196eb6a9c70, 70, 0x80000000000000000212712c7b686966ac55df9d3d563b477a52a198221769b562a8dc6e443d330235f9bb9b6e3a9d26a3d65cd8949bac566dcdac2da59f6ecf47cfa473ebdd9c9d877fb6348d735a257ea1d1d024c1e5d6d203cbbbcd725deb1a1810e248608660997a71f078c9db884547072831385b1a4a1f980000000000000000200000000000000000),
    (0x9d040022b4bda758423d020130937c1e9924b60c51c907476dd3f49e83e2c3a538caf9ec041cb3a1f0ff7869fd9ead387da08de7c915bd0e4e74632d4a45563941b6a9826e593dc8ac6d9582fea17d77db708632296ae6bf96190f4b2bfcf48fdd709e24c6e459dcc9e5b4488a15d89e2f250d578e9bb5c9100d44a2f01c0d3b6e054a94e663e3d0b1d20a1441bcf1aa0577b63ea4be5d8b71c3037e15c0be499622f998f03c42eadef01595f95f5acec55bcf2565781e12c479657b0e0816cfec5e88ee1c047cc5c0967cf2c7c67339d2d5f29411477a13b190dbfa6256ad8c90a1f4129b7d10, 93, 0x800000000000000000000002ebda7adb2729c6610ad2e55e97e91c8333bb006558d52af4ce3ffcc70df0e737db40e925562b1994536ee5edf1cf4347c686a83a4f11602e0059a3bb1bbcbcd2cd42beea4351fcc41a9991809ba9c18251591893f7765d42d1a6aa16adbbdd91e5bc95e4f99004ea4eadc0decd9fee1b6d8850350d87cbf5e711a958167afefb2e3a8cdd97ca3e38e7467dc000000000000000000000020000000000000000000000100000000000000000000000),
    (0x21b8504adf0fcf533f4b2b8990b062e60ef25c672200c5ca88f02cccf93b0e3428ca0802c542b1a591a6dd2334bc8f054fbc5202b2b7d9edf871c5e6e25dd989d227915e1dc3d801abe87a7537e2207ad60210d104d949ca3f5fcb7dc21fc353976b09168f96a771e1059f055a658d8740dd4f10b6f3b0f1ece5090e2f45fb01665bed24ffdd4396c87215052ce9a24ff4e9ca1991c703f63a6cbc17484a830aed0fe523d647cb7ead5749eb97d6ce5ab03dfc60de35d2620e132e0a5ed4a572bbd40174fa613cf7b692a88f1cda514b2eb9ab93aa67a722a4feb977a74e44fd519, 115, 0x80000000000000000000000000000bd83bd6e3e8dd6e2c3b5886079938f05b6a456315cad2bc541655094a23fb1f90f83255b831e1bebb54e3d6a48f80342ff52b9d411cad9a51750a8f358f98d11f4c9a45c5ed8681b4ca98dbe15632cfab8a78e9798b3571c33fdb938a0e83e1fd750b0dfa8881e8fd852e26c9e6cdf5fab07acf051ef083473f6e3c3307530fffb6dca7835b1bcc016e5f53f2377ded664b08ed15c9d0095733dbc756d888000000000000000000000000000100000000000000000000000000002000000000000000000000000000040000000000000000000000000000),
    (0xa67ae4d7e4928b2008880ffebdaa72ca92fd44998b51a8cea5b2ad11c73b60f0bf258fabc02f52062a2401a2421ef6c053133986ec06f0c9148584cfa2f26062cb18429009f109d8fd663089bbee6b16ae6717a2aacab586cd96c6fc38d868b19541948e435048dbe572253e3450c64b3da352fd5fe42be1608511a419844fde0c26caad8bbab9fc19c7d11d02e3b27f7de28c2a8583ea325fb8d5a5c2fb2c6f7a9f8009f141a31e758ee78fa8a46cd08d4c68c6acc427b51eb80d9ceb379fc17f477d105514927fb92452713c5ad6df2917af5f224dea6c0572d23, 139, 0x800000000000000000000000000000000010c8ccf236f9b99fc1d7b78f7416785c2c59eed90ca26bda8c044c5002a71585eaae222959988747aad6a0134af81b38975f0b6bd5f049cec1208e87ddd7a60c3f91397ee344be966519fdf8ea4a42ce961f46d4113177b97e5c2b758c120ceea81fe3d2b95fb29d33c5fa79e2fc4fc82e13ce76f5b11570beaab65fde124d44158b3b951a17e4909fd23accc1701f891724acfb721100a74d8f9f219749d6acd911722cac4441626068fda1ae21400000000000000000000000000000000008000000000000000000000000000000000100000000000000000000000000000000002000000000000000000000000000000000040000000000000000000000000000000000),
    (0x80c8265e4724f26e6019518a79960117e24c267978cd2ed1b65722afd8ff3d810e487d197363b1cfee2974183eccd1b56ee2a419d7b75e7801ed1651b6dc79e27f5dad20ffb39620b7fa7c7df3a0ed13a1b72961eaaeb5b499982ab3e71780ee8f5bc1bf2addc74289e7b6d7a24c0ac06551a0341aaa025e5dad341b941dca87604306a9fe5c0526dbcbb14344105f6883202c304b839f3d770593ccaabefcfa20069e8bdcb106a0757082a89d73257231567ff5f1d644a496d7d3826c051566d5a87a3cb1d93259041ac6af12a0f402a9363dc5ad74, 160, 0x80000000000000000000000000000000000000005fae9577ad70e7a6cafc0889daf31be498e6e0006eacb3e45688c30e3f4787ba0a83def46a06b51843099d25478a56ee38d46c462fad473c136faed18048e509a6317d6d90dca5499036be9920aa12208b8f794938b5ffe69df2d8786f9b697925d78dfc98ca9eb47df68703999097f107662b9acc83b7aeac0952ab31a4432273e6ab97cda24396b4fb7ae6680436a97d98dca631678c9eb81afb2b30ea40deca410180fdcf77728564930c73da28d6f747766d800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000800000000000000000000000000000000000000080000000000000000000000000000000000000008000000000000000000000000000000000000000),
    (0x1b7ef9031ab242d300713cd0daa36f11c668b9edcb2555ecd908636be92db3286693923c7151ab503f583b5f15d5d2042c3ffba1ac0186e68e4c1b86201ef920d015518e0b9a7759039b882d85510eeaf61315c3e03e45baed4b3d8c63ec797115bd1d5fb4c3efb91a56aff3c701ca1e46e17c274318e9b4a727159090bd0e64f20258793939bfae74c8807e5b590be7f4258abb6222fafe7e0eac3a262d37300fee1de00f87a29464b69258aea717b15f8512f513f6596dfc0b237ec5e764f78c19c17514238858a8ccd9efd95bb47b0, 183, 0x8000000000000000000000000000000000000000000000a9dd9cabf36ade786ff5fc9c11127f8d13061d0218da2e0e1877f3dce6cc10422cbbee805a8f9d12244823001a8c1c21d1acac997f6854ad957468dcf8f7d4202982df5c16cc50bc42ea7d247ec30acf835ceed4690b54e7a96cb3324225d29da050aa549f1009a99df88360485537d7ea34e47d6ab8a31eca2001fae7ee9f552e460d4b4c21c613c830f5818f71fc9cfe91b288b1867b981a4843207d5a2f67d5d338add50868cdced58ad9ae86bbf83f12865b3a36df00000000000000000000000000000000000000000000020000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000100000000000000000000000000000000000000000000020000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000),
    (0xc271de493df811db0984235b2c5d41b374352032e60dc07752ed9bacc8562f3c8e56582936233376684d3501e68f0b54c5503b19c578cf59b36cab7081ba054bc17d362e27ad6198911e23a8d508fe852783243662d81100a5f135571d1776ab1e533d1b6254d16f7eda1b61a5026888067e01b8465691df1a9eaa2eddf6d629eef8d7b61581908ac3d3f20fbbb5bc32fe1b76a35592e13589ed6df47c307fc307a685616e98a4fbffc34b1b264d28827114c92a33bdc5316fa1de24d8846b99d8ca525a78ce2198ab7670, 202, 0x800000000000000000000000000000000000000000000000002447a68493e8194fc1e3a4e92b67e1541fff84920b8ec4ec76d200ed7a4b8377aa59bfc842020059a0f0754382b1de16a7b3d880776f6f53f163c99618e2d03aba64633109f4e9435131963b5b019b4c722fdf49a2ea72c85f3e4bfbef02cafa04c13762f2b5c7362db36ecacacd9cfafa8f5ca4969bb21b09cb40eaf3cb3d797d9b655709bfdc07ac39ce639b52d3da2cc2b360b899e2bff800edd6c14d2a4a1c44498df86eeb8e7a50e2de9a1c7e36db80000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000),
    (0x723f96655cef58bd631776f4d9b1cfc68113292809012170b9d0fea67b843d6b86850a618ec6f198610b78631ec3b58f8f495cfbc5f3005eeb51123e03c99642ac413dc86b0660758426d78d9847152daa6f9f2a485ad1726202f30387fb29b34d78df2d6dd2956681c2816b85d38c49b96c61894c62d28a16575b1cfe878ad8178eb26c9b420f2c5f52ef6433c9a12990161ecb435af1d5d8a629fab6313d54fb575e62c372f6504be80978d90eecb11a3f22792ce68ca7b428257e303eb5103cae3e30fe70, 224, 0x800000000000000000000000000000000000000000000000000000007bd2faeaf05c1df79372dfc00d72daa88c6a8c2486849ae6c65a6600828cab333f057919d55118ee2619902dc55b081f6f254e015992e70b7247ea5f8221eed3e43cf9ec1abb904cc1e1d347ef070232092da65b823561d7ccf0b60c39801e8852ee5af28858e867caea2f1ff6b4c4f2464f7fcb162c7c57e66fd27ff3d01782ac46fccaa300ce0c72bf25abc908efb7384ffdc2cc8f3ae5bde7ed5a40119ba9784e46d96425e6ef800000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000),
    (0x38870b54b77a47052da47ec6aa0e57a58ae505610a8426632fc93a276862910cc6f6356d91462172df20fed1b4e1daf4293495043a7c81fa6a7d787f008e1198c207c253dbc30c3f49c292da86cf9d36a0a67406399624f3fcf1d19a0cc0546842b0ce5244ced454c0b808b70f9fe5e5dfac6d51990b53f5bf93732b528c6d96cbc38ea5fc049396478cccacc7f7ec07a2355b7f8074ff1dce8b3038318e7737b7d6bbeeaa1ade53b7c81f9ce0791111d7ecd30e1b5e6eaea36c75e9d43b9c7ab0, 243, 0x8000000000000000000000000000000000000000000000000000000000000bb2ebb56c9da6d85a4bf73cf3d8bc0b0aec2081f88cb494684ecaaa4645d92679141c7066e311aa9a0d38f68c2a6473041d090400aa360b2f485b331b2cbad34a67fe05f3fe13ba4cf59582038b8c27aa9ed06222fba97621e1b7d924de0c27e6918c52968e6b91c68aba0e2ce6ea6a3ef2982db15c731e4a6bfea96d715dfa09218da49c6070d8220ee98b4ab179f2d91286d5d8a67b35e0000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000),
    (0x1bc940e3bc089a60d9d709a8a99355becfa81207e850e76d04fbbaea6292cf00d7a6ffa7e588fa914b32abec45a4e95695fe78f62c36ac7141550dc61414dbb619ad5a98c9b1f185efe44f66fd77e234f771a765019553f2f1bfe039fa4c2cfd801fb80d43b37bec9ba3e07610c59007041640c95eb3897b33402ad4a1c127a1ca9cf0f5298e41f220b4cccab19017146e0f92abdd916ce04db8a34aeeed17d6c7fa4d3c0d83549b3fc8f4220375169f4f69b575e1d8c151d19cde5c08, 258, 0x80000000000000000000000000000000000000000000000000000000000000000b5a73033a8d7aa34483f21e9c5abab24fe76f589c2b82d22cba8c707e6c142cda9517650e9c47cd52f4aa09ba9d136ee1126c59668da79971e21a68b04311278aa512f688b0166276fa965ba7930f7922bcedf41c99ddec80bbd09ecc087a7351ef6f790e18be8923de4ce4bb7901c868abb1ec85c88c01eda5f1ea64a23231b7a0000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000),
    (0x7bcc8479ac6db45f3323747f0b0cd78c80594b4c799e9135803cc734037a7b95619a6a0a985f0c023dd4ff90812faf9bededd892a031186150d11c061b8847768d1d464922f5f9bd8b77c3474aa29948731e6782b112f1a0dcff485573617d7428662fb7f3608401eb235561ee81d6f83792d3814608682a01f083a3eb20b49e52b7982bc177af55ee31a6e3e3e3c62ac0af91dc77f5b21c056beaa4fe8d99a4f6a51926bbd11ffc7ace70c85d43c3ddde361e6103b79dc8, 278, 0x8000000000000000000000000000000000000000000000000000000000000000000001654e93b04bf4e0065b10e37d0c40c87d7515ea292436204189d8f00b9b7ca11171291410f3662e399fcc09da49cdfdbff1c1ed987555d8feedb5fec57e692b123bc6a312a63967492c425a32cf72e5ca90383c2c70724ccc0609c0e723ec4c775a99ff46d45ca2d7800000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000),
    (0xbfeee31f5959f1b07309d57a0dc950d38ee6569f6ced5e2e6cbb7088da90bba05f7f9b3571bdca2ae19cb4b917cc18488b74f70a930da9738037df130b2611ddcf13de9c64e38e9bc1b27850e3ffc78960cb674ef5fdebf47593d98667d9c8aa013b58e605eb0bb4df9b1fd761a25ae319f0e24168f5701762dd1b9fc2e5a66c518796dd64932362ad6b69707eee9665fada8a5eec94112a00358736b457c1e1f6644744a8884510cccf47d4593a6099c9e93fbe4bc9034804212b28a7438a7d1e00ab9efb3c0b70dbaa9ce426e73d902ae922375e8953138b39c5dcffd10b88f0f262424be03ccf12c73c9fc32da888cf32a6ad45db216938042fcdc0, 2, 0x9eaaaaaa)],
   [(210518308, 0x2a808820)]⟩
def blkA121 : Blk := ⟨16, 2510, 10, 0x18c16fa3210cb6f58e7fcae50d85,
   [(0x1fc85bbfcbcadf020363840ed0, 20, 0x800005e14a5e14a284bed12a2d12a2d12a21d435280c8a62a9),
    (0x13d83a48c68763ef0, 38, 0x80000000024c4c8a7819313229e065fe1dc38449205c6b75248171add49205c6b76d2177d3c3e6802e738e000000000),
    (0x74e2590, 56, 0x800000000000006d1f80525331ed6d1f80525331edec53264c0d99ff6879f30519560d6879f30519560d6879f30519560de7ad98fed3be1f8000000000000080000000000000),
    (0x115c7bd002f7f2e0403ba2f857e3a646c0, 4, 0x8663bbb888)],
   []⟩
def blkA222 : Blk := ⟨26, 2710, 16, 0x1,
   [],
   [(62920704, 0xaa828a)]⟩
def oneA : Blk := ⟨0, 0, 14, 0x3c2a21a64ff28ae460d612ccd338d04b796a8c31bc7d62a2502925ab5b58dafec1dba9022dc109fe4a36266262932d37422ba31610df51a257882c3da01801b00377bb4b03e57282dc64dd53cb4c779ec24c7632636c24ec06c013204c9a0d0e63af34fd38f5f7674e4c0440f10635068dd3450d3f,
   [(0x149d2abae383e4a5b9e9e39b713d5393a335ea83aceb9513a6dd2e9fe1cb05213e49207740c78dee69f4c0e2fa680bb1fcc449a0ad2d94dad3e7de7f878a2c88b0168c9fc8c0b57cb26c399eeee3c7dd51b7d2ee86821b0913c6f185d099b5a8406ca42e31c1a740cb33af745977107a78e550e8, 22, 0x8000023f498503a9dd3908afa75a032d0a9cdc292ad47734be8fd0a91bab8805cc2ef7268f036),
    (0x6fc728fd55d3a95979f735668e8a418cd185a53a1b7df1e41dccd21a6b00b2ba62eb35d78e8d207d7d71f6d5296912bf3e7f6978a1ae2b078b543fd36a954cd06b7063cceaaf225e26df2fb0fffd15346405f61cbfb828eaaf3131c887b29c9bd87074b80836082f1d750d2034ab8, 43, 0x20000000000486207bb120979176a8e66c2c9cf38411f5dfb0cb9f37facbedc1c87ea97ae07100bf19adf39d03d56e91ec92ea19493256b6060baf4095e81456e379b0717dd5c0000000000),
    (0x8c87d01a56bdf37a342aeabf55a03c3818769cd49c6b093d7437931fc2511918b110a65df07e3c7a10399b56f3642b8b6bbd1ec87180ea47eb20e99d6556d1502fd55e1466199995099c14a62d87df2cbc3c173ebef8756d7b54fbb96ec604f25f55d73686a2a2879f0, 61, 0x2000000000000001636d1e1ffd675cc6926edea1172b0947c2bc35577a3531a3d29bb7e6f7ec8d093554c7e7af875797a2ac7705b653104492b17ce6a26d0372f7232533cc8c753cd5e89ae3074e337609faa1d6f8e057d4d417859a000000000000001000000000000000),
    (0x729c2b667b4fe04210ed76092da1f66432977958cf2406548a68fc8f79005f8867d04d90f76ff9a8df806f9169e29f0c5b958574e57a205e4aac7b2ac4729797fb67f8c52a2b8d1d10075a02eda8c22feff7c5c1959564b91f42a291bbdb4c91d938cdc3489, 77, 0x20000000000000000000e43fccf9f5f02d6dcbc81809e684f8fe438014c16d2933b27597f762309eb153dfa873964dac96e44e4b6a318f9a1b884c64cf01fd7845b40fad86f8fa0875f0ea31099b2937345de029aecd4ce23a921821a74ba96869cf1bbc02d71a03ba684000000000000000000200000000000000000010000000000000000000),
    (0x6d9850703b408e6cb705489a30d0ab5a8e6f183de64089388268f478afe998fb7e05e36f0b8d2876d9861db422143fe9b239a25b6543f0f5ab8c10f82066b86455593cd55c7dfe7daac021afca247275175eacb406e2ba382d018ef16f2fe6bf9c57, 91, 0x200000000000000000000003857cc021983b665dd386444ddba8f7fe3ce985ad933ef882446696509a8cb4eb38d27fa95d42f7abad37a3708e3a55468264b8304c8f289f89ed3d390a256137de0be876f8107a8648ab78872aecae9dfb7453fd16e4f29c1da254edea7e843609dd6ec5075a8000000000000000000000100000000000000000000002000000000000000000000040000000000000000000000),
    (0x26b565b77bb8a9e9ebcc8099c21c2e728bc229f02671b17ac123d94bc89445d27496da37f6219f20a5457fda813843cb9fd9083397b95f7160d027c832a6adbd2bf79ae9dcab6f2d91ae3502202221be37736b939fe8dfc36510565379870, 106, 0x800000000000000000000000001c9936106f918367c156699a8eca8f2d93fc913b634df649e3bdece6ab25bef9b363d9777bfac67aaa351ece2636861c609b49686f9b102f5cecabb8e783231753e67951a8f67131b430e304da4b437d44f25cda0f1f3b7ad4e63fe803a8f987422843e6344913c67b8f6000000000000000000000000008000000000000000000000000020000000000000000000000000080000000000000000000000000200000000000000000000000000),
    (0x179e5defdb381f289dd9d22cddace6fcfe4aa6e95293558a60dcafc6c3efbfbb99b78061627ab007a21e7a8435858c9307624ea3906d7bb4edd208969a6f751b12dbb4774860a11ef6c2ba3fe0838e5df0ac324adafdc58718bb0, 122, 0x80000000000000000000000000000028e92d6c790cf2c5d13d7d783ac2a2433b33df24dc2f174f88149a8369216b1e72a71651ef09fef1e3571d0d11182f489c1d73ee2ac1013743d784a1e0264e79c051d631f529d810d09a1a64d57a44e0eb9f71560809ba1ebc250f02c2f5dc137036e85e8001c389d2cd81800000000000000000000000000000200000000000000000000000000000080000000000000000000000000000020000000000000000000000000000008000000000000000000000000000002000000000000000000000000000000),
    (0x1d8396352a71bf34eaea95d61018dc97e14940ff7a8df62e983af8b8acc98f3aa014a02d2a31685de585954a2fcaf91bd1cfb7bdea3840dd19c708ebfcff02a00a034228a3369ba78eacda4d3d6325843ad21cc5e842f, 138, 0x800000000000000000000000000000000014ff45f510994316fd53d95df71851453449be02de925db57137bd54c9e8ac40b6db61785f1481c50bbb0eaf9206b51dac8c5f5ec194839e53e52dbcb7971c09209fc79d081bf7480cb5ef52e9d5b15add6bdd8fd6cc9a0ca41cf29f296de5bcb8e04904fe3ce8420000000000000000000000000000000000800000000000000000000000000000000020000000000000000000000000000000000800000000000000000000000000000000020000000000000000000000000000000000800000000000000000000000000000000020000000000000000000000000000000000),
    (0x88aaca205f52cd9798d3884926faf3426d0bf7e3ccd32cb49922504bafbce7cd135540aa1a3460fa8099dd37fb202d0cc7a2a971d0b764a8dbb9bbf8a3e90c7d5276bb7c3f5cfc4a73c0d033c1249d2b7df71, 152, 0x800000000000000000000000000000000000002ff86a0fbe75c4fed73d7972ee30e5a92cb25ce20ccfec953ac0b9ecb0683ce44d6af0b488482b97b50a086aab042238858d334f93513dbeb280000000000000000000000000000000000000aa1a4df96ca0e88304c3e039b09a9cbf4f301f8000000000000000000000000000000000000080000000000000000000000000000000000000800000000000000000000000000000000000008000000000000000000000000000000000000080000000000000000000000000000000000000800000000000000000000000000000000000008000000000000000000000000000000000000080000000000000000000000000000000000000),
    (0x9e4f09fab3ebdb2aee2db383e306cc09dea61f0339563219e7f7f1bee268f22b932a726f35ded22c249ccd0ad1eb8bccd809d9b6c05dc773032aa124bbd45f0c806ef1e83fffb088e7b7c0808eb6d0, 166, 0x800000000000000000000000000000000000000001f8e3d3ac00a6d47bdccdef4ecee329efd96f000344a7ee2bbd68664d81ccfc15d7146b950aeb32bb0efc4eb85474984f18d94b12f80a1af22b31162226d48000000000000000000000000000000000000000020000000000000000000000000000000000000000080000000000000000000000000000000000000000200000000000000000000000000000000000000000800000000000000000000000000000000000000002000000000000000000000000000000000000000008000000000000000000000000000000000000000020000000000000000000000000000000000000000080000000000000000000000000000000000000000200000000000000000000000000000000000000000),
    (0x178065a2fee8782025fde583a36e85aee264ab3802b2196078907a65586298d2cf61137206432e8218f3ca181a7aaed05b836083394eeacde13650c5f7d0c35ad2d7751681bc96ed09723584a62baeec7ada2ea53936365636451a292a3eb02b1ae5ca5ff9ce2f9179035b767485d593754f501d5c73e90, 4, 0x84f88888888888)], []⟩
def rowTabA : Nat := 0xc560000098e00000000000000000000000000000a8200000000000000000000000000000000000007820000000004e00000000003200c76000009ae00000000000000000000000000000a8200000000000000000000000000000000000007a80000000004c40000000002f60c360000096e00000000000000000000000000000a82000000000000000000000000000000000000075c0000000004a80000000002cc0c76000009ae00000000000000000000000000000a6e00000000000000000000000000000000000007360000000004e00000000002a20c76000009ae00000000000000000000000000000a8200000000000000000000000000000000000007a80000000004e000000000034a0c76000009ae00000000000000000000000000000a82000000000000000000000000000000000000071000000000048c0000000002780c160000094e00000000000000000000000000000a5a00000000000000000000000000000000000006ea0000000004e000000000024e0c76000009ae00000000000000000000000000000a8200000000000000000000000000000000000007a80000000004700000000002240bf60000092e00000000000000000000000000000a4600000000000000000000000000000000000006c40000000004540000000001fa0c76000009ae00000000000000000000000000000a8200000000000000000000000000000000000007a80000000004380000000001d00c76000009ae00000000000000000000000000000a32000000000000000000000000000000000000069e0000000004e000000000034a0c76000009ae00000000000000000000000000000a1e00000000000000000000000000000000000006780000000004e00000000001a60c76000009ae00000000000000000000000000000a8200000000000000000000000000000000000007a80000000004e000000000034a0bd6000009ae00000000000000000000000000000a8200000000000000000000000000000000000007a80000000004e000000000034a0bb60000090e00000000000000000000000000000a8200000000000000000000000000000000000007a80000000004e000000000034a0c76000009ae00000000000000000000000000000a8200000000000000000000000000000000000007a800000000041c00000000017c0b96000008ee00000000000000000000000000000a8200000000000000000000000000000000000006520000000004e000000000034a0b76000008ce00000000000000000000000000000a82000000000000000000000000000000000000062c0000000004e00000000001520b56000008ae00000000000000000000000000000a8200000000000000000000000000000000000006060000000004000000000001280c760000088e00000000000000000000000000000a0a00000000000000000000000000000000000005e00000000004e00000000000fe0b360000086e000000000000000000000000000009f600000000000000000000000000000000000005ba0000000003e40000000000d40c760000084e00000000000000000000000000000a8200000000000000000000000000000000000005940000000003c80000000000aa0b16000009ae00000000000000000000000000000a8200000000000000000000000000000000000007a80000000004e000000000034a0af60000082e00000000000000000000000000000a82000000000000000000000000000000000000056e0000000003ac0000000000800ad60000080e000000000000000000000000000009e200000000000000000000000000000000000005480000000003900000000000560ab6000007ee00000000000000000000000000000a8200000000000000000000000000000000000005220000000004e000000000002c0a96000007ce000000000000000000000000000009ce00000000000000000000000000000000000004fc000000000374000000000002
def colTabA : Nat := 0xe0380000000024000000000011001a004de07800000000480000000000240030009340d000000000900000000000400058011781e0000000010000000000007800d0020f03c0000000024000000000012001a0051e078000000004800000000001c0028007b00c00000000070000000000034006800e781e00000000120000000000090009001ab02c000000001800000000000c00100031e0780000000048000000000024001c005bc0f0000000005000000000002c0068014781e0000000008000000000005000d0014f03c0000000024000000000012001a005140780000000048000000000024003400a240a000000000900000000000480068014781e00000000120000000000090006001280240000000024000000000009001a0050e0400000000048000000000010003400418070000000009000000000001c0028007780c0000000006000000000003000d000c5014000000000800000000000500080015e0200000000048000000000008000c002100f000000000900000000000480068014180600000000120000000000018002000620080000000004000000000002000200082008000000004800000000000200340008000000000000000000000000000000000
def valTabA : Nat := 0x80b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff40007ff87fd0001ffe1ff400080b04468001ffe1ff400080b04468001ffe1ff400080000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080028804902000a20124080028804902000a2012408005406f3c2001501bcf07fface0fc01ffeb383f007fface0fc01ffeb383f007fface0fc01ffeb383f0080046b562820011ad58a08005455864200151561907ffe607ca81fff981f2a080000000002000000000080028804902000a20124080028804902000a2012408005406f3c2001501bcf07fface0fc01ffeb383f007fface0fc01ffeb383f007fface0fc01ffeb383f0080046b562820011ad58a08005455864200151561907ffe607ca81fff981f2a08000000000200000000008005406f3c2001501bcf08005406f3c2001501bcf08011dbc0d4200476f03507ff2ae64cc1ffcab993307ff2ae64cc1ffcab993307ff2ae64cc1ffcab99330800f14473c2003c511cf0800b9832502002e60c9407ffbcda1781ffef3685e08000000000200000000007fface0fc01ffeb383f007fface0fc01ffeb383f007ff2ae64cc1ffcab99330800c5aa120200316a8480800c5aa120200316a8480800c5aa120200316a84807ff2fe4a781ffcbf929e07ff2a598541ffca9661508003e244082000f8910208000000000200000000007fface0fc01ffeb383f007fface0fc01ffeb383f007ff2ae64cc1ffcab99330800c5aa120200316a8480800c5aa120200316a8480800c5aa120200316a84807ff2fe4a781ffcbf929e07ff2a598541ffca9661508003e244082000f8910208000000000200000000007fface0fc01ffeb383f007fface0fc01ffeb383f007ff2ae64cc1ffcab99330800c5aa120200316a8480800c5aa120200316a8480800c5aa120200316a84807ff2fe4a781ffcbf929e07ff2a598541ffca9661508003e244082000f89102080000000002000000000080046b562820011ad58a080046b562820011ad58a0800f14473c2003c511cf07ff2fe4a781ffcbf929e07ff2fe4a781ffcbf929e07ff2fe4a781ffcbf929e080117af00420045ebc010800f1a2d0c2003c68b4307ffb4678941ffed19e250800000000020000000000800545586420015156190800545586420015156190800b9832502002e60c9407ff2a598541ffca9661507ff2a598541ffca9661507ff2a598541ffca966150800f1a2d0c2003c68b4308011ec53ec20047b14fb07ffbca99201ffef2a64808000000000200000000007ffe607ca81fff981f2a07ffe607ca81fff981f2a07ffbcda1781ffef3685e08003e244082000f8910208003e244082000f8910208003e244082000f8910207ffb4678941ffed19e2507ffbca99201ffef2a64808001d38964200074e2590824dbff59c1ff9b9df6e07fe6e77db81ff9b9df6e07fe6e77db81ff9b9df6e07fe6e77db81ff9b9df6e07fe6e77db81ff9b9df6e0824dbff59c1ff9b9df6e0824dbff59c1ff9b9df6e0824dbff59c1ff9b9df6e07fe6e77db81ff9b9df6e0824dbff59c1ff9b9df6e07fe6e77db81ff9b9df6e0824dbff59c1ff9b9df6e0824dbff59c1ff9b9df6e07fe6e77db81ff9b9df6e0824dbff59c1ff9b9df6e0824dbff59c1ff9b9df6e07fe6e77db81ff9b9df6e082933ce124200b191a500825adf46101ffd01b38b0825b4054e41ffd19f740082341940ec1ff350324207fede3b0641ffb78ec1907fec314eb81ffb0c53ae07fcb46b7541ff2d1add50827c8b20e820056caa4107fb13abb841fec4eaee10827eca5f842005fc79e807fb031a0fc1fec0c683f07fc886031c1ff22180c70828070e88c2006661c2a07fc805e3bc1ff20178ef07fe53494881ff94d252207fe6e77db81ff9b9df6e0825adf46101ffd01b38b082d62bca90201bd4d4ab0826fe58bb020024344f30827bb1eeec2005365dc207f09ba25541fc26e89550802813ac90200a04eb2407fb66f28c41fed9bca310821d71e4781feda65b2507fd87b447c1ff61ed11f08246ad36201ff7f52f8f07fd9a425041ff66909410800a29d23020028a748c081dc6dfa001fdd65608707fc94809cc1ff252027307ff103dda81ffc40f76a07fe6e77db81ff9b9df6e0825b4054e41ffd19f7400826fe58bb020024344f3082d6a9e6ac201bf45bb20827b99bab820053050b5080290b5534200a42d54d07f089ca0a41fc227282907fb6292b9c1fed8a4ae70821dba29cc1fedb86c7a07fd9ea0d1e1ff67a8347881dba8186c1fdd33e82207fd77c0d7e1ff5df035f87fc94d8f241ff25363c908247ca99201ff83c884f08009c9565c200272559707ff104ecb01ffc413b2c07fe6e77db81ff9b9df6e082341940ec1ff35032420827bb1eeec2005365dc20827b99bab820053050b508296de6b84200c017ce807fa0aec5881fe82bb16207fa18082d01fe86020b407ff7ed73141ffdfb5cc5081d15509cc1fda9f247a0800b53c0fc2002d4f03f081efc9a7a41fe23c4bf00800bf5e3d02002fd78f407ff8d6d9381ffe35b64e081eed431bc1fe1feee7607ff95677341ffe559dcd07fe52fd57c1ff94bf55f0824dbff59c1ff9b9df6e07fede3b0641ffb78ec1907f09ba25541fc26e8955080290b5534200a42d54d07fa0aec5881fe82bb162084b9eeb7282094c58fd1080978b5a2c1f8c2cb8920825ecada401ffdfc9897080526ba4e020149ae938082aeb846c02011f7f3b707f1c4831a81fc7120c6a081cadacc981fd900952d0822fb979e81ff23840810816b766ee4205add9bb90824f5b03681ffa20a2e10824707ea001ff80bdc870824dbff59c1ff9b9df6e07fec314eb81ffb0c53ae0802813ac90200a04eb2407f089ca0a41fc227282907fa18082d01fe86020b4080978b5a2c1f8c2cb892084ba0f58202094cdb80f082607184341ffe66431408050430328201410c0ca081ccbe25141fd9796b4c0816a29b7e0205a8a6df8082b07bdc4c201268d91a082505c51301ffa60f65307f1b2e042c1fc6cb810b082304f65ec1ff25dbb8208246e476481ff802ff990824dbff59c1ff9b9df6e07fcb46b7541ff2d1add507fb66f28c41fed9bca3107fb6292b9c1fed8a4ae707ff7ed73141ffdfb5cc50825ecada401ffdfc9897082607184341ffe6643140829934e890200c971c2b07fa37765201fe8ddd94808279b715642004b7a76007fd45b3a781ff516ce9e0827ae3d00c200502d60a0825453bd401ffb5ed15707fd2a4b2e01ff4a92cb808254fdbc241ffb8951100823eb20d281ff5f6655107fe6e77db81ff9b9df6e0827c8b20e820056caa410821d71e4781feda65b250821dba29cc1fedb86c7a081d15509cc1fda9f247a080526ba4e020149ae93808050430328201410c0ca07fa37765201fe8ddd94808342bd15d82036f9277d07f9610910c1fe5842443082eb69a1802021244a6707f94676f741fe519dbdd07fc47708fc1ff11dc23f082eddfd6c42021c1d7b807fc348568c1ff0d215a307fee56189c1ffb9586270824dbff59c1ff9b9df6e07fb13abb841fec4eaee107fd87b447c1ff61ed11f07fd9ea0d1e1ff67a83478800b53c0fc2002d4f03f082aeb846c02011f7f3b7081ccbe25141fd9796b4c08279b715642004b7a76007f9610910c1fe584244308323db64e4202f40bb4007eda8ee9641fb6a3ba59081e8c471c21fe07afe77882f3abe780202334dbe708081c3b588202070ed62081dc2165681fdd523b610824b562a741ff91f6ca407fe6e77db81ff9b9df6e0827eca5f842005fc79e808246ad36201ff7f52f8f081dba8186c1fdd33e822081efc9a7a41fe23c4bf007f1c4831a81fc7120c6a0816a29b7e0205a8a6df807fd45b3a781ff516ce9e082eb69a1802021244a6707eda8ee9641fb6a3ba590843319f4f42073105f4408082bd56b82020af55ae07f1c3463b01fc70d18ec08174a92f441fc3742dd80806cd239c4201b348e7107fe4a3141c1ff928c5070824dbff59c1ff9b9df6e07fb031a0fc1fec0c683f07fd9a425041ff669094107fd77c0d7e1ff5df035f8800bf5e3d02002fd78f4081cadacc981fd900952d082b07bdc4c201268d91a0827ae3d00c200502d60a07f94676f741fe519dbdd081e8c471c21fe07afe7788082bd56b82020af55ae08326496174202fdc3a64081dbf738901fdd47b02b07ed7cc33701fb5f30cdc082f4d33cf820237eb1450824b3665fc1ff9177b860824dbff59c1ff9b9df6e07fc886031c1ff22180c70800a29d23020028a748c07fc94d8f241ff25363c907ff8d6d9381ffe35b64e0822fb979e81ff2384081082505c51301ffa60f6530825453bd401ffb5ed15707fc47708fc1ff11dc23f082f3abe780202334dbe707f1c3463b01fc70d18ec081dbf738901fdd47b02b083174390c8202c1ac6390806caf7250201b2bdc94081b3501cfc1fd31de94608251b817201ffab7e7cf07fe6e77db81ff9b9df6e0828070e88c2006661c2a081dc6dfa001fdd65608708247ca99201ff83c884f081eed431bc1fe1feee760816b766ee4205add9bb907f1b2e042c1fc6cb810b07fd2a4b2e01ff4a92cb8082eddfd6c42021c1d7b808081c3b588202070ed6208174a92f441fc3742dd807ed7cc33701fb5f30cdc0806caf7250201b2bdc9408435dc80cc2073c1023a07f1abadd501fc6aeb75407fe4cb0bec1ff932c2fb0824dbff59c1ff9b9df6e07fc805e3bc1ff20178ef07fc94809cc1ff252027308009c9565c200272559707ff95677341ffe559dcd0824f5b03681ffa20a2e1082304f65ec1ff25dbb8208254fdbc241ffb89511007fc348568c1ff0d215a3081dc2165681fdd523b610806cd239c4201b348e71082f4d33cf820237eb145081b3501cfc1fd31de94607f1abadd501fc6aeb75408317cc6298202c3cfaad08251a266d01ffab27bbb0824dbff59c1ff9b9df6e07fe53494881ff94d252207ff103dda81ffc40f76a07ff104ecb01ffc413b2c07fe52fd57c1ff94bf55f0824707ea001ff80bdc8708246e476481ff802ff990823eb20d281ff5f6655107fee56189c1ffb9586270824b562a741ff91f6ca407fe4a3141c1ff928c5070824b3665fc1ff9177b8608251b817201ffab7e7cf07fe4cb0bec1ff932c2fb08251a266d01ffab27bbb082565530841ffbdf2e28081b3a96c761ffb5d844b07fed76112c1ffb5d844b07fed76112c1ffb5d844b081b3a96c761ffb5d844b081b3a96c761ffb5d844b081b3a96c761ffb5d844b081b3a96c761ffb5d844b07fed76112c1ffb5d844b07fed76112c1ffb5d844b07fed76112c1ffb5d844b07fed76112c1ffb5d844b07fed76112c1ffb5d844b07fed76112c1ffb5d844b07fed76112c1ffb5d844b081b3a96c761ffb5d844b081b3a96c761ffb5d844b081b3a96c761ffb5d844b07fed76112c1ffb5d844b080d08fbed11ffb5d844b07fed76112c1ffb5d844b0822505c7422017b49afe081a57870ba1ff7d1455c07fd6ede7561ff5bb79d5880106e51e020041b947807fd6ede7561ff5bb79d5880182c23e020060b08f8081bf8969381ffe55837b881acd6d4661ff9a8de470816088bd3e1fe695587d081a92a13b21ff8bdae1a081a57870ba1ff7d1455c081acd6d4661ff9a8de47081d8f8da4e2004b15fc1080106e51e020041b947807fcb1b4eaa1ff2c6d3aa880182c23e020060b08f8081a92a13b21ff8bdae1a080f45dd369200451097107fed76112c1ffb5d844b081a57870ba1ff7d1455c082a6ae744e20381ec64107ffc5812401fff16049007f5e5ba5841fd796e96107ffc5812401fff1604900800e4976602003925d9808171a228861feadbb34f08181104e061feeb73caf081bfa6b7f61ffe5cd72b08145b635e21fdfe0b6a6082655f04462027caea3f0819964645a1ff4cc42440818e265da21ff1fcc09607f44c0ed741fd1303b5d08039701204200e5c048107fe0933d7c1ff824cf5f081a1def67a1ff6eae6cc080c299d8011ff7e00a97081b3a96c761ffb5d844b07fd6ede7561ff5bb79d587ffc5812401fff160490081d987c22a2004d519b8081d69eb11220041ad572081d987c22a2004d519b8081c8774efe200090fced07fda5744981ff695d12607fee8929a81ffba24a6a0800f6e7a7c2003db9e9f07fa7d0a7d81fe9f429f607ffc5812401fff16049007fee8929a81ffba24a6a07fd97d22f81ff65f48be081d69eb11220041ad57208183943c5c1fef583844881c8774efe200090fced07fa7d0a7d81fe9f429f6080b98837b11ff59ba283081b3a96c761ffb5d844b080106e51e020041b947807f5e5ba5841fd796e961081d69eb11220041ad572083563c703e206402453d081d69eb11220041ad572081db7699b6200550cf9b0800c01ced420030073b507fea0ec8681ffa83b21a07fed34f3fc1ffb4d3cff07f5e2f1c981fd78bc72607f44c0ed741fd1303b5d0802a33abec200a8ceafb07ffe1341ec1fff84d07b081ac0845be1ff9753a9d0811bded1521fd56add82081eb2d1e9220093e70d207ffb16f9b01ffec5be6c080cae017851ff9f19a78081b3a96c761ffb5d844b07fd6ede7561ff5bb79d587ffc5812401fff160490081d987c22a2004d519b8081d69eb11220041ad572081d987c22a2004d519b8081c8774efe200090fced07fda5744981ff695d12607fee8929a81ffba24a6a0800f6e7a7c2003db9e9f07fa7d0a7d81fe9f429f607ffc5812401fff16049007fee8929a81ffba24a6a07fd97d22f81ff65f48be081d69eb11220041ad57208183943c5c1fef583844881c8774efe200090fced07fa7d0a7d81fe9f429f6080b98837b11ff59ba283081b3a96c761ffb5d844b080182c23e020060b08f80800e4976602003925d98081c8774efe200090fced081db7699b6200550cf9b081c8774efe200090fced081f9281ec6200cbd30df07fe4c197c81ff93065f207fe2a4f80c1ff8a93e0307fd5bac8281ff56eb20a07f875567e81fe1d559fa07fe0933d7c1ff824cf5f07ff32dbad01ffccb6eb407ff85654c81ffe159532081eb2d1e9220093e70d208174e7137e1febacee0d081cc1e008a20017aa95007fc26dabe01ff09b6af8080d234a50d1ffbc6bdda07fed76112c1ffb5d844b081bf8969381ffe55837b88171a228861feadbb34f07fda5744981ff695d1260800c01ced420030073b507fda5744981ff695d12607fe4c197c81ff93065f2081d179bd2a2002d19878081bf51390a1ffe4777700819cf0208e1ff5af3151081df8ac806200655db2f08171a228861feadbb34f081bf51390a1ffe477770081cd0b30582001b5f5438800c01ced420030073b507fe75ae4e41ff9d6b93907fe4c197c81ff93065f2081df8ac806200655db2f080df2ebe111fff05441b07fed76112c1ffb5d844b081acd6d4661ff9a8de4708181104e061feeb73caf07fee8929a81ffba24a6a07fea0ec8681ffa83b21a07fee8929a81ffba24a6a07fe2a4f80c1ff8a93e03081bf51390a1ffe477770081c86fd05620008f1d43081b8f409e21ffcb02ba6081d61c2baa2003fa34180819964645a1ff4cc4244081b3e3f7921ffb6c2712081bb0729fe1ffd34f3ad0802a33abec200a8ceafb07fd9d250bc1ff674942f07ff32dbad01ffccb6eb40819fd206721ff667aaca080cf8e01411ffb1d14e707fed76112c1ffb5d844b0816088bd3e1fe695587d081bfa6b7f61ffe5cd72b0800f6e7a7c2003db9e9f07fed34f3fc1ffb4d3cff0800f6e7a7c2003db9e9f07fd5bac8281ff56eb20a0819cf0208e1ff5af3151081b8f409e21ffcb02ba608211a4f2722012dc65ca0819c33e66a1ff58022c8081bfa6b7f61ffe5cd72b081b8f409e21ffcb02ba60817f898f961fee558d1307fed34f3fc1ffb4d3cff07fe98390901ffa60e42407fd5bac8281ff56eb20a0819c33e66a1ff58022c8080a83fb10d1ff14980da07fed76112c1ffb5d844b081a92a13b21ff8bdae1a08145b635e21fdfe0b6a607fa7d0a7d81fe9f429f607f5e2f1c981fd78bc72607fa7d0a7d81fe9f429f607f875567e81fe1d559fa081df8ac806200655db2f081d61c2baa2003fa34180819c33e66a1ff58022c8082b7bf497a203c62fb8c081a1def67a1ff6eae6cc0819fd206721ff667aaca081cab1433620011f79fb07ffb16f9b01ffec5be6c08057cc90542015f3241507fc26dabe01ff09b6af808201bb566a200ee1fec8080ee7733ed2002d7619207fed76112c1ffb5d844b081a57870ba1ff7d1455c082655f04462027caea3f07ffc5812401fff16049007f44c0ed741fd1303b5d07ffc5812401fff16049007fe0933d7c1ff824cf5f08171a228861feadbb34f0819964645a1ff4cc4244081bfa6b7f61ffe5cd72b081a1def67a1ff6eae6cc082a6ae744e20381ec64108181104e061feeb73caf0818e265da21ff1fcc09607f5e5ba5841fd796e96108039701204200e5c04810800e4976602003925d9808145b635e21fdfe0b6a6080c299d8011ff7e00a9707fed76112c1ffb5d844b081acd6d4661ff9a8de470819964645a1ff4cc424407fee8929a81ffba24a6a0802a33abec200a8ceafb07fee8929a81ffba24a6a07ff32dbad01ffccb6eb4081bf51390a1ffe477770081b3e3f7921ffb6c2712081b8f409e21ffcb02ba60819fd206721ff667aaca08181104e061feeb73caf081c86fd05620008f1d43081bb0729fe1ffd34f3ad07fea0ec8681ffa83b21a07fd9d250bc1ff674942f07fe2a4f80c1ff8a93e03081d61c2baa2003fa3418080cf8e01411ffb1d14e707fed76112c1ffb5d844b081d8f8da4e2004b15fc10818e265da21ff1fcc09607fd97d22f81ff65f48be07ffe1341ec1fff84d07b07fd97d22f81ff65f48be07ff85654c81ffe159532081cd0b30582001b5f543881bb0729fe1ffd34f3ad0817f898f961fee558d13081cab1433620011f79fb0818e265da21ff1fcc096081bb0729fe1ffd34f3ad081e14a81ea2006c5c9a807ffe1341ec1fff84d07b07fdd3583461ff74d60d187ff85654c81ffe159532081cab1433620011f79fb080e81ab419200140419d081b3a96c761ffb5d844b080106e51e020041b947807f44c0ed741fd1303b5d081d69eb11220041ad572081ac0845be1ff9753a9d081d69eb11220041ad572081eb2d1e9220093e70d20800c01ced420030073b50802a33abec200a8ceafb07fed34f3fc1ffb4d3cff07ffb16f9b01ffec5be6c07f5e5ba5841fd796e96107fea0ec8681ffa83b21a07ffe1341ec1fff84d07b083563c703e206402453d0811bded1521fd56add82081db7699b6200550cf9b07f5e2f1c981fd78bc726080cae017851ff9f19a78081b3a96c761ffb5d844b07fcb1b4eaa1ff2c6d3aa88039701204200e5c048108183943c5c1fef5838448811bded1521fd56add8208183943c5c1fef58384488174e7137e1febacee0d07fe75ae4e41ff9d6b93907fd9d250bc1ff674942f07fe98390901ffa60e42408057cc90542015f3241508039701204200e5c048107fd9d250bc1ff674942f07fdd3583461ff74d60d18811bded1521fd56add82082507cc9f62022925bab08174e7137e1febacee0d08057cc90542015f32415080dcf6d1b51ffe774904081b3a96c761ffb5d844b080182c23e020060b08f807fe0933d7c1ff824cf5f081c8774efe200090fced081eb2d1e9220093e70d2081c8774efe200090fced081cc1e008a20017aa95007fe4c197c81ff93065f207ff32dbad01ffccb6eb407fd5bac8281ff56eb20a07fc26dabe01ff09b6af80800e4976602003925d9807fe2a4f80c1ff8a93e0307ff85654c81ffe159532081db7699b6200550cf9b08174e7137e1febacee0d081f9281ec6200cbd30df07f875567e81fe1d559fa080d234a50d1ffbc6bdda07fed76112c1ffb5d844b081a92a13b21ff8bdae1a081a1def67a1ff6eae6cc07fa7d0a7d81fe9f429f607ffb16f9b01ffec5be6c07fa7d0a7d81fe9f429f607fc26dabe01ff09b6af8081df8ac806200655db2f0819fd206721ff667aaca0819c33e66a1ff58022c808201bb566a200ee1fec808145b635e21fdfe0b6a6081d61c2baa2003fa3418081cab1433620011f79fb07f5e2f1c981fd78bc72608057cc90542015f3241507f875567e81fe1d559fa082b7bf497a203c62fb8c080ee7733ed2002d76192080d08fbed11ffb5d844b080f45dd3692004510971080c299d8011ff7e00a97080b98837b11ff59ba283080cae017851ff9f19a78080b98837b11ff59ba283080d234a50d1ffbc6bdda080df2ebe111fff05441b080cf8e01411ffb1d14e7080a83fb10d1ff14980da080ee7733ed2002d76192080c299d8011ff7e00a97080cf8e01411ffb1d14e7080e81ab419200140419d080cae017851ff9f19a78080dcf6d1b51ffe774904080d234a50d1ffbc6bdda080ee7733ed2002d76192080e554885120008eb6ab0856771d6991ff14852248856771d6991ff14852248856771d6991ff1485224882969567bd1ff14852248856771d6991ff14852248856771d6991ff148522487fc52148921ff148522487fc52148921ff148522488295fdb76e1ff148522488295fdb76e1ff148522487fc52148921ff1485224882969567bd1ff148522487fc52148921ff14852248812ddb58279ff14852248856771d6991ff14852248862868b84d2021860a91885249e35f91fe09369fc88248b7ecb91fddd0f363885ea42fa852011fc9b1f8852455c74d1fe0814e5187f54e9668a1fd53a59a287f6766a40e1fd9d9a903882950c93161ff10c090e88286daba161fed7f92ce87fac4c41da1feb131076883193f4d212011f2cb7d87ff44621221ffd1188488811460f3bb9feae9b9098856771d6991ff1485224885249e35f91fe09369fc8860d9baddd201ad2c7f58821eacec891fd34e3357885156786391fdcc5be0c88594f7ecc11ffca9d7ae87fc42ffae21ff10bfeb887ff18dc06a1ffc63701a88238e09e821fda010be9882a4c7e58a1ff4faddab88097a25c822025e89720882115722fd1fcff8c0f487fa98e6b1a1fea639ac688147c9dc439ff7c3f32b882969567bd1ff148522488248b7ecb91fddd0f3638821eacec891fd34e3357886bbacdc4d2046571391882ac53ca011ff6b7eab588294900c911ff0c6fb598827d3bb3061feb17d10a8824ae04c061fde80f74a880978e925e2025e3a49787fd6b815ea1ff5ae057a881cc2a6cf21fbed37f85884bde15d791fc6e433dc882b437d4e21ff8d6d98188420f691c79ff9d804d58856771d6991ff1485224885ea42fa852011fc9b1f885156786391fdcc5be0c882ac53ca011ff6b7eab5885f5c4a6e92014dd063888533c750411fe45db08e87f674a40be1fd9d2902f87f4e6519641fd3994659082c284576e1ffc69fa248828eca16db1fef7b69ffc7f7a05c9a71fde817269c82dc40c6f52002b329f287fed12177a1ffb4485de8811f80fbff9fedb1bb1a8856771d6991ff14852248852455c74d1fe0814e5188594f7ecc11ffca9d7ae88294900c911ff0c6fb5988533c750411fe45db08e885898225411ff9cc65ce87ff448e7a21ffd1239e887fed0f67f21ffb43d9fc8827a664a621fea6276e1882996408221ff221e65187fe3712a3e1ff8dc4a8f882746bb8c11fe8bde66587faa39da421fea8e769088134deedeb9ff309379587fc52148921ff148522487f54e9668a1fd53a59a287fc42ffae21ff10bfeb88827d3bb3061feb17d10a87f674a40be1fd9d2902f87ff448e7a21ffd1239e888628383829202179ea88885ea426ecb2011fc783108253d615b51fe0987da2882876894411fed7d1d4588519d89e971fdde204240831884fae22011ea2301885246fc8691fe087ce98883e5481f2f9feaec682f87fc52148921ff148522487f6766a40e1fd9d9a90387ff18dc06a1ffc63701a8824ae04c061fde80f74a87f4e6519641fd399465907fed0f67f21ffb43d9fc885ea426ecb2011fc7831085f5c1329d2014dc2925882448fd3591fdcc6ed0b8828f54b2521fef7824c9c857d26d6e81ff6b59238482dbc833722002baf12588533d3ab0d1fe460c741883f05af8939fedb11e8888295fdb76e1ff1485224882950c93161ff10c090e88238e09e821fda010be9880978e925e2025e3a497882c284576e1ffc69fa248827a664a621fea6276e188253d615b51fe0987da2882448fd3591fdcc6ed0b8860d82c4f9201acc8dbc885763fb7051ff4fbca3f8821e89a8491fd345624787f4014a3121fd00528c4882c40e20511ffca6804988147bc48539ff7c08e2f88295fdb76e1ff148522488286daba161fed7f92ce882a4c7e58a1ff4faddab87fd6b815ea1ff5ae057a8828eca16db1fef7b69ffc82996408221ff221e651882876894411fed7d1d458828f54b2521fef7824c9c85763fb7051ff4fbca3f885711742f31ff3b1ad3b082a81d54dd1ff5aa4d6c87f87906c5e1fe1e41b178829a00d7f51ff2232e3288138fd65379ff410d56887fc52148921ff148522487fac4c41da1feb13107688097a25c822025e89720881cc2a6cf21fbed37f8587f7a05c9a71fde817269c7fe3712a3e1ff8dc4a8f88519d89e971fdde204240857d26d6e81ff6b592384821e89a8491fd3456247882a81d54dd1ff5aa4d6c886bb91f14b20465058d1081ec7808ae1fc6e6e6748856556db311ff0c1934a88420f826079ff9d869e5882969567bd1ff1485224883193f4d212011f2cb7d882115722fd1fcff8c0f4884bde15d791fc6e433dc882dc40c6f52002b329f2882746bb8c11fe8bde6658831884fae22011ea2301882dbc833722002baf12587f4014a3121fd00528c487f87906c5e1fe1e41b17881ec7808ae1fc6e6e6748877ff70d292077699fc888273e1089e1fe8c12670883978a6ec39fd77cfc1487fc52148921ff148522487ff44621221ffd11884887fa98e6b1a1fea639ac6882b437d4e21ff8d6d98187fed12177a1ffb4485de87faa39da421fea8e7690885246fc8691fe087ce9888533d3ab0d1fe460c741882c40e20511ffca680498829a00d7f51ff2232e328856556db311ff0c1934a88273e1089e1fe8c126708858972e7a11ff9c8966688405b680a39ff308008c8812ddb58279ff14852248811460f3bb9feae9b90988147c9dc439ff7c3f32b88420f691c79ff9d804d58811f80fbff9fedb1bb1a88134deedeb9ff3093795883e5481f2f9feaec682f883f05af8939fedb11e8888147bc48539ff7c08e2f88138fd65379ff410d56888420f826079ff9d869e5883978a6ec39fd77cfc1488405b680a39ff308008c8841327fd679ff6645fbd880d84675801ffdb2fec008039d7f7101ffdb2fec0080953a79701ffdb2fec0080d84675801ffdb2fec0080953a79701ffdb2fec0080953a79701ffdb2fec0080d84675801ffdb2fec0080953a79701ffdb2fec0080d84675801ffdb2fec007ff6cbfb001ffdb2fec007ff6cbfb001ffdb2fec007ff6cbfb001ffdb2fec007ff6cbfb001ffdb2fec008039d7f7101ffdb2fec0080953a79701ffdb2fec008039d7f7101ffdb2fec007ff6cbfb001ffdb2fec0080953a79701ffdb2fec008039d7f7101ffdb2fec0080953a79701ffdb2fec0080b6c077781ffdb2fec008039d7f7101ffdb2fec0080fdc46ec42007127d1107fd1227a101ff4489e84080227cb1ac1ff7dc2d6707fd1227a101ff4489e84080036a00b82000da802e080227cb1ac1ff7dc2d67080036a00b82000da802e0803c31e92c1ffe497b470806f90f8801ff4489e84080a1d87f282000da802e080a1d87f282000da802e0809b70d6c81fff409616080c0eb301c1ff7dc2d67080036a00b82000da802e080daa0679c1ffe497b47080a1d87f282000da802e07ffd0258581fff409616080daa0679c1ffe497b4707ffd0258581fff4096160801207ead01ffc207b32080953a79701ffdb2fec007fd1227a101ff4489e84081103c4d38200bb074ae080afea060c20045ee1e7080f88982942005c3c205080d6fe30f81ffd60ed9e080abe0d6f020035c9620080deb760401fff4f3970080950c0fb41ffda764510805a1b04242005c3c205080388fb2881ffd60ed9e0800bf9c4d41ff23b72310802231a5d81ff7c96a720800d72588020035c9620080deb760401fff4f397007ff69d91441ffda764510800bf9c4d41ff23b7231080c0a024481ff7c96a7207fee09143c1ffb82450f080f7f77e7820059f40fe080bc84d88c1fff241705080d84675801ffdb2fec0080227cb1ac1ff7dc2d67080afea060c20045ee1e7080fe248df420072a84dd080abe0d6f020035c96200807222357c1ff4ecedc3080e2403cb0200031708c08093db068c1ffd5b2207080daee40101ffe5cf1640800d72588020035c962007fd3b3b70c1ff4ecedc307ffe9bd67c1fffa6f59f07ff84320b41ffe10c82d08043d1be40200031708c08093db068c1ffd5b22070803c7fc1a01ffe5cf16407ffe9bd67c1fffa6f59f08096b19f241ffe10c82d080366665501ffcd69a500807bce08a81ff757e28e080bc204d001fff0af422080953a79701ffdb2fec007fd1227a101ff4489e84080f88982942005c3c205080abe0d6f020035c9620081103c4d38200bb074ae080deb760401fff4f3970080afea060c20045ee1e7080d6fe30f81ffd60ed9e080950c0fb41ffda764510805a1b04242005c3c2050800bf9c4d41ff23b7231080388fb2881ffd60ed9e0802231a5d81ff7c96a720800d72588020035c9620080aa6843441ff23b723107fee09143c1ffb82450f0804048e1d01fff4f3970080f7f77e7820059f40fe07ff69d91441ffda76451080c0a024481ff7c96a72080bc84d88c1fff241705080953a79701ffdb2fec0080036a00b82000da802e080d6fe30f81ffd60ed9e0807222357c1ff4ecedc3080deb760401fff4f397008189db5250202a1835f408093db068c1ffd5b220708157c9de28201d93d8ea0809e0a4f881fffe6f4460800bf9c4d41ff23b72310801806c8741ff53eb31907fea5d39fc1fe9d44f7b07f9d4c8e801fd690249c07ffe9bd67c1fffa6f59f08088cbb86c1fe9d44f7b07feb950de01ffae5437807fea2784e41fe9c6e235081251851542010e775b507ff90836a01ffe420da8081311f35b82013e92ece080b4726a401ffd1f7b72080d84675801ffdb2fec0080227cb1ac1ff7dc2d67080abe0d6f020035c9620080e2403cb0200031708c080afea060c20045ee1e708093db068c1ffd5b2207080fe248df420072a84dd0807222357c1ff4ecedc3080daee40101ffe5cf1640800d72588020035c962007ffe9bd67c1fffa6f59f07fd3b3b70c1ff4ecedc307ff84320b41ffe10c82d08043d1be40200031708c0809d0a54ec1fffa6f59f080366665501ffcd69a5007ff56c881c1ffd5b22070807bce08a81ff757e28e0803c7fc1a01ffe5cf16408096b19f241ffe10c82d080bc204d001fff0af422080953a79701ffdb2fec0080036a00b82000da802e080deb760401fff4f397008093db068c1ffd5b2207080d6fe30f81ffd60ed9e08157c9de28201d93d8ea0807222357c1ff4ecedc308189db5250202a1835f40809e0a4f881fffe6f4460800bf9c4d41ff23b723107fea5d39fc1fe9d44f7b0801806c8741ff53eb31907f9d4c8e801fd690249c07ffe9bd67c1fffa6f59f080889603541fe9c6e23507ff90836a01ffe420da807fea5d39fc1fe9d44f7b081311f35b82013e92ece07feb950de01ffae54378081251851542010e775b5080b4726a401ffd1f7b72080d84675801ffdb2fec00803c31e92c1ffe497b47080950c0fb41ffda76451080daee40101ffe5cf164080950c0fb41ffda764510809e0a4f881fffe6f446080daee40101ffe5cf1640809e0a4f881fffe6f446080e1004c6c1fffe1747b07fee09143c1ffb82450f07feb950de01ffae5437807feb950de01ffae5437807fe1606cb81ff8581b2e080366665501ffcd69a500809776b5101ffe420da8080394521f01ffd8e497807ff90836a01ffe420da80809b9cf6d01fff4b9e18080394521f01ffd8e49780809b9cf6d01fff4b9e18080b78e31481ffde66d3407ff6cbfb001ffdb2fec00806f90f8801ff4489e840805a1b04242005c3c2050800d72588020035c96200805a1b04242005c3c2050800bf9c4d41ff23b72310800d72588020035c96200800bf9c4d41ff23b723107fee09143c1ffb82450f081103c4d38200bb074ae080deb760401fff4f3970080deb760401fff4f3970080f7f77e7820059f40fe080afea060c20045ee1e7080388fb2881ffd60ed9e080950c0fb41ffda76451080d6fe30f81ffd60ed9e0802231a5d81ff7c96a72080950c0fb41ffda764510802231a5d81ff7c96a720801e165a1c1fff24170507ff6cbfb001ffdb2fec0080a1d87f282000da802e080388fb2881ffd60ed9e07fd3b3b70c1ff4ecedc30800bf9c4d41ff23b72310801806c8741ff53eb31907ffe9bd67c1fffa6f59f07fea5d39fc1fe9d44f7b07feb950de01ffae54378080deb760401fff4f397008189db5250202a1835f4080889603541fe9c6e235081251851542010e775b508093db068c1ffd5b2207080b95b5fb8201d93d8ea0809e0a4f881fffe6f44608088cbb86c1fe9d44f7b07f9d4c8e801fd690249c0809776b5101ffe420da808092b0b7482013e92ece0801603ebd01ffd1f7b7207ff6cbfb001ffdb2fec0080a1d87f282000da802e0800bf9c4d41ff23b723107ffe9bd67c1fffa6f59f080388fb2881ffd60ed9e07fea5d39fc1fe9d44f7b07fd3b3b70c1ff4ecedc30801806c8741ff53eb31907feb950de01ffae54378080deb760401fff4f3970080889603541fe9c6e23508189db5250202a1835f4081251851542010e775b508093db068c1ffd5b220707fea5d39fc1fe9d44f7b0809776b5101ffe420da808157c9de28201d93d8ea08092b0b7482013e92ece0809e0a4f881fffe6f44607f9d4c8e801fd690249c0801603ebd01ffd1f7b7207ff6cbfb001ffdb2fec00809b70d6c81fff4096160802231a5d81ff7c96a7207ff84320b41ffe10c82d0802231a5d81ff7c96a7207f9d4c8e801fd690249c07ff84320b41ffe10c82d07f9d4c8e801fd690249c07fe1606cb81ff8581b2e080f7f77e7820059f40fe081251851542010e775b5081251851542010e775b5081a30f69f42030653bdd0807bce08a81ff757e28e08092b0b7482013e92ece0809b9cf6d01fff4b9e18081311f35b82013e92ece07fde2d37041fe6c84ebd0809b9cf6d01fff4b9e1807fde2d37041fe6c84ebd08014f1d92c1ffcdaf6c908039d7f7101ffdb2fec0080c0eb301c1ff7dc2d670800d72588020035c962008043d1be40200031708c0800d72588020035c962007ffe9bd67c1fffa6f59f08043d1be40200031708c07ffe9bd67c1fffa6f59f080366665501ffcd69a50080afea060c20045ee1e708093db068c1ffd5b220708093db068c1ffd5b22070807bce08a81ff757e28e080fe248df420072a84dd07fd3b3b70c1ff4ecedc3080daee40101ffe5cf1640807222357c1ff4ecedc307ff84320b41ffe10c82d080daee40101ffe5cf16407ff84320b41ffe10c82d0801db1ce901fff0af422080953a79701ffdb2fec0080036a00b82000da802e080deb760401fff4f397008093db068c1ffd5b2207080aa6843441ff23b723108088cbb86c1fe9d44f7b0809d0a54ec1fffa6f59f080889603541fe9c6e2350809776b5101ffe420da8080388fb2881ffd60ed9e080b95b5fb8201d93d8ea07fea5d39fc1fe9d44f7b08092b0b7482013e92ece07fd3b3b70c1ff4ecedc308189db5250202a1835f407fff9bd1181fffe6f4460801806c8741ff53eb3190803bbb0cf01fd690249c07feb950de01ffae54378081251851542010e775b5080b4726a401ffd1f7b7208039d7f7101ffdb2fec0080daa0679c1ffe497b4707ff69d91441ffda764510803c7fc1a01ffe5cf16407fee09143c1ffb82450f07feb950de01ffae54378080366665501ffcd69a5007ff90836a01ffe420da8080394521f01ffd8e4978080950c0fb41ffda764510809e0a4f881fffe6f4460809776b5101ffe420da80809b9cf6d01fff4b9e18080daee40101ffe5cf16407fff9bd1181fffe6f446080e1004c6c1fffe1747b0808a038c501ffae5437807fe1606cb81ff8581b2e080d7b3a0601ffd8e497807ffd2e78601fff4b9e18080191fb2d81ffde66d3407ff6cbfb001ffdb2fec0080a1d87f282000da802e0800bf9c4d41ff23b723107ffe9bd67c1fffa6f59f0804048e1d01fff4f397007fea2784e41fe9c6e23507ff56c881c1ffd5b220707fea5d39fc1fe9d44f7b07ff90836a01ffe420da8080d6fe30f81ffd60ed9e08088cbb86c1fe9d44f7b08157c9de28201d93d8ea081311f35b82013e92ece0807222357c1ff4ecedc30801806c8741ff53eb3190808a038c501ffae5437808189db5250202a1835f408086a9d2e42010e775b50809e0a4f881fffe6f44607f9d4c8e801fd690249c0801603ebd01ffd1f7b72080953a79701ffdb2fec007ffd0258581fff409616080c0a024481ff7c96a7208096b19f241ffe10c82d080f7f77e7820059f40fe081251851542010e775b50807bce08a81ff757e28e081311f35b82013e92ece0809b9cf6d01fff4b9e180802231a5d81ff7c96a7207f9d4c8e801fd690249c08092b0b7482013e92ece07fde2d37041fe6c84ebd07ff84320b41ffe10c82d0803bbb0cf01fd690249c07fe1606cb81ff8581b2e08086a9d2e42010e775b5081a30f69f42030653bdd07ffd2e78601fff4b9e180807c9bb5741fe6c84ebd080b360579c1ffcdaf6c908039d7f7101ffdb2fec0080daa0679c1ffe497b4707fee09143c1ffb82450f080366665501ffcd69a5007ff69d91441ffda7645107ff90836a01ffe420da80803c7fc1a01ffe5cf16407feb950de01ffae54378080394521f01ffd8e4978080950c0fb41ffda764510809776b5101ffe420da80809e0a4f881fffe6f4460809b9cf6d01fff4b9e18080daee40101ffe5cf16407feb950de01ffae54378080d7b3a0601ffd8e49780809e0a4f881fffe6f44607ffd2e78601fff4b9e18080e1004c6c1fffe1747b07fe1606cb81ff8581b2e080191fb2d81ffde66d34080953a79701ffdb2fec007ffd0258581fff409616080f7f77e7820059f40fe0807bce08a81ff757e28e080c0a024481ff7c96a72081311f35b82013e92ece08096b19f241ffe10c82d081251851542010e775b50809b9cf6d01fff4b9e180802231a5d81ff7c96a7208092b0b7482013e92ece07f9d4c8e801fd690249c07fde2d37041fe6c84ebd07ff84320b41ffe10c82d081251851542010e775b507ffd2e78601fff4b9e1807f9d4c8e801fd690249c0807c9bb5741fe6c84ebd07fe1606cb81ff8581b2e081a30f69f42030653bdd080b360579c1ffcdaf6c9080b6c077781ffdb2fec00801207ead01ffc207b32080bc84d88c1fff241705080bc204d001fff0af422080bc84d88c1fff241705080b4726a401ffd1f7b72080bc204d001fff0af422080b4726a401ffd1f7b72080b78e31481ffde66d340801e165a1c1fff2417050801603ebd01ffd1f7b720801603ebd01ffd1f7b7208014f1d92c1ffcdaf6c90801db1ce901fff0af422080b4726a401ffd1f7b72080191fb2d81ffde66d340801603ebd01ffd1f7b72080b360579c1ffcdaf6c9080191fb2d81ffde66d34080b360579c1ffcdaf6c9080b8fd15181ffe4226280800000000020000000000
def oneIdxA : Nat := 0x31ab6a4eb391a8321ad3344a28cad08c20
def oneValA : Nat := 0x80000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000002001e00c0007ffb480f201fff9f7d480800094cb601fff6347b8080020ef4102000c512dc07fff1b8b702000e2473007ffbf9e0201ffb062f7808004a000d02000c1d118080000000001ffed203c8080176a1c6c1ffd5a467c07ff73aba181fff30ed1507ff8a098c81ffd247dde08000bfcac41ffe819dde07ff491963c20007d0efe08024dfce6c1ffdb6cdf7080000000001fff9f7d4807ff56919f020049542b007ff93a1630200117b4b207ff9b07ed020003480ee080018e1cf01ffe89b9dc080080e7c7020088677c807fefd8b8c81fff77ea880800000000020002532d807ff73aba181ffe4e858c0801643dff01fff249a840801072491820013b7e8c07fff0f1a702002a82c90080043d18101ffa1360ac07fe9979298200247c1f6080000000001fff6347b807ffcc3b454200117b4b207ffc926a10200121630607ffd6b13002000b5e89107fffaf488c1fff90eefc08005c63a3c20031a363a07ff4a9e788200009b9d008000000000200083bd0407ff8a098c81ffe6c1fb4080107249181fff5ac4c00800dd26f44200194483b07ffd0b2f882002cca55c080012834441ff8351cfc07ff34a14f02002001870080000000002000c512dc07ff491f77820003480ee08004edfa302000b5e891080065120ec2002c74d6107ffbb8e1902001ed11ea080043764041ffab93a0607ff059100c2001c13294080000000001fffc6e2dc08000bfcac4200063873c07fff0f1a701fffebd22307ffd0b2f881ffeee386408004407d0c1ffec1d128080022718302004a4f75e07ffba20fd81fff9445ff080000000002000e2473007ffa0677781ffe89b9dc0800aa0b2401fff90eefc0800b3295702001ed11ea07ffb0744a02002f11e2807ffe1350781ff656d94c07ffcfc97482001b86eea080000000001ffefe780807ff491963c2002039f1c080043d18102001718e8f0800128344420010dd901080022718301fff84d41e0800e83d2042006c820c207fdc03ea902000d92f4e080000000001ffb062f7808001f43bf820088677c807fe84d82b020031a363a07fe0d473f01ffab93a060801293dd781ff656d94c0801b2083082029bef31c07fd51afe581ffb691c0c08000000000200128003408024dfce6c1ffbf62e3207fe99792981ffd2a79e207ff34a14f01ffc16440307ffba20fd81fff3f25d207fdc03ea901ff546bf9608063db87e81ffc1f5379080000000002000c1d11807ff6db37dc1fff77ea88080091f07d8200009b9d0080080061c02001c1329407ffe5117fc2001b86eea0800364bd381ffb691c0c07ff07d4de42001b5fa560
def maskA : Nat := 0x57dcbef
def blocksA : List Blk := [blkA000, blkA010, blkA020, blkA022, blkA121, blkA222]
def tabA : Tables := ⟨rowTabA, colTabA, valTabA, oneIdxA, oneValA, 14⟩
theorem blkA000_ok : blkOk tabA 49 blkA000 = true := by decide +kernel
theorem blkA010_ok : blkOk tabA 49 blkA010 = true := by decide +kernel
theorem blkA020_ok : blkOk tabA 49 blkA020 = true := by decide +kernel
theorem blkA022_ok : blkOk tabA 49 blkA022 = true := by decide +kernel
theorem blkA121_ok : blkOk tabA 49 blkA121 = true := by decide +kernel
theorem blkA222_ok : blkOk tabA 49 blkA222 = true := by decide +kernel
theorem oneA_ok : oneOk tabA oneA = true := by decide +kernel
theorem restA_ok : restOk tabA blocksA = true := by decide +kernel
theorem blocksA_ok : ∀ B, B ∈ blocksA → blkOk tabA 49 B = true := by
  intro B hB
  simp only [blocksA, List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with h | h | h | h | h | h <;> rw [h]
  · exact blkA000_ok
  · exact blkA010_ok
  · exact blkA020_ok
  · exact blkA022_ok
  · exact blkA121_ok
  · exact blkA222_ok
/-- The combined row of Theorem A is nonpositive after symmetrization. -/
def bodyA (c01 c02 c03 c04 c12 c13 c14 c23 c24 c34 : Nat) : Bool :=
  Nat.ble (ev (fun C => Sym (hrow tabA C)) c01 c02 c03 c04 c12 c13 c14 c23 c24 c34) (Nat.mul 240 OFF)
/-- Completeness and sign check in one: all admissible colourings of five points. -/
theorem enumA_ok : enum maskA (sortedLeaf bodyA) = true := by decide +kernel

/-! ## Certificate data for Theorem B -/

def blkB000 : Blk := ⟨0, 2, 21, 0x1,
   [(0x1, 15, 0x40007ea513b662bc4ed7493315dd24d4a189dae925d248bd898aee926a50ba4917b152845ec5f1d),
    (0x1, 18, 0x200007481228fe7305a08f984a11d14596241ea6a823e612847f691f1577451658907a9a9fda47c55d9bf3c5c0e0000),
    (0x1, 16, 0x80009eea3935840d87137886b00d46959ccd871378865ae127e1b00d46959ccd5ae127e1d4fd80008000),
    (0x1, 18, 0x2000075cddf425734962e2097011d6a181541f19f83151fc0b81c29d25677069ef4867b2e50fac21520000800020000),
    (0x1, 17, 0x100007c9f33eedcc2f45a4929fc78e1dfecfea37743beb59b35f18c96c51a8091d4bde03b80004000200010000),
    (0x1, 16, 0x80008fe9858c9a014aac54817d239011984a869f5be96b311cb89a1a58a8cd9880008000800080008000),
    (0x1, 17, 0x100007e1f48e7e2cfce96680393ebaa2af908c0735cb1ee1b096fb52660cef79e0001000080004000200010000),
    (0x1, 16, 0x8000927a63ce880163ce65e0880165e0965580928614861429c8eb4c8000800080008000800080008000),
    (0x1, 17, 0x100006b21bb4e596cced39764ab2d99d92a9dbf9ed9d7742bba1df498000400020001000080004000200010000),
    (0x1, 17, 0x100007e17b40add7c4fcea80efb94a53f2af3049c4d44843a5c500008000400020001000080004000200010000),
    (0x1, 17, 0x100007e3fc0411cd94d0414f88bb87a1456f41599f97486e000100008000400020001000080004000200010000),
    (0x1, 17, 0x1000077a5ba471f4dae91c76ba3e9b5dae8f255dbdbc0002000100008000400020001000080004000200010000),
    (0x1, 16, 0x8000796a7d1a7f207d1a59117f205911c26d800080008000800080008000800080008000800080008000),
    (0x1, 17, 0x100007c74c4d2e1f9af09b65b433bf36f750000800040002000100008000400020001000080004000200010000),
    (0x1, 16, 0x80007f0e65d3755d72968378dd9a80008000800080008000800080008000800080008000800080008000),
    (0x1, 17, 0x100007b3fbd8dda3870fced800c000200010000800040002000100008000400020001000080004000200010000),
    (0x1, 17, 0x1000074a0b8ed5e235ac2480004000200010000800040002000100008000400020001000080004000200010000),
    (0x1, 16, 0x80007b756ab0dbe180008000800080008000800080008000800080008000800080008000800080008000),
    (0x1, 17, 0x100007208e9c0a0001000080004000200010000800040002000100008000400020001000080004000200010000),
    (0x1, 15, 0x4000ed2f00020004000800100020004000800100020004000800100020004000800100020004000)],
   [(5609472, 0x4220aa82a1), (1554432, 0x8821008411), (3830784, 0x46920842a1), (10659840, 0x8822008821)]⟩
def blkB010 : Blk := ⟨3, 884, 17, 0x1,
   [(0x1, 16, 0x800071087e8d76b298009c30924f6a0c88d37e8d6a0c76b27bba9c3084eb88d3c2d1),
    (0x1, 17, 0x1000085a62e259a1f12f699a50c4405e074cab5822834a127b1cff0087d9477c381670000),
    (0x1, 18, 0x2000073411ef41745968fbeaba42163970d6217607a03dc62b71c519eb7ac84f3b0e800020000),
    (0x1, 18, 0x200008340164c27e6766a717e72e08c36a66214a27c28e3d417ad7204ead29520000800020000),
    (0x1, 15, 0x40007644ea422e4bac1afb93791640621146be9005b997890800100020004000),
    (0x1, 17, 0x100008f60a4a2137c51e6176b0bdc81dd7cf01d863642587d529000080004000200010000),
    (0x1, 18, 0x200007d795955c7d209dbf566d45f27247d4def61a82170109800020000800020000800020000),
    (0x1, 17, 0x1000066e0cf02132566a473507c491dfb10d9a4f2e1c00020001000080004000200010000),
    (0x1, 17, 0x100008682bf6b6359702726cd5c4d098ea3adab8000400020001000080004000200010000),
    (0x1, 16, 0x80006cca89284b186c124fa14fd5e5a8800080008000800080008000800080008000),
    (0x1, 16, 0x800060e28e0751bf7ce699d2c1508000800080008000800080008000800080008000),
    (0x1, 18, 0x200007c7d1e4b968f8a1fc9c20a20000800020000800020000800020000800020000800020000),
    (0x1, 17, 0x1000072f02bf0de9cb9df4800040002000100008000400020001000080004000200010000),
    (0x1, 17, 0x10000876f3280330050000800040002000100008000400020001000080004000200010000),
    (0x1, 16, 0x800051e1f43680008000800080008000800080008000800080008000800080008000),
    (0x1, 15, 0x4000f18100020004000800100020004000800100020004000800100020004000)],
   [(1783808, 0x4210a4a9), (1503232, 0x8410a909), (1880064, 0xa8180209), (977920, 0x86a104a4), (999424, 0x2008a201)]⟩
def blkB012 : Blk := ⟨21, 1462, 18, 0x1,
   [(0x1, 17, 0x200011c845dcac2f426218e0f890982df01e41cff158a5f49c69d5231c096a92afbc9f079eef7),
    (0x1, 17, 0x20000d1be57df2665182568529716f49a2d4475b1cd71d865e5ead2efbfe978641dff91d10000),
    (0x1, 18, 0x80001bd186a5757b32a931ed7eb8cd6da60489c6a0ceec80fdf4aa645ed74fbad7af76b4800020000),
    (0x1, 19, 0x200003fe8f703f4f8f0e42374b46780fcf040be00d83d7988508508eb9eac03dc15c5fcb00002000040000),
    (0x1, 18, 0x80002501a864d68e14598a8dfaf7994a25797544e0198269225a108a3aace7a800020000800020000),
    (0x1, 18, 0x800023266807ea44f862fbdc1fb746d23d5371c51ffe43b8e62cadb35ee0000800020000800020000),
    (0x1, 17, 0x20000c63d6008a5e0162041ac482049e4cd7b2fcb60d7a6fefd60001000080004000200010000),
    (0x1, 18, 0x80001adef714c16850925aa1d348df99555e876967f4de33de0000800020000800020000800020000),
    (0x1, 17, 0x20000aef5c25aadf405b54080b76dbcf9657961c87a8000400020001000080004000200010000),
    (0x1, 17, 0x2000129a46a9755f1623d6a2b2aa710693b8a3900008000400020001000080004000200010000),
    (0x1, 18, 0x80001dad27e8cdad8e845c238bd617932c45800020000800020000800020000800020000800020000),
    (0x1, 16, 0x80007809627e7979999174aef25180008000800080008000800080008000800080008000),
    (0x1, 17, 0x20000f4d26321b49fa5025fd50800040002000100008000400020001000080004000200010000),
    (0x1, 17, 0x2000106cb60dac32eb10210000800040002000100008000400020001000080004000200010000),
    (0x1, 16, 0x8000956f3911d02d80008000800080008000800080008000800080008000800080008000),
    (0x1, 16, 0x80004d04cf1d800080008000800080008000800080008000800080008000800080008000),
    (0x1, 15, 0x200074fc800100020004000800100020004000800100020004000800100020004000)],
   []⟩
def blkB020 : Blk := ⟨6, 2110, 23, 0x1,
   [(0x1, 17, 0x40001d37d8a6844fe3fb7e06dcac32ccf23323b14d0de2dc3d9e67914c9b3b0444fe61ecdffc7036eacf23323a76097e16),
    (0x1, 18, 0x2000087335f35a936b5ba5c6ca65e5fba257622178051e1c187d3ddabee882897bf06c4ca955c81b55eeb07a0299a99e18be0000),
    (0x1, 17, 0x400026e72772f94d341ffdc0b928ea31dcb5ae9de54bd518072c0bf9ac82ff7298fa18e9a596f0cf544abe8b7200010000),
    (0x1, 18, 0x200006bfedffe86bd12ab8fada45e22b7c77dcbf989031c21a85e62139677bb1e0cc6a1a5f2d9590a2c743e4cb20000800020000),
    (0x1, 18, 0x2000083625359d921425f357d0462f8a6175632a882e39b7f0687fde0cd6d7c5a23c779cd36e2802171815800020000800020000),
    (0x1, 16, 0x800065f6bfb65ec8908e7f628674895680e7c08950675f9f83f6241e6fa85a8d6327caac80008000800080008000),
    (0x1, 18, 0x200007d582453a7d1fdd31f7250ddbcca41fdfd3b8d32e0fce83839eb188a995efbb68db30ee5800020000800020000800020000),
    (0x1, 17, 0x400026e24ac866be43c81e68e919626f3140ce8e5dcdd405d03a2cf1becb42fdd90ec00020001000080004000200010000),
    (0x1, 18, 0x2000086e59dc0275b91c1a073daddcb770345a3098658e1661a657289c6878475a6f800020000800020000800020000800020000),
    (0x1, 17, 0x4000194ff0fa16c062fc452d80c506900a33a670b077b62cdd6e6d5f3c4b00008000400020001000080004000200010000),
    (0x1, 18, 0x200007b84df34d71d45c0c16a8c1d9c26e1a5d117a20525350ae34b1500800020000800020000800020000800020000800020000),
    (0x1, 17, 0x400022e6ae8b67265361b934d6fe416f55bcbee9676d22ffe8340002000100008000400020001000080004000200010000),
    (0x1, 17, 0x40001d16301a488e924c11d8d0f19db4bdb9b8a0107d31d800040002000100008000400020001000080004000200010000),
    (0x1, 17, 0x40001bb8af2817141430cd515afe6e8b173c233ce6b0000800040002000100008000400020001000080004000200010000),
    (0x1, 16, 0x80008510770174ae80546feb7a6e7581f7b180008000800080008000800080008000800080008000800080008000),
    (0x1, 17, 0x40001cd674ed5567748d364eb6dd6de2924000200010000800040002000100008000400020001000080004000200010000),
    (0x1, 15, 0x10000f9dc37f506d2f29ccb5dff800100020004000800100020004000800100020004000800100020004000),
    (0x1, 17, 0x40001e1390f8359bac4d836291000080004000200010000800040002000100008000400020001000080004000200010000),
    (0x1, 16, 0x80004e8ba01666dfe727800080008000800080008000800080008000800080008000800080008000800080008000),
    (0x1, 16, 0x800086fc2b0cf7aa8000800080008000800080008000800080008000800080008000800080008000800080008000),
    (0x1, 17, 0x40001ca9bb24f8000400020001000080004000200010000800040002000100008000400020001000080004000200010000),
    (0x1, 15, 0x100031bc4000800100020004000800100020004000800100020004000800100020004000800100020004000)],
   [(46502912, 0x88220008821), (105858048, 0x88210008811)]⟩
def blkB022 : Blk := ⟨24, 3168, 25, 0x1,
   [(0x1, 17, 0x100006f1b4502e0c25140b686341849a18ce0d7cbbfc69f6a3d51a7d5593547a9564d1f2c63f3444a5d7cd11298949baf9a25279744),
    (0x1, 18, 0x20000743fe4b4278ee1fa2f8ad2da6ecad4adf6afa0066241a8fc72304771dce5d0b71001a58b65fb6b98a75a42417a930b590f5e36960000),
    (0x1, 17, 0x100008bae4974e613ebc9671173ae6dd44707576a309a149737f6869a686b8bb17e34fc9886523930d9764dc6567e2e990200010000),
    (0x1, 18, 0x2000076f95efef6c0a24605ab725f1f181865f92e9939617949297e289375c7a2ae0726a1b47e6acc21b5763e82ad31e0d2a0000800020000),
    (0x1, 18, 0x200007fbf136de7092ac0bea5bda35375ef5602f586975c8167866a38078fdea3ed261279e8327b52d14827c73f5376800020000800020000),
    (0x1, 17, 0x100008e4aaf325e5c51fa979df495d1c3070a2669a2cc4f191cc930e6ba3ae55e470cea4980b3340eb2d3f000080004000200010000),
    (0x1, 17, 0x1000082045143622789ebd6b7eb7f7698f909689a9d4358e5748e55c49304172db8fac1e069ae7bc120001000080004000200010000),
    (0x1, 16, 0x8000cc8f18608f84186038888f843888570149f637e3b0ad37e3616cb0ad616cae07fece8000800080008000800080008000),
    (0x1, 18, 0x20000769060bc07a7660bc07bb39e9d97bb39b775904de28909239228908c1d648e48c1d7399f800020000800020000800020000800020000),
    (0x1, 18, 0x20000761ea27a07259217687af7de9bca4ad5f1db7b9b6e5fb83a2d684373585e537cf8020000800020000800020000800020000800020000),
    (0x1, 18, 0x200007a7a1e3e77c715ebaf71319dadb72661e9d5998621f06a631a2c6082dfb1c7a800020000800020000800020000800020000800020000),
    (0x1, 18, 0x200007497e1f25784962cb0a4e7dc66b8150df03179e718a2c7866acf00ce6f20000800020000800020000800020000800020000800020000),
    (0x1, 17, 0x100006ddb5126211f0db7e8f26b410e6630f5d59335adb6a2977d37e800040002000100008000400020001000080004000200010000),
    (0x1, 17, 0x100007bfd3cad9bbc4ee7872f942c8da362f5119a85c6dd3dc690000800040002000100008000400020001000080004000200010000),
    (0x1, 17, 0x10000663e3d50da1333d12a399be8b66f78f2a99876f133200010000800040002000100008000400020001000080004000200010000),
    (0x1, 17, 0x1000070b1c2a1e03fd0a87695c407f9a570eecfdc6bc000200010000800040002000100008000400020001000080004000200010000),
    (0x1, 16, 0x80007aae865d8654865d5c0786545c07c35e8000800080008000800080008000800080008000800080008000800080008000),
    (0x1, 17, 0x1000079cc4fc3e2b1ed6dc6163b334776e9000080004000200010000800040002000100008000400020001000080004000200010000),
    (0x1, 15, 0x400071942c8d558ee35a7d5b6520004000800100020004000800100020004000800100020004000800100020004000),
    (0x1, 17, 0x1000077a5bc069a6d32f9cd806c00020001000080004000200010000800040002000100008000400020001000080004000200010000),
    (0x1, 16, 0x80006eb264257290fa3780008000800080008000800080008000800080008000800080008000800080008000800080008000),
    (0x1, 15, 0x40006437401740ec000800100020004000800100020004000800100020004000800100020004000800100020004000),
    (0x1, 16, 0x800066ebf1e88000800080008000800080008000800080008000800080008000800080008000800080008000800080008000),
    (0x1, 14, 0x2000db2600080020008002000800200080020008002000800200080020008002000800200080020008002000)],
   [(27864064, 0x8a2100008020), (87566336, 0x882100008820), (50556928, 0x2289aaaa2289), (3730432, 0x2489aaaa2899), (5331968, 0xa8090000a809)]⟩
def blkB121 : Blk := ⟨16, 4418, 15, 0x1,
   [(0x1, 15, 0x100021283c18782703fd8e33a877830f626653bc13994ed1a1d43f4ae),
    (0x1, 18, 0x20000a6e58ed0bae5725b508745e97b33cfc975bb49596be14450f5e98fb011e0000),
    (0x1, 16, 0x80006a58a8d5734c6ccc7d937437aad7953f6f7474ab6a78cd4580008000),
    (0x1, 17, 0x40001db69210f6f86bb7cdcc38d85092edc61963d26cc74d228c000200010000),
    (0x1, 16, 0x8000b8062264b73794f97b03af1726a9592a43f0e23e8000800080008000),
    (0x1, 17, 0x40001ed2b0dee67ea3c3d1cf4cd04d8e3ac494b5cf5000080004000200010000),
    (0x1, 16, 0x80005b7dc1f2617f544b8036645fcd4ebd28800080008000800080008000),
    (0x1, 16, 0x8000635c8fac52b77e908fd45f93cd018000800080008000800080008000),
    (0x1, 16, 0x800083fc77c77cea7d717c53cd0c80008000800080008000800080008000),
    (0x1, 15, 0x10001f764c5e7daae98f9dc4000800100020004000800100020004000),
    (0x1, 14, 0x200058997e01b7f3b480020008002000800200080020008002000),
    (0x1, 15, 0x100022d02c3cfe0100020004000800100020004000800100020004000),
    (0x1, 15, 0x100016c5f8d0800100020004000800100020004000800100020004000),
    (0x1, 13, 0x4003027000800400200100080040020010008004002001000)],
   [(112502784, 0x8290004)]⟩
def blkB122 : Blk := ⟨25, 4868, 19, 0x1,
   [(0x1, 19, 0x1000021fc5c790d8e4491e436391245b90723387474e14269d1d38509af1205f608c85698b3eb215a62cfac9d14),
    (0x1, 17, 0x400022ab11bd87cd4cd1962bd101726ab613cda7218552481e44beea8714dd279511ba82b33990000),
    (0x1, 17, 0x4000220151c239b10bffda26bd37ee7554a7870d7c48e99b88caeff93c89246a761477dd600010000),
    (0x1, 17, 0x4000224dd32c89011c3899eb5908ac6e569c92dbf066844a50ac6c9e4c70f7e8c949c000200010000),
    (0x1, 17, 0x400021f52fc55846148b5e6faf304074f72309b27849fc129b4b26956397daa780004000200010000),
    (0x1, 16, 0x8000948385488eed85488eed763887560fcea9800fcea980a31ce57c80008000800080008000),
    (0x1, 17, 0x400020919104b76f24412ddbc8c8ff6faa35915f364d6457cd971a420001000080004000200010000),
    (0x1, 17, 0x400020237131eab27354d53f78fa868e574a074bb44ebdbfbf4c00020001000080004000200010000),
    (0x1, 17, 0x40001d38ab8165e58b0e99aa36d34ab41a71a663ce1db458000400020001000080004000200010000),
    (0x1, 17, 0x400020c38e33d6ae43f7f24c80fb36974039e1771b500008000400020001000080004000200010000),
    (0x1, 16, 0x80007b728551910061c25988776592ebd2ac8000800080008000800080008000800080008000),
    (0x1, 16, 0x8000788871669bf771669bf77eb0e51c80008000800080008000800080008000800080008000),
    (0x1, 16, 0x80007bf6839f75a2839f75a2c335800080008000800080008000800080008000800080008000),
    (0x1, 16, 0x800080187d5269247db9d93e8000800080008000800080008000800080008000800080008000),
    (0x1, 15, 0x10001d45925a76bbfb620004000800100020004000800100020004000800100020004000),
    (0x1, 16, 0x80007fd37a79d623800080008000800080008000800080008000800080008000800080008000),
    (0x1, 15, 0x10001912ead0800100020004000800100020004000800100020004000800100020004000),
    (0x1, 13, 0x40033c90008004002001000800400200100080040020010008004002001000)],
   []⟩
def blkB222 : Blk := ⟨26, 5590, 28, 0x1,
   [(0x1, 17, 0x800046b9d9ce5169867394d025bbdb16986ef6cdd399ce534096ef6cd024c7e50ca86ef6c32a1483716986ef6cdd39bbdb0ca8520dcdd394837270d),
    (0x1, 17, 0x800038cea6342da349bd531c1685b0e12ea2d1b137a6f54c705a16c3236f4138eb7b9a843090abbece12ea2d1b137a6a10c242aefb291e37d9b0000),
    (0x1, 16, 0x80008f955d0b8500660a9e1b714e923e66ee9e20660a9e1b714ea1e6247b8d995e48808151b6923e66ee9e205e48808151b6b9f480008000),
    (0x1, 17, 0x80003cc36366cf2d989863988e4f54ea3c8fd5b935a3488e85589e6b98a28deec62b937842fea573ef2948792af84e5490daa8cfbdc000200010000),
    (0x1, 16, 0x80007a468f4d82238fd97cf26fd883056ecd6ea27fe8732383dd73659871706482c170fb9e81676c83b27c2483a2f4018000800080008000),
    (0x1, 17, 0x80003f6ee0beefab5823bbf5add5dcff3e8c6f3d0c603e2fbe48fd3bed461796e6b37a23bd15e3e8eedf77348be6531011000080004000200010000),
    (0x1, 15, 0x80012321958cb14558b463d6a23f0f831d3ca58c6d44f5f234230532c06a7456e69d57d479757e1d8860004000800100020004000),
    (0x1, 17, 0x80003fa0205c4fe4b826dbfd92292afbc876c8bcf16008efce37cc8bf6da0d48ee2b8dc738f3e4658eb10c21dc00020001000080004000200010000),
    (0x1, 15, 0x80011175b33c2426ccf04bd4834242520d0035db449b37f4b26cd4fcc5ea7f4b17a961be22b800100020004000800100020004000),
    (0x1, 17, 0x80003e5621b94f83c86e53c5220e68f83c839a324521472f2d28f1ebcb4a4bf8de888f1eb7a2317a900008000400020001000080004000200010000),
    (0x1, 16, 0x80007ca48b39858a7c5178fb7c4169f47a737eb08a1181c46a1377ff89cb75b78050ef298000800080008000800080008000800080008000),
    (0x1, 17, 0x80003fd52063afc527fdd3fe56268ef13372e8becea00ff00737674bf9120552ed4cc111c0002000100008000400020001000080004000200010000),
    (0x1, 16, 0x80007c257dd6696d8b0b781d7d4b8107772b7db88b4b78177afb80c08b5ced17800080008000800080008000800080008000800080008000),
    (0x1, 16, 0x80006c7ca1927580a19f5d21816875d1837d69bea5b1603386b8603be4048000800080008000800080008000800080008000800080008000),
    (0x1, 14, 0x8001fe136898d88d09e0e920225f8571f2d8c89d7788c7eee8002000800200080020008002000800200080020008002000),
    (0x1, 16, 0x80007f81809370ea81257fd9670f76b88e587b3f80bf7ffdfe8e800080008000800080008000800080008000800080008000800080008000),
    (0x1, 14, 0x8001fe186f61f93755de4861594b9429f328d8fed280020008002000800200080020008002000800200080020008002000),
    (0x1, 14, 0x8001ca87939e867938cbea6ade86a6adceff10200080020008002000800200080020008002000800200080020008002000),
    (0x1, 15, 0x8000f80e248c2868922ffe965c42865971bb920004000800100020004000800100020004000800100020004000800100020004000),
    (0x1, 16, 0x80007f8180c58196815c801170856da9f8238000800080008000800080008000800080008000800080008000800080008000800080008000),
    (0x1, 14, 0x8001f77852de6a7d4a1c973a3e3a8002000800200080020008002000800200080020008002000800200080020008002000),
    (0x1, 16, 0x80007f6c81816daa80f0801ff719800080008000800080008000800080008000800080008000800080008000800080008000800080008000),
    (0x1, 14, 0x8001cf285ca279866775580020008002000800200080020008002000800200080020008002000800200080020008002000),
    (0x1, 14, 0x8001b6b7ed619cd6ba00080020008002000800200080020008002000800200080020008002000800200080020008002000),
    (0x1, 14, 0x8001fe87d53e00800200080020008002000800200080020008002000800200080020008002000800200080020008002000),
    (0x1, 14, 0x8001b61d69a000800200080020008002000800200080020008002000800200080020008002000800200080020008002000),
    (0x1, 10, 0x803d580200802008020080200802008020080200802008020080200802008020080200)],
   [(42688512, 0x22020000011010), (2950144, 0x22020000020000), (509952, 0x8a9aaaaa9aaa9)]⟩
def oneB : Blk := ⟨0, 0, 16, 0x1,
   [(0x1, 16, 0x8000904d6c035b3e84c089365e229bed99cc5d5a5e108e1986223685785d98af),
    (0x1, 16, 0x80008816871150c67c398a064be49abc8ef1789770f780ed59f52d7af8fe8000),
    (0x1, 17, 0x80003db5623ab0a7f7991bf76e08d8f50c7570cc63a244ed38f7ae3e333600010000),
    (0x1, 15, 0x80010a7ea950a61a0c4e5fc0d35f2a68526c5de8eb118a96900020004000),
    (0x1, 16, 0x800072037e25c5626bea790bc38c562d7b299cda987d97d08000800080008000),
    (0x1, 16, 0x8000576ac8dab13190584374914759a17dba69daf34280008000800080008000),
    (0x1, 16, 0x80007c0b839d8a696fbc7d8c8b3a79785483d57f800080008000800080008000),
    (0x1, 15, 0x8000f511fd1516a60f2df6ac272f14e4c700020004000800100020004000),
    (0x1, 16, 0x80007e109d4346d77f6e79720dc6c0c380008000800080008000800080008000),
    (0x1, 15, 0x8000fdc4ff56d1b774ee23346a4000800100020004000800100020004000),
    (0x1, 14, 0x8001a3f9302d126857c3f80020008002000800200080020008002000),
    (0x1, 13, 0x8002f4eff4ec6d5fc00200100080040020010008004002001000),
    (0x1, 15, 0x8000c55e740e03b800100020004000800100020004000800100020004000),
    (0x1, 14, 0x8001371e63a000800200080020008002000800200080020008002000),
    (0x1, 10, 0x803b480200802008020080200802008020080200)], []⟩
def rowTabB : Nat := 0x1b86158a10de0000000007f6000000000000000012c80000000000000000000000000000000000000c040000000005720000000003201b4e156410ac0000000007d2000000000000000012aa0000000000000000000000000000000000000bd60000000005500000000002f61b16153e107a0000000007ae0000000000000000128c0000000000000000000000000000000000000ba800000000052e0000000002cc1ade1518104800000000078a0000000000000000126e0000000000000000000000000000000000000b7a00000000050c0000000002a21aa615b0111000000000081a000000000000000012e60000000000000000000000000000000000000c3200000000059400000000034a1a6e15b01016000000000766000000000000000012e60000000000000000000000000000000000000b4c0000000004ea0000000002781a3614f20fe4000000000742000000000000000012500000000000000000000000000000000000000b1e0000000004c800000000024e19fe15b00fb200000000071e000000000000000012e60000000000000000000000000000000000000af00000000004a600000000022419c614cc0f800000000006fa000000000000000012320000000000000000000000000000000000000ac20000000004840000000001fa198e14a60f4e0000000006d6000000000000000012140000000000000000000000000000000000000a940000000004620000000001d0195614800f1c00000000081a000000000000000011f60000000000000000000000000000000000000a6600000000059400000000034a191e145a0eea00000000081a000000000000000011d80000000000000000000000000000000000000a380000000005940000000001a618e614340eb80000000006b2000000000000000012e60000000000000000000000000000000000000c3200000000059400000000034a18ae15b0111000000000081a000000000000000012e60000000000000000000000000000000000000c3200000000059400000000034a187615b00e8600000000081a000000000000000012e60000000000000000000000000000000000000c3200000000059400000000034a183e140e0e5400000000068e000000000000000012e60000000000000000000000000000000000000a0a00000000044000000000017c180615b00e2200000000081a000000000000000012e600000000000000000000000000000000000009dc00000000059400000000034a17ce13e80df000000000081a000000000000000012e600000000000000000000000000000000000009ae000000000594000000000152179613c20dbe00000000066a000000000000000011ba000000000000000000000000000000000000098000000000041e000000000128175e139c0d8c00000000081a0000000000000000119c00000000000000000000000000000000000009520000000005940000000000fe172613760d5a0000000006460000000000000000117e00000000000000000000000000000000000009240000000003fc0000000000d416ee13500d28000000000622000000000000000012e600000000000000000000000000000000000008f60000000003da0000000000aa16b615b0111000000000081a000000000000000012e60000000000000000000000000000000000000c3200000000059400000000034a167e15b00cf60000000005fe000000000000000012e600000000000000000000000000000000000008c80000000003b80000000000801646132a0cc40000000005da00000000000000001160000000000000000000000000000000000000089a000000000396000000000056160e15b00c9200000000081a000000000000000012e6000000000000000000000000000000000000086c00000000059400000000002c15d613040c600000000005b600000000000000001142000000000000000000000000000000000000083e000000000374000000000002
def colTabB : Nat := 0x1a8dc0080000034000000000015001e004f30b000f0000060000000000028003800961f5001c00000b000000000004c0068011bba80034000014000000000009000c00216960008800003800000000001600200052b29800c0000070000000000022002c007d1b200160000090000000000040005000e9ca2002800001c0000000000078009001b2640004800002000000000000e001000322b78008000003800000000001a001c005c14e0022000006000000000003000800147a5a004400000a00000000000580100014e430003800003800000000001600200051b2c0011000007000000000002c004000a324b002200000e0000000000058008001459d4001800001c00000000000500060012a92400880000380000000000090020005126400110000070000000000010004000420a7000a000004000000000001c0028007390c00440000060000000000030010000c6194002000000800000000000500080014a2200030000070000000000008000c0021258002200000e000000000005800800141c86000800001c0000000000018002000620880008000004000000000002000200083208011000007000000000000200400008000000000000000000000000000000000
def valTabB : Nat := 0x803f43f4001ffe9fea0007ffb4230001ffe9fea000803e816c001ffe9fea0007ffb4230001ffe9fea000803e816c001ffe9fea000803e816c001ffe9fea000803e816c001ffe9fea0007ffae0ec001ffe9fea000803e816c001ffe9fea000803e816c001ffe9fea000803e816c001ffe9fea000803e816c001ffe9fea000803e816c001ffe9fea000803e816c001ffe9fea000803e816c001ffe9fea000803e816c001ffe9fea000803e816c001ffe9fea000803e816c001ffe9fea000803e816c001ffe9fea000801aaf1c001ffe9fea000803e816c001ffe9fea000801eb33c001ffe9fea000803e816c001ffe9fea000803e816c001ffe9fea000803e816c001ffe9fea000801eb33c001ffe9fea000803e816c001ffe9fea000803ee2b0001ffe9fea0007ffb4230001ffe9fea0008041d357dadfff43c2f6b7ff5cdc9cf5ffd737273d80419755341fff34c24d07ff5cdc12c9ffd73704b27fff3cc624dfffcf318937ff6be6293dffdaf98a4f804136112f9fff34c24be7ff6be5bae1ffdaf96eb87fff67bce39fffd9ef38e7ff5cdc3dc9ffd7370f727fff3cc673dfffcf319cf7ff6be5d971ffdaf9765c7fff3cc48c5fffcf312317feca3d9701ffb28f65c07ffc65a5571fff196955c7ff6be5ae8dffdaf96ba37ffc65a5201fff19694807ff2b9289a1ffcae4a268802167e02e9fff34c20ba7ff6be62f1dffdaf98bc7801f35efc05fffd9eff017ff6be6717dffdaf99c5f7ffc65b0dbdfff196c36f7ff2b91c519ffcae47146801f35f9659fffd9f25967ff2b91cf3dffcae473cf7ffbe78faedffee192ebb803e816c001ffe9fea0007ff5cdc9cf5ffd737273d8048c375c5e000ffca7177ff6a01795dffda805e5780478d348a2000b23a2288036aa1b49dffc7973d278045fe74f0a0004e8a3c27ff65cac0a5ffd7eda029804616846f6000548e1bd803624efe69ffc5828f9a80478d34962000b23a2588036aa1a865ffc7973a198045fe80d2a0004e8d34a8035d595c15ffc44527058058d959d260050543749803a50a7391ffd6316ce480469b308ee00075b923b803c6273f55ffde789fd5804e1597a060025452e8180162ad8085ffd7ed902180461676e32000548ab8c801656c28b5ffc5829a2d80469b1c53200075b414c803c6267669ffde786d9a804e15a2602002545598080165e7f6c1ffc5a18db0804cf5b67ce0020c5a9f3803cfee6729ffe26f79ca7ffb4230001ffe9fea00080419755341fff34c24d07ff6a01795dffda805e578043b96faedfffbd48ebb7ff5fb62841ffd7ed8a107fff2096d31fffc825b4c7ff48340d9dffd20d03678041046b71dfff2858dc77ff68fc83c1ffda3f20f07fff8193ff1fffe064ffc7ff5fb64939ffd7ed924e7fff2094899fffc8252267ff483454bdffd20d152f7ffe89aa2f9fffa26a8be7fed9943a9dffb6650ea77ffa59b6521ffe966d9487ff662caa01ffd98b2a807ffdc7e9795fff71fa5e57ff2ba7cf9dffcae9f3e780213642815fff285aa057ff68fad855ffda3eb615801f4fc2e9dfffe064ba77ff662da0b9ffd98b682e7ffdc7f22cdfff71fc8b37ff2ba7dd0dffcae9f743801f2f91ac1fffd8586b07ff16dad6b1ffc5b6b5ac7ffbbd7f6e1ffed70edb8803e816c001ffe9fea0007ff5cdc12c9ffd73704b280478d348a2000b23a2287ff5fb62841ffd7ed8a108048c373ca2000ffc9f288036aa18899ffc79732268046168ea7e0005490a9f7ff701517d5ffda8035f58045fe7d4ce0004e8c533803624e628dffc58268a380478d3a822000b23ba088035d59afbdffc4453bef80469b32d0e00075b9b438036aa15c3dffc797270f8058d964d960050546365803c6267189ffde786c628045fe759620004e8a658803a50ba685ffd631b9a1804e15a56ee00254565bb80162acf495ffd7ed6d2580469b3990a00075bb64280165e87405ffc5a1ad018046167a452000548b914803c6275d9dffde78a767804cf5cb50a0020c5fd42801656bbfd1ffc5827ff4804e15974a20025452d28803cfee6729ffe26f79ca803e816c001ffe9fea0007fff3cc624dfffcf318938036aa1b49dffc7973d277fff2096d31fffc825b4c8036aa18899ffc7973226804959a3e420012555f908037d3d2d5dffcc3e1b577fff81d9b3dfffc8256cf8037d3d8c69ffcc3e331a8048ec5d12a0010a0444a8035d59aab5ffc4453aad80483c4e91a000de00a46803805dc031ffcd06400c80483c4eb62000de00ad88024c1a797dff7ff56e5f8042c3c68a1fff7fdea28803805db30dffcd063cc38042c3bbcb1fff7fdbf2c80305217379ffae372cde801eb92cb5dfffa26e2d780382b7aaa1ffcd9cbaa88029114318200106c9c6080382b819a5ffcd9cd6698043f4c82ddfffcc1f0b7802ffa78b11ffacd8b2c48029114334a00106c9cd2802ffa897d1ffacd8f5f48040deb0dd5fff1eea375803e816c001ffe9fea0007ff6be6293dffdaf98a4f8045fe74f0a0004e8a3c27ff48340d9dffd20d03678046168ea7e0005490a9f8037d3d2d5dffcc3e1b57805815f47ea004d46a1fa7ff6f1042f1ffda3f00bc804450eb6f5fffe327dbd8036c6c5c65ffc809e71980469b2c24a00075b8092803805d44e5ffcd0621398042173d405fff54bc50180382b7c449ffcd9cc11280545f9c222003e6d4088803a7fdff65ffd6ee4fd98049617fab2001274ceac803a85b0a41ffd7059290804c3478746001dc0b1d180169239391ffd98b14e480496198072001275301c8015f9fce81ffc40f83a080432054025fff9702009803787abbb9ffcb0d7eee804f4c67ec6002a206fb18016d02ab39ffc7683ace804ec738bde00280bb2f7803d9608025ffe4cc00097ffae0ec001ffe9fea000804136112f9fff34c24be7ff65cac0a5ffd7eda0298041046b71dfff2858dc77ff701517d5ffda8035f57fff81d9b3dfffc8256cf7ff6f1042f1ffda3f00bc804358263b1fffbd478ec7ff4e486235ffd20d088d7fffe2d2411fffe0639047ff65cac76dffd7eda1db7ffeeafa9d9fffa26da767ff6c4112cdffd98b34b37fff81d95d1fffc8255747fedfa8ac05ffb6651b017ffe29295f5fff71f957d7ff4e4a594dffd20d86537ffabaff0d1ffe966ec347ff31bbe8bdffcae9ea2f80213644255fff285b0957ff6c406849ffd98b0a12801f90cbf8dfffd855fe37ff6f0f8a49ffda3ed2927ffe29354fdfff71fc53f7ff1cefbc91ffc5b6df24801fb10c3e1fffe0660f87ff31bb9f79ffcae9d7de7ffbbd7f6e1ffed70edb8803e816c001ffe9fea0007ff6be5bae1ffdaf96eb8804616846f6000548e1bd7ff68fc83c1ffda3f20f08045fe7d4ce0004e8c5338037d3d8c69ffcc3e331a804450eb6f5fffe327dbd7ff4e486235ffd20d088d805815d61de004d4628778036c6c1241ffc809d49080469b3063600075b918d80382b75819ffcd9ca60680496196cbe0012752b2f803805d42c5ffcd0620b180545facafa003e6d82be803a85961fdffd705287f80421747bb5fff54beeed803a7ff6d4dffd6eeab53804c347cf6e001dc0c3db80169239811ffd98b160480432064001fff97060008016d0291edffc768347b804961948ce0012752233803787a8205ffcb0d7081804ec7453fa00280be4fe8015f9f09d9ffc40f5276804f4c7261a002a209986803d9608025ffe4cc0009803e816c001ffe9fea0007fff67bce39fffd9ef38e803624efe69ffc5828f9a7fff8193ff1fffe064ffc803624e628dffc58268a38048ec5d12a0010a0444a8036c6c5c65ffc809e7197fffe2d2411fffe0639048036c6c1241ffc809d490804db6a58ee0023c9663b80362cb9fc9ffc5a1b7f28048df7560e00106ca5838035c81af25ffc40f3bc98048df7265200106c999480234d2fb8dff7a238ee380457f1566a0002eb259a8035c832aedffc40f9abb80457f113060002eb14c180293f5bac9ff91ec3eb2801f90d37e5fffd857df980369e6ade9ffc7687b7a80297009a3e0011e7b68f80369e6e589ffc768896280428d6b679fff7247d9e802f48b6081ffaa11a820802970009520011e79254802f48c1c01ffaa11d7008040fe9c3d9fff26e50f6803e816c001ffe9fea0007ff5cdc3dc9ffd7370f7280478d34962000b23a2587ff5fb64939ffd7ed924e80478d3a822000b23ba088035d59aab5ffc4453aad80469b2c24a00075b80927ff65cac76dffd7eda1db80469b3063600075b918d80362cb9fc9ffc5a1b7f28048c36dd4a000ffc87528036aa16c71ffc7972b1c80461678ee6000548b3b98036aa194ddffc79735378058d95fad20050544eb4803c626b519ffde787d468046166e2120005488884803c6269ba9ffde7876ea804cf5bffae0020c5cfeb8016cf7ddc9ffda8027728045fe8511a0004e8e446801656c0255ffc58290958045fe7cc8a0004e8c322803a50c00d9ffd631d036804e159b4aa0025453d2a801656bbfd1ffc5827ff4804e15974a20025452d28803cfee6729ffe26f79ca803e816c001ffe9fea0007fff3cc673dfffcf319cf8036aa1a865ffc7973a197fff2094899fffc8252268035d59afbdffc4453bef80483c4e91a000de00a46803805d44e5ffcd0621397ffeeafa9d9fffa26da7680382b75819ffcd9ca6068048df7560e00106ca5838036aa16c71ffc7972b1c804959a0ff600125553fd8037d3cb03dffcc3dfc0f80483c4da0e000de006838024c1a9e69ff7ff5779a8042c3d989dfff7fe362780382b77fd5ffcd9caff58043f4b9911fffcc1b644802ffa7f891ffacd8ce24801f5007619fffc824d868037d3dff09ffcc3e4fc280291e35aba0010a066ae803805dc90dffcd0642438042c3d3ee1fff7fe1fb8803051ffb29ffae36ceca8029114334a00106c9cd2802ffa897d1ffacd8f5f48040deb0dd5fff1eea375803e816c001ffe9fea0007ff6be5d971ffdaf9765c8045fe80d2a0004e8d34a7ff483454bdffd20d152f80469b32d0e00075b9b43803805dc031ffcd06400c8042173d405fff54bc5017ff6c4112cdffd98b34b380496196cbe0012752b2f8035c81af25ffc40f3bc980461678ee6000548b3b98037d3cb03dffcc3dfc0f805816061b2004d46e86c80382b76c4dffcd9cab1380545fb5606003e6da581803a7fe898dffd6ee72638043206aab5fff9707aad8037879990dffcb0d3643804f4c7da06002a20c6818016bf2726dffda3ecc9b8044510a2c9fffe32f8b28016f889b39ffc809b6ce80496187f4e001274efd3803a85b2fadffd7059beb804c347460a001dc0a1828016d02ab39ffc7683ace804ec738bde00280bb2f7803d9608025ffe4cc0009803e816c001ffe9fea0007fff3cc48c5fffcf312318035d595c15ffc44527057ffe89aa2f9fffa26a8be8036aa15c3dffc797270f80483c4eb62000de00ad880382b7c449ffcd9cc1127fff81d95d1fffc825574803805d42c5ffcd0620b18048df7265200106c99948036aa194ddffc797353780483c4da0e000de0068380382b76c4dffcd9cab13804959a815e00125570578024c1aa231ff7ff5788c8043f4dbf5dfffcc23fd78037d3dfb59ffcc3e4ed68042c3b8595fff7fdb165802ffa7f9e9ffacd8ce7a801f5008d39fffc82534e803805d46bdffcd0621af802911435d200106c9d748037d3efa3dffcc3e8e8f8042c3c1ba5fff7fdd6e9802ffa7bc85ffacd8bf2180291e3467a0010a0619e8030521c949ffae3742528040deb0dd5fff1eea375803e816c001ffe9fea0007feca3d9701ffb28f65c08058d959d2600505437497fed9943a9dffb6650ea78058d964d9600505463658024c1a797dff7ff56e5f80545f9c222003e6d40887fedfa8ac05ffb6651b0180545facafa003e6d82be80234d2fb8dff7a238ee38058d95fad20050544eb48024c1a9e69ff7ff5779a80545fb5606003e6da5818024c1aa231ff7ff5788c808cc855bb201201026ec8033c9d20f9ffbc16183e80545f8124e003e6cd4938033c9e99f5ffbc16767d806b3256a220099b82a88800dc8a71f5ffb664cc7d80545fa99d2003e6d767480037f077f9ff7a23adfe80545f7eb52003e6ccad48033c9dd631ffbc16458c806b32502360099b8108d80037ef8c61ff7a237318806b3231dca0099b797728038ef2c529ffd230914a803e816c001ffe9fea0007ffc65a5571fff196955c803a50a7391ffd6316ce47ffa59b6521ffe966d948803c6267189ffde786c628042c3c68a1fff7fdea28803a7fdff65ffd6ee4fd97ffe29295f5fff71f957d803a85961fdffd705287f80457f1566a0002eb259a803c626b519ffde787d468042c3d989dfff7fe3627803a7fe898dffd6ee72638043f4dbf5dfffcc23fd78033c9d20f9ffbc16183e8051a5ef3be0033868cef803787a48ddffcb0d6237804101a0931fff0f5524c8032a016cf1ffb76f2b3c801df7664b5fff71fc92d803a859e609ffd70549828025b0f19860002eb566180378791981ffcb0d1660804101abaadfff0f57eab8032a00f165ffb76f0c598022bf4deb1fff724c7ac803a4e684ddffd6287137803f5e3f221ffebecdc88803e816c001ffe9fea0007ff6be5ae8dffdaf96ba380469b308ee00075b923b7ff662caa01ffd98b2a808045fe759620004e8a658803805db30dffcd063cc38049617fab2001274ceac7ff4e4a594dffd20d865380421747bb5fff54beeed8035c832aedffc40f9abb8046166e212000548888480382b77fd5ffcd9caff58043206aab5fff9707aad8037d3dfb59ffcc3e4ed680545f8124e003e6cd493803787a48ddffcb0d6237805815abb0e004d457ec3803a7ff1e15ffd6ee9785804f4c618fa002a20563e8016bf340e5ffda3f00398049616de5200127487948016d03aec5ffc7687bb1804450f430dfffe32a0c3803a85ac885ffd7058221804ec71f8be00280b4e2f8016f89e659ffc80a0996804c345cd9e001dc04367803d9608025ffe4cc0009803e816c001ffe9fea0007ffc65a5201fff1969480803c6273f55ffde789fd57ffdc7e9795fff71fa5e5803a50ba685ffd631b9a18042c3bbcb1fff7fdbf2c803a85b0a41ffd70592907ffabaff0d1ffe966ec34803a7ff6d4dffd6eeab5380457f113060002eb14c1803c6269ba9ffde7876ea8043f4b9911fffcc1b6448037879990dffcb0d36438042c3b8595fff7fdb1658033c9e99f5ffbc16767d804101a0931fff0f5524c803a7ff1e15ffd6ee97858051a605c6a003386e71a8032a02c531ffb76f814c801df755fd9fff71f87f68037879b6c1ffcb0d3db08022bf37ce5fff7246f39803a85beaf9ffd705cabe804101b1541fff0f59550803a4e87be1ffd628eef88025b0e38520002eb1e148032a014249ffb76f2092803f5e3f221ffebecdc88803e816c001ffe9fea0007ff2b9289a1ffcae4a268804e1597a060025452e817ff2ba7cf9dffcae9f3e7804e15a56ee00254565bb80305217379ffae372cde804c3478746001dc0b1d17ff31bbe8bdffcae9ea2f804c347cf6e001dc0c3db80293f5bac9ff91ec3eb2804cf5bffae0020c5cfeb802ffa7f891ffacd8ce24804f4c7da06002a20c681802ffa7f9e9ffacd8ce7a806b3256a220099b82a888032a016cf1ffb76f2b3c804f4c618fa002a20563e8032a02c531ffb76f814c806b106dca6009930872980119d25671ffc5b6c59c804ec7454f600280be53d800f7a7aa15ffaa117a85804ec7259c600280b6671803a4e6c2cdffd62880b38059051dc1a0051034706800f7a7a009ffaa1178028059050f35e0051030cd7803b618c97dffdbfa125f801aaf1c001ffe9fea000802167e02e9fff34c20ba80162ad8085ffd7ed902180213642815fff285aa0580162acf495ffd7ed6d25801eb92cb5dfffa26e2d780169239391ffd98b14e480213644255fff285b09580169239811ffd98b1604801f90d37e5fffd857df98016cf7ddc9ffda802772801f5007619fffc824d868016bf2726dffda3ecc9b801f5008d39fffc82534e800dc8a71f5ffb664cc7d801df7664b5fff71fc92d8016bf340e5ffda3f0039801df755fd9fff71f87f680119d25671ffc5b6c59c80238a0510dfffbd4b4438014b2b1525ffd20cf549801fb11798dfffe068e638014b2b9d21ffd20d1748801a8923d99ffe966bf668012e9d65b1ffcae9896c801fb10c3e1fffe0660f88012e9e9f79ffcae9d7de801b8baf6e1ffed70edb8803e816c001ffe9fea0007ff6be62f1dffdaf98bc780461676e32000548ab8c7ff68fad855ffda3eb61580469b3990a00075bb64280382b7aaa1ffcd9cbaa880496198072001275301c7ff6c406849ffd98b0a1280432064001fff970600080369e6ade9ffc7687b7a8045fe8511a0004e8e4468037d3dff09ffcc3e4fc28044510a2c9fffe32f8b2803805d46bdffcd0621af80545fa99d2003e6d7674803a859e609ffd70549828049616de5200127487948037879b6c1ffcb0d3db0804ec7454f600280be53d8014b2b1525ffd20cf549805815fc136004d46c04d8016f88ef6dffc809cbdb80421747815fff54bee05803a7fe15d9ffd6ee5576804c347aa72001dc0ba9c8015f9f09d9ffc40f5276804f4c7261a002a209986803d9608025ffe4cc0009801eb33c001ffe9fea000801f35efc05fffd9eff01801656c28b5ffc5829a2d801f4fc2e9dfffe064ba780165e87405ffc5a1ad018029114318200106c9c608015f9fce81ffc40f83a0801f90cbf8dfffd855fe38016d0291edffc768347b80297009a3e0011e7b68f801656c0255ffc582909580291e35aba0010a066ae8016f889b39ffc809b6ce802911435d200106c9d7480037f077f9ff7a23adfe8025b0f19860002eb56618016d03aec5ffc7687bb18022bf37ce5fff7246f39800f7a7aa15ffaa117a85801fb11798dfffe068e638016f88ef6dffc809cbdb802de88a24a0023c9b8928015f9fa799ffc40f79e68025b0d94a20002eaf52880097116dbdff91ebeb6f802970009520011e79254800f7a91c01ffaa11d7008021306c3d9fff26e50f6803e816c001ffe9fea0007ff6be6717dffdaf99c5f80469b1c53200075b414c7ff662da0b9ffd98b682e8046167a452000548b91480382b819a5ffcd9cd66980432054025fff97020097ff6f0f8a49ffda3ed292804961948ce001275223380369e6e589ffc76889628045fe7cc8a0004e8c322803805dc90dffcd06424380496187f4e001274efd38037d3efa3dffcc3e8e8f80545f7eb52003e6ccad480378791981ffcb0d1660804450f430dfffe32a0c3803a85beaf9ffd705cabe804ec7259c600280b66718014b2b9d21ffd20d174880421747815fff54bee058015f9fa799ffc40f79e6805815e23b6004d4658ed803a7ff2309ffd6ee98c2804f4c705de002a2091778016f89e659ffc80a0996804c345cd9e001dc04367803d9608025ffe4cc0009803e816c001ffe9fea0007ffc65b0dbdfff196c36f803c6267669ffde786d9a7ffdc7f22cdfff71fc8b3803c6275d9dffde78a7678043f4c82ddfffcc1f0b7803787abbb9ffcb0d7eee7ffe29354fdfff71fc53f803787a8205ffcb0d708180428d6b679fff7247d9e803a50c00d9ffd631d0368042c3d3ee1fff7fe1fb8803a85b2fadffd7059beb8042c3c1ba5fff7fdd6e98033c9dd631ffbc16458c804101abaadfff0f57eab803a85ac885ffd7058221804101b1541fff0f59550803a4e6c2cdffd62880b3801a8923d99ffe966bf66803a7fe15d9ffd6ee55768025b0d94a20002eaf528803a7ff2309ffd6ee98c28051a5f3a1a0033869e868032a01fa49ffb76f4e928025b0e38520002eb1e148032a014249ffb76f2092803f5e3f221ffebecdc88803e816c001ffe9fea0007ff2b91c519ffcae47146804e15a260200254559807ff2ba7dd0dffcae9f743804cf5cb50a0020c5fd42802ffa78b11ffacd8b2c4804f4c67ec6002a206fb17ff1cefbc91ffc5b6df24804ec7453fa00280be4fe802f48b6081ffaa11a820804e159b4aa0025453d2a803051ffb29ffae36ceca804c347460a001dc0a182802ffa7bc85ffacd8bf21806b32502360099b8108d8032a00f165ffb76f0c59804ec71f8be00280b4e2f803a4e87be1ffd628eef88059051dc1a00510347068012e9d65b1ffcae9896c804c347aa72001dc0ba9c80097116dbdff91ebeb6f804f4c705de002a2091778032a01fa49ffb76f4e92806b10716ea00993095ba800f7a7a009ffaa1178028059050f35e0051030cd7803b618c97dffdbfa125f801eb33c001ffe9fea000801f35f9659fffd9f259680165e7f6c1ffc5a18db0801f2f91ac1fffd8586b0801656bbfd1ffc5827ff48029114334a00106c9cd28016d02ab39ffc7683ace801fb10c3e1fffe0660f88015f9f09d9ffc40f5276802970009520011e79254801656bbfd1ffc5827ff48029114334a00106c9cd28016d02ab39ffc7683ace80291e3467a0010a0619e80037ef8c61ff7a2373188022bf4deb1fff724c7ac8016f89e659ffc80a09968025b0e38520002eb1e14800f7a7a009ffaa117802801fb10c3e1fffe0660f88015f9f09d9ffc40f5276802970009520011e792548016f89e659ffc80a09968025b0e38520002eb1e14800f7a7a009ffaa117802802de88d2520023c9c49480097128549ff91ec31528021306c3d9fff26e50f6803e816c001ffe9fea0007ff2b91cf3dffcae473cf804cf5b67ce0020c5a9f37ff16dad6b1ffc5b6b5ac804e15974a20025452d28802ffa897d1ffacd8f5f4804ec738bde00280bb2f77ff31bb9f79ffcae9d7de804f4c7261a002a209986802f48c1c01ffaa11d700804e15974a20025452d28802ffa897d1ffacd8f5f4804ec738bde00280bb2f78030521c949ffae374252806b3231dca0099b79772803a4e684ddffd6287137804c345cd9e001dc043678032a014249ffb76f20928059050f35e0051030cd78012e9e9f79ffcae9d7de804f4c7261a002a209986800f7a91c01ffaa11d700804c345cd9e001dc043678032a014249ffb76f20928059050f35e0051030cd780097128549ff91ec3152806b1056c0a0099302b02803b618c97dffdbfa125f803ee2b0001ffe9fea0007ffbe78faedffee192ebb803cfee6729ffe26f79ca7ffbbd7f6e1ffed70edb8803cfee6729ffe26f79ca8040deb0dd5fff1eea375803d9608025ffe4cc00097ffbbd7f6e1ffed70edb8803d9608025ffe4cc00098040fe9c3d9fff26e50f6803cfee6729ffe26f79ca8040deb0dd5fff1eea375803d9608025ffe4cc00098040deb0dd5fff1eea3758038ef2c529ffd230914a803f5e3f221ffebecdc88803d9608025ffe4cc0009803f5e3f221ffebecdc88803b618c97dffdbfa125f801b8baf6e1ffed70edb8803d9608025ffe4cc00098021306c3d9fff26e50f6803d9608025ffe4cc0009803f5e3f221ffebecdc88803b618c97dffdbfa125f8021306c3d9fff26e50f6803b618c97dffdbfa125f80405fedaa5ffeff396a980000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080069080e02001a420380800ab653afe002ad94ebf8009cd137b20027344dec800ab659596002ad965658009cd1829600273460a58007c2bbd52001f0aef547ff42e6a6e1ffd0b9a9b87fcc9bb4e7dff326ed39f80041d6c456001075b1157fcc9bb0f91ff326ec3e480041daad2e001076ab4b7ffd7ae0aa9fff5eb82aa80002a24b6a0000a892da800b52209fa002d48827e8008c9a232600232688c9800b5225c16002d4897058008c9af49e002326bd278009bf4d7720026fd35dc800000000020000000000800ab653afe002ad94ebf801cfbc7dd20073ef1f7480172334bd2005c8cd2f480115c81d3a004572074e800cf8398ae0033e0e62b800f1d96c36003c765b0d7fe59e88801ff967a22007fa29522485fe8a5489217ff5db9d195ffd76e74657f9e0e79bd9fe7839e6f68011022ff36004408bfcd7ffd4707a21fff51c1e887fff7e50a81fffdf942a0800ea3aa9ba003a8eaa6e801280dfd26004a037f4980155051b1200554146c4800ed0e9a46003b43a6918012919b812004a466e048000000000200000000008009cd137b20027344dec80172334bd2005c8cd2f480279c78012009e71e004800cf834c6e0033e0d31b8005ab41b060016ad06c180107bf42c20041efd0b07feef1b45c9ffbbc6d1727fb0136aab1fec04daaac7fe5f69e3cdff97da78f37fa640c0d41fe990303508020e81ee320083a07b8c7ff2dd838ddffcb760e377ffa3417231ffe8d05c8c8012a093dce004a824f73800d5139f42003544e7d0801ad18edce006b463b738009132d08200244cb4208011823fb42004608fed0800000000020000000000800ab659596002ad9656580115c81d3a004572074e800cf834c6e0033e0d31b801cfbb796e0073eede5b80172315a46005c8c5691800f1d930ca003c764c327fe59ea0119ff967a80467f9e0eae26dfe783ab89b8011021d06600440874197fa29543971fe8a550e5c7ff5dbbae1dffd76eeb877ffd470f5c1fff51c3d707fff7e5fd51fffdf97f548015505d1160055417445800ed0eb20a003b43ac82800ea382ad6003a8e0ab5801280defb6004a037bed8012919b812004a466e048000000000200000000008009cd1829600273460a5800cf8398ae0033e0e62b8005ab41b060016ad06c180172315a46005c8c569180279c88dc2009e72237080107c087c20041f021f07feef1d2629ffbbc7498a7fa640da9adfe99036a6b8020e8123ca0083a048f27fb0137ba19fec04dee867fe5f6c16c5ff97db05b17ff2dd81badffcb7606eb7ffa3419155ffe8d06455801ad19eca6006b467b2980091329e8200244ca7a08012a08af2a004a822bca800d5137552003544dd548011823fb42004608fed08000000000200000000008007c2bbd52001f0aef54800f1d96c36003c765b0d80107bf42c20041efd0b0800f1d930ca003c764c3280107c087c20041f021f0801720b565e005c82d5977ff00a47505ffc0291d417fbbae8d315feeeba34c58000e5f5efa000397d7be7fbbae8a115feeeba28458000e5ca0fa000397283e7fe9b359631ffa6cd658c7ff4a4df2f1ffd2937cbc80181a5aa6a0060696a9a800842b3d6a00210acf5a80181a6092a006069824a800842be6a200210af9a8800e0b9dd0200382e77408000000000200000000007ff42e6a6e1ffd0b9a9b87fe59e88801ff967a22007feef1b45c9ffbbc6d1727fe59ea0119ff967a80467feef1d2629ffbbc7498a7ff00a47505ffc0291d418028c1a69be00a3069a6f806339cc386018ce730e18001bfa99560006fea655806339dff76018ce77fdd8001bf5498a0006fd52627fffff68cadfffffda32b800278baeca0009e2ebb27feddfe81d1ffb77fa0747fefe854f3dffbfa153cf7feddfd25c5ffb77f49717fefe84d171ffbfa1345c7fef11030c1ffbc440c308000000000200000000007fcc9bb4e7dff326ed39f7fa29522485fe8a5489217fb0136aab1fec04daaac7f9e0eae26dfe783ab89b7fa640da9adfe99036a6b7fbbae8d315feeeba34c5806339cc386018ce730e181b63237eea06d8c8dfba7fd8f49ada9ff63d26b6a81b036bd4e206c0daf5387fed436f1fdffb50dbc7f8015255626a005495589a8000fd01f860003f407e17fa2325fc7dfe88c97f1f7fb54db1709fed536c5c27fa5b5725cdfe96d5c9737fb469a3bddfed1a68ef77faa60b2df1fea982cb7c80000000002000000000080041d6c456001075b1157ff5db9d195ffd76e74657fe5f69e3cdff97da78f38011021d06600440874198020e8123ca0083a048f28000e5f5efa000397d7be8001bfa99560006fea6557fd8f49ada9ff63d26b6a806e47ad0da01b91eb4367fed43ce01dffb50f38077fb09858889fec26162228001a667f820006999fe08008bafbc6e0022ebef1b801dd96510e007765944380041b9737a00106e5cde7fe3b479d5dff8ed1e757800c1bbe10600306ef84180062e97c120018ba5f048000000000200000000007fcc9bb0f91ff326ec3e47f9e0e79bd9fe7839e6f67fa640c0d41fe990303507fa29543971fe8a550e5c7fb0137ba19fec04dee867fbbae8a115feeeba2845806339dff76018ce77fdd81b036bd4e206c0daf5387fed43ce01dffb50f380781b6328012a06d8ca004a7fd8f42fa49ff63d0be928015255598a00549556628000fd01b0a0003f406c27fa5b57d3a1fe96d5f4e87fb469ac33dfed1a6b0cf7fa23257381fe88c95ce07fb54da1a7dfed536869f7faa60b2df1fea982cb7c80000000002000000000080041daad2e001076ab4b8011022ff36004408bfcd8020e81ee320083a07b8c7ff5dbbae1dffd76eeb877fe5f6c16c5ff97db05b18000e5ca0fa000397283e8001bf5498a0006fd52627fed436f1fdffb50dbc7f7fb09858889fec26162227fd8f42fa49ff63d0be92806e47981e601b91e60798001a6447ae00069911eb8008bacb5b20022eb2d6c7fe3b4957b9ff8ed255ee800c1bb9c0200306ee700801dd97d74a007765f5d280041bb884600106ee21180062e97c120018ba5f048000000000200000000007ffd7ae0aa9fff5eb82aa7ffd4707a21fff51c1e887ff2dd838ddffcb760e377ffd470f5c1fff51c3d707ff2dd81badffcb7606eb7fe9b359631ffa6cd658c7fffff68cadfffffda32b8015255626a005495589a8001a667f820006999fe08015255598a00549556628001a6447ae00069911eb8035828b20e00d60a2c83801370f5cf2004dc3d73c7fe86293599ffa18a4d668001f113fe20007c44ff87fe8626b10dffa189ac438001f106ab60007c41aad7ff6df9dc51ffdb7e771480000000002000000000080002a24b6a0000a892da7fff7e50a81fffdf942a07ffa3417231ffe8d05c8c7fff7e5fd51fffdf97f547ffa3419155ffe8d064557ff4a4df2f1ffd2937cbc800278baeca0009e2ebb28000fd01f860003f407e18008bafbc6e0022ebef1b8000fd01b0a0003f406c28008bacb5b20022eb2d6c801370f5cf2004dc3d73c801fa0be37a007e82f8de7fe6a0ac151ff9a82b054800864807ae00219201eb7fe6a0801c5ff9a820071800864884f6002192213d7ffcf137951fff3c4de54800000000020000000000800b52209fa002d48827e800ea3aa9ba003a8eaa6e8012a093dce004a824f738015505d1160055417445801ad19eca6006b467b2980181a5aa6a0060696a9a7feddfe81d1ffb77fa0747fa2325fc7dfe88c97f1f801dd96510e00776594437fa5b57d3a1fe96d5f4e87fe3b4957b9ff8ed255ee7fe86293599ffa18a4d667fe6a0ac151ff9a82b05480429d3e05e010a74f81780086bf8e6a0021afe39a801a132242600684c890980067c6e2460019f1b891801476f44d20051dbd1348000000000200000000008008c9a232600232688c9801280dfd26004a037f49800d5139f42003544e7d0800ed0eb20a003b43ac8280091329e8200244ca7a0800842b3d6a00210acf5a7fefe854f3dffbfa153cf7fb54db1709fed536c5c280041b9737a00106e5cde7fb469ac33dfed1a6b0cf800c1bb9c0200306ee7008001f113fe20007c44ff8800864807ae00219201eb80086bf8e6a0021afe39a801f0062fae007c018beb80067c6608e0019f19823800e3b30d760038ecc35d800dcc920920037324824800000000020000000000800b5225c16002d48970580155051b1200554146c4801ad18edce006b463b73800ea382ad6003a8e0ab58012a08af2a004a822bca80181a6092a006069824a7feddfd25c5ffb77f49717fa5b5725cdfe96d5c9737fe3b479d5dff8ed1e7577fa23257381fe88c95ce0801dd97d74a007765f5d27fe8626b10dffa189ac437fe6a0801c5ff9a820071801a132242600684c890980067c6608e0019f1982380429d663ba010a7598ee80086bea1d60021afa875801476f44d20051dbd1348000000000200000000008008c9af49e002326bd27800ed0e9a46003b43a6918009132d08200244cb420801280defb6004a037bed800d5137552003544dd54800842be6a200210af9a87fefe84d171ffbfa1345c7fb469a3bddfed1a68ef7800c1bbe10600306ef8417fb54da1a7dfed536869f80041bb884600106ee2118001f106ab60007c41aad800864884f6002192213d80067c6e2460019f1b891800e3b30d760038ecc35d80086bea1d60021afa875801f006fc26007c01bf09800dcc9209200373248248000000000200000000008009bf4d7720026fd35dc8012919b812004a466e048011823fb42004608fed08012919b812004a466e048011823fb42004608fed0800e0b9dd0200382e77407fef11030c1ffbc440c307faa60b2df1fea982cb7c80062e97c120018ba5f047faa60b2df1fea982cb7c80062e97c120018ba5f047ff6df9dc51ffdb7e77147ffcf137951fff3c4de54801476f44d20051dbd134800dcc920920037324824801476f44d20051dbd134800dcc920920037324824801818626420060618990809a3b18001ffca5ac0007ff296b0001ffca5ac000809a3b18001ffca5ac000809a3b18001ffca5ac0007ff296b0001ffca5ac0007ff296b0001ffca5ac000804668e4001ffca5ac000809a3b18001ffca5ac000809a3b18001ffca5ac000809a3b18001ffca5ac000809a3b18001ffca5ac000809a3b18001ffca5ac000809a3b18001ffca5ac000804668e4001ffca5ac000809a3b18001ffca5ac0007ff296b0001ffca5ac00080b87431b4200433f26d07fbe35caf29fef8d72bca8015fee697e0057fb9a5f80ab86caff6000f898bfd809e9089491ffdbb0852480639c97e72003f298f9c7fbe35ac2c5fef8d6b0b17fd83727931ff60dc9e4c7fcc50b84f1ff3142e13c8015fee4dd20057fb93747fcc50a7089ff31429c227fed84c0409ffb613010280639ca3b2a003f29beca7ff2b524981ffcad49260809a3b18001ffca5ac0007fbe35caf29fef8d72bca80f7d14bf020140b38fc0805d89b4e35fed795338d7fd38e39b11ff4e38e6c47feaef1d245ffabbc749180141930d11ff011bf34480f3dcfda420130e2569080c8bd6e6ae00846419ab80dd127e93200d5b85a4c805c1c4e7bdfed1df99ef80ddef0cb7a00d92a92de80a361ca139ffeef5884e8012cd3bad5fefbec1eb5809a07a6141ffc98cf850809a3b18001ffca5ac0008015fee697e0057fb9a5f805d89b4e35fed795338d80c9acac90e00882112438006aaeaef6001aababbd7ff8e4fb1bdffe393ec6f806a1f23682005933bda0805c1c33d3dfed1df2f4f807b629e7e9ff4ef8d9fa806662ee8c1fefafa1a3080c3bfd6e4e00706dbb93806a7c5e839ff0b5fda0e80954126661ffb672f99880693c5d2260055a8a489809a07643a9ffc98bf0ea7ff296b0001ffca5ac00080ab86caff6000f898bfd7fd38e39b11ff4e38e6c48006aaeaef6001aababbd80a5fcb52b9fff96134ae809d4354489ffd67bb12280578cceb06000eea6ac17fd38e33431ff4e38cd0c7fe1c0c72d1ff87031cb47fdb15b3a69ff6c56ce9a8006aaf476e001aabd1db7fdb15b27b1ff6c56c9ec7fef208d111ffbc82344480578cdbea6000eea9fa97ff2a3ce549ffca8f39527ff296b0001ffca5ac000809e9089491ffdbb085247feaef1d245ffabbc74917ff8e4fb1bdffe393ec6f809d4354489ffd67bb122809f637f9e1ffdefc5e78804bf2b4ec5ffe08203b17feaef1c761ffabbc71d87fedcb3c859ffb72cf2167fe79cbbf65ff9e72efd97ff8e4fd065ffe393f4197fe79c9d1a5ff9e7274697ff1eddbba1ffc7b76ee8804bf2af32dffe081eccb7ff1db53251ffc76d4c94804668e4001ffca5ac00080639c97e72003f298f9c80141930d11ff011bf344806a1f23682005933bda080578cceb06000eea6ac1804bf2b4ec5ffe08203b1806a8af527e005ae3049f8012cd36d91fefbec0b64802c75b3585ff628dfd61801a12b9f39ff190217ce80693c51a420055a87690801d4b79341ff25e514d0804242022a1ffb9bf38a88062ec7575a003c6905d6804620d0f09ffc93a73c2809a3b18001ffca5ac0007fbe35ac2c5fef8d6b0b180f3dcfda420130e25690805c1c33d3dfed1df2f4f7fd38e33431ff4e38cd0c7feaef1c761ffabbc71d88012cd36d91fefbec0b6480f7d190ef60140b4a3bd80c8bd8314a0084646c5280ddef3120600d92b2481805d89a91ddfed795047780dd127759600d5b83d6580a361d9b85ffeef5c6e180141906319ff011b48c6809a07a6141ffc98cf850809a3b18001ffca5ac0007fd83727931ff60dc9e4c80c8bd6e6ae00846419ab807b629e7e9ff4ef8d9fa7fe1c0c72d1ff87031cb47fedcb3c859ffb72cf216802c75b3585ff628dfd6180c8bd8314a0084646c5280b361d6ab2002ef5baac80bd80c00960057716025807b629f331ff4ef8dccc80bd80b45ae005771316b809ee465c61ffdcfff718802c75bd071ff628e241c809a1aa1c79ffc9d8e71e809a3b18001ffca5ac0007fcc50b84f1ff3142e13c80dd127e93200d5b85a4c806662ee8c1fefafa1a307fdb15b3a69ff6c56ce9a7fe79cbbf65ff9e72efd9801a12b9f39ff190217ce80ddef3120600d92b248180bd80c0096005771602580eb7cbdb9e010f6156e7806a7c5ae05ff0b5fcb8180d1f8d839600a951c0e5809da13ba1dffd7f34e87801d4b5c451ff25e4a114809ae1b9609ffccf54582809a3b18001ffca5ac0008015fee4dd20057fb9374805c1c4e7bdfed1df99ef80c3bfd6e4e00706dbb938006aaf476e001aabd1db7ff8e4fd065ffe393f41980693c51a420055a87690805d89a91ddfed7950477807b629f331ff4ef8dccc806a7c5ae05ff0b5fcb8180c9aca031a008820e0c6806662e3815fefaf9ee05809541297edffb67305fb806a1f30e46005933f391809a07643a9ffc98bf0ea809a3b18001ffca5ac0007fcc50a7089ff31429c2280ddef0cb7a00d92a92de806a7c5e839ff0b5fda0e7fdb15b27b1ff6c56c9ec7fe79c9d1a5ff9e727469801d4b79341ff25e514d080dd127759600d5b83d6580bd80b45ae005771316b80d1f8d839600a951c0e5806662e3815fefaf9ee0580eb7ce156e010f61e55b809da13350dffd7f32d43801a12abbf1ff1901defc809ae1b9609ffccf54582809a3b18001ffca5ac0007fed84c0409ffb613010280a361ca139ffeef5884e80954126661ffb672f9987fef208d111ffbc8234447ff1eddbba1ffc7b76ee8804242022a1ffb9bf38a880a361d9b85ffeef5c6e1809ee465c61ffdcfff718809da13ba1dffd7f34e87809541297edffb67305fb809da13350dffd7f32d4380a0af3f2e9ffe42b5cba80424202605ffb9bf39818099a267ac1ffc7f7feb0804668e4001ffca5ac00080639ca3b2a003f29beca8012cd3bad5fefbec1eb580693c5d2260055a8a48980578cdbea6000eea9fa9804bf2af32dffe081eccb8062ec7575a003c6905d680141906319ff011b48c6802c75bd071ff628e241c801d4b5c451ff25e4a114806a1f30e46005933f391801a12abbf1ff1901defc80424202605ffb9bf3981806a8b05b8a005ae346e2804620d0f09ffc93a73c2809a3b18001ffca5ac0007ff2b524981ffcad49260809a07a6141ffc98cf850809a07643a9ffc98bf0ea7ff2a3ce549ffca8f39527ff1db53251ffc76d4c94804620d0f09ffc93a73c2809a07a6141ffc98cf850809a1aa1c79ffc9d8e71e809ae1b9609ffccf54582809a07643a9ffc98bf0ea809ae1b9609ffccf545828099a267ac1ffc7f7feb0804620d0f09ffc93a73c2809cf0e1911ffd531e64480effa14001ffac87a000803c06e4001ffac87a0008097231c001ffac87a00080393f5e001ffac87a000807b1ed8001ffac87a000809f1518001ffac87a0008043f8e0001ffac87a0008097231c001ffac87a000806d8dfe001ffac87a000809f1518001ffac87a000809f1518001ffac87a000809f1518001ffac87a000809f1518001ffac87a000809f1518001ffac87a000809f1518001ffac87a000809f1518001ffac87a000809f1518001ffac87a000803c06e4001ffac87a0008097231c001ffac87a000805ffd24001ffac87a00080a4a424001ffac87a000809f1518001ffac87a0008041315a001ffac87a0008097231c001ffac87a00080c38e98001ffac87a000803c06e4001ffac87a0008107fae091e000c8ad2477fdfb10915dff5efc345780fa4a33fe1ffe0e637f88006d35a7d1ff5efc09f47fd4d3fa2f1ff534fe8bc80f51fcd085ffe0e674217fdcc5d28f9ff534f5a3e80725abe935ffbfbaa24d7fc9fd6068dff27f581a37fd3162c27dff4c58b09f7fdbd1eae29ff6f47ab8a7fd3160146dff4c58051b7fe1bff22d5ff86ffc8b57fdbd1f4205ff6f47d0817fe1bfff06dff86fffc1b7fe7e4f1041ff9f93c41081033f1326dfff99b9c9b7fe84021f75ff813897dd80ca733916dffd2bd945b7fe5dd2c1d5ff813880757fd84464b4dff611192d380eece1c63dffd2bdc98f7fe03647175ff61112c5d80128f9c161ff989080588097231c001ffac87a0007fdfb10915dff5efc3457814f8ff45da012adf2176800651820b5ffee60002d8088956e825feeb0e5a0980cc9ec0bc9ff3ee242f27fc8f31a24dff23cc689381393dd331600d1969cc5806ec3b23d9ffb15e70f680f7d478001ffebb9200080f2cab2079ffd792081e80ecb221a19ffbf2fc68680fecdfe28600079f38a180df6eea8a9ff8a22ea2a80da7bf4e61ff765713988103e179aee001bed26bb80e3e7c0245ff9c0640917fdfde5e411ff5fb18904813e05a030e00e4b5d0c3801773409c5ff81b3b27180a0e96d225fea649248980e622b6d81ffa4f21b607feb7f8ff31ffa2e027cc810d909cf6e0022e1c3db80c6848bfb1ffb85f6fec80393f5e001ffac87a00080fa4a33fe1ffe0e637f8800651820b5ffee60002d810784e6f960015d103e57ff53fcb649ff23cbe5927fc4bbf5001ff07d1bc0080e54c8cad1ffacb78ab47ff3cfea981ffa459a26080721ec32b5ffbecab4ad7fdbe6d42d5ff647d38b57fd136f66d9ff39bdc1b67fdc371d205ff65be5c817fed386bcadffa9c3972b7fe83e2cdb1ff95da9b6c7fe0f4e0371ff78b568dc7fe422610cdff856b6c337ff0e690385ffb87c28e180f93b63189ffdcaaf46280003c6a1fdffd60ba07f80c9e8121b9ffc572e06e7fc88d8fc45ff171827117fcb6e1fa65ff229a669980f017fcc11ffd7e54b047feafc217b9ff810a7dee801872f2b21ffb01ddac8807b1ed8001ffac87a0008006d35a7d1ff5efc09f48088956e825feeb0e5a097ff53fcb649ff23cbe592814f9027e0a012adfef82810a29c6a5a00d197ca9680329e1f95dffee5f2e57809d8af8319ff3ee480c6806ec38f951ffb15de65480d0b1ed835ffebb8660d80d7ac08a4a0007a0d29280b359b4ca5ff7657832980cba85a895ffd7921a2580dcbf68122001bee504880c58fdd60dffbf30258380b84cfc1a5ff8a24a06980bcc5a91f1ff9c07547c800700e2665ff5fb229998077645e321fea64a18c87fe8b831d5dffa2e0c75781148070b8200e4b642e080de7c571d20022e20c748014ab8ed75ff81b3035d80b70e9ae71ffa4f30b9c809cff3ffb1ffb85f6fec809f1518001ffac87a0007fd4d3fa2f1ff534fe8bc80cc9ec0bc9ff3ee242f27fc4bbf5001ff07d1bc00810a29c6a5a00d197ca968174dcaca4a01c01202927ff10863699ffa4599da680e247ba24dff95862893806df7eae05ffae2f538180f7b49896dffcb71b25b80e733dbec9ff896ebfb280e0645ea0dff6e30ca83812823df326008d2eccc981256ea8412008259f10480ed951c47dffa2f3c11f80d3e5d0d3dff3c36934f80d4c26510dff3fa8e4437fd0b897a75ff42e25e9d80c8ccc2da5ff2f9a4b698003f198271ff5375009c813cde659de00f65516778135791518600c283a4617fed3f7e8adff8a17f22b80f7fc99025ffec59a40980bc94a7a61ff909fde988043f8e0001ffac87a00080f51fcd085ffe0e674217fc8f31a24dff23cc689380e54c8cad1ffacb78ab480329e1f95dffee5f2e577ff10863699ffa4599da6810a4c68b6e0015d0f2db7fc1f45d8fdff07d1763f80721ec0d21ffbecaab487fe1114d55dff647d45577ff262a8f65ffa9c2b3d97fe61f8924dff78b634937fd6619c38dff39be80e37fe94cf6e19ff856beb867fe161e197dff65bf965f7fed6893009ff95da5c027ff6112b1ddffb87cbc7780f41102c75ffdcab4b1d7fc5c6566f1ff171959bc80c3cb3035dffd7e560d7800303c4ff1ffd60af3fc7fe8346770dff8109adc380f36d46b21ffc57282c87fc8a6bc9c9ff229af272801872f2b21ffb01ddac88097231c001ffac87a0007fdcc5d28f9ff534f5a3e81393dd331600d1969cc57ff3cfea981ffa459a260809d8af8319ff3ee480c680e247ba24dff958628937fc1f45d8fdff07d1763f8174dc83d8601c0115f61806df817ef1ffae3007bc80efc2dc48dffcb72b123812031a548e008d2dd52380e5a309965ffa2f3665980df41dce15ff896eb38580cbf3cab81ff3c366ae080d8723c0fdff6e30303f811d7c8a9d20082596a7480ccd02da59ff3fa7f6967fd8aa63da1ff42e19f6881426cf7f5200f6532fd480198c3aa89ff8a179aa280c33e2b7e9ff2f9c1dfa80f7fcf49a9ffec5b126a7fd7a4b632dff5374c0cb813578e45a600c282e16980bc94a7a61ff909fde98806d8dfe001ffac87a00080725abe935ffbfbaa24d806ec3b23d9ffb15e70f680721ec32b5ffbecab4ad806ec38f951ffb15de654806df7eae05ffae2f538180721ec0d21ffbecaab48806df817ef1ffae3007bc807bb169685ffe5154da1805e2e363a1ff6f0880e880677aa53f5ff943a3cfd805c5af5b61ff67bb7ed880677a5edf9ff9439237e8069a597d51ff9ce60754805c5ad812dff67bb084b8069a5d16ddff9ce6edb78054fe12e9dff4a47f3a7806b5659e89ffa3a90fa2806c0257549ffa659055280705e60e35ffb7c92b8d806c021f391ffa65824e480695f049ddff9bcbba7780705e46d95ffb7c8c36580695f24d01ff9bcc3b408068f3a0871ff9a1e2a1c809f1518001ffac87a0007fc9fd6068dff27f581a380f7d478001ffebb920007fdbe6d42d5ff647d38b580d0b1ed835ffebb8660d80f7b49896dffcb71b25b7fe1114d55dff647d455780efc2dc48dffcb72b123805e2e363a1ff6f0880e8816192386b20172e831ac810eb954f8a002784a3e2813119885ea00b105717a810eb91b29a002783bca680d1fec0a95ff349a52a58131194971600b10475c580d1feeeef5ff349b0bbd80f0a10b4bdffaf237d2f7fc35d04b71ff0d7412dc810e1516d2e0044bb9b4b800243ee729ff4cbe59ca811077ef0e60044bb3c39812477d8ca6007e7eb3297fdde8ffd1dff4cbdf747811c85e842a007e7ee10a80d9efa1af200060bc6bc809f1518001ffac87a0007fd3162c27dff4c58b09f80f2cab2079ffd792081e7fd136f66d9ff39bdc1b680d7ac08a4a0007a0d29280e733dbec9ff896ebfb27ff262a8f65ffa9c2b3d9812031a548e008d2dd52380677aa53f5ff943a3cfd810eb954f8a002784a3e28183285f26201f940cc98810fc71ea7a002bbbca9e809a3607365fe55776cd980ad8742bc5fea2bc5af180f5fb1eb65ffc48bcad98147807bfa6010aa13fe980f4fc40b3dffc09052cf7fd9c30fd01ff670c3f4081015e0986e0011df661b80256872601ffd950698080e3e57f4edff92717d3b810334608edfff970d23b7fd8cbe82c1ff384998b080f687fda25ffe687368980c778490d1ffbc2e6434809f1518001ffac87a0007fdbd1eae29ff6f47ab8a80ecb221a19ffbf2fc6867fdc371d205ff65be5c8180b359b4ca5ff7657832980e0645ea0dff6e30ca837fe61f8924dff78b6349380e5a309965ffa2f36659805c5af5b61ff67bb7ed8813119885ea00b105717a810fc71ea7a002bbbca9e81619a255c6017307e57180f5fad73d9ffc48aacf680d2c2e64e9ff37aae93a81351ee502200c11ae40880ecbf324b9ff9f9c192e80ff628b05dffea297c177fddcf0c0f1ff773c303c810c70fd0e2003e2b34388009cb19a29ff6adb068a80f4c52f961ffd5f03e588115982caee00430002bb7fe1ffdf721ff5d1975c88102063d9aa001480366a80cfa84a0a1ffdcee6828809f1518001ffac87a0007fd3160146dff4c58051b80fecdfe28600079f38a17fed386bcadffa9c3972b80cba85a895ffd7921a25812823df326008d2eccc97fd6619c38dff39be80e380df41dce15ff896eb38580677a5edf9ff9439237e810eb91b29a002783bca6809a3607365fe55776cd980f5fad73d9ffc48aacf6818328df83e01f942ce0f814780bb3c6010aa23cf1810fc6d77ee002bbaadfb80ad8704b59fea2bb62d680f4fc330f1ffc0901c3c7fd9c3110e1ff670c443880e18230595ff927001657ffd26b41edff3849707b8103c1152960011dfd4a580fe7a04e35ffe687638d80010da1e05ffd9507f8180fb4266229fff970d88a80c778490d1ffbc2e6434809f1518001ffac87a0007fe1bff22d5ff86ffc8b580df6eea8a9ff8a22ea2a7fe83e2cdb1ff95da9b6c80dcbf68122001bee504881256ea8412008259f1047fe94cf6e19ff856beb8680cbf3cab81ff3c366ae08069a597d51ff9ce6075480d1fec0a95ff349a52a580ad8742bc5fea2bc5af180d2c2e64e9ff37aae93a814780bb3c6010aa23cf18178cf9fcb601cfddcf2d80ecbf67545ff9f9ced5180e5d59c415ff83f5c1058108a72b89e000f3bfe277ff9a4a7ffdffe6929fff80b2efa6eddfed825dbb78017d8e3175ffa3122c5d80f0d448ffdffc62ca3ff80d723b32d9ff492e1cb6800a2a241cdfffdc2887380d0884dbc5ff4e8876f180b705d0061ff7a648018809f1518001ffac87a0007fdbd1f4205ff6f47d08180da7bf4e61ff765713987fe0f4e0371ff78b568dc80c58fdd60dffbf30258380ed951c47dffa2f3c11f7fe161e197dff65bf965f80d8723c0fdff6e30303f805c5ad812dff67bb084b8131194971600b10475c580f5fb1eb65ffc48bcad981351ee502200c11ae408810fc6d77ee002bbaadfb80ecbf67545ff9f9ced51816199a42a6017305e0a980d2c2e30a5ff37aadc2980ff62a096dffea29d25b7fddcf23fd5ff773c8ff580f261fdf49ffd5ef37d280065ad6d6dff5d19fb5b810ed3f8602003e2b61808109f8392a600148034a97fe5704330dff6adb04c3810da5f91d60042ff247580cfa84a0a1ffdcee6828809f1518001ffac87a0007fe1bfff06dff86fffc1b8103e179aee001bed26bb7fe422610cdff856b6c3380b84cfc1a5ff8a24a06980d3e5d0d3dff3c36934f7fed6893009ff95da5c02811d7c8a9d20082596a748069a5d16ddff9ce6edb780d1feeeef5ff349b0bbd8147807bfa6010aa13fe980ecbf324b9ff9f9c192e80ad8704b59fea2bb62d680e5d59c415ff83f5c10580d2c2e30a5ff37aadc298178cfa490a01cfdde2428108a731ae6000f3c16b97ff9a4ab339ffe692acce80ee712c621ffc62bf188802e84f4cd1fffdc2733480b552ac151fed826305480d87a43991ff4e885e647ff37e21291ffa3127ca480cf3169b49ff492ce6d280b705d0061ff7a648018809f1518001ffac87a0007fe7e4f1041ff9f93c41080e3e7c0245ff9c0640917ff0e690385ffb87c28e180bcc5a91f1ff9c07547c80d4c26510dff3fa8e4437ff6112b1ddffb87cbc7780ccd02da59ff3fa7f6968054fe12e9dff4a47f3a780f0a10b4bdffaf237d2f80f4fc40b3dffc09052cf80ff628b05dffea297c1780f4fc330f1ffc0901c3c8108a72b89e000f3bfe2780ff62a096dffea29d25b8108a731ae6000f3c16b98165667b3520182393cd48001a4b0856000692c21580ce39b0009ff454e00028022db4afb5ffcf1bcbed80d09cdc1b1ff454ef06c80cd6a66c5dff2248eb177ffe805863dffcf1b598f80c57867f6dff2248dfdb80c82966ec1ffbef2dbb0803c06e4001ffac87a00081033f1326dfff99b9c9b7fdfde5e411ff5fb1890480f93b63189ffdcaaf462800700e2665ff5fb229997fd0b897a75ff42e25e9d80f41102c75ffdcab4b1d7fd8aa63da1ff42e19f68806b5659e89ffa3a90fa27fc35d04b71ff0d7412dc7fd9c30fd01ff670c3f407fddcf0c0f1ff773c303c7fd9c3110e1ff670c44387ff9a4a7ffdffe6929fff7fddcf23fd5ff773c8ff57ff9a4ab339ffe692acce8001a4b0856000692c2158116cd0d63a0047d3858e7fd67f2c5d9ff3a34c17680cf563fbedffe649aefb7fd41c600f9ff3a35503e7fc1b341f3dff06cd07cf80f3b10e5d5ffe64991757fc9a53e74dff06cd09d3800f43d4c61ff8b6163188097231c001ffac87a0007fe84021f75ff813897dd813e05a030e00e4b5d0c380003c6a1fdffd60ba07f8077645e321fea64a18c880c8ccc2da5ff2f9a4b697fc5c6566f1ff171959bc81426cf7f5200f6532fd4806c0257549ffa6590552810e1516d2e0044bb9b4b81015e0986e0011df661b810c70fd0e2003e2b343880e18230595ff9270016580b2efa6eddfed825dbb780f261fdf49ffd5ef37d280ee712c621ffc62bf18880ce39b0009ff454e00027fd67f2c5d9ff3a34c1768183831091e01faab92478014f097a41ff77a90e9080a620e4f5dfebb2703d78101c4b540a00137a15027fd508666a1ff490381a8813856691f600cdf8f47d80c61787791ffb6ab5de4805ffd24001ffac87a00080ca733916dffd2bd945b801773409c5ff81b3b27180c9e8121b9ffc572e06e7fe8b831d5dffa2e0c7578003f198271ff5375009c80c3cb3035dffd7e560d780198c3aa89ff8a179aa280705e60e35ffb7c92b8d800243ee729ff4cbe59ca80256872601ffd95069808009cb19a29ff6adb068a7ffd26b41edff3849707b8017d8e3175ffa3122c5d80065ad6d6dff5d19fb5b802e84f4cd1fffdc273348022db4afb5ffcf1bcbed80cf563fbedffe649aefb8014f097a41ff77a90e908117675ee2a004a3ccb8a7ffbc64cee9ff490403ba7feeba0aa71fefe96ca9c80b820b6bd1ff9e1d62f48011b38af89ff6ab4dbe2803e1a84c61ffa0a6f31880a4a424001ffac87a0007fe5dd2c1d5ff8138807580a0e96d225fea64924897fc88d8fc45ff1718271181148070b8200e4b642e0813cde659de00f6551677800303c4ff1ffd60af3fc80c33e2b7e9ff2f9c1dfa806c021f391ffa65824e4811077ef0e60044bb3c3980e3e57f4edff92717d3b80f4c52f961ffd5f03e588103c1152960011dfd4a580f0d448ffdffc62ca3ff810ed3f8602003e2b618080b552ac151fed826305480d09cdc1b1ff454ef06c7fd41c600f9ff3a35503e80a620e4f5dfebb2703d77ffbc64cee9ff490403ba818383ad14e01faae04538132c7bfb8200cdfa7ee07fe8a3a5b61ff77a88ed880fc35d48b600137ac22d80c61787791ffb6ab5de4809f1518001ffac87a0007fd84464b4dff611192d380e622b6d81ffa4f21b607fcb6e1fa65ff229a669980de7c571d20022e20c748135791518600c283a4617fe8346770dff8109adc380f7fcf49a9ffec5b126a80695f049ddff9bcbba77812477d8ca6007e7eb329810334608edfff970d23b8115982caee00430002bb80fe7a04e35ffe687638d80d723b32d9ff492e1cb68109f8392a600148034a980d87a43991ff4e885e6480cd6a66c5dff2248eb177fc1b341f3dff06cd07cf8101c4b540a00137a15027feeba0aa71fefe96ca9c8132c7bfb8200cdfa7ee0818abac3d3e02178a5f4f7fe566cbd8dff6ab527638105f3109aa002433826a80c64d01031ffb781440c8041315a001ffac87a00080eece1c63dffd2bdc98f7feb7f8ff31ffa2e027cc80f017fcc11ffd7e54b048014ab8ed75ff81b3035d7fed3f7e8adff8a17f22b80f36d46b21ffc57282c87fd7a4b632dff5374c0cb80705e46d95ffb7c8c3657fdde8ffd1dff4cbdf7477fd8cbe82c1ff384998b07fe1ffdf721ff5d1975c880010da1e05ffd9507f81800a2a241cdfffdc288737fe5704330dff6adb04c37ff37e21291ffa3127ca47ffe805863dffcf1b598f80f3b10e5d5ffe64991757fd508666a1ff490381a880b820b6bd1ff9e1d62f47fe8a3a5b61ff77a88ed87fe566cbd8dff6ab5276381149ff9476004a3d4d1d7fc26d2dfedfefe969ffb80149538c61ffa0a6f3188097231c001ffac87a0007fe03647175ff61112c5d810d909cf6e0022e1c3db7feafc217b9ff810a7dee80b70e9ae71ffa4f30b9c80f7fc99025ffec59a4097fc8a6bc9c9ff229af272813578e45a600c282e16980695f24d01ff9bcc3b40811c85e842a007e7ee10a80f687fda25ffe68736898102063d9aa001480366a80fb4266229fff970d88a80d0884dbc5ff4e8876f1810da5f91d60042ff247580cf3169b49ff492ce6d280c57867f6dff2248dfdb7fc9a53e74dff06cd09d3813856691f600cdf8f47d8011b38af89ff6ab4dbe280fc35d48b600137ac22d8105f3109aa002433826a7fc26d2dfedfefe969ffb818aba9f30a021789ccc280c64d01031ffb781440c80c38e98001ffac87a00080128f9c161ff9890805880c6848bfb1ffb85f6fec801872f2b21ffb01ddac8809cff3ffb1ffb85f6fec80bc94a7a61ff909fde98801872f2b21ffb01ddac880bc94a7a61ff909fde988068f3a0871ff9a1e2a1c80d9efa1af200060bc6bc80c778490d1ffbc2e643480cfa84a0a1ffdcee682880c778490d1ffbc2e643480b705d0061ff7a64801880cfa84a0a1ffdcee682880b705d0061ff7a64801880c82966ec1ffbef2dbb0800f43d4c61ff8b61631880c61787791ffb6ab5de4803e1a84c61ffa0a6f31880c61787791ffb6ab5de480c64d01031ffb781440c80149538c61ffa0a6f31880c64d01031ffb781440c80d9e6ea8420005e8ea1080d0df68001ffb75940007fedd650001ffb759400080d0df68001ffb75940007fedd650001ffb759400080d0df68001ffb759400080d0df68001ffb75940007fedd650001ffb759400080d0df68001ffb7594000803cb522001ffb759400080d0df68001ffb759400080d0df68001ffb759400080d0df68001ffb759400080d0df68001ffb759400080d0df68001ffb759400080d0df68001ffb75940007fedd650001ffb759400080d0df68001ffb75940007fedd650001ffb759400080d0df68001ffb759400080d0df68001ffb7594000803cb522001ffb759400080d0df68001ffb7594000805f5adc001ffb75940007fedd650001ffb759400080eba7affd600227a5ff57fcece46ff1ff3b391bfc80e5cef97d6000b1785f57fdcf44b2d9ff73d12cb67fe21aa8749ff886aa1d280dbb671cc9ffe2b567327fd6ed4a3b5ff5bb528ed80890d10565ffd38b29597fceceae2ddff3b3ab8b77fe1aeac1edff86bab07b7fe2f32bce1ff8bccaf387fd6edbbbb1ff5bb6eeec7fe8bfd6355ffa2ff58d57ff7875f039ffde1d7c0e80e5cee7fb2000b173fec7fe2f2e6a2dff8bcb9a8b80ddc3d81ddffeaeb00777fe21afc83dff886bf20f7fc54e022f5ff153808bd80890d1db95ffd38b5ee57ff7875226dffde1d489b805c9d42951ffac62da5480d0df68001ffb75940007fcece46ff1ff3b391bfc815d556c6da01e93151b67fb9d58a361fee75628d880c5a528421ff8a70410880db46d2639ffe0f6e98e7fce32ac601ff38cab1808131985c412013a3d11048032f31d4f5ff90512d3d80f14fb766a00391a7d9a80e57ecb4be0009d6cd2f80ef6303e3e003167af8f80eeebc7a5a002f8abe9680d9ba4dd4dffdac4d75380d955dd6d1ffd93315b47fc7b73794dff1edcde53812e875a1a2012df908687fec5213f31ffb1484fcc809871bf891fed5a29e2480ed22be7f600286699fd80213f3b379ff4981a4de80d407a2c99ffc3fa2b26807065a13c1fffb8454f07fedd650001ffb759400080e5cef97d6000b1785f57fb9d58a361fee75628d881184960e9600d50123a57fe2f1c1365ff8bc704d97fd52f4c629ff54bd318a80e6f9f0ff6000fc363fd7fcf7fe29bdff3dff8a6f8097ae127be000e0f31ef7fc7b743d99ff1edd0f667fee3e83721ffb8fa0dc87fbb5ab4625feed6ad1897fbbdd9c119feef7670467ff2bcfd6fdffcaf3f5bf7fc90212a15ff24084a8580da52de129ffdd27184a7fd3e53b56dff4f94ed5b80dd1fbf67dffe85a9d9f7ff0b9621c9ffc2e588727fbd0bee931fef42fba4c8086dd01b55ffcacaeed58004a2132ce0012884cb38050d2d4ea1ff7d3923a880d0df68001ffb75940007fdcf44b2d9ff73d12cb680c5a528421ff8a7041087fe2f1c1365ff8bc704d98122e64843e00ff74c10f810d928514e00aa25b4537ff9c497651ffe7125d9480b60bfea45ff4c0b9a918044eea31c9ffd83f447280c5a5342f5ff8a7070bd809963a0e91fed96a23a480a41a47dddff0444bf7780b60c047a1ff4c0bb1e880b33d975e9ff40d1fd7a80b6457db29ff4cf196ca7fe2f1bf04dff8bc6fc1380a41a646d5ff044531b57fd4de1bb6dff53786edb810d927678e00aa2579e3811505e55c600c7f335718044eea4749ffd83f49d280b64597d81ff4cf1ff60805f37464a9ffb6cae92a80d0df68001ffb75940007fe21aa8749ff886aa1d280db46d2639ffe0f6e98e7fd52f4c629ff54bd318a810d928514e00aa25b4538144b96d1d60186c154757ff5b632865ffd6d8ca1980ce200a35dffac5bc8d780404f5c259ffc5c22896809871d23bdfed5a2e8ef80afaf41511ff3298a54480934123e99fec0e02fa680a8ec966ddff178df9b780b4cc91dedff470de77b80ca7972fc9ff9dc16bf27ff0b993d61ffc2e64f5880bc676d159ff657954567fd01a47bc1ff40691ef080f20de3b62003c132ed8811e882b48a00edfc4d22803f2af9615ffc1309d8580b393b9f3dff422a87cf805fc6f7dd1ffb909af747fedd650001ffb759400080dbb671cc9ffe2b567327fce32ac601ff38cab18080e6f9f0ff6000fc363fd7ff9c497651ffe7125d947ff5b632865ffd6d8ca1980e760af6de00115e5db77fc74f65265ff1d3d9499808f4beca49ffec869a927fce32ba7b1ff38cae9ec7fdc16975a5ff705a5d697fc5f9f9b45ff17e7e6d17fc74f69f99ff1d3da7e67fe32d19a6dff8cb4669b7fdf178e4fdff7c5e393f80e6f9c73d6000fc2bcf57fc5f9f5555ff17e7d55580d787a1335ffd1fa24cd7ff5b637a45ffd6d8de917fd69a49101ff5a692440808f4bd875dffec8649d77fdf17c4775ff7c5f11dd80550936131ff8e12a84c80d0df68001ffb75940007fd6ed4a3b5ff5bb528ed8131985c412013a3d11047fcf7fe29bdff3dff8a6f80b60bfea45ff4c0b9a9180ce200a35dffac5bc8d77fc74f65265ff1d3d94998173068e95a023ff5da56803dc6e854dffbba0595380eeebd9166002f8b045980fa055e3d2005bf118f480d8c7e3015ffd6fb2c0580c9a301915ff9a67a64580e0bf28879fff6d8421e80b9b5599c1ff5ab106707fbbdd90081feef764020814f4d3ce5201b11093947feaae7bc55ffaab9ef1580a8ec81b2dff178da6cb80e7b6c73960012b6bce5800e84d9025fefe981c09810e151e68e00ac3019a380724db8662000324b198803cb522001ffb759400080890d10565ffd38b29598032f31d4f5ff90512d3d8097ae127be000e0f31ef8044eea31c9ffd83f447280404f5c259ffc5c22896808f4beca49ffec869a92803dc6e854dffbba0595380a887ccfe60051761bf980213f35f49ff49818fd2803104e8a1dff88985a87800e3bc2addfefd73c2b7800e84c478dfefe97c9e3803757aac8dffa1e3632380131ad1149ff10effc528086dd14f61ffcacb3bd880372019e0dffa1051f8380887157d9dffd11c4767803f2afe725ffc130b1c98027b133981ff63498660807aa59a16dff99ed505b8046bb701c5ffdf7278718059053a0d1ff9e02b83480d0df68001ffb75940007fceceae2ddff3b3ab8b780f14fb766a00391a7d9a7fc7b743d99ff1edd0f6680c5a5342f5ff8a7070bd809871d23bdfed5a2e8ef7fce32ba7b1ff38cae9ec80eeebd9166002f8b045980213f35f49ff49818fd2815d55130d201e92fec3480e57ec50820009d6b420812e8730fd6012df863f5813197f4e66013a3b739980d9ba2bcadffdac44f2b80d40752841ffc3f8ea107fb9d56d82dfee755b60b80ef6302dda003167ab767fec523100dffb148c40380db46c51f1ffe0f6b47c80ed22d22f2002866e8bc8032f330cddff90517b3780d95609ea5ffd933c7a9807065a13c1fffb8454f080d0df68001ffb75940007fe1aeac1edff86bab07b80e57ecb4be0009d6cd2f7fee3e83721ffb8fa0dc8809963a0e91fed96a23a480afaf41511ff3298a5447fdc16975a5ff705a5d6980fa055e3d2005bf118f4803104e8a1dff88985a8780e57ec50820009d6b4208127428274a0110e5a9d280ef23e418600306b306180fa052b332005bf04ccc80f8678ad96005579cb6580d9a09f27dffda5e1c9f7fee3e58635ffb8f9618d80ef23dd1fa00306b147e7ff107872e9ffc41e1cba80afaf74b65ff329972d980bc9a3e00dff66449803803104f3ba9ff889886ea80d9a0cc071ffda5ed01c805b30ab779ffa6b07dde80d0df68001ffb75940007fe2f32bce1ff8bccaf3880ef6303e3e003167af8f7fbb5ab4625feed6ad18980a41a47dddff0444bf7780934123e99fec0e02fa67fc5f9f9b45ff17e7e6d180d8c7e3015ffd6fb2c05800e3bc2addfefd73c2b7812e8730fd6012df863f580ef23e418600306b30618180a8dbaae02767f0eab814f4d378e201b1107e3880ece503a0600276fae8181119abf66e00ba469d9b7fd3e526f85ff4f949be180f7e62e08200537458207fe7c9ba7f9ff9f26e9fe80bc678c659ff6579d19680e63a94416000cc5f105803720076d5ffa104d5b580d47d10c95ffc5cfe3258070104cd89fffa2f036280d0df68001ffb75940007fd6edbbbb1ff5bb6eeec80eeebc7a5a002f8abe967fbbdd9c119feef76704680b60c047a1ff4c0bb1e880a8ec966ddff178df9b77fc74f69f99ff1d3da7e680c9a301915ff9a67a645800e84c478dfefe97c9e3813197f4e66013a3b739980fa052b332005bf04ccc814f4d378e201b1107e388173066b73a023ff54dce80e0bf62a91fff6d92aa4810e15629fa00ac312a7e7fcf7fcd02dff3dff340b80d8c7d8ae9ffd6fb02ba7feaae9d3f5ffaaba74fd80ce2002f05ffac5babc180e7b6b31da0012b66c76803dc6f3ff9ffbba087fe80b9b52e109ff5ab0584280724db8662000324b19880d0df68001ffb75940007fe8bfd6355ffa2ff58d580d9ba4dd4dffdac4d7537ff2bcfd6fdffcaf3f5bf80b33d975e9ff40d1fd7a80b4cc91dedff470de77b7fe32d19a6dff8cb4669b80e0bf28879fff6d8421e803757aac8dffa1e3632380d9ba2bcadffdac44f2b80f8678ad96005579cb6580ece503a0600276fae8180e0bf62a91fff6d92aa481063da613e008cd2384f80d823694e5ffd46945397ff2bd39019ffcaf4e40680ece4c9fba00276ec7ee7fea89caf15ffaa272bc580b4cc9c0d1ff470e103480c00c8163dff740da58f803757d6591ffa1e4116480d823307c9ffd46861f280544f68279ff8b2b709e80d0df68001ffb75940007ff7875f039ffde1d7c0e80d955dd6d1ffd93315b47fc90212a15ff24084a8580b6457db29ff4cf196ca80ca7972fc9ff9dc16bf27fdf178e4fdff7c5e393f80b9b5599c1ff5ab1067080131ad1149ff10effc5280d40752841ffc3f8ea1080d9a09f27dffda5e1c9f81119abf66e00ba469d9b810e15629fa00ac312a7e80d823694e5ffd46945398168f298dde0217a603778004a22b0b6001288ac2d80d47d182edffc5d000bb7ff06f4be99ffc1bd2fa680b393e1489ff422b252280ccec20ef9ffa78c23be8046bb64281ffdf7248a080a1f3f6481fefbab792080669f1e961ffd46a4a587fedd650001ffb759400080e5cee7fb2000b173fec7fc7b73794dff1edcde5380da52de129ffdd27184a7fe2f1bf04dff8bc6fc137ff0b993d61ffc2e64f5880e6f9c73d6000fc2bcf57fbbdd90081feef7640208086dd14f61ffcacb3bd87fb9d56d82dfee755b60b7fee3e58635ffb8f9618d7fd3e526f85ff4f949be17fcf7fcd02dff3dff340b7ff2bd39019ffcaf4e4068004a22b0b6001288ac2d8118497be8200d5018fa07fbb5ace009feed6b380280dd1faf575ffe85a5d5d7fd52f71459ff54bdc5167fbd0bf1d71fef42fc75c8097ae0096a000e0eea5a7fc9020c079ff2408301e8050d2d4ea1ff7d3923a880d0df68001ffb75940007fe2f2e6a2dff8bcb9a8b812e875a1a2012df908687fd3e53b56dff4f94ed5b80a41a646d5ff044531b580bc676d159ff657954567fc5f9f5555ff17e7d555814f4d3ce5201b110939480372019e0dffa1051f8380ef6302dda003167ab7680ef23dd1fa00306b147e80f7e62e082005374582080d8c7d8ae9ffd6fb02ba80ece4c9fba00276ec7ee80d47d182edffc5d000bb7fbb5ace009feed6b38028180a8c507202767eb41c7fe7c98bdd5ff9f262f7580934154d75fec0e0f35d80e63abdeea000cc697ba800e3baefb9fefd7373ee81119ae4ec200ba4733b08070104cd89fffa2f03627fedd650001ffb759400080ddc3d81ddffeaeb00777fec5213f31ffb1484fcc80dd1fbf67dffe85a9d9f7fd4de1bb6dff53786edb7fd01a47bc1ff40691ef080d787a1335ffd1fa24cd7feaae7bc55ffaab9ef1580887157d9dffd11c47677fec523100dffb148c4037ff107872e9ffc41e1cba7fe7c9ba7f9ff9f26e9fe7feaae9d3f5ffaaba74fd7fea89caf15ffaa272bc57ff06f4be99ffc1bd2fa680dd1faf575ffe85a5d5d7fe7c98bdd5ff9f262f7580f008ca8f20033feca3c7fd01a715f9ff4069c57e7fab206b63dfeac81ad8f808871679edffd11c867b7ff06f13e9dffc1bc4fa7805f5749e09ffb74af78280d0df68001ffb75940007fe21afc83dff886bf20f809871bf891fed5a29e247ff0b9621c9ffc2e58872810d927678e00aa2579e380f20de3b62003c132ed87ff5b637a45ffd6d8de9180a8ec81b2dff178da6cb803f2afe725ffc130b1c980db46c51f1ffe0f6b47c80afaf74b65ff329972d980bc678c659ff6579d19680ce2002f05ffac5babc180b4cc9c0d1ff470e103480b393e1489ff422b25227fd52f71459ff54bdc51680934154d75fec0e0f35d7fd01a715f9ff4069c57e8144b90affe0186bfcbff811e87fee7e00edfb9b9f80404f72b01ffc5c282c080ca793e821ff9dc09a08805fc6f7dd1ffb909af7480d0df68001ffb75940007fc54e022f5ff153808bd80ed22be7f600286699fd7fbd0bee931fef42fba4c811505e55c600c7f33571811e882b48a00edfc4d227fd69a49101ff5a69244080e7b6c73960012b6bce58027b133981ff6349866080ed22d22f2002866e8bc80bc9a3e00dff6644980380e63a94416000cc5f10580e7b6b31da0012b66c7680c00c8163dff740da58f80ccec20ef9ffa78c23be7fbd0bf1d71fef42fc75c80e63abdeea000cc697ba7fab206b63dfeac81ad8f811e87fee7e00edfb9b9f8185cff7a56028b1b7e958027b136cd9ff6349933680ccec5a599ffa78d0966806a6c58661ffe39f3198803cb522001ffb759400080890d1db95ffd38b5ee580213f3b379ff4981a4de8086dd01b55ffcacaeed58044eea4749ffd83f49d2803f2af9615ffc1309d85808f4bd875dffec8649d7800e84d9025fefe981c09807aa59a16dff99ed505b8032f330cddff90517b37803104f3ba9ff889886ea803720076d5ffa104d5b5803dc6f3ff9ffbba087fe803757d6591ffa1e411648046bb64281ffdf7248a08097ae0096a000e0eea5a800e3baefb9fefd7373ee808871679edffd11c867b80404f72b01ffc5c282c08027b136cd9ff6349933680a887a4d160051757b4580131abb13dff10efa44f8059053a0d1ff9e02b83480d0df68001ffb75940007ff7875226dffde1d489b80d407a2c99ffc3fa2b268004a2132ce0012884cb380b64597d81ff4cf1ff6080b393b9f3dff422a87cf7fdf17c4775ff7c5f11dd810e151e68e00ac3019a38046bb701c5ffdf72787180d95609ea5ffd933c7a980d9a0cc071ffda5ed01c80d47d10c95ffc5cfe32580b9b52e109ff5ab0584280d823307c9ffd46861f280a1f3f6481fefbab79207fc9020c079ff2408301e81119ae4ec200ba4733b07ff06f13e9dffc1bc4fa780ca793e821ff9dc09a0880ccec5a599ffa78d096680131abb13dff10efa44f8168f2ed2c60217a754b180669f1e961ffd46a4a58805f5adc001ffb7594000805c9d42951ffac62da54807065a13c1fffb8454f08050d2d4ea1ff7d3923a8805f37464a9ffb6cae92a805fc6f7dd1ffb909af7480550936131ff8e12a84c80724db8662000324b1988059053a0d1ff9e02b834807065a13c1fffb8454f0805b30ab779ffa6b07dde8070104cd89fffa2f036280724db8662000324b19880544f68279ff8b2b709e80669f1e961ffd46a4a588050d2d4ea1ff7d3923a88070104cd89fffa2f0362805f5749e09ffb74af782805fc6f7dd1ffb909af74806a6c58661ffe39f31988059053a0d1ff9e02b83480669f1e961ffd46a4a58806ee146791fff572e9e4800000000020000000000800000000020000000000800000000020000000000800000000020000000000800000000020000000000800000000020000000000800000000020000000000800000000020000000000800000000020000000000800000000020000000000800000000020000000000800000000020000000000800000000020000000000800000000020000000000800000000020000000000800000000020000000000800000000020000000000800000000020000000000800000000020000000000802940fe70e00a503f9c38000efc295a0003bf0a56803cd17ec6e00f345fb1b7ff71605f35ffdc5817cd7ff266754f9ffc999d53e7ffe5272731fff949c9cc8004279a33e00109e68cf8009d81bd420027606f507fd1bbb5bfdff46eed6ff7f9bceae559fe6f3ab9567ff5f684a2dffd7da128b8010160ee920040583ba4801a3f3e73e0068fcf9cf7ff001cb7bdffc0072def7fe55e0c3a9ff957830ea7ff6b544c81ffdad513208006a78ed72001a9e3b5c8000000000200000000008000efc295a0003bf0a56804fa3654fa013e8d953e8018af2946e0062bca51b7fb8bb92b5dfee2ee4ad77fbe235db59fef88d76d67fee0af7475ffb82bdd1d802aab5f44a00aaad7d127ff513a45a9ffd44e916a7ffc04059ddfff01016777fb869b1231fee1a6c48c7fe0a586da5ff82961b69800aa15c6da002a8571b68013b4ba6d2004ed2e9b47faae0e61c9feab8398727fe40e8f601ff903a3d807ff0c5c0c71ffc317031c7ff008a0b0dffc02282c3800000000020000000000803cd17ec6e00f345fb1b8018af2946e0062bca51b80719ffbd3201c67fef4c7fdc8f34141ff723cd0507fcb9127805ff2e449e017ffeb658e59fffad963968006a3a0d26001a8e834980125641e1200495907847fb81cadb21fee072b6c87f4bcffdcf1fd2f3ff73c7fe79155a09ff9e455682801a1d1f04a0068747c128030648a6d600c19229b57fd3c447d55ff4f111f557fcde75c8d1ff379d72347febd0c4b81ffaf4312e08002c1b16c2000b06c5b08000000000200000000007ff71605f35ffdc5817cd7fb8bb92b5dfee2ee4ad77fdc8f34141ff723cd05080a191e36b60286478dad80c2245e07e030891781f801f7b0e7d2007dec39f47fd3a8f2cd1ff4ea3cb348031054146a00c415051a7fc1eee98bdff07bba62f809a07726d202681dc9b47fd554da631ff5553698c7fc4f154bfdff13c552ff7fc78dddcf5ff1e37773d8060be28f4e0182f8a3d38038b83726600e2e0dc997ff34cf1721ffcd33c5c8800b721ea52002dc87a948000000000200000000007ff266754f9ffc999d53e7fbe235db59fef88d76d67fcb9127805ff2e449e0180c2245e07e030891781f816c8bcc57e05b22f315f800e194bc460038652f11800ef551c52003bd547148031cc8492600c73212497f8b6c25295fe2db094a580a0046f37a028011bcde7f9c0efc649fe703bf1927fbf818b67dfefe062d9f7fa1dad16a1fe876b45a88084a71168202129c45a0805014c300e0140530c037fe8226bd21ffa089af487ff8c227d21ffe3089f488000000000200000000007ffe5272731fff949c9cc7fee0af7475ffb82bdd1d7ffeb658e59fffad96396801f7b0e7d2007dec39f4800e194bc460038652f11802d0806c7600b4201b1d7fb2a7e8aadfeca9fa2ab801abccf4d6006af33d357fff62570f1fffd895c3c803bf4247da00efd091f67ff96032e8dffe580cba37feca7aaf2dffb29eabcb7ff4986b0d1ffd261ac34800ab785a12002ade16848010786adfa0041e1ab7e7ffa08541c1ffe82150708007bea9542001efaa5508000000000200000000008004279a33e00109e68cf802aab5f44a00aaad7d128006a3a0d26001a8e83497fd3a8f2cd1ff4ea3cb34800ef551c52003bd547147fb2a7e8aadfeca9fa2ab80d14d560fe034535583f7fc88e2e641ff2238b9907fe1415750dff85055d437f6e110f2d9fdb8443cb67fe94f6ce35ffa53db38d801b9d54a92006e7552a48011136106e00444d841b7ffda83dbedfff6a0f6fb7fe3f1ec915ff8fc7b24580081c25be200207096f87fef23b2901ffbc8eca408000000000200000000008009d81bd420027606f507ff513a45a9ffd44e916a80125641e1200495907848031054146a00c415051a8031cc8492600c7321249801abccf4d6006af33d357fc88e2e641ff2238b990803ec4a77fe00fb129dff7fd96a025f5ff65a8097d802bb877dd200aee1df747fda9cc22f5ff6a7308bd7fe6ef50e71ff9bbd439c7ff1f64d419ffc7d93506800424ff032001093fc0c800e81f012a003a07c04a7fedb527f61ffb6d49fd87ffcbee3e09fff2fb8f828000000000200000000007fd1bbb5bfdff46eed6ff7ffc04059ddfff01016777fb81cadb21fee072b6c87fc1eee98bdff07bba62f7f8b6c25295fe2db094a57fff62570f1fffd895c3c7fe1415750dff85055d437fd96a025f5ff65a8097d8080198580e02006616038050c1333de014304ccf7804ae943b76012ba50edd800f609ba9a003d826ea67fff4324d95fffd0c93657ff4694dc5dffd1a5371780061754b9600185d52e58022e41aad2008b906ab47fffc928d0dffff24a3438000000000200000000007f9bceae559fe6f3ab9567fb869b1231fee1a6c48c7f4bcffdcf1fd2f3ff73c809a07726d202681dc9b480a0046f37a028011bcde803bf4247da00efd091f67f6e110f2d9fdb8443cb6802bb877dd200aee1df748050c1333de014304ccf781d1fba1bd20747ee86f47ffa8a00e11ffea2803847f97291c399fe5ca470e67f900128335fe4004a0cd80470d15e56011c3457958067f3468e2019fcd1a387ffa49b1021ffe926c4088004d729d4a00135ca7528000000000200000000007ff5f684a2dffd7da128b7fe0a586da5ff82961b697fe79155a09ff9e4556827fd554da631ff5553698c7f9c0efc649fe703bf1927ff96032e8dffe580cba37fe94f6ce35ffa53db38d7fda9cc22f5ff6a7308bd804ae943b76012ba50edd7ffa8a00e11ffea28038480612adecfe0184ab7b3f80184e554e200613955388012ecb6142004bb2d8508016d2b0e2a005b4ac38a7ffa7a3ec15ffe9e8fb05801d71ecbc20075c7b2f080091ff985a00247fe6168000000000200000000008010160ee920040583ba4800aa15c6da002a8571b6801a1d1f04a0068747c127fc4f154bfdff13c552ff7fbf818b67dfefe062d9f7feca7aaf2dffb29eabcb801b9d54a92006e7552a47fe6ef50e71ff9bbd439c800f609ba9a003d826ea67f97291c399fe5ca470e680184e554e200613955388040548cd2201015233488017d1b0222005f46c0887fda00d49c9ff680352727fd98ddb5ddff66376d77801126b8b5200449ae2d47ffaff87f9dffebfe1fe7800000000020000000000801a3f3e73e0068fcf9cf8013b4ba6d2004ed2e9b48030648a6d600c19229b57fc78dddcf5ff1e37773d7fa1dad16a1fe876b45a87ff4986b0d1ffd261ac348011136106e00444d841b7ff1f64d419ffc7d935067fff4324d95fffd0c93657f900128335fe4004a0cd8012ecb6142004bb2d8508017d1b0222005f46c088803e8cc892e00fa33224b7fd24e63d9dff49398f677fcb51c5801ff2d4716007fff0046131fffc01184c80068adaabe001a2b6aaf8000000000200000000007ff001cb7bdffc0072def7faae0e61c9feab8398727fd3c447d55ff4f111f558060be28f4e0182f8a3d38084a71168202129c45a0800ab785a12002ade16847ffda83dbedfff6a0f6fb800424ff032001093fc0c7ff4694dc5dffd1a5371780470d15e56011c3457958016d2b0e2a005b4ac38a7fda00d49c9ff680352727fd24e63d9dff49398f67815668821ee0559a2087b8045a2764aa011689d92a80098e33e32002638cf8c7ff5ffc32cdffd7ff0cb38000000000200000000007fe55e0c3a9ff957830ea7fe40e8f601ff903a3d807fcde75c8d1ff379d72348038b83726600e2e0dc99805014c300e0140530c038010786adfa0041e1ab7e7fe3f1ec915ff8fc7b245800e81f012a003a07c04a80061754b9600185d52e58067f3468e2019fcd1a387ffa7a3ec15ffe9e8fb057fd98ddb5ddff66376d777fcb51c5801ff2d4716008045a2764aa011689d92a808d4caf156023532bc558001f6ccf420007db33d07ff0d18ddf9ffc346377e8000000000200000000007ff6b544c81ffdad513207ff0c5c0c71ffc317031c7febd0c4b81ffaf4312e07ff34cf1721ffcd33c5c87fe8226bd21ffa089af487ffa08541c1ffe821507080081c25be200207096f87fedb527f61ffb6d49fd88022e41aad2008b906ab47ffa49b1021ffe926c408801d71ecbc20075c7b2f0801126b8b5200449ae2d47fff0046131fffc01184c80098e33e32002638cf8c8001f6ccf420007db33d0802779e8142009de7a0507ffe3012791fff8c049e48000000000200000000008006a78ed72001a9e3b5c7ff008a0b0dffc02282c38002c1b16c2000b06c5b0800b721ea52002dc87a947ff8c227d21ffe3089f488007bea9542001efaa5507fef23b2901ffbc8eca407ffcbee3e09fff2fb8f827fffc928d0dffff24a3438004d729d4a00135ca75280091ff985a00247fe6167ffaff87f9dffebfe1fe780068adaabe001a2b6aaf7ff5ffc32cdffd7ff0cb37ff0d18ddf9ffc346377e7ffe3012791fff8c049e48037c40c94600df1032518009cb5c001fffc97e0008001f774001fffc97e000800580ec001fffc97e000800524ee001fffc97e0008005add8001fffc97e00080085650001fffc97e00080047cc4001fffc97e000800580ec001fffc97e000800910d6001fffc97e00080036834001fffc97e00080036834001fffc97e00080057f2a001fffc97e00080046234001fffc97e0008005add8001fffc97e0008005add8001fffc97e00080015dbe001fffc97e00080053330001fffc97e0008001f774001fffc97e0008016cb134560035e7ad157ff7fedd9e5ffcf75c6798011174265a00267d6196800276ac495fff8c091257ffe832fe39ffe8f29f8e8002effea35fff0909a8d8004a23ec8a0002034b228004b1136ce00049445b37ff76f1fda9ffcf75cf6a8004125a632000202b98c800f68ca10200267d60408009166db32000f5926cc7ffe8328e91ffe8f283a47ff3feedf41ffbee197d08009bbcdef2000494afbc8002c419e21fff8afb788800580ec001fffc97e0007ff7fedd9e5ffcf75c6798058458fa6a013680ae9a800b760644a00109c81127fd5ddf2c0dff4e820b037ffaf3fc995ffd83852658003df7c36a000017c0da8033419e08600a270e82180059305fb1ffffca5fec800017ff249fff496cc927fe155e0dd5ff798e53757fe7f4bbf29ff9797e7ca80094bb8cf5ffff14333d7fcb43400ddff241740377ffa2426a75ffdf9ada9d7ff53a1fc65ffc6c9a71980051afac75fffc370b1d800524ee001fffc97e0008011174265a00267d6196800b760644a00109c811280451fb9b4e00f14e4ed38001fc70f8dfffa97cbe37ff5463e56dffbd1d215b80028200835fff1c2ba0d80084a8feb60003eea7ad8010a5c968a002a9b4da27fe7bf24e99ff97979ba680019361c25fffee88f097fecceb4a39ffa08fea8e800b4207c66000fcc87197ff7581cf4dffd0067bd37ff2ba341b1ffbd8ed86c7ffc5b66879ffd8dee21e8003dd3cd49fffa2a2b528005add8001fffc97e000800276ac495fff8c091257fd5ddf2c0dff4e820b038001fc70f8dfffa97cbe3805da2d95be014bf5d56f8043db2b16e00ef78fc5b8009727235e000a9a68d77ff463fa6e5ffc89a29b9800f891d51200211add447fd9163a739ff4e8249ce7ff79c6ef79ffc89b1bde8004ff3f1e1fffa9834787ff2afc7eb1ffc6443fac804683db0c200ef79dc308037855d75200b37fe5d4800d27219ae00211b8e6b80054f0a0020002db780080085650001fffc97e0007ffe832fe39ffe8f29f8e7ffaf3fc995ffd83852657ff5463e56dffbd1d215b8043db2b16e00ef78fc5b8094559422e0226c0c08b800d6686862001a6aba18800c72656fa001e31f5be800c4317bea000960e6fa7fcbd2fe20dff241738837fdaaeab9d5ff5f85ee757ffa5adcfb9ffd006abee7ff3760f879ffbebb7e1e802512b64fa007457293e803e849ff8200da1ecfe0800b835008e00252e2823800594fccc20003f3433080047cc4001fffc97e0008002effea35fff0909a8d8003df7c36a000017c0da80028200835fff1c2ba0d8009727235e000a9a68d7800d6686862001a6aba18800ead1c97a001f85125e7ffd4154599ffe59f2166800892e7082000a0654208003df7bafa000017bebe7ffd4184d51ffe59fe354800281df031fff1c2340c80019a6828dfff70370a3800d666eae6001a6a5ab9800d5deca4e001a485293800892d6b42000a0612d08004eff81fe00015f307f800580ec001fffc97e0008004a23ec8a0002034b228033419e08600a270e82180084a8feb60003eea7ad7ff463fa6e5ffc89a29b9800c72656fa001e31f5be7ffd4154599ffe59f2166805495f390a0127c23e427ffc06a9b29ffd998eeca7fe1561642dff798f290b7fc98085d05ff1a38e7418001c8f1b71fffee8bedc800d0d61e42000e1ad7907fda1ee17f1ff5f85c5fc7fee28da0d1ffafada8347fff855e1c9ffeff6a0728003c47af31fff6dd0bcc800910d6001fffc97e0008004b1136ce00049445b380059305fb1ffffca5fec8010a5c968a002a9b4da2800f891d51200211add44800c4317bea000960e6fa800892e7082000a0654207ffc06a9b29ffd998eeca802d67a836a008df328da7ff53a555a5ffc6ca7d697fff85853c5ffeff73cf17ffc90c4ba9ffd8de4aea80036e22249fffbb1b09280108df56ca00252e3db2800c1573e8600134c37a17ff769d49e1ffd4c83a7880050c1090dfffee57a4380036834001fffc97e0007ff76f1fda9ffcf75cf6a800017ff249fff496cc927fe7bf24e99ff97979ba67fd9163a739ff4e8249ce7fcbd2fe20dff241738838003df7bafa000017bebe7fe1561642dff798f290b7ff53a555a5ffc6ca7d698058458f71a013680adc6803341722f200a27038bc800b408d8a200109cae288003d609265ffff1414997ffb83c42a5ffd83870a97ffd5c68105ffdf9b0041800592f489dffffca1a2780051afac75fffc370b1d80036834001fffc97e0008004125a632000202b98c7fe155e0dd5ff798e537580019361c25fffee88f097ff79c6ef79ffc89b1bde7fdaaeab9d5ff5f85ee757ffd4184d51ffe59fe3547fc98085d05ff1a38e7417fff85853c5ffeff73cf1803341722f200a27038bc805495e6db60127c20b6d8008150463a0003ee898e800797ba5be000e1ad96f800d0253236001e32ac8d7ff16126079ffafadf81e7ffc06c48c1ffd9995a308003c47af31fff6dd0bcc80057f2a001fffc97e000800f68ca10200267d60407fe7f4bbf29ff9797e7ca7fecceb4a39ffa08fea8e8004ff3f1e1fffa9834787ffa5adcfb9ffd006abee800281df031fff1c2340c8001c8f1b71fffee8bedc7ffc90c4ba9ffd8de4aea800b408d8a200109cae288008150463a0003ee898e8044ea211f200f14dfc7c8007208cb62000fcc4ad87ff5a080321ffbd1d38c87ff5bd0be79ffbd8f679e80107045c02002a9b4f008003dd3cd49fffa2a2b5280046234001fffc97e0008009166db32000f5926cc80094bb8cf5ffff14333d800b4207c66000fcc87197ff2afc7eb1ffc6443fac7ff3760f879ffbebb7e1e80019a6828dfff70370a3800d0d61e42000e1ad79080036e22249fffbb1b0928003d609265ffff141499800797ba5be000e1ad96f8007208cb62000fcc4ad88015156c366002e3b00d97ff0cd77cf5ffbebaff3d7fe24969b01ff84aac6c0800392cbd39fffbb1774e8004ebcdb69fffb7a56da8005add8001fffc97e0007ffe8328e91ffe8f283a47fcb43400ddff241740377ff7581cf4dffd0067bd3804683db0c200ef79dc30802512b64fa007457293e800d666eae6001a6a5ab97fda1ee17f1ff5f85c5fc80108df56ca00252e3db27ffb83c42a5ffd83870a9800d0253236001e32ac8d7ff5a080321ffbd1d38c87ff0cd77cf5ffbebaff3d8094565a6f60226c3d9bd80412d43bea00da1f7efa8007388341a0009611506800594fccc20003f343308005add8001fffc97e0007ff3feedf41ffbee197d07ffa2426a75ffdf9ada9d7ff2ba341b1ffbd8ed86c8037855d75200b37fe5d4803e849ff8200da1ecfe0800d5deca4e001a4852937fee28da0d1ffafada834800c1573e8600134c37a17ffd5c68105ffdf9b00417ff16126079ffafadf81e7ff5bd0be79ffbd8f679e7fe24969b01ff84aac6c080412d43bea00da1f7efa806ba0555f60183ebc57d8009b34b20600134c34818004104a76dfffde079db80015dbe001fffc97e0008009bbcdef2000494afbc7ff53a1fc65ffc6c9a7197ffc5b66879ffd8dee21e800d27219ae00211b8e6b800b835008e00252e2823800892d6b42000a0612d07fff855e1c9ffeff6a0727ff769d49e1ffd4c83a78800592f489dffffca1a277ffc06c48c1ffd9995a3080107045c02002a9b4f00800392cbd39fffbb1774e8007388341a00096115068009b34b20600134c3481802d678cc4a008df2bb1280050c1090dfffee57a4380053330001fffc97e0008002c419e21fff8afb78880051afac75fffc370b1d8003dd3cd49fffa2a2b5280054f0a0020002db7800800594fccc20003f343308004eff81fe00015f307f8003c47af31fff6dd0bcc80050c1090dfffee57a4380051afac75fffc370b1d8003c47af31fff6dd0bcc8003dd3cd49fffa2a2b528004ebcdb69fffb7a56da800594fccc20003f343308004104a76dfffde079db80050c1090dfffee57a4380098f4ba86000e084ea1801dafb4001fff5aca000800473be001fff5aca000801dafb4001fff5aca0008008a1aa001fff5aca000800f9e88001fff5aca0008017fa60001fff5aca000800045d2001fff5aca000801dafb4001fff5aca0008006ef7c001fff5aca000801553dc001fff5aca000801553dc001fff5aca000800f9e88001fff5aca000801553dc001fff5aca000800045d2001fff5aca000801dafb4001fff5aca000800ca4d0001fff5aca000800f9e88001fff5aca000800f9e88001fff5aca0007ffe93a4001fff5aca000801dafb4001fff5aca000800d8d6e001fff5aca000800473be001fff5aca00080224b0b54200243c55507ffe306f431ffdc9f650c801e6a553c20014b97cf07ffe3074b95ffdc9f7ae57ffebc5cbb5ffdecf1aed801e6a5dc3a0014b99f0e7ffebc6f761ffdecf65d8801c8a1cf220011da8bc87ffe3051b35ffdc9eeecd7ffebc5f035ffdecf240d7ffebc6c175ffdecf585d7ff7f52f475ffc3b2651d801e6a54f520014b97bd47ffebc5bb79ffdecf16de801c8a331560011dae4557ffebc75671ffdecf7d9c7ff7f4ed909ffc3b15e42801c8a276820011dab5a07ff7f50f4f1ffc3b1e53c800d8824929fff5977a4a801dafb4001fff5aca0007ffe306f431ffdc9f650c8049646372e00a47f5dcb800a5ce0dfdfffc997b7f800781131e1ffd536cc788014d29c995ffe90d92657ff8caeb099ffd7c10426803047393a200400ab4e88006bec52e5fff4e9c4b9800d366b80dffd536de0380122bd0db1ffe90c736c80068e61ba1ffd16c06e880178572f7dfffe72fbdf7ff8caca1b1ffd7c0806c8030475a56e00400b395b800c740a32dfff4e988cb80068e6a075ffd16c281d8011d03880dfffe7362037ff4cb93621ffce8c5d8880289accfca00215903f2800db3be765fff645e1d98008a1aa001fff5aca000801e6a553c20014b97cf0800a5ce0dfdfffc997b7f8030adce18e004d0fb0637ff8caedf85ffd7c10fe17ffb78399f1ffc106de7c801852531ba000d11246e800a461bebdfffc3e67af802279f54020018e23d007ff8cac5245ffd7c06c917ff31c64685ffc106e9a17ff67b45049ffce826c127ff2e96b6f9ffc03b05be8018525610e000d113043800a4606ef9fffc3e13be802279f42760018e2389d7ff67b3b70dffce8245c37ff2e9509cdffc03a9a738016f8ed9ca000c4d7e727ff9db9b2a9ffba9464aa800ded69b6dfff72c8edb800f9e88001fff5aca0007ffe3074b95ffdc9f7ae5800781131e1ffd536cc787ff8caedf85ffd7c10fe18049647cd9a00a47fc3668027eb7cbce00400b22f3800a5cf03ddfffc99b8f7800c769aac9ffe90ceab280041843ca9fff4e9cf2a800fdce2069ffd536a81a800eea2dc89ffd16bd722801a87a77c9ffe90c6df2801a2bfe52dfffe73194b800126b4b85ffd7c0cae180068e66eb9ffd16c1bae7ff4cb87059ffce8c2c168030475ef6200400b4bd880289ac6f2a002158ebca800c74178bdfff4e9be2f8011d02c38dfffe7330e3800db3be765fff645e1d98017fa60001fff5aca0007ffebc5cbb5ffdecf1aed8014d29c995ffe90d92657ffb78399f1ffc106de7c8027eb7cbce00400b22f3805692be2a200d938c8a88001ea3796dfffc3e365b801186fa509ffdbdf09428009ada89bdffe9d0026f80068e7a821ffd16c6a087ffb37361fdffa40f587f80142504795fff0f141e5800f447ab09fff4446ac27ff67b56dc9ffce82b3728016cb95245fff0f174917ff966ed715ffbf8a65c580250531252003471f494802dbfce22a00575c688a8001bd83e8dffeb7ecfa3801d5069092000b04c424800d60fa515fff4fad145800045d2001fff5aca000801e6a5dc3a0014b99f0e7ff8caeb099ffd7c10426801852531ba000d11246e800a5cf03ddfffc99b8f78001ea3796dfffc3e365b8030ada8362004d0f18d87ff31c722f1ffc10720bc801a1e191460018e22c51800126a369dffd7c085a77ffed730e95ffce82bba57ffb78425a5ffc10701697ffb4535141ffc03acc508020ae2e226000d1130897ff67b3d5d9ffce824d768016f8ec6d6000c4d79b5800a4624649fffc3e89927ff9db93471ffba94451c802279fcc3e0018e25b0f7ff2e9554ddffc03aad37800ded69b6dfff72c8edb801dafb4001fff5aca0007ffebc6f761ffdecf65d8803047393a200400ab4e8800a461bebdfffc3e67af800c769aac9ffe90ceab2801186fa509ffdbdf09427ff31c722f1ffc10720bc805692dc27e00d939409f8003f8384f5ffe9cf913d800c43cfff1ffd16c6ffc80142515895fff0f186257ffb371e3fdffa40ef8ff8014f9f73c1fff4450cf07ff67b3f921ffce825648802d6106eba003471ebae800a194bad9ffeb7e8eb6800e6fbf761fff0f17dd88014f474ef6000b0453bd7ff10b04769ffbf8a21da80361bb692200575caa48800d60fa515fff4fad1458006ef7c001fff5aca000801c8a1cf220011da8bc88006bec52e5fff4e9c4b9802279f54020018e23d0080041843ca9fff4e9cf2a8009ada89bdffe9d0026f801a1e191460018e22c518003f8384f5ffe9cf913d802dc5d8186003aa720617ff4cb7d105ffce8c04417ff10b1226dffbf8a589b7ff6c08499dffbf8ad2677fe243ddffdff846d87ff8016f8f7086000c4da421800463f0d39ffeb7e734e801bbc1d0b6000955842d8001bd70355ffeb7e80d57ffd5a6c8ddffd9f272378019159e1e20009559878800000d2059ffd9f1f816800e2de34f5fff82e753d801553dc001fff5aca0007ffe3051b35ffdc9eeecd800d366b80dffd536de037ff8cac5245ffd7c06c91800fdce2069ffd536a81a80068e7a821ffd16c6a08800126a369dffd7c085a7800c43cfff1ffd16c6ffc7ff4cb7d105ffce8c04418049648037200a47fd0dc8030474183a00400ad60e802a91eb72e00400acdcb80289acfc9a0021590f26800a5cd02adfffc9938ab80122bf4a5dffe90d029780041839fd1fff4e9a7f48014d27dbc5ffe90d16f1801a2c15369fffe7374da8006bec38bdfff4e9be2f8017858038dfffe7330e3800db3be765fff645e1d9801553dc001fff5aca0007ffebc5f035ffdecf240d80122bd0db1ffe90c736c7ff31c64685ffc106e9a1800eea2dc89ffd16bd7227ffb37361fdffa40f587f7ffed730e95ffce82bba580142515895fff0f186257ff10b1226dffbf8a589b8030474183a00400ad60e805692b7c7200d938af1c8027aba4442003471b11080361b92d2a00575c1b4a800a461048dfffc3e3923800ee094cbdffdbdf832f800151bfa11ffe9cfbe848016cb694ddfff0f0c5378017a040b59fff44422d680046407e8dffeb7ecfa3801aa9e5092000b04c424800d60fa515fff4fad145800f9e88001fff5aca0007ffebc6c175ffdecf585d80068e61ba1ffd16c06e87ff67b45049ffce826c12801a87a77c9ffe90c6df280142504795fff0f141e57ffb78425a5ffc10701697ffb371e3fdffa40ef8ff7ff6c08499dffbf8ad267802a91eb72e00400acdcb8027aba4442003471b110805692e945600d93975158030663381a00575bee06800a460b479fffc3e251e800e6fb211dfff0f148477ffc0820d19ffeb7e934680173c53aedffdbdf1ebb802305cf576000b050d5d8009ada3bc9ffe9cfeef2800f4479611fff4446584800d60fa515fff4fad145801553dc001fff5aca0007ff7f52f475ffc3b2651d80178572f7dfffe72fbdf7ff2e96b6f9ffc03b05be801a2bfe52dfffe73194b800f447ab09fff4446ac27ffb4535141ffc03acc508014f9f73c1fff4450cf07fe243ddffdff846d87ff80289acfc9a0021590f2680361b92d2a00575c1b4a8030663381a00575bee06806c5ddc77201306541dc7ff9db7e845ffba93f211801aa9f76be000b050daf7ffd5a6252dffd9f2494b801d504b192000b044c648016a3ee729fff052d9ca800000e0b29ffd9f232ca8013fd56d15fff0528b45800bf7bdde1ffef55df78800045d2001fff5aca000801e6a54f520014b97bd47ff8caca1b1ffd7c0806c8018525610e000d113043800126b4b85ffd7c0cae17ff67b56dc9ffce82b3728020ae2e226000d1130897ff67b3f921ffce8256488016f8f7086000c4da421800a5cd02adfffc9938ab800a461048dfffc3e3923800a460b479fffc3e251e7ff9db7e845ffba93f2118030adbe396004d0f70e57ff31c5b02dffc106c40b801a1e1d66a0018e23d9a7ffb7854195ffc10748657ffb4538341ffc03ad8d0802279fcc3e0018e25b0f7ff2e9554ddffc03aad37800ded69b6dfff72c8edb801dafb4001fff5aca0007ffebc5bb79ffdecf16de8030475a56e00400b395b800a4606ef9fffc3e13be80068e66eb9ffd16c1bae8016cb95245fff0f174917ff67b3d5d9ffce824d76802d6106eba003471ebae800463f0d39ffeb7e734e80122bf4a5dffe90d0297800ee094cbdffdbdf832f800e6fb211dfff0f14847801aa9f76be000b050daf7ff31c5b02dffc106c40b805692bea2e00d938ca8b8009ad81fa9ffe9cf67ea7ffb3735289ffa40f54a2800f4496475fff444d91d7ff10b04769ffbf8a21da80361bb692200575caa48800d60fa515fff4fad145800ca4d0001fff5aca000801c8a331560011dae455800c740a32dfff4e988cb802279f42760018e2389d7ff4cb87059ffce8c2c167ff966ed715ffbf8a65c58016f8ec6d6000c4d79b5800a194bad9ffeb7e8eb6801bbc1d0b6000955842d80041839fd1fff4e9a7f4800151bfa11ffe9cfbe847ffc0820d19ffeb7e93467ffd5a6252dffd9f2494b801a1e1d66a0018e23d9a8009ad81fa9ffe9cf67ea802dc5f5c2e003aa7970b7ff10b10799ffbf8a51e67fe243a529dff846ca4a78013604a1e200095598788005b626059ffd9f1f816800e2de34f5fff82e753d800f9e88001fff5aca0007ffebc75671ffdecf7d9c80068e6a075ffd16c281d7ff67b3b70dffce8245c38030475ef6200400b4bd880250531252003471f494800a4624649fffc3e8992800e6fbf761fff0f17dd88001bd70355ffeb7e80d58014d27dbc5ffe90d16f18016cb694ddfff0f0c53780173c53aedffdbdf1ebb801d504b192000b044c647ffb7854195ffc10748657ffb3735289ffa40f54a27ff10b10799ffbf8a51e6805692e157e00d939555f80361bc007600575cd01d8009ada3bc9ffe9cfeef2800f4479611fff4446584800d60fa515fff4fad145800f9e88001fff5aca0007ff7f4ed909ffc3b15e428011d03880dfffe7362037ff2e9509cdffc03a9a7380289ac6f2a002158ebca802dbfce22a00575c688a7ff9db93471ffba94451c8014f474ef6000b0453bd7ffd5a6c8ddffd9f27237801a2c15369fffe7374da8017a040b59fff44422d6802305cf576000b050d5d8016a3ee729fff052d9ca7ffb4538341ffc03ad8d0800f4496475fff444d91d7fe243a529dff846ca4a780361bc007600575cd01d806c5e2c48a01306681228005b634b29ffd9f232ca800e4802d15fff0528b45800bf7bdde1ffef55df787ffe93a4001fff5aca000801c8a276820011dab5a07ff4cb93621ffce8c5d888016f8ed9ca000c4d7e72800c74178bdfff4e9be2f8001bd83e8dffeb7ecfa3802279fcc3e0018e25b0f7ff10b04769ffbf8a21da8019159e1e200095598788006bec38bdfff4e9be2f80046407e8dffeb7ecfa38009ada3bc9ffe9cfeef2800000e0b29ffd9f232ca802279fcc3e0018e25b0f7ff10b04769ffbf8a21da8013604a1e200095598788009ada3bc9ffe9cfeef28005b634b29ffd9f232ca802dc5e5fce003aa757f37fe243d2ec5ff846d5bb1800e2de34f5fff82e753d801dafb4001fff5aca0007ff7f50f4f1ffc3b1e53c80289accfca00215903f27ff9db9b2a9ffba9464aa8011d02c38dfffe7330e3801d5069092000b04c4247ff2e9554ddffc03aad3780361bb692200575caa48800000d2059ffd9f1f8168017858038dfffe7330e3801aa9e5092000b04c424800f4479611fff44465848013fd56d15fff0528b457ff2e9554ddffc03aad3780361bb692200575caa488005b626059ffd9f1f816800f4479611fff4446584800e4802d15fff0528b457fe243d2ec5ff846d5bb1806c5da81260130647049800bf7bdde1ffef55df78800d8d6e001fff5aca000800d8824929fff5977a4a800db3be765fff645e1d9800ded69b6dfff72c8edb800db3be765fff645e1d9800d60fa515fff4fad145800ded69b6dfff72c8edb800d60fa515fff4fad145800e2de34f5fff82e753d800db3be765fff645e1d9800d60fa515fff4fad145800d60fa515fff4fad145800bf7bdde1ffef55df78800ded69b6dfff72c8edb800d60fa515fff4fad145800e2de34f5fff82e753d800d60fa515fff4fad145800bf7bdde1ffef55df78800e2de34f5fff82e753d800bf7bdde1ffef55df78800e7f70525fff974a949800000000020000000000
def oneIdxB : Nat := 0x39ab6a4eb39188321ef33c4a28caf08c20
def oneValB : Nat := 0x80000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000002000000000080000000002000a9e31ca7ffc238f9cdffed854db77fffed3b8e2000a72cd5c7ffd540a3f2000b7e805c8000e08d4a9fffc053ec27ffa44b592e0001108f367ffff115e9dfff3ac130e8000d5767360001925ca380000000001fff08e3e73800927ac99e000153655c800151bfa49ffee6070527ffbaf1e771fffd16d5077ffea99d289fffd98880a8008f87ec45fffa6c9d037fffde1d71a000d445e3a8000fbe7fd5fffe129e0d80000000001ffed854db7800054d95720050f5312f7ffdc2ba3a9fff1857286801509befe5ffcd7f0cfc7ffec418fee0017252b04800971e6af200058f16058000587269e001f8c23457ffab1aa7e9fffc74af6280000000001ffffb4ee38800151bfa49fff70ae8ea8001c629b49fffc8881a87ffd46b7b2a0004cc1d2c8000203721dfff18122cf8000fbab181ffffa8a0628000a0e04a9fff8c786f17fff84ac93a0000753f4080000000002000a72cd5c7ffb981c149fff18572867fff22206a20013334df47ffe4e26aca000a81a1e180005e46df600029eef037ff88beb8c60000a5b9017fff929c1cdfff8f20e4980011d9aa4a0000e35bea80000000001fff55028fc7ffbaf1e772005426fbf97ffd46b7b29fff9389ab2801b6788295ffc2ab66937fff60b30620019ce1bb68005b3a3822000717af0a80006da7992001cf36cce7ffa1873a49fffcbc093e80000000002000b7e805c7fff45b541dffcd7f0cfc800133074b2000a81a1e17ff0aad9a4e00285a70708000afd0dc5fff14207987ff914b0515fffdd4bb657fffe9d7d09ffe95794558002f358e860002b14f0380000000002000382352a7ffea99d289fffb1063fb8000203721e0001791b7d7fff60b30620002bf43718005cb69b29ffead275a77ffe36868b200056165e07fff92255e1ffe8298d03800192b28ea00027cc27480000000001fffc053ec27fff662202a0017252b047ffc6048b3e00029eef0380067386ed9fff14207987ffab49d69e003589ffd380006fc7cd1fffa4b9e2f7ffed3ab416002796d56e7fff6201e11fffca8c08680000000001ffe912d64b8008f87ec460025c79abc8000fbab181ffe22fae318005b3a3821ffe452c1457ffe36868b20001bf1f34800f3bec261fffd5f154c80001da14e20018925c417ffe7a02389fffcba4cf0800000000020001108f367ffe9b2740e00058f16057fffea2818a0000a5b9018001c5ebc29fffdd4bb6580015859781fffa4b9e2f7fff57c5532000b93defb8000313c4b1ffe3365072800001168ee00015bfb1780000000001ffffc457a77fffde1d71a000161c9a78000a0e04a9fffe4a707380006da7991ffffa75f427fff92255e1fffb4ead0580001da14e20000c4f12c8001f8800fa0004e16fc77ffb7590dc2000097613e80000000001fff3ac130e800351178ea001f8c23457ffe31e1bc5fff8f20e4980073cdb339ffe95794557ffa0a6340e002796d56e80062497105ffe33650728001385bf1e007d225b667ff6cc1d575fff8ea3ceb80000000002000355d9cd8000fbe7fd5ffeac6a9fa7fff84ac93a0004766a927ffa1873a4a000bcd63a1800192b28e9fffd8807847ffe7a0238a0000045a3b7ffb7590dc1ffdb30755d800e5a5b735ffff437f93800000000020001925ca37fff84a7835fffc74af6280001d4fd020000e35bea7fff2f024fa0002b14f0380009f309d1fffca8c0867fff2e933c200015bfb17800025d84f9fff8ea3ceb7fffd0dfe4e00026147a1
def maskB : Nat := 0x7ffcbef
def blocksB : List Blk := [blkB000, blkB010, blkB012, blkB020, blkB022, blkB121, blkB122, blkB222]
def tabB : Tables := ⟨rowTabB, colTabB, valTabB, oneIdxB, oneValB, 16⟩
def tauB : Nat := 509138944
theorem blkB000_ok : blkOk tabB 25 blkB000 = true := by decide +kernel
theorem blkB010_ok : blkOk tabB 25 blkB010 = true := by decide +kernel
theorem blkB012_ok : blkOk tabB 25 blkB012 = true := by decide +kernel
theorem blkB020_ok : blkOk tabB 25 blkB020 = true := by decide +kernel
theorem blkB022_ok : blkOk tabB 25 blkB022 = true := by decide +kernel
theorem blkB121_ok : blkOk tabB 25 blkB121 = true := by decide +kernel
theorem blkB122_ok : blkOk tabB 25 blkB122 = true := by decide +kernel
theorem blkB222_ok : blkOk tabB 25 blkB222 = true := by decide +kernel
theorem oneB_ok : oneOk tabB oneB = true := by decide +kernel
theorem restB_ok : restOk tabB blocksB = true := by decide +kernel
theorem blocksB_ok : ∀ B, B ∈ blocksB → blkOk tabB 25 B = true := by
  intro B hB
  simp only [blocksB, List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with h | h | h | h | h | h | h | h <;> rw [h]
  · exact blkB000_ok
  · exact blkB010_ok
  · exact blkB012_ok
  · exact blkB020_ok
  · exact blkB022_ok
  · exact blkB121_ok
  · exact blkB122_ok
  · exact blkB222_ok
/-- The combined row of Theorem B, with the five-cycle row, is negative after symmetrization. -/
def bodyB (c01 c02 c03 c04 c12 c13 c14 c23 c24 c34 : Nat) : Bool :=
  Nat.blt (Nat.add (ev (fun C => Sym (hrow tabB C)) c01 c02 c03 c04 c12 c13 c14 c23 c24 c34) (Nat.mul 4 tauB))
    (Nat.add (Nat.mul 240 OFF)
      (Nat.mul (Nat.mul 200 tauB) (ev (fun C => Sym (walk C)) c01 c02 c03 c04 c12 c13 c14 c23 c24 c34)))
theorem enumB_ok : enum maskB (sortedLeaf bodyB) = true := by decide +kernel

theorem ite_t {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a := by
  split
  · rfl
  · contradiction
theorem ite_f {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬c) : (if c then a else b) = b := by
  split
  · contradiction
  · rfl

/-! ## Graph definitions used in the final statements

A graph on `N` vertices is a Boolean adjacency function on `Fin N`. -/

/-- A simple graph: no loops, and adjacency is symmetric. -/
def Simple (N : Nat) (adj : Fin N → Fin N → Bool) : Prop :=
  (∀ u, adj u u = false) ∧ ∀ u v, adj u v = adj v u

/-- No `K_3`. -/
def TriangleFree (N : Nat) (adj : Fin N → Fin N → Bool) : Prop :=
  ∀ a b c, ¬(adj a b = true ∧ adj b c = true ∧ adj c a = true)

/-- `(a, b, c, d, e)` is a labelled directed five-cycle: five distinct vertices, consecutive
ones adjacent, and `e` adjacent to `a`. -/
def isC5 (N : Nat) (adj : Fin N → Fin N → Bool) (a b c d e : Fin N) : Bool :=
  decide (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e) &&
    (adj a b && (adj b c && (adj c d && (adj d e && adj e a))))

/-- No `C_5` (as a subgraph, not necessarily induced). -/
def C5Free (N : Nat) (adj : Fin N → Fin N → Bool) : Prop :=
  ∀ a b c d e, isC5 N adj a b c d e = false

/-- The number of five-tuples of vertices satisfying `p`. -/
def count5 (N : Nat) (p : Fin N → Fin N → Fin N → Fin N → Fin N → Bool) : Nat :=
  ((List.finRange N).map fun a => ((List.finRange N).map fun b => ((List.finRange N).map fun c =>
    ((List.finRange N).map fun d => (List.finRange N).countP fun e => p a b c d e).sum).sum).sum).sum

/-- Labelled directed five-cycles. Every five-cycle subgraph is counted 10 times:
5 starting points times 2 directions. -/
def orderedC5 (N : Nat) (adj : Fin N → Fin N → Bool) : Nat := count5 N (isC5 N adj)

/-- Unordered five-cycles, that is, five-cycle subgraphs, each counted exactly once: the labelling
starts at the least vertex `a` and is directed so that the neighbour `b` of `a` that comes second
is smaller than the neighbour `e` that comes last. -/
def countC5 (N : Nat) (adj : Fin N → Fin N → Bool) : Nat :=
  count5 N fun a b c d e => isC5 N adj a b c d e &&
    decide (a.val < b.val ∧ a.val < c.val ∧ a.val < d.val ∧ a.val < e.val ∧ b.val < e.val)

/-- The balanced blow-up of the seven-cycle on `7 * m` vertices. The part of `u` is `u % 7`, each
part has `m` vertices, and two vertices are adjacent when their parts are consecutive modulo 7. -/
def c7Blowup (m : Nat) (u v : Fin (7 * m)) : Bool :=
  decide ((u.val % 7 + 1) % 7 = v.val % 7 ∨ (v.val % 7 + 1) % 7 = u.val % 7)

/-! ## Ordered against unordered counts -/

/-- Indicator of a Boolean. -/
def ind (b : Bool) : Int := if b then 1 else 0

theorem mono_cast (N : Nat) (adj : Fin N → Fin N → Bool) (S : Fin N → Bool) :
    (monoEdges N adj S : Int) = lsum (List.finRange N) fun u => lsum (List.finRange N) fun v =>
      ind (decide (u.val < v.val) && (adj u v && (S u == S v))) := sum_countP _ _ _

theorem ordered_cast (N : Nat) (adj : Fin N → Fin N → Bool) (S : Fin N → Bool) :
    (orderedMonoPairs N adj S : Int) = lsum (List.finRange N) fun u => lsum (List.finRange N) fun v =>
      ind (adj u v && (S u == S v)) := sum_countP _ _ _

/-- Each unordered monochromatic edge gives exactly two ordered pairs. -/
theorem orderedMonoPairs_eq (N : Nat) (adj : Fin N → Fin N → Bool) (hG : Simple N adj) (S : Fin N → Bool) :
    orderedMonoPairs N adj S = 2 * monoEdges N adj S := by
  have key : (orderedMonoPairs N adj S : Int) = monoEdges N adj S + monoEdges N adj S := by
    rw [ordered_cast, mono_cast]
    have h2 : (lsum (List.finRange N) fun u => lsum (List.finRange N) fun v =>
        ind (decide (u.val < v.val) && (adj u v && (S u == S v))))
        = lsum (List.finRange N) fun u => lsum (List.finRange N) fun v =>
          ind (decide (v.val < u.val) && (adj u v && (S u == S v))) := by
      rw [lsum_swap]
      apply lsum_ext; intro u; apply lsum_ext; intro v
      rw [hG.2 v u, Bool.beq_comm]
    conv => rhs; rhs; rw [h2]
    rw [← lsum_add]
    apply lsum_ext; intro u
    rw [← lsum_add]
    apply lsum_ext; intro v
    by_cases e : u = v
    · subst e; simp [hG.1, ind]
    · have e' : u.val ≠ v.val := fun h => e (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne e' with h | h
      · have h' : ¬ v.val < u.val := by omega
        simp [h, h', ind]
      · have h' : ¬ u.val < v.val := by omega
        have h'' : v.val < u.val := h
        simp [h', h'', ind]
  omega

theorem sum_cast {α : Type} (l : List α) (f : α → Nat) :
    (((l.map f).sum : Nat) : Int) = lsum l fun a => (f a : Int) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, lsum, Int.natCast_add, ih]

theorem count5_cast (N : Nat) (p : Fin N → Fin N → Fin N → Fin N → Fin N → Bool) :
    (count5 N p : Int) = S5 (List.finRange N) fun a b c d e => ind (p a b c d e) := by
  unfold count5 S5
  rw [sum_cast]; apply lsum_ext; intro a
  rw [sum_cast]; apply lsum_ext; intro b
  rw [sum_cast]; apply lsum_ext; intro c
  exact sum_countP _ _ _

theorem S5_rot {α : Type} (l : List α) (f : α → α → α → α → α → Int) :
    S5 l (fun a b c d e => f b c d e a) = S5 l f :=
  (S5_sw1 l fun a b c d e => f a c d e b).trans <| (S5_sw2 l fun a b c d e => f a b d e c).trans <|
    (S5_sw3 l fun a b c d e => f a b c e d).trans <| S5_sw4 l f

theorem S5_refl {α : Type} (l : List α) (f : α → α → α → α → α → Int) :
    S5 l (fun a b c d e => f a e d c b) = S5 l f :=
  (S5_sw2 l fun a b c d e => f a e d b c).trans <| (S5_sw3 l fun a b c d e => f a e c b d).trans <|
    (S5_sw2 l fun a b c d e => f a e b c d).trans <| (S5_sw4 l fun a b c d e => f a d b c e).trans <|
      (S5_sw3 l fun a b c d e => f a c b d e).trans <| S5_sw2 l f

/-- Exactly one of the ten labellings of a five-cycle is the canonical one. -/
theorem canon_unique (a b c d e : Nat) (h : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧
    c ≠ d ∧ c ≠ e ∧ d ≠ e) :
    let q : Nat → Nat → Nat → Nat → Nat → Int := fun a b c d e =>
      ind (decide (a < b ∧ a < c ∧ a < d ∧ a < e ∧ b < e))
    (q a b c d e + q b c d e a + q c d e a b + q d e a b c + q e a b c d)
      + (q a e d c b + q b a e d c + q c b a e d + q d c b a e + q e d c b a) = 1 := by
  simp only [ind, decide_eq_true_eq]
  have m : (a < b ∧ a < c ∧ a < d ∧ a < e) ∨ (b < a ∧ b < c ∧ b < d ∧ b < e) ∨
      (c < a ∧ c < b ∧ c < d ∧ c < e) ∨ (d < a ∧ d < b ∧ d < c ∧ d < e) ∨
      (e < a ∧ e < b ∧ e < c ∧ e < d) := by omega
  rcases m with m | m | m | m | m
  · rcases Nat.lt_or_gt_of_ne h.2.2.2.2.2.2.1 with n | n <;>
      simp [m, n, Nat.lt_asymm m.1, Nat.lt_asymm m.2.1, Nat.lt_asymm m.2.2.1, Nat.lt_asymm m.2.2.2, Nat.lt_asymm n]
  · rcases Nat.lt_or_gt_of_ne h.2.1 with n | n <;>
      simp [m, n, Nat.lt_asymm m.1, Nat.lt_asymm m.2.1, Nat.lt_asymm m.2.2.1, Nat.lt_asymm m.2.2.2, Nat.lt_asymm n]
  · rcases Nat.lt_or_gt_of_ne h.2.2.2.2.2.1 with n | n <;>
      simp [m, n, Nat.lt_asymm m.1, Nat.lt_asymm m.2.1, Nat.lt_asymm m.2.2.1, Nat.lt_asymm m.2.2.2, Nat.lt_asymm n]
  · rcases Nat.lt_or_gt_of_ne h.2.2.2.2.2.2.2.2.1 with n | n <;>
      simp [m, n, Nat.lt_asymm m.1, Nat.lt_asymm m.2.1, Nat.lt_asymm m.2.2.1, Nat.lt_asymm m.2.2.2, Nat.lt_asymm n]
  · rcases Nat.lt_or_gt_of_ne h.2.2.1 with n | n <;>
      simp [m, n, Nat.lt_asymm m.1, Nat.lt_asymm m.2.1, Nat.lt_asymm m.2.2.1, Nat.lt_asymm m.2.2.2, Nat.lt_asymm n]

theorem isC5_iff {N : Nat} {adj : Fin N → Fin N → Bool} {a b c d e : Fin N} :
    isC5 N adj a b c d e = true ↔
      (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e) ∧
        adj a b = true ∧ adj b c = true ∧ adj c d = true ∧ adj d e = true ∧ adj e a = true := by
  simp only [isC5, Bool.and_eq_true, decide_eq_true_eq]

theorem isC5_rot {N : Nat} {adj : Fin N → Fin N → Bool} (a b c d e : Fin N) :
    isC5 N adj b c d e a = isC5 N adj a b c d e := by
  rw [Bool.eq_iff_iff, isC5_iff, isC5_iff]
  constructor
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩, k1, k2, k3, k4, k5⟩
    exact ⟨⟨h4.symm, h7.symm, h9.symm, h10.symm, h1, h2, h3, h5, h6, h8⟩, k5, k1, k2, k3, k4⟩
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩, k1, k2, k3, k4, k5⟩
    exact ⟨⟨h5, h6, h7, h1.symm, h8, h9, h2.symm, h10, h3.symm, h4.symm⟩, k2, k3, k4, k5, k1⟩

theorem isC5_refl {N : Nat} {adj : Fin N → Fin N → Bool} (hs : ∀ u v, adj u v = adj v u) (a b c d e : Fin N) :
    isC5 N adj a e d c b = isC5 N adj a b c d e := by
  rw [Bool.eq_iff_iff, isC5_iff, isC5_iff]
  constructor
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩, k1, k2, k3, k4, k5⟩
    exact ⟨⟨h4, h3, h2, h1, h10.symm, h9.symm, h7.symm, h8.symm, h6.symm, h5.symm⟩,
      hs b a ▸ k5, hs c b ▸ k4, hs d c ▸ k3, hs e d ▸ k2, hs a e ▸ k1⟩
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩, k1, k2, k3, k4, k5⟩
    exact ⟨⟨h4, h3, h2, h1, h10.symm, h9.symm, h7.symm, h8.symm, h6.symm, h5.symm⟩,
      hs e a ▸ k5, hs d e ▸ k4, hs c d ▸ k3, hs b c ▸ k2, hs a b ▸ k1⟩

/-- The factor 10 between labelled directed five-cycles and five-cycle subgraphs. -/
theorem orderedC5_eq (N : Nat) (adj : Fin N → Fin N → Bool) (hG : Simple N adj) :
    orderedC5 N adj = 10 * countC5 N adj := by
  let f : Fin N → Fin N → Fin N → Fin N → Fin N → Int := fun a b c d e =>
    ind (isC5 N adj a b c d e &&
      decide (a.val < b.val ∧ a.val < c.val ∧ a.val < d.val ∧ a.val < e.val ∧ b.val < e.val))
  let l := List.finRange N
  let g : Fin N → Fin N → Fin N → Fin N → Fin N → Int := fun a b c d e => f a e d c b
  have hc : (countC5 N adj : Int) = S5 l f := count5_cast _ _
  have r1 := S5_rot l f
  have r2 := (S5_rot l fun a b c d e => f b c d e a).trans r1
  have r3 := (S5_rot l fun a b c d e => f c d e a b).trans r2
  have r4 := (S5_rot l fun a b c d e => f d e a b c).trans r3
  have s0 : S5 l g = S5 l f := S5_refl l f
  have s1 := (S5_rot l g).trans s0
  have s2 := (S5_rot l fun a b c d e => g b c d e a).trans s1
  have s3 := (S5_rot l fun a b c d e => g c d e a b).trans s2
  have s4 := (S5_rot l fun a b c d e => g d e a b c).trans s3
  have ho : (orderedC5 N adj : Int) = S5 l fun a b c d e =>
      (f a b c d e + (f b c d e a + (f c d e a b + (f d e a b c + f e a b c d))))
        + (g a b c d e + (g b c d e a + (g c d e a b + (g d e a b c + g e a b c d)))) := by
    unfold orderedC5
    rw [count5_cast]
    congr 1
    funext a b c d e
    have t1 := isC5_rot (adj := adj) a b c d e
    have t2 := (isC5_rot (adj := adj) b c d e a).trans t1
    have t3 := (isC5_rot (adj := adj) c d e a b).trans t2
    have t4 := (isC5_rot (adj := adj) d e a b c).trans t3
    have u0 := isC5_refl hG.2 a b c d e
    have u1 := (isC5_refl hG.2 b c d e a).trans t1
    have u2 := (isC5_refl hG.2 c d e a b).trans t2
    have u3 := (isC5_refl hG.2 d e a b c).trans t3
    have u4 := (isC5_refl hG.2 e a b c d).trans t4
    simp only [f, g, t1, t2, t3, t4, u0, u1, u2, u3, u4]
    by_cases h : isC5 N adj a b c d e = true
    · have hd := (isC5_iff.mp h).1
      simp only [ne_eq, ← Fin.val_inj] at hd
      have := canon_unique a.val b.val c.val d.val e.val hd
      simp only [h, Bool.true_and]
      simp only at this
      have i1 : ind true = 1 := rfl
      omega
    · have h' : isC5 N adj a b c d e = false := by simpa using h
      simp [h', ind]
  simp only [S5_add] at ho
  omega

/-! ## Rounding: from half-integral states to a genuine two-colouring -/

def upd {N : Nat} (s : Fin N → Nat) (v : Fin N) (k : Nat) : Fin N → Nat := fun x => if x = v then k else s x

def cost {N : Nat} (E : Fin N → Fin N → Nat) (s : Fin N → Nat) : Int :=
  lsum (List.finRange N) fun x => lsum (List.finRange N) fun y => ((E x y * qn (s x) (s y) : Nat) : Int)

/-- Vertices in state 1 can be moved one at a time to state 0 or 2 without raising the cost. -/
theorem round_step {N : Nat} (E : Fin N → Fin N → Nat) (hE : ∀ x, E x x = 0) (l : List (Fin N)) :
    ∀ s : Fin N → Nat, (∀ x, s x ≤ 2) → ∃ s' : Fin N → Nat, (∀ x, s' x ≤ 2) ∧
      (∀ x, x ∈ l → s' x ≠ 1) ∧ (∀ x, s x ≠ 1 → s' x ≠ 1) ∧ cost E s' ≤ cost E s := by
  induction l with
  | nil => intro s hs; exact ⟨s, hs, by simp, fun _ h => h, Int.le_refl _⟩
  | cons v l ih =>
    intro s hs
    have step : ∃ s1 : Fin N → Nat, (∀ x, s1 x ≤ 2) ∧ s1 v ≠ 1 ∧ (∀ x, s x ≠ 1 → s1 x ≠ 1) ∧
        cost E s1 ≤ cost E s := by
      by_cases hv : s v = 1
      · have havg : cost E (upd s v 0) + cost E (upd s v 2) = 2 * cost E s := by
          unfold cost
          rw [← lsum_add, ← lsum_mul]
          apply lsum_ext; intro x
          rw [← lsum_add, ← lsum_mul]
          apply lsum_ext; intro y
          have hx := hs x
          have hy := hs y
          have q : E x y * qn (upd s v 0 x) (upd s v 0 y) + E x y * qn (upd s v 2 x) (upd s v 2 y)
              = 2 * (E x y * qn (s x) (s y)) := by
            by_cases ex : x = v
            · by_cases ey : y = v
              · rw [ex, ey, hE]; simp
              · subst ex
                simp only [upd, ite_t, ite_f ey, hv, qn, Nat.add_eq, Nat.mul_eq, Nat.sub_eq, ← Nat.mul_add]
                rw [Nat.mul_left_comm]; congr 1; omega
            · by_cases ey : y = v
              · subst ey
                simp only [upd, ite_t, ite_f ex, hv, qn, Nat.add_eq, Nat.mul_eq, Nat.sub_eq, ← Nat.mul_add]
                rw [Nat.mul_left_comm]; congr 1; omega
              · simp only [upd, ite_f ex, ite_f ey]; omega
          omega
        by_cases hle : cost E (upd s v 0) ≤ cost E s
        · refine ⟨upd s v 0, ?_, ?_, ?_, hle⟩
          · intro x; have := hs x; unfold upd; split <;> omega
          · simp [upd]
          · intro x hx; unfold upd; split <;> omega
        · refine ⟨upd s v 2, ?_, ?_, ?_, by omega⟩
          · intro x; have := hs x; unfold upd; split <;> omega
          · simp [upd]
          · intro x hx; unfold upd; split <;> omega
      · exact ⟨s, hs, hv, fun _ h => h, Int.le_refl _⟩
    obtain ⟨s1, a1, a2, a3, a4⟩ := step
    obtain ⟨s2, b1, b2, b3, b4⟩ := ih s1 a1
    refine ⟨s2, b1, ?_, fun x hx => b3 x (a3 x hx), Int.le_trans b4 a4⟩
    intro x hx
    rcases List.mem_cons.mp hx with e | e
    · rw [e]; exact b3 v a2
    · exact b2 x e

/-- If every two-colouring has more than `N ^ 2 / kap` monochromatic edges, then every rooted cut is costly. -/
theorem costly_of {N : Nat} {adj : Fin N → Fin N → Bool} (hG : Simple N adj) {C : Fin N → Fin N → Nat}
    (hC : ∀ x y, C x y % 2 = if adj x y then 1 else 0) {kap : Nat}
    (h : ∀ S : Fin N → Bool, N * N + 1 ≤ kap * monoEdges N adj S) : Costly (List.finRange N) C kap := by
  intro s hs
  obtain ⟨s', a1, a2, _, a4⟩ := round_step (fun x y => C x y % 2)
    (fun x => by simp only [hC, hG.1]; simp) (List.finRange N) s hs
  have hk := h fun x => s' x == 2
  have ho := orderedMonoPairs_eq N adj hG fun x => s' x == 2
  have e : cost (fun x y => C x y % 2) s' = 4 * (orderedMonoPairs N adj (fun x => s' x == 2) : Int) := by
    rw [ordered_cast]
    unfold cost
    rw [← lsum_mul]
    apply lsum_ext; intro x
    rw [← lsum_mul]
    apply lsum_ext; intro y
    have x1 := a1 x; have x2 := a2 x (List.mem_finRange x)
    have y1 := a1 y; have y2 := a2 y (List.mem_finRange y)
    have hx : s' x = 0 ∨ s' x = 2 := by omega
    have hy : s' y = 0 ∨ s' y = 2 := by omega
    simp only [hC]
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy] <;>
      cases adj x y <;> simp [qn, ind]
  have h1 : 8 * ((N * N : Nat) : Int) + 8 ≤ kap * cost (fun x y => C x y % 2) s' := by
    rw [e, ho]
    have h2 : ((N * N + 1 : Nat) : Int) ≤ ((kap * monoEdges N adj (fun x => s' x == 2) : Nat) : Int) :=
      Int.ofNat_le.mpr hk
    rw [Int.natCast_add, Int.natCast_mul kap] at h2
    have e3 : (kap : Int) * (4 * ((2 * monoEdges N adj (fun x => s' x == 2) : Nat) : Int))
        = 8 * (kap * (monoEdges N adj (fun x => s' x == 2) : Int)) := by
      rw [Int.natCast_mul]; grind
    rw [e3]; omega
  have h3 := Int.mul_le_mul_of_nonneg_left a4 (Int.natCast_nonneg kap)
  rw [List.length_finRange, ← Int.natCast_mul]
  have h4 : (kap : Int) * cost (fun x y => C x y % 2) s = kap * lsum (List.finRange N) fun x =>
    lsum (List.finRange N) fun y => ((C x y % 2 * qn (s x) (s y) : Nat) : Int) := rfl
  omega

/-! ## The colouring of pairs attached to a graph -/

/-- Colour 1: an edge. Colour 2: not an edge, but equal or with a common neighbour. Colour 0: the rest. -/
def col {N : Nat} (adj : Fin N → Fin N → Bool) (x y : Fin N) : Nat :=
  if adj x y = true then 1
  else if x = y ∨ ((List.finRange N).any fun z => adj x z && adj y z) = true then 2 else 0

section Colour
variable {N : Nat} {adj : Fin N → Fin N → Bool}

theorem col_le (x y : Fin N) : col adj x y ≤ 2 := by
  unfold col; split
  · omega
  · split <;> omega

theorem col_mod (x y : Fin N) : col adj x y % 2 = if adj x y then 1 else 0 := by
  unfold col; split
  · rfl
  · split <;> rfl

theorem col_one {x y : Fin N} (h : col adj x y = 1) : adj x y = true := by
  unfold col at h; split at h
  · assumption
  · split at h <;> omega

theorem col_two {x y : Fin N} (h : col adj x y = 2) : x = y ∨ ∃ z, adj x z = true ∧ adj y z = true := by
  unfold col at h; split at h
  · omega
  · split at h
    · rename_i k
      rcases k with k | k
      · exact Or.inl k
      · obtain ⟨z, _, hz⟩ := List.any_eq_true.mp k
        exact Or.inr ⟨z, (Bool.and_eq_true _ _).mp hz⟩
    · omega

theorem col_common {x y z : Fin N} (h1 : adj x z = true) (h2 : adj y z = true) (h3 : ¬ adj x y = true) :
    col adj x y = 2 := by
  unfold col
  rw [ite_f h3, ite_t]
  exact Or.inr (List.any_eq_true.mpr ⟨z, List.mem_finRange z, by rw [h1, h2]; rfl⟩)

theorem col_symm (hG : Simple N adj) (x y : Fin N) : col adj x y = col adj y x := by
  unfold col
  rw [hG.2 x y]
  have e2 : (fun z => adj x z && adj y z) = fun z => adj y z && adj x z := by
    funext z; exact Bool.and_comm _ _
  rw [e2]
  by_cases h : x = y
  · subst h; rfl
  · have h' : ¬ y = x := fun k => h k.symm
    simp only [h, h', false_or]

theorem col_diag (hG : Simple N adj) (x : Fin N) : col adj x x = 2 := by
  unfold col
  rw [ite_f (by rw [hG.1]; exact Bool.false_ne_true), ite_t (Or.inl rfl)]

/-- Two edges at a common vertex force colour 2 on the third pair. -/
theorem col_cherry (hG : Simple N adj) (hT : TriangleFree N adj) {x y z : Fin N}
    (h1 : col adj x y = 1) (h2 : col adj x z = 1) : col adj y z = 2 := by
  have a1 := col_one h1
  have a2 := col_one h2
  exact col_common (z := x) (by rw [hG.2]; exact a1) (by rw [hG.2]; exact a2)
    fun h => hT x y z ⟨a1, h, by rw [hG.2]; exact a2⟩

/-- In a triangle-free graph the five vertices of a closed 5-walk are distinct. -/
theorem walk_isC5 (hG : Simple N adj) (hT : TriangleFree N adj) {a b c d e : Fin N}
    (h1 : adj a b = true) (h2 : adj b c = true) (h3 : adj c d = true) (h4 : adj d e = true)
    (h5 : adj e a = true) : isC5 N adj a b c d e = true := by
  have ne : ∀ {u v}, adj u v = true → u ≠ v := fun {u v} h e => by
    rw [e, hG.1] at h; exact Bool.false_ne_true h
  rw [isC5_iff]
  refine ⟨⟨ne h1, ?_, ?_, (ne h5).symm, ne h2, ?_, ?_, ne h3, ?_, ne h4⟩, h1, h2, h3, h4, h5⟩ <;> intro q <;>
    subst q
  · exact hT _ _ _ ⟨h3, h4, h5⟩
  · exact hT _ _ _ ⟨h1, h2, h3⟩
  · exact hT _ _ _ ⟨h4, h5, h1⟩
  · exact hT _ _ _ ⟨h2, h3, h4⟩
  · exact hT _ _ _ ⟨h5, h1, h2⟩

/-- Without triangles and five-cycles, an edge never sees two pairs of colour 2. -/
theorem col_no122 (hG : Simple N adj) (hT : TriangleFree N adj) (h5 : C5Free N adj) {x y z : Fin N}
    (h1 : col adj x y = 1) (h2 : col adj x z = 2) (h3 : col adj y z = 2) : False := by
  rcases col_two h2 with e | ⟨u, u1, u2⟩
  · rw [← e, col_symm hG, h1] at h3; omega
  · rcases col_two h3 with e | ⟨w, w1, w2⟩
    · rw [← e, h1] at h2; omega
    · have := walk_isC5 hG hT (a := x) (b := u) (c := z) (d := w) (e := y) u1
        (by rw [hG.2]; exact u2) w2 (by rw [hG.2]; exact w1) (by rw [hG.2]; exact col_one h1)
      rw [h5] at this; exact Bool.false_ne_true this

end Colour

/-- The combined row, summed over all five-tuples, is nonnegative; also a lower bound by any
one root triple. -/
theorem row_total {T : Tables} {kap : Nat} {blocks : List Blk} {one : Blk}
    (hB : ∀ B, B ∈ blocks → blkOk T kap B = true) (hr0 : restOk T blocks = true) (h1 : oneOk T one = true)
    {N : Nat} {C : Fin N → Fin N → Nat} (hC : ∀ x y, C x y ≤ 2) (H : Costly (List.finRange N) C kap)
    (v : Fin N) :
    (lsum (List.finRange N) fun x => lsum (List.finRange N) fun y => (hr T (c3 (C v v) (C v v) (C v v))
      (c3 (C x v) (C x v) (C x v)) (c3 (C y v) (C y v) (C y v)) (Nat.mod (C x y) 2) : Int) - OFF)
    ≤ S5 (List.finRange N) (toI (hrow T C)) - ((N ^ 5 : Nat) : Int) * (2 * OFF) := by
  let l := List.finRange N
  let R : Fin N → Fin N → Fin N → Int := fun a b c => lsum l fun x => lsum l fun y =>
    (hr T (c3 (C a b) (C a c) (C b c)) (c3 (C x a) (C x b) (C x c)) (c3 (C y a) (C y b) (C y c))
      (Nat.mod (C x y) 2) : Int) - OFF
  let O : Fin N → Fin N → Fin N → Int := fun a b c => lsum l fun x => lsum l fun y =>
    (ho T (c3 (C a b) (C a c) (C b c)) (c3 (C a x) (C a y) (C x y)) : Int) - OFF
  have hR : ∀ a b c, 0 ≤ R a b c := fun a b c => rooted_nonneg hB hr0 hC H a b c
  have e : S5 l (toI (hrow T C)) = (lsum l fun a => lsum l fun b => lsum l fun c => R a b c)
      + ((lsum l fun a => lsum l fun b => lsum l fun c => O a b c) + ((N ^ 5 : Nat) : Int) * (2 * OFF)) := by
    have k := S5_const l (2 * (OFF : Int))
    rw [List.length_finRange] at k
    rw [← k]
    have k2 := S5_add l (fun a b c x y => (hr T (c3 (C a b) (C a c) (C b c)) (c3 (C x a) (C x b) (C x c))
      (c3 (C y a) (C y b) (C y c)) (Nat.mod (C x y) 2) : Int) - OFF) (fun a b c x y =>
      ((ho T (c3 (C a b) (C a c) (C b c)) (c3 (C a x) (C a y) (C x y)) : Int) - OFF) + 2 * OFF)
    rw [S5_add l (fun a b c x y =>
      ((ho T (c3 (C a b) (C a c) (C b c)) (c3 (C a x) (C a y) (C x y)) : Int) - OFF))] at k2
    refine Eq.trans ?_ k2
    congr 1
    funext a b c x y
    simp only [toI, hrow, Nat.add_eq, Int.natCast_add]
    omega
  have hO : 0 ≤ lsum l fun a => lsum l fun b => lsum l fun c => O a b c :=
    lsum_nonneg _ _ fun a => one_nonneg h1 hC a
  have m := List.mem_finRange v
  have p1 : R v v v ≤ lsum l fun c => R v v c := lsum_ge_mem l (fun c => R v v c) (fun c => hR v v c) v m
  have p2 : (lsum l fun c => R v v c) ≤ lsum l fun b => lsum l fun c => R v b c := lsum_ge_mem l (fun b => lsum l fun c => R v b c) (fun b => lsum_nonneg _ _ fun c => hR v b c) v m
  have p3 : (lsum l fun b => lsum l fun c => R v b c) ≤ lsum l fun a => lsum l fun b => lsum l fun c => R a b c :=
    lsum_ge_mem l (fun a => lsum l fun b => lsum l fun c => R a b c)
    (fun a => lsum_nonneg _ _ fun b => lsum_nonneg _ _ fun c => hR a b c) v m
  have q : R v v v ≤ S5 l (toI (hrow T C)) - ((N ^ 5 : Nat) : Int) * (2 * OFF) := by
    rw [e]; omega
  exact q

/-! ## The blow-up of the seven-cycle -/

/-- `g 0 + ... + g (n - 1)`. -/
def tsum (g : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => g 0 + tsum (fun k => g (k + 1)) n

theorem lsum_finRange (n : Nat) : ∀ g : Nat → Int, lsum (List.finRange n) (fun u => g u.val) = tsum g n := by
  induction n with
  | zero => intro g; rfl
  | succ n ih =>
    intro g
    rw [List.finRange_succ]
    simp only [lsum, lsum_map, tsum, Fin.val_succ, ← ih]
    rfl

/-- Every residue class modulo 7 has `m` members below `7 * m`. -/
theorem class_size (i : Nat) (hi : i < 7) (m : Nat) :
    (lsum (List.finRange (7 * m)) fun u => if u.val % 7 = i then 1 else 0) = (m : Int) := by
  rw [lsum_finRange (7 * m) fun k => if k % 7 = i then 1 else 0]
  induction m with
  | zero => rfl
  | succ m ih =>
    have e : 7 * (m + 1) = 7 * m + 7 := by omega
    rw [e]
    simp only [tsum]
    have p : (fun k : Nat => if (k + 1 + 1 + 1 + 1 + 1 + 1 + 1) % 7 = i then (1 : Int) else 0)
        = fun k => if k % 7 = i then 1 else 0 := by
      funext k
      have : (k + 1 + 1 + 1 + 1 + 1 + 1 + 1) % 7 = k % 7 := by omega
      rw [this]
    rw [p, ih]
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases this with h | h | h | h | h | h | h <;> subst h <;> simp <;> omega

/-- Monochromatic pairs between two classes of size `m` with `x` and `y` members on the first side. -/
def mm (m x y : Int) : Int := x * y + (m - x) * (m - y)

/-- A path of three edges is at least as costly as a direct edge between its ends. -/
theorem mm_path {m x y z w : Int} (hm : 0 < m) (x0 : 0 ≤ x) (x1 : x ≤ m) (y0 : 0 ≤ y) (y1 : y ≤ m)
    (z0 : 0 ≤ z) (z1 : z ≤ m) (w0 : 0 ≤ w) (w1 : w ≤ m) : mm m x w ≤ mm m x y + mm m y z + mm m z w := by
  have e : (m * m) * (mm m x y + mm m y z + mm m z w - mm m x w)
      = 2 * (m * (x * y * z) + x * y * ((m - z) * (m - w)) + x * (m - y) * ((m - z) * (m - w))
        + m * ((m - x) * (m - y) * (m - z)) + (m - x) * (m - y) * (z * w) + (m - x) * y * (z * w)) := by
    unfold mm; grind
  have x2 : 0 ≤ m - x := by omega
  have y2 : 0 ≤ m - y := by omega
  have z2 : 0 ≤ m - z := by omega
  have w2 : 0 ≤ m - w := by omega
  have k : ∀ {a b : Int}, 0 ≤ a → 0 ≤ b → 0 ≤ a * b := Int.mul_nonneg
  have h : 0 ≤ (m * m) * (mm m x y + mm m y z + mm m z w - mm m x w) := by
    rw [e]
    have a1 := k (Int.le_of_lt hm) (k (k x0 y0) z0)
    have a2 := k (k x0 y0) (k z2 w2)
    have a3 := k (k x0 y2) (k z2 w2)
    have a4 := k (Int.le_of_lt hm) (k (k x2 y2) z2)
    have a5 := k (k x2 y2) (k z0 w0)
    have a6 := k (k x2 y0) (k z0 w0)
    omega
  have := Int.nonneg_of_mul_nonneg_right h (Int.mul_pos hm hm)
  omega

theorem mm_triangle {m x y z : Int} (hm : 0 < m) (x0 : 0 ≤ x) (x1 : x ≤ m) (y0 : 0 ≤ y) (y1 : y ≤ m)
    (z0 : 0 ≤ z) (z1 : z ≤ m) : m * m ≤ mm m x y + mm m y z + mm m z x := by
  have e : m * (mm m x y + mm m y z + mm m z x - m * m)
      = 2 * (x * y * z + (m - x) * (m - y) * (m - z)) := by unfold mm; grind
  have k : ∀ {a b : Int}, 0 ≤ a → 0 ≤ b → 0 ≤ a * b := Int.mul_nonneg
  have h : 0 ≤ m * (mm m x y + mm m y z + mm m z x - m * m) := by
    rw [e]
    have a1 := k (k x0 y0) z0
    have a2 := k (k (show 0 ≤ m - x by omega) (show 0 ≤ m - y by omega)) (show 0 ≤ m - z by omega)
    omega
  have := Int.nonneg_of_mul_nonneg_right h hm
  omega

/-- Number of members of class `i` coloured `b`. -/
def cls {m : Nat} (S : Fin (7 * m) → Bool) (i : Nat) (b : Bool) (u : Fin (7 * m)) : Int :=
  if u.val % 7 = i ∧ S u = b then 1 else 0

theorem lsum_prod {α β : Type} (l : List α) (k : List β) (f : α → Int) (g : β → Int) :
    (lsum l fun a => lsum k fun b => f a * g b) = lsum l f * lsum k g := by
  have h : ∀ a, lsum k (fun b => f a * g b) = lsum k g * f a := fun a => by rw [lsum_mul, Int.mul_comm]
  rw [lsum_ext l _ _ h, lsum_mul, Int.mul_comm]

/-- Contribution of the pairs from class `i` to class `j`. -/
def link {m : Nat} (S : Fin (7 * m) → Bool) (i j : Nat) (u v : Fin (7 * m)) : Int :=
  cls S i true u * cls S j true v + cls S i false u * cls S j false v

theorem c7_pair {m : Nat} (S : Fin (7 * m) → Bool) (u v : Fin (7 * m)) :
    ind (c7Blowup m u v && (S u == S v)) =
      ((link S 0 1 u v + link S 1 0 u v) + (link S 1 2 u v + link S 2 1 u v)
      + (link S 2 3 u v + link S 3 2 u v) + (link S 3 4 u v + link S 4 3 u v)
      + (link S 4 5 u v + link S 5 4 u v) + (link S 5 6 u v + link S 6 5 u v)
      + (link S 6 0 u v + link S 0 6 u v)) := by
  simp only [link, cls, c7Blowup]
  have hu : u.val % 7 < 7 := Nat.mod_lt _ (by omega)
  have hv : v.val % 7 < 7 := Nat.mod_lt _ (by omega)
  generalize u.val % 7 = i at *
  generalize v.val % 7 = j at *
  generalize S u = p
  generalize S v = q
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
  rcases hi with h | h | h | h | h | h | h <;> subst h <;>
    rcases hj with h | h | h | h | h | h | h <;> subst h <;> cases p <;> cases q <;> rfl

theorem c7_total {m : Nat} (hm : 0 < m) (S : Fin (7 * m) → Bool) :
    2 * ((m : Int) * m) ≤ lsum (List.finRange (7 * m)) fun u => lsum (List.finRange (7 * m)) fun v =>
      ind (c7Blowup m u v && (S u == S v)) := by
  let l := List.finRange (7 * m)
  let p : Nat → Int := fun i => lsum l (cls S i true)
  have hq : ∀ i, i < 7 → lsum l (cls S i false) = m - p i := by
    intro i hi
    have := class_size i hi m
    have e : (lsum l fun u => if u.val % 7 = i then (1 : Int) else 0) = p i + lsum l (cls S i false) := by
      show _ = lsum l (cls S i true) + _
      rw [← lsum_add]
      apply lsum_ext; intro u
      unfold cls
      by_cases h : u.val % 7 = i <;> cases S u <;> simp [h]
    have e' : (lsum l fun u => if u.val % 7 = i then (1 : Int) else 0) = m := this
    omega
  have hnn : ∀ i b, 0 ≤ lsum l (cls S i b) := fun i b => lsum_nonneg _ _ fun u => by
    unfold cls; split <;> omega
  have hp0 : ∀ i, 0 ≤ p i := fun i => hnn i true
  have hp1 : ∀ i, i < 7 → p i ≤ m := fun i hi => by
    have := hnn i false; rw [hq i hi] at this; omega
  have hl : ∀ i j, i < 7 → j < 7 → (lsum l fun u => lsum l fun v => link S i j u v) = mm m (p i) (p j) := by
    intro i j hi hj
    unfold link mm
    simp only [lsum_add, lsum_prod, hq i hi, hq j hj]
    rfl
  have hc : ∀ x y : Int, mm m x y = mm m y x := fun x y => by unfold mm; grind
  have e : (lsum l fun u => lsum l fun v => ind (c7Blowup m u v && (S u == S v)))
      = 2 * (mm m (p 0) (p 1) + mm m (p 1) (p 2) + mm m (p 2) (p 3) + mm m (p 3) (p 4)
        + mm m (p 4) (p 5) + mm m (p 5) (p 6) + mm m (p 6) (p 0)) := by
    simp only [c7_pair, lsum_add]
    rw [hl 0 1, hl 1 0, hl 1 2, hl 2 1, hl 2 3, hl 3 2, hl 3 4, hl 4 3, hl 4 5, hl 5 4, hl 5 6, hl 6 5,
      hl 6 0, hl 0 6] <;> try omega
    rw [hc (p 1) (p 0), hc (p 2) (p 1), hc (p 3) (p 2), hc (p 4) (p 3), hc (p 5) (p 4), hc (p 6) (p 5),
      hc (p 0) (p 6)]
    omega
  have hm' : (0 : Int) < m := by omega
  have s1 := mm_path hm' (hp0 0) (hp1 0 (by omega)) (hp0 1) (hp1 1 (by omega)) (hp0 2) (hp1 2 (by omega))
    (hp0 3) (hp1 3 (by omega))
  have s2 := mm_path hm' (hp0 3) (hp1 3 (by omega)) (hp0 4) (hp1 4 (by omega)) (hp0 5) (hp1 5 (by omega))
    (hp0 6) (hp1 6 (by omega))
  have s3 := mm_triangle hm' (hp0 0) (hp1 0 (by omega)) (hp0 3) (hp1 3 (by omega)) (hp0 6) (hp1 6 (by omega))
  show _ ≤ (lsum l fun u => lsum l fun v => ind (c7Blowup m u v && (S u == S v)))
  rw [e]
  omega

/-! ## From the certificates to graphs -/

theorem maskA_fin : ∀ a b c : Fin 3, ok3 maskA a.val b.val c.val = true ∨
    (a.val = 1 ∧ b.val = 1 ∧ c.val ≠ 2) ∨ (a.val = 1 ∧ c.val = 1 ∧ b.val ≠ 2) ∨ (b.val = 1 ∧ c.val = 1 ∧ a.val ≠ 2) ∨
    (a.val = 1 ∧ b.val = 2 ∧ c.val = 2) ∨ (a.val = 2 ∧ b.val = 1 ∧ c.val = 2) ∨ (a.val = 2 ∧ b.val = 2 ∧ c.val = 1) := by decide +kernel
/-- The colour triples allowed by the mask of Theorem A. -/
theorem maskA_spec (a : Nat) (ha : a < 3) (b : Nat) (hb : b < 3) (c : Nat) (hc : c < 3) :
    ok3 maskA a b c = true ∨
    (a = 1 ∧ b = 1 ∧ c ≠ 2) ∨ (a = 1 ∧ c = 1 ∧ b ≠ 2) ∨ (b = 1 ∧ c = 1 ∧ a ≠ 2) ∨
    (a = 1 ∧ b = 2 ∧ c = 2) ∨ (a = 2 ∧ b = 1 ∧ c = 2) ∨ (a = 2 ∧ b = 2 ∧ c = 1) := maskA_fin ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩

theorem maskB_fin : ∀ a b c : Fin 3, ok3 maskB a.val b.val c.val = true ∨
    (a.val = 1 ∧ b.val = 1 ∧ c.val ≠ 2) ∨ (a.val = 1 ∧ c.val = 1 ∧ b.val ≠ 2) ∨ (b.val = 1 ∧ c.val = 1 ∧ a.val ≠ 2) := by decide +kernel
/-- The colour triples allowed by the mask of Theorem B. -/
theorem maskB_spec (a : Nat) (ha : a < 3) (b : Nat) (hb : b < 3) (c : Nat) (hc : c < 3) :
    ok3 maskB a b c = true ∨
    (a = 1 ∧ b = 1 ∧ c ≠ 2) ∨ (a = 1 ∧ c = 1 ∧ b ≠ 2) ∨ (b = 1 ∧ c = 1 ∧ a ≠ 2) := maskB_fin ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩

section Final
variable {N : Nat} {adj : Fin N → Fin N → Bool}

theorem cherry1 (hG : Simple N adj) (hT : TriangleFree N adj) (x y z : Fin N) :
    ¬(col adj x y = 1 ∧ col adj x z = 1 ∧ col adj y z ≠ 2) :=
  fun h => h.2.2 (col_cherry hG hT h.1 h.2.1)
theorem cherry2 (hG : Simple N adj) (hT : TriangleFree N adj) (x y z : Fin N) :
    ¬(col adj x y = 1 ∧ col adj y z = 1 ∧ col adj x z ≠ 2) :=
  fun h => h.2.2 (col_cherry hG hT (by rw [col_symm hG]; exact h.1) h.2.1)
theorem cherry3 (hG : Simple N adj) (hT : TriangleFree N adj) (x y z : Fin N) :
    ¬(col adj x z = 1 ∧ col adj y z = 1 ∧ col adj x y ≠ 2) :=
  fun h => h.2.2 (col_cherry hG hT (by rw [col_symm hG]; exact h.1) (by rw [col_symm hG]; exact h.2.1))

theorem okB (hG : Simple N adj) (hT : TriangleFree N adj) (x y z : Fin N) :
    ok3 maskB (col adj x y) (col adj x z) (col adj y z) = true := by
  rcases maskB_spec _ (Nat.lt_succ_of_le (col_le x y)) _ (Nat.lt_succ_of_le (col_le x z)) _
    (Nat.lt_succ_of_le (col_le y z)) with h | h | h | h
  · exact h
  · exact absurd h (cherry1 hG hT x y z)
  · exact absurd h (cherry2 hG hT x y z)
  · exact absurd h (cherry3 hG hT x y z)

theorem okA (hG : Simple N adj) (hT : TriangleFree N adj) (h5 : C5Free N adj) (x y z : Fin N) :
    ok3 maskA (col adj x y) (col adj x z) (col adj y z) = true := by
  rcases maskA_spec _ (Nat.lt_succ_of_le (col_le x y)) _ (Nat.lt_succ_of_le (col_le x z)) _
    (Nat.lt_succ_of_le (col_le y z)) with h | h | h | h | h | h | h
  · exact h
  · exact absurd h (cherry1 hG hT x y z)
  · exact absurd h (cherry2 hG hT x y z)
  · exact absurd h (cherry3 hG hT x y z)
  · exact (col_no122 hG hT h5 h.1 h.2.1 h.2.2).elim
  · exact (col_no122 hG hT h5 h.2.1 h.1 (by rw [col_symm hG]; exact h.2.2)).elim
  · exact (col_no122 hG hT h5 h.2.2 (by rw [col_symm hG]; exact h.1) (by rw [col_symm hG]; exact h.2.1)).elim

/-- Pointwise sign of the Theorem A row on every five-tuple of vertices. -/
theorem signA (hG : Simple N adj) (hT : TriangleFree N adj) (h5 : C5Free N adj) (a b c d e : Fin N) :
    Sym (hrow tabA (col adj)) a b c d e ≤ Nat.mul 240 OFF := by
  obtain ⟨s4, s3, s2, s1⟩ := Sym_symm (hrow tabA (col adj))
  refine pointwise enumA_ok (col adj) col_le (col_symm hG) (col_diag hG) (okA hG hT h5)
    (fun a b c d e => Sym (hrow tabA (col adj)) a b c d e ≤ Nat.mul 240 OFF) ?_ ?_ ?_ ?_ ?_ a b c d e
  · intro a b c d e h; rw [s4]; exact h
  · intro a b c d e h; rw [s3]; exact h
  · intro a b c d e h; rw [s2]; exact h
  · intro a b c d e h; rw [s1]; exact h
  · intro a b c d e h
    unfold bodyA at h
    rw [ev_Sym_hrow tabA (col adj) (col_symm hG)] at h
    exact Nat.le_of_ble_eq_true h

/-- Pointwise strict sign of the Theorem B row on every five-tuple of vertices. -/
theorem signB (hG : Simple N adj) (hT : TriangleFree N adj) (a b c d e : Fin N) :
    Nat.succ (Nat.add (Sym (hrow tabB (col adj)) a b c d e) (Nat.mul 4 tauB)) ≤
      Nat.add (Nat.mul 240 OFF) (Nat.mul (Nat.mul 200 tauB) (Sym (walk (col adj)) a b c d e)) := by
  obtain ⟨s4, s3, s2, s1⟩ := Sym_symm (hrow tabB (col adj))
  obtain ⟨t4, t3, t2, t1⟩ := Sym_symm (walk (col adj))
  refine pointwise enumB_ok (col adj) col_le (col_symm hG) (col_diag hG) (okB hG hT)
    (fun a b c d e => Nat.succ (Nat.add (Sym (hrow tabB (col adj)) a b c d e) (Nat.mul 4 tauB)) ≤
      Nat.add (Nat.mul 240 OFF) (Nat.mul (Nat.mul 200 tauB) (Sym (walk (col adj)) a b c d e)))
    ?_ ?_ ?_ ?_ ?_ a b c d e
  · intro a b c d e h; rw [s4, t4]; exact h
  · intro a b c d e h; rw [s3, t3]; exact h
  · intro a b c d e h; rw [s2, t2]; exact h
  · intro a b c d e h; rw [s1, t1]; exact h
  · intro a b c d e h
    unfold bodyB at h
    rw [ev_Sym_hrow tabB (col adj) (col_symm hG), ev_Sym_walk (col adj) (col_symm hG)] at h
    exact Nat.le_of_ble_eq_true h

/-- In a triangle-free graph the closed-walk row counts labelled directed five-cycles. -/
theorem walk_total (hG : Simple N adj) (hT : TriangleFree N adj) :
    S5 (List.finRange N) (toI (walk (col adj))) = orderedC5 N adj := by
  unfold orderedC5
  rw [count5_cast]
  congr 1
  funext a b c d e
  have hw : walk (col adj) a b c d e = (if adj a b then 1 else 0) * ((if adj b c then 1 else 0) *
      ((if adj c d then 1 else 0) * ((if adj d e then 1 else 0) * (if adj e a then 1 else 0)))) := by
    simp only [← col_mod]; rfl
  unfold toI
  rw [hw]
  by_cases h : adj a b = true ∧ adj b c = true ∧ adj c d = true ∧ adj d e = true ∧ adj e a = true
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h
    rw [walk_isC5 hG hT h1 h2 h3 h4 h5, h1, h2, h3, h4, h5]; rfl
  · have h' : isC5 N adj a b c d e = false := by
      rw [Bool.eq_false_iff]; intro k; exact h (isC5_iff.mp k).2
    rw [h']
    cases h1 : adj a b <;> cases h2 : adj b c <;> cases h3 : adj c d <;> cases h4 : adj d e <;>
      cases h5 : adj e a <;> first | rfl | exact absurd ⟨h1, h2, h3, h4, h5⟩ h

end Final

/-! ## Main theorems -/

/-- **Theorem A.** Every simple graph on `N` vertices without `K_3` and `C_5` has a two-colouring
with at most `N ^ 2 / 49` monochromatic edges. Deleting them leaves a bipartite graph. -/
theorem erdos_odd_girth_7_bipartization (N : Nat) (adj : Fin N → Fin N → Bool)
    (hG : Simple N adj) (hT : TriangleFree N adj) (h5 : C5Free N adj) :
    ∃ S : Fin N → Bool, 49 * monoEdges N adj S ≤ N * N := by
  apply Classical.byContradiction
  intro hno
  have hall : ∀ S : Fin N → Bool, N * N + 1 ≤ 49 * monoEdges N adj S := fun S =>
    Nat.lt_of_not_le fun h => hno ⟨S, h⟩
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h
      have : 0 * 0 + 1 ≤ 49 * 0 := hall fun _ => false
      omega
    · exact h
  let v : Fin N := ⟨0, hN⟩
  have hc : Costly (List.finRange N) (col adj) 49 := costly_of hG col_mod hall
  have t := row_total blocksA_ok restA_ok oneA_ok col_le hc v
  have r := rooted_sum blkA222_ok col_le hc v v v
  have hl : 1 ≤ lamSum blkA222.cuts := by decide +kernel
  have ht : blkA222.t = c3 2 2 2 := by decide +kernel
  rw [ht] at r
  rw [col_diag hG v] at t
  have r' := Int.le_trans r t
  have u := S5_le (List.finRange N) (toI (Sym (hrow tabA (col adj)))) (fun _ _ _ _ _ => ((Nat.mul 240 OFF : Nat) : Int))
    fun a b c d e => Int.ofNat_le.mpr (signA hG hT h5 a b c d e)
  rw [S5_Sym, S5_const, List.length_finRange] at u
  generalize S5 (List.finRange N) (toI (hrow tabA (col adj))) = X at u r'
  generalize lamSum blkA222.cuts = L at hl r'
  generalize OFF = o at u r'
  have e : ((N ^ 5 : Nat) : Int) * ((Nat.mul 240 o : Nat) : Int) = 120 * (((N ^ 5 : Nat) : Int) * (2 * o)) := by
    rw [Nat.mul_eq, Int.natCast_mul]; grind
  rw [e] at u
  omega

/-- **Theorem B, labelled count.** `orderedC5` counts labelled directed five-cycles, 10 for each
five-cycle subgraph, so the threshold here is `6000` where the subgraph count has `60000`. -/
theorem erdos23_low_c5_bipartization_ordered (N : Nat) (adj : Fin N → Fin N → Bool)
    (hG : Simple N adj) (hT : TriangleFree N adj) (h5 : 6000 * orderedC5 N adj ≤ N ^ 5) :
    ∃ S : Fin N → Bool, 25 * monoEdges N adj S ≤ N * N := by
  apply Classical.byContradiction
  intro hno
  have hall : ∀ S : Fin N → Bool, N * N + 1 ≤ 25 * monoEdges N adj S := fun S =>
    Nat.lt_of_not_le fun h => hno ⟨S, h⟩
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h
      have : 0 * 0 + 1 ≤ 25 * 0 := hall fun _ => false
      omega
    · exact h
  let v : Fin N := ⟨0, hN⟩
  have hc : Costly (List.finRange N) (col adj) 25 := costly_of hG col_mod hall
  have t := row_total blocksB_ok restB_ok oneB_ok col_le hc v
  have r := Int.le_trans (rooted_nonneg blocksB_ok restB_ok col_le hc v v v) t
  have u := S5_le (List.finRange N)
    (fun a b c d e => toI (Sym (hrow tabB (col adj))) a b c d e + (4 * (tauB : Int) + 1))
    (fun a b c d e => 240 * (OFF : Int) + 200 * (tauB : Int) * toI (Sym (walk (col adj))) a b c d e)
    fun a b c d e => by
      have h := Int.ofNat_le.mpr (signB hG hT a b c d e)
      simp only [Nat.succ_eq_add_one, Nat.add_eq, Nat.mul_eq, Int.natCast_add, Int.natCast_mul] at h
      unfold toI
      generalize (OFF : Int) = o at h ⊢
      generalize (tauB : Int) = q at h ⊢
      generalize ((Sym (walk (col adj)) a b c d e : Nat) : Int) = w at h ⊢
      have e : ((200 : Nat) : Int) * q * w = 200 * q * w := rfl
      omega
  have uL := S5_add (List.finRange N) (toI (Sym (hrow tabB (col adj)))) (fun _ _ _ _ _ => 4 * (tauB : Int) + 1)
  have uR := S5_add (List.finRange N) (fun _ _ _ _ _ => 240 * (OFF : Int))
    (fun a b c d e => 200 * (tauB : Int) * toI (Sym (walk (col adj))) a b c d e)
  rw [uL, uR, S5_const _ (4 * (tauB : Int) + 1), S5_const _ (240 * (OFF : Int)), S5_mul _ (200 * (tauB : Int)),
    S5_Sym, S5_Sym, List.length_finRange, walk_total hG hT] at u
  have h5' : (6000 : Int) * orderedC5 N adj ≤ ((N ^ 5 : Nat) : Int) := by
    have := Int.ofNat_le.mpr h5
    rw [Int.natCast_mul] at this
    exact this
  have hM : (0 : Int) < ((N ^ 5 : Nat) : Int) := Int.ofNat_lt.mpr (Nat.pow_pos hN)
  generalize S5 (List.finRange N) (toI (hrow tabB (col adj))) = X at u r
  generalize (OFF : Int) = o at u r
  have hq : (0 : Int) ≤ (tauB : Int) := Int.natCast_nonneg _
  generalize (tauB : Int) = q at u hq
  generalize ((N ^ 5 : Nat) : Int) = M at u r h5' hM
  generalize (orderedC5 N adj : Int) = W at u h5'
  have k := Int.mul_le_mul_of_nonneg_left h5' (show 0 ≤ 4 * q by omega)
  have e1 : M * (4 * q + 1) = 4 * q * M + M := by grind
  have e2 : M * (240 * o) = 120 * (M * (2 * o)) := by grind
  have e3 : 200 * q * (120 * W) = 4 * q * (6000 * W) := by grind
  rw [e1, e2, e3] at u
  omega

/-- **Theorem B.** Every triangle-free simple graph on `N` vertices with at most `N ^ 5 / 60000`
five-cycle subgraphs has a two-colouring with at most `N ^ 2 / 25` monochromatic edges. -/
theorem erdos23_low_c5_bipartization (N : Nat) (adj : Fin N → Fin N → Bool)
    (hG : Simple N adj) (hT : TriangleFree N adj) (h5 : 60000 * countC5 N adj ≤ N ^ 5) :
    ∃ S : Fin N → Bool, 25 * monoEdges N adj S ≤ N * N :=
  erdos23_low_c5_bipartization_ordered N adj hG hT (by rw [orderedC5_eq N adj hG]; omega)

/-- **Sharpness of Theorem A.** For every `m` the balanced blow-up of `C_7` on `7 * m` vertices is
simple, has no `K_3` and no `C_5`, every two-colouring leaves at least `m ^ 2 = (7 * m) ^ 2 / 49`
monochromatic edges, and some two-colouring leaves exactly that many. -/
theorem c7_blowup_sharp (m : Nat) :
    Simple (7 * m) (c7Blowup m) ∧ TriangleFree (7 * m) (c7Blowup m) ∧ C5Free (7 * m) (c7Blowup m) ∧
      (∀ S : Fin (7 * m) → Bool, m * m ≤ monoEdges (7 * m) (c7Blowup m) S) ∧
      ∃ S : Fin (7 * m) → Bool, monoEdges (7 * m) (c7Blowup m) S = m * m := by
  have hG : Simple (7 * m) (c7Blowup m) := by
    constructor
    · intro u; simp only [c7Blowup, decide_eq_false_iff_not]; omega
    · intro u v; simp only [c7Blowup, decide_eq_decide]; exact Or.comm
  have hT : TriangleFree (7 * m) (c7Blowup m) := by
    intro a b c h; simp only [c7Blowup, decide_eq_true_eq] at h; omega
  have h5 : C5Free (7 * m) (c7Blowup m) := by
    intro a b c d e
    rw [Bool.eq_false_iff]; intro k
    have h := (isC5_iff.mp k).2
    simp only [c7Blowup, decide_eq_true_eq] at h
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    omega
  have hlow : ∀ S : Fin (7 * m) → Bool, m * m ≤ monoEdges (7 * m) (c7Blowup m) S := by
    intro S
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; exact Nat.zero_le _
    · have h1 := c7_total h S
      rw [← ordered_cast, orderedMonoPairs_eq _ _ hG, ← Int.natCast_mul] at h1
      omega
  refine ⟨hG, hT, h5, hlow, ?_⟩
  obtain ⟨S, hS⟩ := erdos_odd_girth_7_bipartization _ _ hG hT h5
  refine ⟨S, Nat.le_antisymm ?_ (hlow S)⟩
  have e : 7 * m * (7 * m) = 49 * (m * m) := by grind
  omega

end Erdos23E2E

#print axioms Erdos23E2E.erdos_odd_girth_7_bipartization
#print axioms Erdos23E2E.c7_blowup_sharp
#print axioms Erdos23E2E.erdos23_low_c5_bipartization
#print axioms Erdos23E2E.erdos23_low_c5_bipartization_ordered
#print axioms Erdos23E2E.orderedC5_eq
#print axioms Erdos23E2E.orderedMonoPairs_eq
