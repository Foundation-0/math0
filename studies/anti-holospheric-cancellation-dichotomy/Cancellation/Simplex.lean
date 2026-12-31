import Cancellation.Chart

namespace Cancellation.Simplex
open Lean.Grind Std

abbrev Vec (K : Type) (n : Nat) := Fin n → K
variable {K : Type} [Field K] {n : Nat}

def sumOn (l : List (Fin n)) (f : Vec K n) : K := (l.map f).sum
def total (f : Vec K n) := sumOn (List.finRange n) f
def square (x : Vec K n) : Vec K n := fun i => x i * x i
def mix (t : K) (x y : Vec K n) : Vec K n := fun i => (1-t)*x i + t*y i

theorem linear (a b : K) (x y : Vec K n) :
    total (fun i => a*x i + b*y i) = a*total x + b*total y := by
  unfold total sumOn
  induction List.finRange n with
  | nil => simp only [List.map_nil, List.sum_nil]; grind
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    grind

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

def simplex (p : Vec K n) := (∀ i, 0 ≤ p i) ∧ total p = 1
def orthant (x : Vec K n) := (∀ i, 0 ≤ x i) ∧ total (square x) = 1
def hasRoot (p : K) := ∃ x, 0 ≤ x ∧ x*x = p
def liftable (p : Vec K n) := simplex p ∧ ∀ i, hasRoot (p i)

theorem convex (p q : Vec K n) (hp : simplex p) (hq : simplex q)
    (t : K) (ht : 0 ≤ t) (ht' : t ≤ 1) : simplex (mix t p q) := by
  constructor
  · intro i
    have := OrderedRing.mul_nonneg (show 0 ≤ 1-t by grind) (hp.1 i)
    have := OrderedRing.mul_nonneg ht (hq.1 i)
    unfold mix
    grind
  · unfold mix
    rw [linear, hp.2, hq.2]
    grind

theorem uniqueRoot (a b : K) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a*a = b*b) : a = b := by
  have hz : (a-b)*(a+b) = 0 := by grind
  rcases Field.of_mul_eq_zero hz with h' | h' <;> grind

noncomputable def root (p : K) : K := by
  classical
  exact if h : hasRoot p then Classical.choose h else 0

omit [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem rootSpec (p : K) (h : hasRoot p) : 0 ≤ root p ∧ root p * root p = p := by
  unfold root
  rw [dite_eq_left h]
  exact Classical.choose_spec h

noncomputable def lift (p : Vec K n) : Vec K n := fun i => root (p i)

theorem squareChart :
    Bijection (orthant (K := K) (n := n)) liftable square lift := by
  constructor
  · rintro x ⟨hx,hm⟩
    have hr : ∀ i, hasRoot (square x i) := fun i => ⟨_, hx i, rfl⟩
    refine ⟨⟨⟨fun i => OrderedRing.mul_nonneg (hx i) (hx i), hm⟩, hr⟩, ?_⟩
    funext i
    exact uniqueRoot _ _ (rootSpec _ (hr i)).1 (hx i) (rootSpec _ (hr i)).2
  · rintro p ⟨⟨_,hm⟩,hr⟩
    have e : square (lift p) = p := funext fun i => (rootSpec _ (hr i)).2
    exact ⟨⟨fun i => (rootSpec _ (hr i)).1, by rw [e, hm]⟩, e⟩

/-- Surjectivity onto the full simplex uses exactly the extra square-root hypothesis. -/
theorem fullChart (roots : ∀ p : K, 0 ≤ p → hasRoot p) :
    Bijection (orthant (K := K) (n := n)) simplex square lift := by
  constructor
  · intro x hx
    obtain ⟨h,e⟩ := squareChart.forward x hx
    exact ⟨h.1,e⟩
  · intro p hp
    exact squareChart.backward p ⟨hp, fun i => roots _ (hp.1 i)⟩

/-- The affine segment is taken in mixture coordinates, then lifted. -/
theorem transportedMix (roots : ∀ p : K, 0 ≤ p → hasRoot p)
    (x y : Vec K n) (hx : orthant x) (hy : orthant y)
    (t : K) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    let p := mix t (square x) (square y)
    orthant (lift p) ∧ square (lift p) = p :=
  (fullChart roots).backward _ (convex _ _ ((fullChart roots).forward _ hx).1
    ((fullChart roots).forward _ hy).1 _ ht ht')

theorem noRationalHalf (a : Rat) : a*a ≠ 1/2 := by
  intro e
  have h : (a^2).den = ((1:Rat)/2).den := congrArg Rat.den (by grind)
  rw [Rat.den_pow, Rat.div_def, Rat.one_mul, Rat.den_inv] at h
  simp at h
  have := Nat.le_self_pow (by decide : 2 ≠ 0) a.den
  have hd : a.den = 0 ∨ a.den = 1 ∨ a.den = 2 := by omega
  rcases hd with h' | h' | h' <;> simp [h'] at h

theorem rationalMidpoint :
    let p : Vec Rat 2 := fun _ => 1/2
    simplex p ∧ ¬ ∃ x, square x = p := by
  dsimp
  constructor
  · constructor
    · intro i
      grind
    · change (1:Rat)/2 + (1/2 + 0) = 1
      grind
  · rintro ⟨x,e⟩
    exact noRationalHalf (x 0) (congrFun e 0)

end Cancellation.Simplex
