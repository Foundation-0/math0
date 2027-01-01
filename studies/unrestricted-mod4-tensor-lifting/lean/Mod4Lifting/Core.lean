/-
  Algebraic core for mod-4 lifting of rank decompositions (Init-only).

  Tensors are functions `Nat → Nat → Nat → Int`. A term is a triple of vectors (u,v,w);
  its tensor is u(i)·v(j)·w(k). A perturbed term carries a base term and a perturbation
  δ = (x,y,z); its lift is (u+2x, v+2y, w+2z).
-/
namespace Mod4Lifting

/-- sum over a list of items -/
def LS {α : Type} (L : List α) (f : α → Int) : Int := (L.map f).sum

theorem LS_nil {α : Type} (f : α → Int) : LS [] f = 0 := rfl

theorem LS_cons {α : Type} (x : α) (L : List α) (f : α → Int) :
    LS (x :: L) f = f x + LS L f := by
  simp [LS]

theorem LS_append {α : Type} (L M : List α) (f : α → Int) :
    LS (L ++ M) f = LS L f + LS M f := by
  induction L with
  | nil => simp [LS]
  | cons x L ih => rw [List.cons_append, LS_cons, LS_cons, ih]; omega

theorem LS_map {α β : Type} (L : List α) (g : α → β) (f : β → Int) :
    LS (L.map g) f = LS L (fun x => f (g x)) := by
  simp [LS, List.map_map]; rfl

/-- the mod-4 parity expansion identity -/
theorem triple_expand (u v w x y z : Int) :
    (u + 2 * x) * (v + 2 * y) * (w + 2 * z) =
      u * v * w + 2 * (x * v * w + u * y * w + u * v * z) +
        4 * (x * y * w + x * v * z + u * y * z + 2 * (x * y * z)) := by
  simp only [Int.add_mul, Int.mul_add]
  grind

structure Term where
  u : Nat → Int
  v : Nat → Int
  w : Nat → Int

abbrev Tensor := Nat → Nat → Nat → Int

def Term.ten (t : Term) : Tensor := fun i j k => t.u i * t.v j * t.w k

/-- evaluation of a list of terms -/
def eval (L : List Term) : Tensor := fun i j k => LS L (fun t => t.ten i j k)

theorem eval_append (L M : List Term) (i j k : Nat) :
    eval (L ++ M) i j k = eval L i j k + eval M i j k := by
  unfold eval; exact LS_append _ _ _

/-- a base term together with its perturbation δ = (x,y,z) -/
structure Pert where
  base : Term
  dlt : Term

def Pert.lifted (p : Pert) : Term :=
  ⟨fun i => p.base.u i + 2 * p.dlt.u i, fun j => p.base.v j + 2 * p.dlt.v j,
   fun k => p.base.w k + 2 * p.dlt.w k⟩

/-- first-order Jacobian applied to δ -/
def Pert.jac (p : Pert) : Tensor := fun i j k =>
  p.dlt.u i * p.base.v j * p.base.w k + p.base.u i * p.dlt.v j * p.base.w k +
    p.base.u i * p.base.v j * p.dlt.w k

def Pert.quad (p : Pert) : Tensor := fun i j k =>
  p.dlt.u i * p.dlt.v j * p.base.w k + p.dlt.u i * p.base.v j * p.dlt.w k +
    p.base.u i * p.dlt.v j * p.dlt.w k + 2 * (p.dlt.u i * p.dlt.v j * p.dlt.w k)

def liftedL (P : List Pert) : List Term := P.map Pert.lifted
def baseL (P : List Pert) : List Term := P.map Pert.base
def jacL (P : List Pert) : Tensor := fun i j k => LS P (fun p => p.jac i j k)
def quadL (P : List Pert) : Tensor := fun i j k => LS P (fun p => p.quad i j k)

/-- entrywise expansion of a lifted decomposition: F + 2·J(δ) + 4·Q -/
theorem lift_expand (P : List Pert) (i j k : Nat) :
    eval (liftedL P) i j k = eval (baseL P) i j k + 2 * jacL P i j k + 4 * quadL P i j k := by
  simp only [eval, liftedL, baseL, jacL, quadL, LS_map]
  induction P with
  | nil => simp [LS]
  | cons p P ih =>
    simp only [LS_cons, ih]
    simp only [Term.ten, Pert.lifted, Pert.jac, Pert.quad]
    rw [triple_expand]; omega

/-- classical witness extraction -/
theorem exists_not_of_not_forall {α : Type} {p : α → Prop} (h : ¬ ∀ x, p x) : ∃ x, ¬ p x :=
  Classical.byContradiction fun hne => h fun x => Classical.byContradiction fun hx => hne ⟨x, hx⟩

/-! ### parity helpers -/

theorem two_dvd_mul_iff (x y : Int) : 2 ∣ x * y ↔ 2 ∣ x ∨ 2 ∣ y := by
  have h := Int.mul_emod x y 2
  have hx2 : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have hy2 : y % 2 = 0 ∨ y % 2 = 1 := by omega
  rcases hx2 with hx | hx <;>
    rcases hy2 with hy | hy <;>
    rw [hx, hy] at h <;> omega

theorem odd_mul {x y : Int} (hx : ¬ 2 ∣ x) (hy : ¬ 2 ∣ y) : ¬ 2 ∣ x * y :=
  fun hh => ((two_dvd_mul_iff _ _).1 hh).elim hx hy

theorem odd3 {x y z : Int} (h : ¬ 2 ∣ x * y * z) : ¬ 2 ∣ x ∧ ¬ 2 ∣ y ∧ ¬ 2 ∣ z := by
  have h1 : ¬ 2 ∣ x * y := fun hh => h ((two_dvd_mul_iff _ _).2 (Or.inl hh))
  exact ⟨fun hh => h1 ((two_dvd_mul_iff _ _).2 (Or.inl hh)),
    fun hh => h1 ((two_dvd_mul_iff _ _).2 (Or.inr hh)),
    fun hh => h ((two_dvd_mul_iff _ _).2 (Or.inr hh))⟩

/-- multiplying by an odd number does not change parity -/
theorem odd_mul_congr (m x : Int) (hm : ¬ 2 ∣ m) : 2 ∣ m * x - x := by
  obtain ⟨q, hq⟩ : 2 ∣ m - 1 := by omega
  have e : m = 2 * q + 1 := by omega
  rw [e, Int.add_mul, Int.one_mul, Int.mul_assoc]
  omega

end Mod4Lifting
