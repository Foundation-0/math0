/-
  Algebraic core for mod-p² lifting of rank decompositions (Init-only).

  Tensors are functions `Nat → Nat → Nat → Int`. A term is a triple of vectors (u,v,w);
  its tensor is u(i)·v(j)·w(k). A perturbed term carries a base term and a perturbation
  δ = (x,y,z); its lift with respect to a modulus parameter p is (u+p·x, v+p·y, w+p·z).
-/
namespace PrimeModP2Lifting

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

/-- a sum of multiples of d is a multiple of d -/
theorem LS_dvd {α : Type} {d : Int} (L : List α) (f : α → Int) (h : ∀ x ∈ L, d ∣ f x) :
    d ∣ LS L f := by
  induction L with
  | nil => exact Int.dvd_zero d
  | cons x L ih =>
    rw [LS_cons]
    exact Int.dvd_add (h x (List.mem_cons_self ..))
      (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- the expansion identity (u+px)(v+py)(w+pz) = uvw + p·(first order) + p²·(rest) -/
theorem triple_expand (p u v w x y z : Int) :
    (u + p * x) * (v + p * y) * (w + p * z) =
      u * v * w + p * (x * v * w + u * y * w + u * v * z) +
        p * p * (x * y * w + x * v * z + u * y * z + p * (x * y * z)) := by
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

/-- the lifted term (u + p·x, v + p·y, w + p·z) -/
def Pert.lifted (p : Nat) (q : Pert) : Term :=
  ⟨fun i => q.base.u i + p * q.dlt.u i, fun j => q.base.v j + p * q.dlt.v j,
   fun k => q.base.w k + p * q.dlt.w k⟩

/-- first-order Jacobian applied to δ -/
def Pert.jac (q : Pert) : Tensor := fun i j k =>
  q.dlt.u i * q.base.v j * q.base.w k + q.base.u i * q.dlt.v j * q.base.w k +
    q.base.u i * q.base.v j * q.dlt.w k

/-- the coefficient of p² in the expansion -/
def Pert.quad (p : Nat) (q : Pert) : Tensor := fun i j k =>
  q.dlt.u i * q.dlt.v j * q.base.w k + q.dlt.u i * q.base.v j * q.dlt.w k +
    q.base.u i * q.dlt.v j * q.dlt.w k + p * (q.dlt.u i * q.dlt.v j * q.dlt.w k)

def liftedL (p : Nat) (P : List Pert) : List Term := P.map (Pert.lifted p)
def baseL (P : List Pert) : List Term := P.map Pert.base
def jacL (P : List Pert) : Tensor := fun i j k => LS P (fun q => q.jac i j k)
def quadL (p : Nat) (P : List Pert) : Tensor := fun i j k => LS P (fun q => q.quad p i j k)

/-- entrywise expansion of a lifted decomposition: F + p·J(δ) + p²·Q -/
theorem lift_expand (p : Nat) (P : List Pert) (i j k : Nat) :
    eval (liftedL p P) i j k =
      eval (baseL P) i j k + p * jacL P i j k + p * p * quadL p P i j k := by
  simp only [eval, liftedL, baseL, jacL, quadL, LS_map]
  induction P with
  | nil => simp [LS]
  | cons q P ih =>
    simp only [LS_cons, ih]
    simp only [Term.ten, Pert.lifted, Pert.jac, Pert.quad]
    rw [triple_expand]
    simp only [Int.mul_add]
    omega

/-- classical witness extraction -/
theorem exists_not_of_not_forall {α : Type} {p : α → Prop} (h : ¬ ∀ x, p x) : ∃ x, ¬ p x :=
  Classical.byContradiction fun hne => h fun x => Classical.byContradiction fun hx => hne ⟨x, hx⟩

end PrimeModP2Lifting
