import OAI.Jet

namespace OAI.BalancedTransport.Jet
noncomputable section
open Set

/-- A vector field has one polynomial representation per component
throughout the closed half-space of nonnegative times. -/
def Models (v : Velocity) (h : ℝ) (p : Fin 3 → P) :=
  ∀ t, 0 ≤ t → ∀ x i, v t x i = eval (atom h (t,x)) (p i)

private lemma time_deriv (h t : ℝ) (x : Space) (p : P) :
    HasDerivAt (fun s => eval (atom h (s,x)) p)
      (eval (atom h (t,x)) (diff none p)) t := by
  exact eval_deriv h none (fun s => (s,x)) t (hasDerivAt_id' t)
    (fun i => hasDerivAt_const t (x i)) p

variable {v : Velocity} {h : ℝ} {p : Fin 3 → P}

lemma Models.time (hp : Models v h p) : Models (timeD v) h (fun i => diff none (p i)) := by
  intro t ht x i
  have hd : HasDerivWithinAt (fun s => v s x)
      (fun j => eval (atom h (t,x)) (diff none (p j))) (Ici 0) t :=
    hasDerivWithinAt_pi.mpr fun j =>
      (time_deriv h t x (p j)).hasDerivWithinAt.congr
        (fun s hs => hp s hs x j) (hp t ht x j)
  exact congrFun (hd.derivWithin (uniqueDiffOn_Ici 0 t ht)) i

lemma Models.space (hp : Models v h p) (hv : Localized v) (j : Fin 3) :
    Models (spaceD j v) h (fun i => diff (some j) (p i)) := by
  intro t ht x i
  let b : Space := Pi.single j 1
  have hd : HasLineDerivAt ℝ (v t)
      (fun k => eval (atom h (t,x)) (diff (some j) (p k))) x b := by
    apply hasDerivAt_pi.mpr
    intro k
    have hx (l : Fin 3) : HasDerivAt (fun s : ℝ => (x + s • b) l) (dx (some j) l) 0 := by
      simpa [dx, b, Pi.single_apply, eq_comm] using
        (((hasDerivAt_id' (0:ℝ)).mul_const (b l)).const_add (x l))
    have he := eval_deriv h (some j) (fun s => (t, x + s • b)) 0
      (hasDerivAt_const _ t) hx (p k)
    simp only [hp t ht]
    simpa only [zero_smul, add_zero] using he
  have hs : ContDiff ℝ (⊤ : ℕ∞) (v t) :=
    hv.regular.comp (contDiff_const.prodMk contDiff_id)
  exact congrFun ((((hs.differentiable (by simp)) x).hasFDerivAt.hasLineDerivAt b).unique hd) i

lemma Models.mixed (hp : Models v h p) (hv : Localized v) (a : MultiIndex) :
    Models (mixedD a v) h (fun i => many (p i) a) := by
  induction a with
  | nil => exact hp
  | cons d a ih =>
    cases d with
    | none => exact ih.time
    | some j => exact ih.space (hv.mixed a) j

def ang : P := [[(9,0),(4,0),(7,0)]]
def vel : Fin 3 → P :=
  ![times (diff none ang) [[(0,1),(8,0),(6,0),(2,0)]],
    times (diff none ang) [[(8,0),(6,0),(1,0)]], []]

private lemma angle_eval (h t : ℝ) (x : Space) :
    eval (atom h (t,x)) ang = angle h t := by
  simp [ang, eval, mono, atom, angle, Real.smoothTransition, denom, div_eq_mul_inv]

lemma velocity_models (h : ℝ) : Models (driven h) h vel := by
  intro t _ x i
  have he := time_deriv h t x ang
  simp_rw [angle_eval] at he
  have hd := he.deriv
  fin_cases i <;> simp [driven, spin, vel, hd] <;>
    simp [eval, mono, atom, radial] <;> ring

def inertia (i : Fin 3) : P :=
  diff none (vel i) ++ (times (vel 0) (diff (some 0) (vel i)) ++
    times (vel 1) (diff (some 1) (vel i)) ++ times (vel 2) (diff (some 2) (vel i)))

def viscosity (i : Fin 3) : P :=
  times [[(0,1)]] (diff (some 0) (diff (some 0) (vel i)) ++
    diff (some 1) (diff (some 1) (vel i)) ++ diff (some 2) (diff (some 2) (vel i)))

lemma inertia_models (h : ℝ) : Models (inertialCoefficient (driven h)) h inertia := by
  intro t ht x i
  have hm := velocity_models h
  have hs := hm.space (driven_local h)
  simp only [inertialCoefficient, convection, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Fin.sum_univ_three, inertia, eval_append, eval_times,
    hm.time t ht x, hm t ht x, fun j => hs j t ht x]

lemma viscosity_models (h : ℝ) : Models (viscousCoefficient (driven h)) h viscosity := by
  intro t ht x i
  have hs (j : Fin 3) := ((velocity_models h).space (driven_local h) j).space
    ((driven_local h).space j) j t ht x i
  have hneg : eval (atom h (t,x)) [[(0,1)]] = -1 := by simp [eval, mono, atom]
  simp only [viscousCoefficient, laplacian, Pi.neg_apply, Pi.add_apply, Fin.sum_univ_three,
    viscosity, eval_times, eval_append, hneg, neg_one_mul, hs]

end
end OAI.BalancedTransport.Jet
