import RamseyFit
import RamseyBudget

/- Scaled copies can hit arbitrary pairs. We charge the sum of their
   squared scales, so that no chain of unit distances is needed. -/
namespace OAI.EuclideanRamsey
noncomputable section

variable {s d : ℕ} {shape : Fin s → Fin s → ℝ}

abbrev Letters := ℕ →₀ ℝ
abbrev LetterGroup := FreeGroup Letters
abbrev Paths (shape : Fin s → Fin s → ℝ) := WeightedPath finiteSq shape

private theorem path_nonneg {u : Fin s → LetterGroup} {t : ℝ} (h : Paths shape u t) :
    0 ≤ t := by
  induction h with
  | common => exact le_rfl
  | copy _ _ ht => exact ht
  | mul _ _ ih ik => exact add_nonneg ih ik

private def reachable (shape : Fin s → Fin s → ℝ) (u : Fin s → LetterGroup) :=
  ∃ t, Paths shape u t

private theorem reach_const (x : LetterGroup) : reachable shape (fun _ => x) :=
  ⟨_,.common x⟩

private theorem reach_mul (u v : Fin s → LetterGroup)
    (hu : reachable shape u) (hv : reachable shape v) : reachable shape (u*v) := by
  obtain ⟨_,h⟩ := hu
  obtain ⟨_,g⟩ := hv
  exact ⟨_,.mul h g⟩

private def Flexible (shape : Fin s → Fin s → ℝ) : Prop :=
  ∀ i j : Fin s, i ≠ j → ∀ x y : Letters, ∃ u, reachable shape u ∧
    u i = FreeGroup.of x ∧ u j = FreeGroup.of y

private theorem inverse_on_two (h : Flexible shape) (i j : Fin s) (hij : i ≠ j)
    (u : Fin s → LetterGroup) (hu : reachable shape u) :
    ∃ v, reachable shape v ∧ v i = (u i)⁻¹ ∧ v j = (u j)⁻¹ := by
  obtain ⟨_,hw⟩ := hu
  induction hw with
  | common x => exact ⟨_,reach_const x⁻¹,rfl,rfl⟩
  | copy f t ht hf =>
    obtain ⟨v,hv,hi,hj⟩ := h i j hij (f j) (f i)
    exact ⟨_,reach_mul _ _ (reach_mul _ _ (reach_const (FreeGroup.of (f i))⁻¹) hv)
      (reach_const (FreeGroup.of (f j))⁻¹), by simp [hi], by simp [hj]⟩
  | mul _ _ ih ik =>
    obtain ⟨v,hv,hi,hj⟩ := ih
    obtain ⟨w,hw,hk,hl⟩ := ik
    exact ⟨_,reach_mul _ _ hw hv,by simp [hi,hk],by simp [hj,hl]⟩

private def onTwo (h : Flexible shape) (i j : Fin s) (hij : i ≠ j) : Subgroup LetterGroup where
  carrier := {x | ∃ u, reachable shape u ∧ u i = x ∧ u j = 1}
  one_mem' := ⟨_,reach_const 1,rfl,rfl⟩
  mul_mem' := by
    rintro x y ⟨u,hu,hi,hj⟩ ⟨v,hv,hk,hl⟩
    exact ⟨_,reach_mul _ _ hu hv,by simp [hi,hk],by simp [hj,hl]⟩
  inv_mem' := by
    rintro x ⟨u,hu,hi,hj⟩
    obtain ⟨v,hv,hk,hl⟩ := inverse_on_two h i j hij u hu
    exact ⟨v,hv,hk.trans (congrArg Inv.inv hi),by simp [hl,hj]⟩

private instance onTwo_normal (h : Flexible shape) (i j : Fin s) (hij : i ≠ j) :
    (onTwo h i j hij).Normal where
  conj_mem := by
    rintro x ⟨u,hu,hi,hj⟩ y
    exact ⟨_,reach_mul _ _ (reach_mul _ _ (reach_const y) hu) (reach_const y⁻¹),
      by simp [hi],by simp [hj]⟩

def differences : Subgroup LetterGroup :=
  Subgroup.normalClosure {x | ∃ a b : Letters, x = FreeGroup.of a * (FreeGroup.of b)⁻¹}

instance differences_normal : differences.Normal := by unfold differences; infer_instance

theorem difference_mem (x y : Letters) :
    FreeGroup.of x * (FreeGroup.of y)⁻¹ ∈ differences :=
  Subgroup.subset_normalClosure ⟨x,y,rfl⟩

private theorem projection_two (h : Flexible shape) (i j : Fin s) (hij : i ≠ j) :
    differences ≤ onTwo h i j hij := by
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨x,y,rfl⟩
  obtain ⟨u,hu,hi,hj⟩ := h i j hij x y
  exact ⟨_,reach_mul _ _ hu (reach_const (FreeGroup.of y)⁻¹),by simp [hi],by simp [hj]⟩

/-- A pair of paths for a quotient with its combined cost bounded above. -/
def PathFraction (shape : Fin s → Fin s → ℝ) (z : Fin s → LetterGroup) (b : ℝ) : Prop :=
  ∃ u v t r, Paths shape u t ∧ Paths shape v r ∧ t+r ≤ b ∧ ∀ i, u i * (v i)⁻¹ = z i

private theorem empty_fraction : PathFraction shape (fun _ => 1) 0 :=
  ⟨_,_,_,_,.common 1,.common 1,by simp,by simp⟩

private theorem add_one_fraction {u : Fin s → LetterGroup} {b c : ℝ}
    (hu : PathFraction shape u b) {i : Fin s} {x : LetterGroup}
    (hx : PathFraction shape (fun j => if j = i then x else 1) c) :
    PathFraction shape (fun j => u j * (if j = i then x else 1)) (b+c) := by
  obtain ⟨p,q,t,r,hp,hq,hb,he⟩ := hu
  obtain ⟨f,g,a,d,hf,hg,hc,hh⟩ := hx
  refine ⟨_,_,_,_,.mul (.mul hp (.common (q i)⁻¹)) hf,
    .mul (.mul hq (.common (q i)⁻¹)) hg,by linarith,fun j => ?_⟩
  dsimp only at hh ⊢
  rw [← he j]
  by_cases h : j = i
  · subst j
    rw [← hh i]
    group
  · have eq : f j = g j := mul_inv_eq_one.mp (by simpa [h] using hh j)
    simp only [h, ↓reduceIte,eq]
    group

def pathBudget (shape : Fin s → Fin s → ℝ) (i : Fin s) : Budget LetterGroup where
  ok x b := PathFraction shape (fun j => if j = i then x else 1) b
  one := by simpa using (empty_fraction (shape := shape))
  mono := by
    rintro x a b ⟨u,v,t,r,hu,hv,h,he⟩ hab
    exact ⟨u,v,t,r,hu,hv,h.trans hab,he⟩
  mul := by
    intro x y a b hx hy
    convert add_one_fraction hx hy using 1
    funext j
    by_cases h : j = i <;> simp [h]
  inv := by
    rintro x a ⟨u,v,t,r,hu,hv,h,he⟩
    refine ⟨v,u,r,t,hv,hu,by rwa [add_comm],fun j => ?_⟩
    by_cases hj : j = i <;> simpa [hj] using congrArg Inv.inv (he j)
  conj := by
    rintro g x a ⟨u,v,t,r,hu,hv,h,he⟩
    refine ⟨_,_,_,_,.mul (.common g) hu,.mul (.common g) hv,by simpa using h,fun j => ?_⟩
    rw [show g * u j * (g * v j)⁻¹ = g * (u j * (v j)⁻¹) * g⁻¹ by group,he]
    by_cases hj : j = i <;> simp [hj]

theorem finite_budget (a : Fin s → Space d) (ha : Function.Injective a)
    (i : Fin s) (x : LetterGroup) (hx : x ∈ correctionSeries differences s) :
    ∃ b, (pathBudget (fun j k => dist (a j) (a k) ^ 2) i).ok x b := by
  have h : Flexible (fun j k => dist (a j) (a k) ^ 2) := by
    intro j k hjk y z
    obtain ⟨f,t,ht,hj,hk,hf⟩ := fit_pair a ha j k hjk y z
    exact ⟨_,⟨_,.copy f t ht hf⟩,by rw [hj],by rw [hk]⟩
  obtain ⟨u,v,⟨t,hu⟩,⟨r,hv⟩,he⟩ := correction_fraction (N := differences) (M := reachable _)
    reach_const reach_mul (fun j k hjk x hx => projection_two h j k hjk hx)
    (inverse_on_two h) i x hx
  exact ⟨t+r,u,v,t,r,hu,hv,le_rfl,he⟩

theorem join_budgets {x y : Fin s → LetterGroup} {b : ℝ}
    (h : ∀ i, (pathBudget shape i).ok (x i * (y i)⁻¹) b) :
    ∃ u v t r, Paths shape u t ∧ Paths shape v r ∧ 0 ≤ t ∧ t+r ≤ s*b ∧
      (∀ i, x i * u i = y i * v i) := by
  have step (S : Finset (Fin s)) :
      PathFraction shape (fun i => if i ∈ S then (x i)⁻¹ * y i else 1) (S.card*b) := by
    induction S using Finset.induction_on with
    | empty => simpa using (empty_fraction (shape := shape))
    | @insert i S hi ih =>
      have hh := (pathBudget shape i).conj (x i)⁻¹ ((pathBudget shape i).inv (h i))
      rw [show (x i)⁻¹ * (x i * (y i)⁻¹)⁻¹ * ((x i)⁻¹)⁻¹ = (x i)⁻¹ * y i by group] at hh
      change PathFraction shape (fun j => if j = i then (x i)⁻¹ * y i else 1) b at hh
      convert add_one_fraction ih hh using 1
      · funext j
        by_cases hj : j = i
        · simp [hj,hi]
        · simp [hj]
      · rw [Finset.card_insert_of_notMem hi]
        push_cast
        ring
  obtain ⟨u,v,t,r,hu,hv,hb,he⟩ := step Finset.univ
  refine ⟨u,v,t,r,hu,hv,path_nonneg hu,by simpa using hb,fun i => ?_⟩
  have hi : u i * (v i)⁻¹ = (x i)⁻¹ * y i := by simpa using he i
  exact (mul_inv_eq_iff_eq_mul.mp (by rw [mul_assoc,hi,mul_inv_cancel_left]))

end
end OAI.EuclideanRamsey
