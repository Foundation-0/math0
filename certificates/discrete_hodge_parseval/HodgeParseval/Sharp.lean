import HodgeParseval.Contraction

/-!
# The step condition is exact

The bound in `Contraction` cannot be improved from the numbers `h, m, ρ, β` alone. Two sites
with equal weights already contain pairs that come as close to the bound as desired, so the
condition is necessary as well as sufficient.
-/

namespace HodgeParseval

/-- Equal weights. -/
def flat {n : Nat} : Vec n := fun _ => 1

def dot {n : Nat} (u v : Vec n) : Rat := wdot flat u v

theorem flat_nonneg {n : Nat} (i : Fin n) : 0 ≤ flat i := by unfold flat; decide +kernel

theorem sum_two (f : Fin 2 → Rat) : sum f = f 0 + f 1 := by
  show f 0 + (f 1 + 0) = _
  grind

/-- A symmetric matrix with eigenvalue average `c`. -/
def tilt (c p q : Rat) : Mat 2 := fun i j =>
  if i = 0 then if j = 0 then c + p else q else if j = 0 then q else c - p

/-- A quarter turn scaled by `k`. -/
def turn (k : Rat) : Mat 2 := fun i j =>
  if i = 0 then if j = 0 then 0 else -k else if j = 0 then k else 0

theorem act_tilt (c p q : Rat) (v : Vec 2) :
    act (tilt c p q) v 0 = (c + p) * v 0 + q * v 1 ∧
      act (tilt c p q) v 1 = q * v 0 + (c - p) * v 1 := by
  unfold act tilt; simp only [sum_two]; constructor <;> rfl

theorem act_turn (k : Rat) (v : Vec 2) :
    act (turn k) v 0 = -k * v 1 ∧ act (turn k) v 1 = k * v 0 := by
  unfold act turn; simp only [sum_two]
  constructor
  · show 0 * v 0 + -k * v 1 = _; grind
  · show k * v 0 + 0 * v 1 = _; grind

theorem dot_two (u v : Vec 2) : wdot flat u v = u 0 * v 0 + u 1 * v 1 := by
  unfold wdot flat; rw [sum_two]; grind

/-- The two-site pairs used below satisfy the assumptions. -/
theorem tilt_turn_admissible {ρ β p q k : Rat} (hρ : 0 ≤ ρ)
    (hpq : p ^ 2 + q ^ 2 ≤ (ρ / 2) ^ 2) (hk : k ^ 2 ≤ β ^ 2) :
    Admissible flat ρ β (tilt (ρ / 2) p q) (turn k) := by
  have bound : ∀ e x y : Rat, e ^ 2 = 1 →
      e * (p * (x * x - y * y) + 2 * q * (x * y)) ≤ ρ / 2 * (x * x + y * y) := fun e x y he => by
    apply le_of_sq_le
    · have := sq_nonneg x; have := sq_nonneg y
      exact Rat.mul_nonneg (by grind) (by grind)
    · have h1 := sq_nonneg (p * (2 * (x * y)) - q * (x * x - y * y))
      have h2 := Rat.mul_nonneg (sq_nonneg (x * x + y * y))
        (show 0 ≤ (ρ / 2) ^ 2 - (p ^ 2 + q ^ 2) by grind)
      have h3 : e * (p * (x * x - y * y) + 2 * q * (x * y)) *
          (e * (p * (x * x - y * y) + 2 * q * (x * y))) =
          (p * (x * x - y * y) + 2 * q * (x * y)) ^ 2 := by
        have : ∀ w : Rat, e * w * (e * w) = e ^ 2 * w ^ 2 := fun w => by grind
        rw [this, he]; grind
      rw [h3]; grind
  constructor
  · intro u v; rw [dot_two, dot_two, (act_tilt _ _ _ v).1, (act_tilt _ _ _ v).2,
      (act_tilt _ _ _ u).1, (act_tilt _ _ _ u).2]; grind
  · intro v; rw [dot_two, (act_tilt _ _ _ v).1, (act_tilt _ _ _ v).2]
    have := bound (-1) (v 0) (v 1) (by grind); grind
  · intro v; rw [dot_two, dot_two, (act_tilt _ _ _ v).1, (act_tilt _ _ _ v).2]
    have := bound 1 (v 0) (v 1) (by grind); grind
  · intro u v; rw [dot_two, dot_two, (act_turn _ v).1, (act_turn _ v).2,
      (act_turn _ u).1, (act_turn _ u).2]; grind
  · intro v; rw [dot_two, dot_two, (act_turn _ v).1, (act_turn _ v).2]
    have h1 := sq_nonneg (v 0); have h2 := sq_nonneg (v 1)
    have := Rat.mul_nonneg (show 0 ≤ β ^ 2 - k ^ 2 by grind)
      (show 0 ≤ v 0 * v 0 + v 1 * v 1 by grind)
    grind

/-- Rational square roots to any accuracy. -/
theorem exists_sqrt {p η : Rat} (hp : 0 ≤ p) (hη : 0 < η) :
    ∃ y : Rat, 0 ≤ y ∧ y ^ 2 ≤ p ∧ p < (y + η) ^ 2 := by
  have search : ∀ N : Nat, p < ((N : Rat) * η) ^ 2 →
      ∃ y : Rat, 0 ≤ y ∧ y ^ 2 ≤ p ∧ p < (y + η) ^ 2 := by
    intro N
    induction N with
    | zero => intro h; exfalso; have : ((0 : Nat) : Rat) = 0 := rfl; rw [this] at h; grind
    | succ N ih =>
        intro h
        by_cases h1 : p < ((N : Rat) * η) ^ 2
        · exact ih h1
        · refine ⟨N * η, Rat.mul_nonneg (by exact_mod_cast Nat.zero_le N) (Rat.le_of_lt hη),
            by grind, ?_⟩
          have : ((N + 1 : Nat) : Rat) = (N : Rat) + 1 := by simp
          rw [this] at h; grind
  obtain ⟨N, hN⟩ : ∃ N : Nat, (p + 1) / η < N := by
    refine ⟨(((p + 1) / η).floor + 1).toNat, ?_⟩
    have h1 := Rat.lt_floor_add_one ((p + 1) / η)
    have h2 : (((p + 1) / η).floor + 1 : Int) ≤ ((((p + 1) / η).floor + 1).toNat : Int) :=
      Int.self_le_toNat _
    have h3 : ((((p + 1) / η).floor + 1 : Int) : Rat) ≤
        ((((p + 1) / η).floor + 1).toNat : Rat) := by exact_mod_cast h2
    grind
  apply search N
  have h1 := Rat.mul_pos hη (show 0 < (N : Rat) - (p + 1) / η by grind)
  have h2 : η * ((N : Rat) - (p + 1) / η) = N * η - (p + 1) := by grind
  rw [h2] at h1
  have h3 := Rat.mul_pos (show 0 < N * η - (p + 1) by grind) (show 0 < N * η + (p + 1) by grind)
  have h4 := sq_nonneg p
  grind

/-- The bound `(1 + t)² p ≤ σ²` for all rational `t` with `t² p ≤ r²` forces
`p ≤ (σ - r)²`. -/
theorem sharp_scalar {p r σ : Rat} (hr : 0 ≤ r) (hσ : r ≤ σ) (hp : 0 ≤ p)
    (H : ∀ t : Rat, t ^ 2 * p ≤ r ^ 2 → (1 + t) ^ 2 * p ≤ σ ^ 2) : p ≤ (σ - r) ^ 2 := by
  apply Classical.byContradiction
  intro hn
  have hs : 0 ≤ σ - r := by grind
  generalize hsd : σ - r = s at *
  have hσ' : σ = s + r := by grind
  subst hσ'
  -- a gap below the square root of `p`
  obtain ⟨g, hg, hgp⟩ : ∃ g : Rat, 0 < g ∧ (s + g) ^ 2 ≤ p := by
    obtain ⟨y, hy0, hy1, hy2⟩ := exists_sqrt (p := p) (η := (p - s ^ 2) / (2 * (s + p + 1))) hp
      (by rw [Rat.div_def]; exact Rat.mul_pos (by grind) (Rat.inv_pos.mpr (by grind)))
    refine ⟨y - s, ?_, by grind⟩
    apply Classical.byContradiction
    intro hc
    generalize hη : (p - s ^ 2) / (2 * (s + p + 1)) = η at hy2
    have e : η * (2 * (s + p + 1)) = p - s ^ 2 := by rw [← hη]; grind
    have hη0 : 0 < η := by
      apply Classical.byContradiction; intro h
      have := Rat.mul_nonneg (show 0 ≤ -η by grind) (show 0 ≤ 2 * (s + p + 1) by grind)
      grind
    have hη1 : η ≤ 1 := by
      apply Classical.byContradiction; intro h
      have := Rat.mul_pos (show 0 < η - 1 by grind) (show 0 < 2 * (s + p + 1) by grind)
      have := sq_nonneg s
      grind
    -- `p < (y + η)² ≤ (s + η)² ≤ s² + η (2 s + 1)`
    have k1 := Rat.mul_nonneg (show 0 ≤ s - y by grind) (show 0 ≤ s + y + 2 * η by grind)
    have k2 := Rat.mul_nonneg (Rat.le_of_lt hη0) (show 0 ≤ 1 - η by grind)
    have k3 := Rat.mul_nonneg (Rat.le_of_lt hη0) hp
    grind
  -- a rational just above the square root of `p`
  obtain ⟨y, hy0, hy1, hy2⟩ := exists_sqrt (p := p) (η := g * g / (4 * (r + g + 1))) hp
    (by rw [Rat.div_def]
        exact Rat.mul_pos (Rat.mul_pos hg hg) (Rat.inv_pos.mpr (by grind)))
  generalize hη : g * g / (4 * (r + g + 1)) = η at hy2
  have e : η * (4 * (r + g + 1)) = g * g := by rw [← hη]; grind
  have hη0 : 0 < η := by
    apply Classical.byContradiction; intro h
    have := Rat.mul_nonneg (show 0 ≤ -η by grind) (show 0 ≤ 4 * (r + g + 1) by grind)
    have := Rat.mul_pos hg hg
    grind
  have hηg : 4 * η ≤ g := by
    apply Classical.byContradiction; intro h
    have h1 := Rat.mul_pos hg (show 0 < 4 * η - g by grind)
    have h2 := Rat.mul_nonneg (Rat.le_of_lt hη0) hr
    grind
  have hx : 0 < y + η := by grind
  have hxg : s + g < y + η := by
    apply Classical.byContradiction; intro h
    have := Rat.mul_nonneg (show 0 ≤ s + g - (y + η) by grind)
      (show 0 ≤ s + g + (y + η) by grind)
    grind
  generalize hX : y + η = x at *
  have hy : y = x - η := by grind
  subst hy
  have hxx : r / x * x = r := by grind
  have h1 : (r / x) ^ 2 * p ≤ r ^ 2 := by
    have := Rat.mul_nonneg (sq_nonneg (r / x)) (show 0 ≤ x ^ 2 - p by grind)
    have e1 : r / x * (r / x) * (x ^ 2 - p) = (r / x * x) ^ 2 - (r / x) ^ 2 * p := by grind
    rw [e1, hxx] at this; grind
  have h2 := H _ h1
  have h3 : (x + r) ^ 2 * p ≤ ((s + r) * x) ^ 2 := by
    have := Rat.mul_nonneg (sq_nonneg x) (show 0 ≤ (s + r) ^ 2 - (1 + r / x) ^ 2 * p by grind)
    have e1 : (1 + r / x) * x = x + r := by grind
    have e2 : x * x * ((s + r) ^ 2 - (1 + r / x) ^ 2 * p) =
        ((s + r) * x) ^ 2 - ((1 + r / x) * x) ^ 2 * p := by grind
    rw [e2, e1] at this; grind
  have h4 : (x + r) * (x - η) ≤ (s + r) * x := by
    apply le_of_sq_le (Rat.mul_nonneg (by grind) (by grind))
    have := Rat.mul_nonneg (sq_nonneg (x + r)) (show 0 ≤ p - (x - η) ^ 2 by grind)
    grind
  -- so `x (x - η - s) ≤ r η`, while the left side is at least `g (g / 2)`
  have h5 := Rat.mul_nonneg (show 0 ≤ x - g by grind) (show 0 ≤ x - η - s by grind)
  have h6 := Rat.mul_nonneg (Rat.le_of_lt hg) (show 0 ≤ x - η - s - g / 2 by grind)
  have h7 := Rat.mul_nonneg (Rat.le_of_lt hη0) (Rat.le_of_lt hg)
  have h8 := Rat.mul_pos hg hg
  grind

/-- The choice of potential that lines the two pieces up. -/
theorem sharp_choice {h ρ β c t : Rat} (hh : 0 < h)
    (ht : t ^ 2 * (c ^ 2 + h ^ 2 * β ^ 2) ≤ (h * ρ / 2) ^ 2) :
    ∃ w : Rat, h * w = t * c ∧ (-w) ^ 2 + (-(t * β)) ^ 2 ≤ (ρ / 2) ^ 2 := by
  refine ⟨t * c / h, by grind, ?_⟩
  have e : h * (t * c / h) = t * c := by grind
  generalize t * c / h = w at *
  apply Classical.byContradiction
  intro hn
  have h1 := Rat.mul_pos (Rat.mul_pos hh hh)
    (show 0 < (-w) ^ 2 + (-(t * β)) ^ 2 - (ρ / 2) ^ 2 by grind)
  have h2 : (h * w) ^ 2 = (t * c) ^ 2 := by rw [e]
  have h3 : h * h * ((-w) ^ 2 + (-(t * β)) ^ 2 - (ρ / 2) ^ 2) =
      (h * w) ^ 2 + t ^ 2 * (h ^ 2 * β ^ 2) - (h * ρ / 2) ^ 2 := by grind
  rw [h3, h2] at h1
  have h4 : t ^ 2 * (c ^ 2 + h ^ 2 * β ^ 2) = (t * c) ^ 2 + t ^ 2 * (h ^ 2 * β ^ 2) := by grind
  rw [h4] at ht
  grind

/-- **Exact worst case.** For step size `h > 0`, a factor `σ ≥ 0` bounds every admissible
two-site step if and only if `σ ≥ h ρ / 2 + √((1 - h m - h ρ / 2)² + h² β²)`, written here
without a square root. By `step_bound` the same factor then works for every size. -/
theorem worst_case_iff {h m ρ β σ : Rat} (hh : 0 < h) (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) :
    (∀ S K : Mat 2, Admissible flat ρ β S K → ∀ v,
        dot (step h m S K v) (step h m S K v) ≤ σ ^ 2 * dot v v) ↔
      h * ρ / 2 ≤ σ ∧
        (1 - h * m - h * ρ / 2) ^ 2 + h ^ 2 * β ^ 2 ≤ (σ - h * ρ / 2) ^ 2 := by
  constructor
  · intro H
    -- the image of the first coordinate vector
    have img : ∀ p q k : Rat, p ^ 2 + q ^ 2 ≤ (ρ / 2) ^ 2 → k ^ 2 ≤ β ^ 2 →
        (1 - h * m - h * (ρ / 2 + p)) ^ 2 + (h * (k - q)) ^ 2 ≤ σ ^ 2 := fun p q k h1 h2 => by
      have := H _ _ (tilt_turn_admissible hρ h1 h2) (fun i => if i = 0 then 1 else 0)
      unfold dot step at this
      simp only [dot_two, (act_tilt _ _ _ _).1, (act_tilt _ _ _ _).2, (act_turn _ _).1,
        (act_turn _ _).2] at this
      simp at this
      grind
    have sqb := sq_nonneg β
    have a1 := img (-(ρ / 2)) 0 0 (by grind) (by grind)
    have a2 := img (ρ / 2) 0 0 (by grind) (by grind)
    have b1 := le_of_sq_le (a := 1 - h * m) hσ (by grind)
    have b2 := le_of_sq_le (a := -(1 - h * m - h * ρ)) hσ (by grind)
    have hr : h * ρ / 2 ≤ σ := by grind
    refine ⟨hr, sharp_scalar ?_ hr ?_ fun t ht => ?_⟩
    · have := Rat.mul_nonneg (Rat.le_of_lt hh) hρ; grind
    · have := sq_nonneg (1 - h * m - h * ρ / 2); have := sq_nonneg (h * β); grind
    · obtain ⟨w, hw, hwb⟩ := sharp_choice hh ht
      have hc := img (-w) (-(t * β)) β hwb (Rat.le_refl)
      have e1 : 1 - h * m - h * (ρ / 2 + -w) = (1 + t) * (1 - h * m - h * ρ / 2) := by
        clear img hc; grind
      have e2 : h * (β - -(t * β)) = (1 + t) * (h * β) := by clear img hc; grind
      rw [e1, e2] at hc
      clear img; grind
  · intro ⟨h1, h2⟩ S K hA v
    exact step_bound flat_nonneg hρ (Rat.le_of_lt hh) hA h1 h2 v

/-- **Exact step condition.** Every admissible two-site step is nonexpansive if and only if
`h (m² + m ρ + β²) ≤ 2 m`. By `step_nonexpansive` the condition then covers every size. -/
theorem nonexpansive_iff {h m ρ β : Rat} (hh : 0 < h) (hm : 0 < m) (hρ : 0 ≤ ρ) :
    (∀ S K : Mat 2, Admissible flat ρ β S K → ∀ v,
        dot (step h m S K v) (step h m S K v) ≤ dot v v) ↔
      h * (m ^ 2 + m * ρ + β ^ 2) ≤ 2 * m := by
  constructor
  · intro H
    have hw := (worst_case_iff (m := m) (β := β) hh hρ (show (0 : Rat) ≤ 1 by decide +kernel)).mp
      (fun S K hA v => by have := H S K hA v; grind)
    apply Classical.byContradiction
    intro hn
    have := Rat.mul_pos hh (show 0 < h * (m ^ 2 + m * ρ + β ^ 2) - 2 * m by grind)
    grind
  · intro hc S K hA v
    exact step_nonexpansive flat_nonneg hρ (Rat.le_of_lt hh) hm hA hc v

/-- The condition obtained by bounding the cross term separately implies the exact one. -/
theorem separate_bound_implies {h m ρ β : Rat} (hh : 0 ≤ h) (hρ : 0 ≤ ρ) (hc : h * m < 1)
    (H : h * β ^ 2 ≤ (2 * m - h * m ^ 2) * (1 - h * ρ / (2 * (1 - h * m)))) :
    h * (m ^ 2 + m * ρ + β ^ 2) ≤ 2 * m := by
  have e : (2 * m - h * m ^ 2) * (1 - h * ρ / (2 * (1 - h * m))) =
      2 * m - h * m ^ 2 - h * m * ρ - h * h * (m * m) * ρ * (1 / (2 * (1 - h * m))) := by grind
  have h1 : 0 ≤ 1 / (2 * (1 - h * m)) := by
    rw [Rat.div_def]
    exact Rat.mul_nonneg (by decide +kernel) (Rat.le_of_lt (Rat.inv_pos.mpr (by grind)))
  have h2 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg hh hh)
    (sq_nonneg m)) hρ) h1
  grind

end HodgeParseval
