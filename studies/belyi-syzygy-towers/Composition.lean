import Balance

namespace BelyiTowers

theorem degree_scale (t : Nat) (xs : List Nat) : (scale t xs).sum = t * xs.sum := by
  induction xs with
  | nil => simp [scale]
  | cons e xs ih =>
    simp only [scale, List.map_cons, List.sum_cons, Nat.mul_add] at *
    rw [ih]

theorem cost_scale {m : Nat} (hm : 0 < m) (t : Nat) (xs : List Nat) :
    cost m (scale t xs) = cost (residual m t) xs := by
  have hp := Rat.natCast_pos.mpr hm
  have hr := Rat.natCast_pos.mpr (residual_pos hm t)
  have prod : (residual m t : Rat) * (m.gcd t : Rat) = m := by
    rw [← Rat.natCast_mul, residual, Nat.div_mul_cancel (Nat.gcd_dvd_left ..)]
  unfold cost
  rw [modes_scale hm, Rat.natCast_mul]
  have h1 := Rat.div_mul_cancel (a := (m.gcd t : Rat) * modes xs (residual m t)) (Rat.ne_of_gt hp)
  have h2 := Rat.div_mul_cancel (a := (modes xs (residual m t) : Rat)) (Rat.ne_of_gt hr)
  have hn := Rat.ne_of_gt hp
  grind

structure Branch where
  index : Nat
  children : List Nat

def Regular (d : Nat) (bs : List Branch) :=
  ∀ b ∈ bs, 0 < b.index ∧ b.children.sum = d ∧ ∀ f ∈ b.children, 0 < f

def parents (bs : List Branch) := bs.map Branch.index
def composite (bs : List Branch) := bs.flatMap (fun b => scale b.index b.children)
def lower (m : Nat) (bs : List Branch) : List Fibre :=
  bs.map fun b => ⟨residual m b.index, b.children⟩

theorem lower_valid {m d : Nat} (hm : 0 < m) {bs : List Branch} (hb : Regular d bs) :
    Valid d (lower m bs) := by
  intro f hf
  obtain ⟨b, h, rfl⟩ := List.mem_map.mp hf
  exact ⟨residual_pos hm _, (hb b h).2⟩

theorem tower_data {d : Nat} {bs : List Branch} (hb : Regular d bs) :
    (composite bs).sum = d * (parents bs).sum ∧
    (∀ n ∈ composite bs, 0 < n) ∧
    ram (composite bs) = d * ram (parents bs) + (bs.map fun b => ram b.children).sum := by
  induction bs with
  | nil => simp [parents, composite, ram]
  | cons b bs ih =>
    simp only [Regular, List.forall_mem_cons] at hb
    obtain ⟨he,hd,hp⟩ := hb.1
    obtain ⟨deg,pos,rr⟩ := ih hb.2
    have ps : ∀ n ∈ scale b.index b.children, 0 < n := by
      intro n hn
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hn
      exact Nat.mul_pos he (hp i hi)
    have count := ram_count _ ps
    have count' := ram_count _ hp
    have len : (scale b.index b.children).length = b.children.length := List.length_map _
    rw [len, degree_scale, hd] at count
    have sub : ram (scale b.index b.children) = d * (b.index-1) + ram b.children := by
      rw [Nat.mul_sub, Nat.mul_one, Nat.mul_comm d b.index]
      have := Nat.le_mul_of_pos_left d he
      omega
    have ra (xs ys : List Nat) : ram (xs ++ ys) = ram xs + ram ys := by
      simp [ram, List.sum_append]
    change (scale b.index b.children ++ composite bs).sum = d * (b.index :: parents bs).sum ∧
      (∀ n ∈ scale b.index b.children ++ composite bs, 0 < n) ∧
      ram (scale b.index b.children ++ composite bs) =
        d * ram (b.index :: parents bs) + (List.map (fun a => ram a.children) (b::bs)).sum
    rw [List.sum_append, degree_scale, hd, deg, List.sum_cons, ra, rr, sub]
    refine ⟨by grind, ?_, ?_⟩
    · intro n hn
      exact (List.mem_append.mp hn).elim (ps n) (pos n)
    · simp only [ram, List.map_cons, List.sum_cons, Nat.mul_add]
      omega

/-- The direct response equals the sum of the responses at the transported orders. -/
theorem tower_cost {m : Nat} (hm : 0 < m) (bs : List Branch) :
    cost m (composite bs) = weight (lower m bs) := by
  induction bs with
  | nil => simp [cost, composite, modes, weight, total, lower]; grind
  | cons b bs ih =>
    have split (xs ys : List Nat) : cost m (xs ++ ys) = cost m xs + cost m ys := by
      simp only [cost, modes, List.map_append, List.sum_append, Rat.natCast_add]
      grind
    change cost m (scale b.index b.children ++ composite bs) =
      cost (residual m b.index) b.children + weight (lower m bs)
    rw [split, cost_scale hm, ih]

/-- Each stage contributes its own nonnegative term, repeated with the inner degree. -/
theorem tower_excess {m d : Nat} (hm : 0 < m) {bs : List Branch} (hb : Regular d bs) :
    excess m (composite bs) =
      d * excess m (parents bs) + correction (lower m bs) := by
  have reci : reciprocal (lower m bs) = cost m (parents bs) := by
    induction bs with
    | nil => simp [reciprocal, total, lower, cost, modes, parents]; grind
    | cons b bs ih =>
      have h := cost_scale hm b.index [1]
      simp only [cost, modes, scale, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.mul_one, Nat.add_zero, Nat.gcd_one_right, Rat.natCast_ofNat] at h
      have tail : Regular d bs := fun i hi => hb i (List.mem_cons_of_mem _ hi)
      change 1 / (residual m b.index : Rat) + reciprocal (lower m bs) = cost m (b.index :: parents bs)
      rw [ih tail]
      simp only [cost, modes, List.map_cons, List.sum_cons, Rat.natCast_add]
      grind
  have bal := (fibre_balance (lower_valid hm hb)).2.1
  rw [reci] at bal
  unfold excess
  rw [(tower_data hb).1, Rat.natCast_mul, tower_cost hm]
  grind

theorem tower_exact {m d : Nat} (hm : 0 < m) (hd : 0 < d) {bs : List Branch}
    (hb : Regular d bs) :
    excess m (composite bs) = 0 ↔
    (∀ e ∈ parents bs, e ∣ m) ∧ (∀ f ∈ lower m bs, ∀ i ∈ f.parts, i ∣ f.order) := by
  have pp : ∀ n ∈ parents bs, 0 < n := by
    intro n hn
    obtain ⟨b, h, rfl⟩ := List.mem_map.mp hn
    exact (hb b h).1
  have h1 := excess_rigidity hm _ pp
  have h2 := (fibre_balance (lower_valid hm hb)).2.2
  rw [tower_excess hm hb, ← h1.2, ← h2.2]
  have pd := Rat.natCast_pos.mpr hd
  have t := Rat.mul_lt_mul_left pd (a := 0) (b := excess m (parents bs))
  grind

/-- Off the full inverse image of the marks, outer ramification is repeated d times. -/
theorem outside_comp (D d g h k R S T A B : Rat)
    (outer : 2*h-2 = D*(2*k-2) + A + R)
    (inner : 2*g-2 = d*(2*h-2) + B + S)
    (joint : 2*g-2 = (d*D)*(2*k-2) + (d*A+B) + T) :
    T = d*R + S := by grind

#print axioms degree_scale
#print axioms cost_scale
#print axioms lower_valid
#print axioms tower_data
#print axioms tower_cost
#print axioms tower_excess
#print axioms tower_exact
#print axioms outside_comp

end BelyiTowers
