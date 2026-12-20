import Init

/-!
A fibre is a list of local degrees. Its response at order m is the number
of independent coordinates fixed by translation by m on the disjoint cycles.
All genus statements take the numerical Riemann–Hurwitz identity as input.
-/
namespace BelyiTowers

/-! ## Local orders and cyclic shifts -/

def residual (m e : Nat) := m / m.gcd e

theorem residual_pos {m : Nat} (hm : 0 < m) (e : Nat) : 0 < residual m e :=
  Nat.div_gcd_pos_of_pos_left e hm

/-- The exact exponent imposed on a valuation upstairs. -/
theorem residual_dvd {m : Nat} (hm : 0 < m) (e v : Nat) :
    residual m e ∣ v ↔ m ∣ e * v := by
  have hg := Nat.gcd_pos_of_pos_left e hm
  rw [← Nat.dvd_gcd_mul_iff_dvd_mul, ← Nat.mul_dvd_mul_iff_left hg,
    residual, Nat.mul_div_cancel' (Nat.gcd_dvd_left m e)]

theorem residual_comp {m : Nat} (hm : 0 < m) (e f : Nat) :
    residual m (e * f) = residual (residual m e) f := by
  have eq (v : Nat) : residual m (e*f) ∣ v ↔ residual (residual m e) f ∣ v := by
    rw [residual_dvd hm, residual_dvd (residual_pos hm e), residual_dvd hm, Nat.mul_assoc]
  exact Nat.dvd_antisymm ((eq _).mpr (Nat.dvd_refl _)) ((eq _).mp (Nat.dvd_refl _))

theorem gcd_chain {m : Nat} (hm : 0 < m) (e f : Nat) :
    m.gcd (e*f) = m.gcd e * (residual m e).gcd f := by
  apply Nat.eq_of_mul_eq_mul_left (residual_pos hm (e*f))
  rw [show residual m (e*f) * m.gcd (e*f) = m from Nat.div_mul_cancel (Nat.gcd_dvd_left ..)]
  rw [residual_comp hm, Nat.mul_comm (m.gcd e), ← Nat.mul_assoc,
    show residual (residual m e) f * (residual m e).gcd f = residual m e from
      Nat.div_mul_cancel (Nat.gcd_dvd_left ..)]
  exact (Nat.div_mul_cancel (Nat.gcd_dvd_left ..)).symm

def shift (n : Nat) (u : Nat → Rat) : Nat → Rat := fun i => u (i+n)
def Fixed (n : Nat) (u : Nat → Rat) := shift n u = u

theorem fixed_multiple {n d : Nat} {u : Nat → Rat} (h : Fixed d u) (hd : d ∣ n) :
    Fixed n u := by
  obtain ⟨k, rfl⟩ := hd
  induction k with
  | zero => simp [Fixed]; rfl
  | succ k ih =>
    funext i
    change u (i + d * (k+1)) = u i
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact (congrFun h (i+d*k)).trans (congrFun ih i)

theorem fixed_mod {u : Nat → Rat} {d : Nat} (h : Fixed d u) (i : Nat) :
    u (i % d) = u i := by
  have t := fixed_multiple h (Nat.dvd_mul_right d (i/d))
  exact (congrFun t (i%d)).symm.trans (congrArg u (Nat.mod_add_div i d))

theorem fixed_gcd (u : Nat → Rat) (e m : Nat) :
    Fixed e u ∧ Fixed m u ↔ Fixed (e.gcd m) u := by
  constructor
  · rintro ⟨he, hm⟩
    induction e, m using Nat.gcd.induction with
    | H0 n => simpa using hm
    | H1 a b ha ih =>
      rw [Nat.gcd_rec]
      apply ih _ he
      funext i
      change u (i + b % a) = u i
      rw [← fixed_mod he (i+b%a), Nat.add_mod_mod, fixed_mod he]
      exact congrFun hm i
  · exact fun h => ⟨fixed_multiple h (Nat.gcd_dvd_left ..), fixed_multiple h (Nat.gcd_dvd_right ..)⟩

/-- Restriction to the first gcd coordinates and periodic extension are inverse. -/
theorem fixed_coordinates {e : Nat} (he : 0 < e) (m : Nat) :
    let g := e.gcd m
    let pull := fun (v : Fin g → Rat) (i : Nat) =>
      v ⟨i % g, Nat.mod_lt i (Nat.gcd_pos_of_pos_left m he)⟩
    let take := fun (u : Nat → Rat) (i : Fin g) => u i.val
    (∀ v, Fixed e (pull v) ∧ Fixed m (pull v)) ∧
    (∀ v, take (pull v) = v) ∧
    (∀ u, Fixed e u → Fixed m u → pull (take u) = u) := by
  refine ⟨fun v => (fixed_gcd _ _ _).mpr ?_, fun v => ?_, fun u he' hm => ?_⟩
  · funext i
    simp [shift]
  · funext i
    simp [Nat.mod_eq_of_lt i.isLt]
  · funext i
    exact fixed_mod ((fixed_gcd _ _ _).mp ⟨he',hm⟩) i

def modes (xs : List Nat) (m : Nat) : Nat := (xs.map (Nat.gcd m)).sum

def scale (t : Nat) (xs : List Nat) := xs.map (t * ·)

theorem modes_scale {m : Nat} (hm : 0 < m) (t : Nat) (xs : List Nat) :
    modes (scale t xs) m = m.gcd t * modes xs (residual m t) := by
  induction xs with
  | nil => simp [modes, scale]
  | cons e xs ih =>
    simp only [scale, modes, List.map_cons, List.sum_cons, gcd_chain hm t e, Nat.mul_add] at *
    rw [ih]

theorem modes_diagonal (t : Nat) (m : Nat) (xs : List Nat) :
    modes (scale t xs) (t*m) = t * modes xs m := by
  induction xs with
  | nil => simp [modes, scale]
  | cons e xs ih =>
    simp only [scale, modes, List.map_cons, List.sum_cons, Nat.gcd_mul_left, Nat.mul_add] at *
    rw [ih]

#print axioms residual_pos
#print axioms residual_dvd
#print axioms residual_comp
#print axioms gcd_chain
#print axioms fixed_multiple
#print axioms fixed_mod
#print axioms fixed_gcd
#print axioms fixed_coordinates
#print axioms modes_scale
#print axioms modes_diagonal

end BelyiTowers
