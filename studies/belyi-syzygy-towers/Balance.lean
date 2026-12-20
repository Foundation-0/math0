import BelyiTowers

namespace BelyiTowers

/-! ## Ramification, conductor weights and the exact threshold -/

def ram (xs : List Nat) := (xs.map (· - 1)).sum
def cost (m : Nat) (xs : List Nat) : Rat := (modes xs m : Rat) / m
def excess (m : Nat) (xs : List Nat) : Rat := (xs.sum : Rat) / m - cost m xs

theorem ram_count (xs : List Nat) (hp : ∀ e ∈ xs, 0 < e) :
    xs.length + ram xs = xs.sum := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    simp only [List.forall_mem_cons] at hp
    specialize ih hp.2
    simp only [ram, List.length_cons, List.map_cons, List.sum_cons] at *
    omega

theorem modes_bound (m : Nat) (xs : List Nat) (hp : ∀ e ∈ xs, 0 < e) :
    modes xs m ≤ xs.sum ∧ (modes xs m = xs.sum ↔ ∀ e ∈ xs, e ∣ m) := by
  induction xs with
  | nil => simp [modes]
  | cons e xs ih =>
    simp only [List.forall_mem_cons] at hp
    specialize ih hp.2
    have h := Nat.gcd_le_right m hp.1
    simp only [modes, List.map_cons, List.sum_cons, List.forall_mem_cons] at *
    have hg := Nat.gcd_eq_right_iff_dvd (m := e) (n := m)
    grind

theorem excess_rigidity {m : Nat} (hm : 0 < m) (xs : List Nat) (hp : ∀ e ∈ xs, 0 < e) :
    0 ≤ excess m xs ∧ (excess m xs = 0 ↔ ∀ e ∈ xs, e ∣ m) := by
  obtain ⟨b,iff'⟩ := modes_bound m xs hp
  have a := Rat.natCast_le_natCast.mpr b
  have pos := Rat.natCast_pos.mpr hm
  have hx : excess m xs * (m : Rat) = (xs.sum : Rat) - modes xs m := by
    unfold excess cost
    have hn := Rat.ne_of_gt pos
    grind
  rw [← iff', ← Rat.natCast_inj (a := modes xs m) (b := xs.sum)]
  constructor
  · have cmp := Rat.mul_lt_mul_right pos (a := excess m xs) (b := 0)
    grind
  · have lo := Rat.mul_lt_mul_right pos (a := excess m xs) (b := 0)
    have hi := Rat.mul_lt_mul_right pos (a := 0) (b := excess m xs)
    grind

structure Fibre where
  order : Nat
  parts : List Nat

def Valid (D : Nat) (fs : List Fibre) : Prop :=
  ∀ f ∈ fs, 0 < f.order ∧ f.parts.sum = D ∧ ∀ e ∈ f.parts, 0 < e

def total (fs : List Fibre) (f : Fibre → Rat) := (fs.map f).sum
def reduced (fs : List Fibre) := total fs (fun f => f.parts.length)
def inside (fs : List Fibre) := total fs (fun f => ram f.parts)
def weight (fs : List Fibre) := total fs (fun f => cost f.order f.parts)
def saving (fs : List Fibre) := reduced fs - weight fs
def reciprocal (fs : List Fibre) := total fs (fun f => 1 / (f.order : Rat))
def correction (fs : List Fibre) := total fs (fun f => excess f.order f.parts)
def slope (D h : Nat) (fs : List Fibre) : Rat := D * (2 * (h : Rat) - 2 + fs.length)
def quality (D h : Nat) (fs : List Fibre) := slope D h fs / weight fs

/-- Numerical Riemann–Hurwitz, with g upstairs and h downstairs. -/
def Hurwitz (D g h R : Nat) (fs : List Fibre) : Prop :=
  2 * (g : Rat) - 2 = D * (2 * (h : Rat) - 2) + inside fs + R

theorem fibre_balance {D : Nat} {fs : List Fibre} (hv : Valid D fs) :
    reduced fs + inside fs = (D : Rat) * fs.length ∧
    weight fs + correction fs = (D : Rat) * reciprocal fs ∧
    0 ≤ correction fs ∧
    (correction fs = 0 ↔ ∀ f ∈ fs, ∀ e ∈ f.parts, e ∣ f.order) := by
  induction fs with
  | nil => simp [reduced, inside, total, weight, correction, reciprocal]; grind
  | cons f fs ih =>
    simp only [Valid, List.forall_mem_cons] at hv
    specialize ih hv.2
    obtain ⟨hm,hd,hp⟩ := hv.1
    have h := congrArg (fun n : Nat => (n : Rat)) ((ram_count _ hp).trans hd)
    simp only [Rat.natCast_add] at h
    have hc := excess_rigidity hm _ hp
    have hw : cost f.order f.parts + excess f.order f.parts = (D : Rat) * (1 / f.order) := by
      unfold excess
      rw [hd]
      grind
    simp only [reduced, inside, total, weight, correction, reciprocal, List.map_cons,
      List.sum_cons, List.length_cons, Rat.natCast_add, List.forall_mem_cons] at ih ⊢
    grind

theorem conservation {D g h R : Nat} {fs : List Fibre} (hv : Valid D fs)
    (rh : Hurwitz D g h R fs) :
    slope D h fs - weight fs = saving fs + 2 * (g : Rat) - 2 - R ∧
    slope D h fs - weight fs =
      D * (2 * (h : Rat) - 2 + fs.length - reciprocal fs) + correction fs := by
  obtain ⟨hc, hw, _⟩ := fibre_balance hv
  unfold Hurwitz at rh
  unfold slope saving
  constructor <;> grind

/-- A rational loss above unity is possible precisely on the strict side. -/
theorem threshold {D g h R : Nat} {fs : List Fibre} (hv : Valid D fs)
    (rh : Hurwitz D g h R fs) (hw : 0 < weight fs) :
    (1 < quality D h fs ↔ 2 + (R : Rat) < saving fs + 2 * g) ∧
    (1 < quality D h fs ↔ (D : Rat) * reciprocal fs < slope D h fs + correction fs) ∧
    ((∃ eps : Rat, 0 < eps ∧ (1 + eps) * weight fs < slope D h fs) ↔ 1 < quality D h fs) := by
  have h1 := (conservation hv rh).1
  have h2 := (fibre_balance hv).2.1
  unfold quality
  rw [Rat.lt_div_iff hw, Rat.one_mul]
  refine ⟨by grind, by grind, ?_⟩
  constructor
  · rintro ⟨eps, he, hlt⟩
    have := Rat.mul_lt_mul_of_pos_right he hw
    grind
  · intro hlt
    refine ⟨(slope D h fs - weight fs) / (2 * weight fs), ?_, ?_⟩
    · rw [Rat.lt_div_iff (by grind : (0 : Rat) < 2 * weight fs)]
      grind
    · have half : (slope D h fs - weight fs) / (2 * weight fs) * weight fs =
          (slope D h fs - weight fs) / 2 := by
        have hn : weight fs ≠ 0 := Rat.ne_of_gt hw
        grind
      grind

#print axioms ram_count
#print axioms modes_bound
#print axioms excess_rigidity
#print axioms fibre_balance
#print axioms conservation
#print axioms threshold

end BelyiTowers
