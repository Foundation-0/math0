import BelyiTowers

/-!
The first failure of prime-power separation, and how it behaves in towers.
-/
namespace BelyiTowers

def leftFibre : List Nat := [2,3,3,10]
def rightFibre : List Nat := [1,5,6,6]

def PrimeBase (p : Nat) : Prop :=
  1 < p ∧ ∀ d : Fin p, d.val ∣ p → d.val = 1

def SameProbes (xs ys : List Nat) : Prop :=
  ∀ p, PrimeBase p → ∀ k : Nat, modes xs (p^k) = modes ys (p^k)

theorem response_difference (m : Nat) :
    modes leftFibre m + (if 6 ∣ m then 4 else 0) =
    modes rightFibre m + (if 10 ∣ m then 4 else 0) := by
  have periodic (e : Nat) (he : e ∣ 30) :
      m.gcd e = (m % 30).gcd e := by
    rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm (m%30), Nat.gcd_rec e (m%30),
      Nat.mod_mod_of_dvd _ he]
  have div (e : Nat) (he : e ∣ 30) : e ∣ m ↔ e ∣ m % 30 := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.mod_mod_of_dvd _ he]
  have small : ∀ r : Fin 30,
      modes leftFibre r + (if 6 ∣ r.val then 4 else 0) =
      modes rightFibre r + (if 10 ∣ r.val then 4 else 0) := by decide +kernel
  simp only [modes, leftFibre, rightFibre, List.map_cons, List.sum_cons,
    periodic 1 (by decide), periodic 2 (by decide), periodic 3 (by decide),
    periodic 5 (by decide), periodic 6 (by decide), periodic 10 (by decide),
    div 6 (by decide), div 10 (by decide)]
  exact small ⟨m%30, Nat.mod_lt _ (by decide)⟩

theorem prime_blind {p : Nat} (hp : PrimeBase p) {k m : Nat} (hm : m ∣ p^k) :
    modes leftFibre m = modes rightFibre m := by
  have h := response_difference m
  by_cases he : p = 2
  · subst p
    have h3 : Nat.gcd 3 (2^k) = 1 := Nat.gcd_pow_right_of_gcd_eq_one (by decide)
    have h5 : Nat.gcd 5 (2^k) = 1 := Nat.gcd_pow_right_of_gcd_eq_one (by decide)
    have n6 : ¬ 6 ∣ m := fun h6 => by
      have := Nat.gcd_eq_left (Nat.dvd_trans (by decide : 3 ∣ 6) (Nat.dvd_trans h6 hm))
      omega
    have n10 : ¬ 10 ∣ m := fun h10 => by
      have := Nat.gcd_eq_left (Nat.dvd_trans (by decide : 5 ∣ 10) (Nat.dvd_trans h10 hm))
      omega
    simpa [n6,n10] using h
  · have h2 : Nat.gcd 2 p = 1 := by
      have hh := hp.1
      exact hp.2 ⟨_, Nat.lt_of_le_of_lt (Nat.gcd_le_left p (by decide : 0 < 2)) (by omega)⟩
        (Nat.gcd_dvd_right ..)
    have hpow : Nat.gcd 2 (p^k) = 1 := Nat.gcd_pow_right_of_gcd_eq_one h2
    have neven : ¬ 2 ∣ m := fun h' => by
      have := Nat.gcd_eq_left (Nat.dvd_trans h' hm)
      omega
    have n6 : ¬ 6 ∣ m := fun d => neven (Nat.dvd_trans (by decide : 2 ∣ 6) d)
    have n10 : ¬ 10 ∣ m := fun d => neven (Nat.dvd_trans (by decide : 2 ∣ 10) d)
    simpa [n6,n10] using h

theorem scaled_blind (t : Nat) : SameProbes (scale t leftFibre) (scale t rightFibre) := by
  intro p hp k
  have h := Nat.pow_pos (Nat.lt_trans Nat.zero_lt_one hp.1) (n := k)
  rw [modes_scale h, modes_scale h, residual, prime_blind hp (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left (p^k) t))]

/-! ## Classification through degree eighteen -/

private def dot (x : Nat → Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => dot x f n + x (n+1) * f (n+1)

private def freq (xs : List Nat) (i : Nat) := xs.count i

private theorem insert_dot (xs : List Nat) (f : Nat → Nat) {a : Nat} (ha : 0 < a) (n : Nat) :
    dot (freq (a::xs)) f n = dot (freq xs) f n + if a ≤ n then f a else 0 := by
  induction n with
  | zero => simp [dot, Nat.ne_of_gt ha]
  | succ n ih =>
    rw [dot, dot, ih]
    by_cases h : a = n+1
    · subst a
      simp [freq, Nat.add_mul, Nat.not_succ_le_self]
      omega
    · simp [freq, h, show a ≤ n+1 ↔ a ≤ n by omega]
      omega

private theorem dot_eq (xs : List Nat) (f : Nat → Nat) (pos : ∀ i ∈ xs, 0 < i)
    (small : xs.sum ≤ 18) : dot (freq xs) f 18 = (xs.map f).sum := by
  induction xs with
  | nil =>
    have hn (n : Nat) : dot (freq []) f n = 0 := by
      induction n with
      | zero => rfl
      | succ _ ih => simp [dot, freq, ih]
    rw [hn]; rfl
  | cons a xs ih =>
    simp only [List.sum_cons] at small
    simp only [List.forall_mem_cons] at pos
    rw [insert_dot xs f pos.1, ih pos.2 (by omega), ite_eq_left (by omega)]
    simp [Nat.add_comm]

private structure Mix where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  f : Nat
deriving DecidableEq
private def mixMass (x : Mix) := 6*x.a + 10*x.b + 12*x.c + 14*x.d + 15*x.e + 18*x.f
private def score (x : Mix) := x.a + 2*x.b + 3*x.c + 3*x.d + 4*x.e + 4*x.f
private def options : List Mix :=
  [⟨0,0,0,0,0,0⟩, ⟨1,0,0,0,0,0⟩, ⟨2,0,0,0,0,0⟩, ⟨3,0,0,0,0,0⟩,
   ⟨0,1,0,0,0,0⟩, ⟨1,1,0,0,0,0⟩, ⟨0,0,1,0,0,0⟩, ⟨1,0,1,0,0,0⟩,
   ⟨0,0,0,1,0,0⟩, ⟨0,0,0,0,1,0⟩, ⟨0,0,0,0,0,1⟩]
set_option maxRecDepth 4096
private theorem cheap : ∀ a : Fin 4, ∀ b c d e f : Fin 2,
    mixMass ⟨a,b,c,d,e,f⟩ ≤ 18 → (⟨a,b,c,d,e,f⟩ : Mix) ∈ options := by decide +kernel
private theorem in_options (x : Mix) (h : mixMass x ≤ 18) : x ∈ options := by
  unfold mixMass at h
  exact cheap ⟨x.a,by omega⟩ ⟨x.b,by omega⟩ ⟨x.c,by omega⟩ ⟨x.d,by omega⟩
    ⟨x.e,by omega⟩ ⟨x.f,by omega⟩ h
private def need (x y : Mix) :=
  mixMass x + 4*(y.c-x.c) + 5*(y.b+y.e-(x.b+x.e)) + 7*(y.d-x.d) + 9*(y.f-x.f)
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
private theorem finite_cases : ∀ x ∈ options, ∀ y ∈ options, score x = score y →
    need x y ≤ 18 → need y x ≤ 18 →
    x = y ∨ (x = ⟨0,1,0,0,0,0⟩ ∧ y = ⟨2,0,0,0,0,0⟩) ∨
    (y = ⟨0,1,0,0,0,0⟩ ∧ x = ⟨2,0,0,0,0,0⟩) := by decide +kernel

private def mixed (x : Nat → Nat) : Mix := ⟨x 6, x 10, x 12, x 14, x 15, x 18⟩

private def DataEq (x y : Nat → Nat) : Prop :=
  dot x id 18 = dot y id 18 ∧
  ∀ p, PrimeBase p → ∀ k : Nat, dot x (Nat.gcd (p^k)) 18 = dot y (Nat.gcd (p^k)) 18

private def Margins (x y : Nat → Nat) : Prop :=
  score (mixed x) = score (mixed y) ∧
  x 1 + y 6 + y 10 + y 12 + y 14 + y 15 + y 18 = y 1 + x 6 + x 10 + x 12 + x 14 + x 15 + x 18 ∧
  x 2 + x 6 + x 10 + x 14 + x 18 = y 2 + y 6 + y 10 + y 14 + y 18 ∧
  x 3 + x 6 + x 12 + x 15 = y 3 + y 6 + y 12 + y 15 ∧
  x 4 + x 12 = y 4 + y 12 ∧ x 5 + x 10 + x 15 = y 5 + y 10 + y 15 ∧
  x 7 + x 14 = y 7 + y 14 ∧ x 9 + x 18 = y 9 + y 18 ∧
  x 8 = y 8 ∧ x 11 = y 11 ∧ x 13 = y 13 ∧ x 16 = y 16 ∧ x 17 = y 17

private theorem margins {x y : Nat → Nat} (h : DataEq x y) : Margins x y := by
  obtain ⟨deg,h⟩ := h
  have h2 := h 2 (by unfold PrimeBase; decide)
  have h3 := h 3 (by unfold PrimeBase; decide)
  have h1 := h2 0
  have h4 := h2 2
  have h8 := h2 3
  have h16 := h2 4
  have h9 := h3 2
  specialize h2 1
  specialize h3 1
  have h5 := h 5 (by unfold PrimeBase; decide) 1
  have h7 := h 7 (by unfold PrimeBase; decide) 1
  have h11 := h 11 (by unfold PrimeBase; decide) 1
  have h13 := h 13 (by unfold PrimeBase; decide) 1
  have h17 := h 17 (by unfold PrimeBase; decide) 1
  clear h
  simp [dot, Margins, mixed, score] at *
  grind (splits := 20) only

private theorem budget {x y : Nat → Nat} (hx : dot x id 18 ≤ 18)
    (h : Margins x y) : mixMass (mixed x) ≤ 18 ∧ need (mixed x) (mixed y) ≤ 18 := by
  simp [dot] at hx
  unfold Margins at h
  have hc : y 12 - x 12 ≤ x 4 := by grind only
  have hb : y 10 + y 15 - (x 10 + x 15) ≤ x 5 := by grind only
  have hd : y 14 - x 14 ≤ x 7 := by grind only
  have hf : y 18 - x 18 ≤ x 9 := by grind only
  clear h
  simp only [need, mixMass, mixed]
  omega

private def window (x : Nat → Nat) :=
  [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18].map x

private theorem recover {x y : Nat → Nat} (h : Margins x y) (eq : mixed x = mixed y) :
    window x = window y := by
  simp [Margins, mixed, window] at *
  grind (splits := 24) only

private theorem exceptional {x y : Nat → Nat} (hx : dot x id 18 ≤ 18)
    (h : Margins x y) (ex : mixed x = ⟨0,1,0,0,0,0⟩) (ey : mixed y = ⟨2,0,0,0,0,0⟩) :
    window x = window (freq leftFibre) ∧ window y = window (freq rightFibre) := by
  simp [dot, Margins, mixed, window, freq, leftFibre, rightFibre] at *
  grind (splits := 42) only

private theorem part_le {a : Nat} {xs : List Nat} (h : a ∈ xs) : a ≤ xs.sum := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.sum_cons]
    rcases List.eq_or_mem_of_mem_cons h with rfl | ht
    · omega
    · have := ih ht
      omega

private theorem perm_of_window {xs ys : List Nat}
    (px : ∀ i ∈ xs, 0 < i) (py : ∀ i ∈ ys, 0 < i)
    (sx : xs.sum ≤ 18) (sy : ys.sum ≤ 18) (h : window (freq xs) = window (freq ys)) :
    xs.Perm ys := by
  rw [List.perm_iff_count]
  intro i
  by_cases hi : 0 < i ∧ i ≤ 18
  · apply List.map_inj_left.mp h i
    simp
    omega
  · have hn {zs : List Nat} (p : ∀ j ∈ zs, 0 < j) (s : zs.sum ≤ 18) : i ∉ zs :=
      fun hz => hi ⟨p i hz, Nat.le_trans (part_le hz) s⟩
    rw [List.count_eq_zero_of_not_mem (hn px sx), List.count_eq_zero_of_not_mem (hn py sy)]

/-- At fixed degree at most 18, the only ambiguous pair up to permutation and swap. -/
theorem classify {xs ys : List Nat}
    (px : ∀ i ∈ xs, 0 < i) (py : ∀ i ∈ ys, 0 < i)
    (deg : xs.sum = ys.sum) (sx : xs.sum ≤ 18) (h : SameProbes xs ys) :
    xs.Perm ys ∨ (xs.Perm leftFibre ∧ ys.Perm rightFibre) ∨
      (ys.Perm leftFibre ∧ xs.Perm rightFibre) := by
  have sy := deg ▸ sx
  have dx : dot (freq xs) id 18 = xs.sum := by simpa using dot_eq xs id px sx
  have dy : dot (freq ys) id 18 = ys.sum := by simpa using dot_eq ys id py sy
  have data : DataEq (freq xs) (freq ys) := by
    refine ⟨dx.trans (deg.trans dy.symm), fun p hp k => ?_⟩
    rw [dot_eq xs _ px sx, dot_eq ys _ py sy]
    exact h p hp k
  have mx := margins data
  have my := margins (x := freq ys) (y := freq xs)
    ⟨data.1.symm, fun p hp k => (data.2 p hp k).symm⟩
  have ux := Nat.le_trans (Nat.le_of_eq dx) sx
  have uy := Nat.le_trans (Nat.le_of_eq dy) sy
  obtain ⟨ax, bx⟩ := budget ux mx
  obtain ⟨ay, by'⟩ := budget uy my
  rcases finite_cases _ (in_options _ ax) _ (in_options _ ay) mx.1 bx by' with eq|⟨ex,ey⟩|⟨ey,ex⟩
  · exact .inl (perm_of_window px py sx sy (recover mx eq))
  · obtain ⟨l,r⟩ := exceptional ux mx ex ey
    exact .inr (.inl ⟨perm_of_window px (by decide) sx (by decide) l,
      perm_of_window py (by decide) sy (by decide) r⟩)
  · obtain ⟨l,r⟩ := exceptional uy my ey ex
    exact .inr (.inr ⟨perm_of_window py (by decide) sy (by decide) l,
      perm_of_window px (by decide) sx (by decide) r⟩)

theorem perm_sum {xs ys : List Nat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [Nat.add_left_comm]
  | trans _ _ ih ig => exact ih.trans ig

theorem below_eighteen {xs ys : List Nat}
    (px : ∀ i ∈ xs, 0 < i) (py : ∀ i ∈ ys, 0 < i)
    (deg : xs.sum = ys.sum) (sx : xs.sum < 18) (h : SameProbes xs ys) : xs.Perm ys := by
  have l : leftFibre.sum = 18 := by decide
  rcases classify px py deg (by omega) h with eq|⟨u,_⟩|⟨u,_⟩
  · exact eq
  · have := perm_sum u
    omega
  · have := perm_sum u
    omega

theorem repaired {xs ys : List Nat}
    (px : ∀ i ∈ xs, 0 < i) (py : ∀ i ∈ ys, 0 < i)
    (deg : xs.sum = ys.sum) (sx : xs.sum ≤ 18) (h : SameProbes xs ys)
    (h6 : modes xs 6 = modes ys 6) : xs.Perm ys := by
  have hne : modes leftFibre 6 ≠ modes rightFibre 6 := by decide
  unfold modes at h6 hne
  rcases classify px py deg sx h with eq|⟨u,v⟩|⟨u,v⟩
  · exact eq
  · rw [perm_sum (u.map _), perm_sum (v.map _)] at h6
    contradiction
  · rw [perm_sum (u.map _), perm_sum (v.map _)] at h6
    exact False.elim (hne h6.symm)

#print axioms response_difference
#print axioms prime_blind
#print axioms scaled_blind
#print axioms insert_dot
#print axioms dot_eq
#print axioms cheap
#print axioms in_options
#print axioms finite_cases
#print axioms margins
#print axioms budget
#print axioms recover
#print axioms exceptional
#print axioms part_le
#print axioms perm_of_window
#print axioms classify
#print axioms perm_sum
#print axioms below_eighteen
#print axioms repaired

end BelyiTowers
