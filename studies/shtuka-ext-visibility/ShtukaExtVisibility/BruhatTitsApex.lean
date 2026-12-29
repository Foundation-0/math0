import Init

/-! Valuation coordinates on the rank-two building and global changes of scale. -/
namespace ShtukaExtVisibility.Apartment

/-- The class of span(e₁, ℓ^k e₂ + y e₁). The finite negative digits of y
are stored as a natural number, with the ℓ⁻¹ digit least significant.
Thus ℓ^r y is integral exactly when offset < ℓ^r. -/
structure Vertex where
  k : Int
  offset : Nat
  deriving DecidableEq

def axis (k : Int) : Vertex := ⟨k,0⟩

/-- A diagonal basis has exponents i and j. Scaling changes both by the same integer. -/
def normalize (i j : Int) := axis (j-i)

theorem homothety_iff (i j i' j' : Int) :
    normalize i j = normalize i' j' ↔ ∃ t, i' = i + t ∧ j' = j + t := by
  simp only [normalize, axis, Vertex.mk.injEq]
  constructor
  · intro h
    exact ⟨i'-i,by omega⟩
  · rintro ⟨t,hi,hj⟩
    exact ⟨by omega,trivial⟩

/-- The zero extension has infinite valuation, represented by none. -/
def Stable (m : Option Int) (k : Int) : Prop :=
  ∀ t : Int, (∃ v, m = some v ∧ v ≤ t) → 0 ≤ k + t

/-- The torus depth is v(χ-1). Infinite depth imposes no condition. -/
def Fixed (l : Nat) (depth : Option Nat) (m : Option Int) (x : Vertex) : Prop :=
  Stable m x.k ∧ ∀ r, depth = some r → x.offset < l^r

def Least (m : Option Int) (k : Int) :=
  Stable m k ∧ ∀ j, Stable m j → k ≤ j

def Apex (l : Nat) (depth : Option Nat) (m : Option Int) (x : Vertex) : Prop :=
  Fixed l depth m x ∧ ∀ y, Fixed l depth m y → x.k ≤ y.k

theorem half_ray (v k : Int) : Stable (some v) k ↔ -v ≤ k := by
  constructor
  · intro h
    have := h v ⟨v,rfl,Int.le_refl _⟩
    omega
  · rintro hk t ⟨w,e,h⟩
    cases e
    omega

theorem split_line (k : Int) : Stable none k := by
  rintro t ⟨v,e,_⟩
  cases e

theorem split_unbounded (b : Int) : ∃ k, Stable none k ∧ k < b :=
  ⟨b-1, split_line _, by omega⟩

theorem no_split_apex (k : Int) : ¬ Least none k := by
  intro h
  obtain ⟨j,hj,hlt⟩ := split_unbounded k
  have := h.2 j hj
  omega

theorem unique_apex (v k : Int) : Least (some v) k ↔ k = -v := by
  simp only [Least, half_ray]
  constructor
  · rintro ⟨hl,h⟩
    have := h (-v) (by omega)
    omega
  · intro e
    subst k
    exact ⟨Int.le_refl _,fun _ h => h⟩

theorem axis_fixed {l : Nat} (hl : 1 < l) (d : Option Nat) (v k : Int) :
    Fixed l d (some v) (axis k) ↔ -v ≤ k := by
  rw [Fixed, half_ray]
  exact ⟨fun h => h.1,fun h => ⟨h,fun _ _ => Nat.pow_pos (by omega)⟩⟩

theorem torus_tube (l r : Nat) (v : Int) (x : Vertex) :
    Fixed l (some r) (some v) x ↔ -v ≤ x.k ∧ x.offset < l^r := by
  simp [Fixed, half_ray]

theorem pinned_ray (l : Nat) (v : Int) (x : Vertex) :
    Fixed l (some 0) (some v) x ↔ -v ≤ x.k ∧ x = axis x.k := by
  rw [torus_tube]
  cases x
  simp [axis]

theorem horoball (l : Nat) (v : Int) (x : Vertex) :
    Fixed l none (some v) x ↔ -v ≤ x.k := by
  simp [Fixed, half_ray]

theorem apex_iff {l : Nat} (hl : 1 < l) (d : Option Nat) (v : Int) (x : Vertex) :
    Apex l d (some v) x ↔ x.k = -v ∧ ∀ r, d = some r → x.offset < l^r := by
  constructor
  · rintro ⟨⟨hs,hx⟩,h⟩
    have he := h (axis (-v)) ((axis_fixed hl _ _ _).mpr (Int.le_refl _))
    change x.k ≤ -v at he
    exact ⟨Int.le_antisymm he ((half_ray ..).mp hs),hx⟩
  · rintro ⟨he,hx⟩
    refine ⟨⟨(half_ray ..).mpr (by omega),hx⟩,?_⟩
    intro y hy
    rw [he]
    exact (half_ray ..).mp hy.1

theorem pinned_apex {l : Nat} (hl : 1 < l) (v : Int) (x : Vertex) :
    Apex l (some 0) (some v) x ↔ x = axis (-v) := by
  rw [apex_iff hl]
  cases x
  simp [axis]

theorem positive_depth_nonunique {l : Nat} (hl : 1 < l) {r : Nat} (hr : 0 < r) (v : Int) :
    ∃ x y, Apex l (some r) (some v) x ∧ Apex l (some r) (some v) y ∧ x ≠ y := by
  have hp : 1 < l^r := by simpa using Nat.pow_lt_pow_right hl hr
  refine ⟨⟨-v,0⟩,⟨-v,1⟩,?_,?_,by simp⟩
  · simp [apex_iff hl]; omega
  · simp [apex_iff hl, hp]

theorem unique_in_tree_iff {l : Nat} (hl : 1 < l) (r : Nat) (v : Int) :
    (∀ x, Apex l (some r) (some v) x ↔ x = axis (-v)) ↔ r = 0 := by
  constructor
  · intro h
    by_cases hr : r = 0
    · exact hr
    obtain ⟨x,y,hx,hy,hn⟩ := positive_depth_nonunique hl (Nat.pos_of_ne_zero hr) v
    exact False.elim (hn (((h x).mp hx).trans ((h y).mp hy).symm))
  · rintro rfl
    exact pinned_apex hl v

theorem horosphere {l : Nat} (hl : 1 < l) (v : Int) (x : Vertex) :
    Apex l none (some v) x ↔ x.k = -v := by
  simp [apex_iff hl]

theorem unbounded_multiplicity {l : Nat} (hl : 1 < l) (v : Int) (b : Nat) :
    ∃ x, Apex l none (some v) x ∧ b < x.offset :=
  ⟨⟨-v,b+1⟩,(horosphere hl _ _).mpr rfl,Nat.lt_succ_self b⟩

/-- Relative elementary divisors at the axis vertex b.
The smaller exponent is at least -r and the determinant has order k-b. -/
def InBall (l : Nat) (b : Int) (R : Nat) (x : Vertex) :=
  ∃ r : Nat, x.offset < l^r ∧ -(r : Int) ≤ x.k - b ∧ x.k - b + 2*r ≤ (R : Int)

theorem boundary_ball {l : Nat} (hl : 1 < l) (v : Int) (R : Nat) (x : Vertex) :
    Apex l none (some v) x ∧ InBall l (-v) R x ↔ x.k = -v ∧ x.offset < l^(R/2) := by
  rw [horosphere hl, InBall]
  constructor
  · rintro ⟨e,r,hr,_,hd⟩
    exact ⟨e,Nat.lt_of_lt_of_le hr (Nat.pow_le_pow_right (by omega) (by omega))⟩
  · rintro ⟨e,h⟩
    exact ⟨e,R/2,h,by omega,by omega⟩

theorem horoball_apex_count {l : Nat} (hl : 1 < l) (v : Int) (R : Nat) :
    ∃ f : Fin (l^(R/2)) → Vertex, (∀ i j, f i = f j → i = j) ∧
      ∀ x, Apex l none (some v) x ∧ InBall l (-v) R x ↔ ∃ i, f i = x := by
  refine ⟨fun i => ⟨-v,i.val⟩, fun _ _ h => Fin.ext (congrArg Vertex.offset h), ?_⟩
  intro x
  rw [boundary_ball hl]
  constructor
  · rintro ⟨e,h⟩
    exact ⟨⟨x.offset,h⟩,by simp [← e]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨rfl,i.isLt⟩

theorem shift (v w k : Int) : Least (some (w+v)) (k-w) ↔ Least (some v) k := by
  rw [unique_apex, unique_apex]
  omega

end ShtukaExtVisibility.Apartment

namespace ShtukaExtVisibility.Global

def IsPrime (p : Nat) := 1 < p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

abbrev Prime := {p : Nat // IsPrime p}

theorem prime_factor {n : Nat} (h : 1 < n) : ∃ p : Prime, p.val ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hp : IsPrime n
    · exact ⟨⟨n,hp⟩, Nat.dvd_refl _⟩
    have he : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
      apply Classical.byContradiction
      intro hn
      apply hp
      refine ⟨h,fun d hd => ?_⟩
      by_cases e : d = 1
      · exact .inl e
      · exact .inr (Classical.byContradiction fun en => hn ⟨d,hd,e,en⟩)
    obtain ⟨d,hd,h₁,h₂⟩ := he
    have := Nat.le_of_dvd (by omega) hd
    have := Nat.pos_of_dvd_of_pos hd (by omega)
    obtain ⟨p,hp⟩ := ih d (by omega) (by omega)
    exact ⟨p,Nat.dvd_trans hp hd⟩

theorem prime_dvd {p : Prime} {a b : Nat} (h : p.val ∣ a*b) : p.val ∣ a ∨ p.val ∣ b := by
  by_cases ha : p.val ∣ a
  · exact .inl ha
  have hc : p.val.Coprime a := by
    apply Nat.gcd_eq_one_iff.mpr
    intro d hp hd
    rcases p.property.2 d hp with eq|eq
    · exact eq
    · exact False.elim (ha (eq ▸ hd))
  exact .inr (hc.dvd_of_dvd_mul_left h)

theorem prime_pos (p : Prime) : 0 < p.val := Nat.lt_trans (by decide) p.property.1

def order (p : Prime) (n : Nat) : Nat :=
  if h : 0 < n ∧ p.val ∣ n then
    have := Nat.div_lt_self h.1 p.property.1
    order p (n / p.val) + 1
  else 0
termination_by n

theorem order_unit (p : Prime) {n : Nat} (h : ¬ p.val ∣ n) : order p n = 0 := by
  rw [order, dite_eq_right (fun hc => h hc.2)]

theorem order_one (p : Prime) : order p 1 = 0 := by
  apply order_unit
  intro h
  have := Nat.eq_one_of_dvd_one h
  have := p.property.1
  omega

theorem order_step (p : Prime) {n : Nat} (h : 0 < n) :
    order p (p.val * n) = order p n + 1 := by
  rw [order, dite_eq_left ⟨Nat.mul_pos (prime_pos p) h, Nat.dvd_mul_right ..⟩,
    Nat.mul_div_cancel_left _ (prime_pos p)]

theorem order_prime (p q : Prime) :
    order p q.val = if q = p then 1 else 0 := by
  split
  · next h =>
    subst q
    simpa [order_one] using order_step p (n := 1) (by decide)
  · next h =>
    apply order_unit
    intro hd
    rcases q.property.2 _ hd with e|e
    · have := p.property.1
      omega
    · exact h (Subtype.ext e.symm)

theorem order_mul (p : Prime) {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    order p (a*b) = order p a + order p b := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases h : p.val ∣ a
    · have hlt := Nat.div_lt_self ha p.property.1
      have he := Nat.mul_div_cancel' h
      have hpos : 0 < a / p.val := by
        by_cases ez : a / p.val = 0
        · rw [ez,Nat.mul_zero] at he; omega
        · exact Nat.pos_of_ne_zero ez
      have hi := ih _ hlt hpos
      calc
        _ = order p (p.val * (a / p.val * b)) := by rw [← Nat.mul_assoc, he]
        _ = _ := by
          rw [order_step _ (Nat.mul_pos hpos hb), hi]
          have hs := order_step p hpos
          rw [he] at hs
          omega
    · rw [order_unit p h,Nat.zero_add]
      clear ih
      induction b using Nat.strongRecOn with
      | ind b ihb =>
        by_cases hd : p.val ∣ b
        · have he := Nat.mul_div_cancel' hd
          have hpos : 0 < b / p.val := by
            by_cases ez : b / p.val = 0
            · rw [ez,Nat.mul_zero] at he; omega
            · exact Nat.pos_of_ne_zero ez
          have hi := ihb _ (Nat.div_lt_self hb p.property.1) hpos
          calc
            _ = order p (p.val * (a * (b / p.val))) := by rw [Nat.mul_left_comm,he]
            _ = _ := by
              rw [order_step _ (Nat.mul_pos ha hpos), hi, ← order_step p hpos, he]
        · rw [order_unit p hd, order_unit p (fun e => hd ((prime_dvd e).resolve_left h))]

def valuation (c : Rat) (p : Prime) : Int :=
  (order p c.num.natAbs : Int) - order p c.den

def apex (c : Rat) (p : Prime) : Int := -valuation c p

theorem numerator_pos {c : Rat} (h : c ≠ 0) : 0 < c.num.natAbs :=
  Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (mt Rat.num_eq_zero.mp h))

theorem valuation_mul {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) (p : Prime) :
    valuation (a*b) p = valuation a p + valuation b p := by
  have hp : a*b ≠ 0 := fun e => (Rat.mul_eq_zero.mp e).elim ha hb
  have he := (Rat.mkRat_eq_iff (a*b).den_nz (Nat.mul_ne_zero a.den_nz b.den_nz)).mp
    ((Rat.mkRat_self (a*b)).trans (Rat.mul_def' a b))
  have e := congrArg (fun z : Int => order p z.natAbs) he
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at e
  rw [order_mul _ (numerator_pos hp) (Nat.mul_pos a.den_pos b.den_pos),
      order_mul _ a.den_pos b.den_pos,
      order_mul _ (Nat.mul_pos (numerator_pos ha) (numerator_pos hb)) (a*b).den_pos,
      order_mul _ (numerator_pos ha) (numerator_pos hb)] at e
  unfold valuation
  omega

theorem apex_shift {c u : Rat} (hc : c ≠ 0) (hu : u ≠ 0) (p : Prime) :
    apex (u*c) p = apex c p - valuation u p := by
  unfold apex
  rw [valuation_mul hu hc]
  omega

theorem local_minimum {c : Rat} (hc : c ≠ 0) (p : Prime) (k : Int) :
    Apartment.Least (if c = 0 then none else some (valuation c p)) k ↔ k = apex c p := by
  rw [ite_eq_right hc, Apartment.unique_apex]
  rfl

/-- Rational units illustrate the two torus regimes. -/
def UnitAt (p : Prime) (u : Rat) := ¬ p.val ∣ u.num.natAbs ∧ ¬ p.val ∣ u.den

def torusDepth (p : Prime) (u : Rat) : Option Nat :=
  if u = 1 then none else some (valuation (u-1) p).toNat

theorem difference_integral {p : Prime} {u : Rat} (h : UnitAt p u) :
    0 ≤ valuation (u-1) p := by
  have hd : (u-1).den ∣ u.den := by
    have he := (Rat.sub_def' u 1).symm
    change mkRat _ (u.den * 1) = _ at he
    rw [Nat.mul_one] at he
    obtain ⟨k,_,_,hk⟩ := Rat.mkRat_num_den u.den_nz he
    exact ⟨k,hk⟩
  rw [valuation, order_unit p (fun e => h.2 (Nat.dvd_trans e hd))]
  omega

theorem torus_rigidity {p : Prime} {u : Rat} (hu : UnitAt p u) (hne : u ≠ 1) (v : Int) :
    (∀ k, Apartment.Fixed p.val (torusDepth p u) (some v) (Apartment.axis k) ↔ -v ≤ k) ∧
    ((∀ x, Apartment.Apex p.val (torusDepth p u) (some v) x ↔ x = Apartment.axis (-v)) ↔
      valuation (u-1) p = 0) := by
  refine ⟨Apartment.axis_fixed p.property.1 _ v,?_⟩
  rw [torusDepth,ite_eq_right hne,Apartment.unique_in_tree_iff p.property.1]
  have := difference_integral hu
  omega

theorem trivial_character (p : Prime) (v : Int) (x : Apartment.Vertex) :
    Apartment.Fixed p.val (torusDepth p 1) (some v) x ↔ -v ≤ x.k := by
  simp [torusDepth,Apartment.horoball]

/-- A list may include extra primes, each with exponent zero. -/
def Covers (ps : List Prime) (n : Nat) := ∀ p : Prime, p.val ∣ n → p ∈ ps

def Complete (ps : List Prime) (c : Rat) :=
  ps.Nodup ∧ Covers ps c.num.natAbs ∧ Covers ps c.den

theorem enough_primes (n : Nat) :
    ∃ ps : List Prime, ps.Nodup ∧ ∀ p : Prime, p.val ≤ n → p ∈ ps := by
  induction n with
  | zero =>
    refine ⟨[],List.nodup_nil,?_⟩
    intro p h
    have := prime_pos p
    omega
  | succ n ih =>
    obtain ⟨ps,hd,hps⟩ := ih
    by_cases hex : ∃ q : Prime, q.val = n+1 ∧ q ∉ ps
    · obtain ⟨q,he,hq⟩ := hex
      refine ⟨q::ps,List.nodup_cons.mpr ⟨hq,hd⟩,?_⟩
      intro p hp
      by_cases e : p.val = n+1
      · exact List.mem_cons.mpr (.inl (Subtype.ext (e.trans he.symm)))
      · exact List.mem_cons.mpr (.inr (hps p (by omega)))
    · refine ⟨ps,hd,?_⟩
      intro p hp
      by_cases e : p.val = n+1
      · exact Classical.byContradiction fun hn => hex ⟨p,e,hn⟩
      · exact hps p (by omega)

theorem complete_exists {c : Rat} (hc : c ≠ 0) : ∃ ps, Complete ps c := by
  obtain ⟨ps,hd,hh⟩ := enough_primes (c.num.natAbs + c.den)
  refine ⟨ps,hd,?_,?_⟩
  · intro p hp
    have := Nat.le_of_dvd (numerator_pos hc) hp
    exact hh p (by omega)
  · intro p hp
    have := Nat.le_of_dvd c.den_pos hp
    exact hh p (by omega)

theorem outside_support {c : Rat} {ps : List Prime} (hs : Complete ps c) {p : Prime}
    (h : p ∉ ps) : valuation c p = 0 := by
  rw [valuation, order_unit _ (mt (hs.2.1 p) h), order_unit _ (mt (hs.2.2 p) h)]
  rfl

def mass : List Prime → (Prime → Int) → Rat
  | [], _ => 1
  | p::ps, f => (p.val : Rat) ^ (f p) * mass ps f

theorem mass_pos (ps : List Prime) (f : Prime → Int) : 0 < mass ps f := by
  induction ps with
  | nil => simp only [mass]; grind
  | cons p ps ih => exact Rat.mul_pos (Rat.zpow_pos (Rat.natCast_pos.mpr (prime_pos p))) ih

theorem mass_add (ps : List Prime) (f g : Prime → Int) :
    mass ps (fun p => f p + g p) = mass ps f * mass ps g := by
  induction ps with
  | nil => simp [mass]
  | cons p ps ih =>
    have hn := Rat.ne_of_gt (Rat.natCast_pos.mpr (prime_pos p))
    simp only [mass, Rat.zpow_add hn, ih]
    grind

theorem mass_neg (ps : List Prime) (f : Prime → Int) :
    mass ps (fun p => -f p) = (mass ps f)⁻¹ := by
  induction ps with
  | nil => exact (Rat.inv_eq_of_mul_eq_one (Rat.one_mul 1)).symm
  | cons p ps ih =>
    simp only [mass, Rat.zpow_neg, ih, Rat.inv_mul_rev]
    exact Rat.mul_comm ..

theorem mass_point (q : Prime) {ps : List Prime} (hd : ps.Nodup) :
    mass ps (fun p => (order p q.val : Int)) = if q ∈ ps then (q.val : Rat) else 1 := by
  induction ps with
  | nil => simp [mass]
  | cons p ps ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hd
    rw [mass, ih ht, order_prime]
    by_cases h : q = p
    · subst q
      simp [hn, Rat.zpow_one]
    · simp [h, Rat.zpow_zero]

theorem reconstruct {n : Nat} (hn : 0 < n) {ps : List Prime} (hd : ps.Nodup)
    (hs : Covers ps n) : mass ps (fun p => (order p n : Int)) = (n : Rat) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hu : n = 1
    · subst n
      clear hs ih
      induction ps with
      | nil => simp [mass]
      | cons p ps hi =>
        simp only [mass, order_one, Int.natCast_zero, Rat.zpow_zero, Rat.one_mul]
        simpa only [order_one, Int.natCast_zero] using hi (List.nodup_cons.mp hd).2
    obtain ⟨q,hq⟩ := prime_factor (n := n) (by omega)
    obtain ⟨m,hm⟩ := hq
    have mp : 0 < m := Nat.pos_of_dvd_of_pos (hm ▸ Nat.dvd_mul_left m q.val) hn
    have ml : m < n := by
      rw [hm]
      simpa using Nat.mul_lt_mul_of_pos_right q.property.1 mp
    have ms : Covers ps m := fun p hp => hs p (Nat.dvd_trans hp (hm ▸ Nat.dvd_mul_left m q.val))
    have hmem := hs q (hm ▸ Nat.dvd_mul_right q.val m)
    have he : (fun p => (order p n : Int)) =
        (fun p => (order p q.val : Int) + (order p m : Int)) := by
      funext p
      rw [hm, order_mul _ (prime_pos q) mp, Int.natCast_add]
    rw [he, mass_add, mass_point q hd, ite_eq_left hmem, ih m ml mp ms, hm, Rat.natCast_mul]

theorem abs_fraction (c : Rat) : c.abs = (c.num.natAbs : Rat) / (c.den : Rat) := by
  rw [← Rat.intCast_natCast, ← Rat.mkRat_eq_div, Rat.abs]
  split
  · next h => rw [Int.natAbs_of_nonneg (Rat.num_nonneg.mpr h), Rat.mkRat_self]
  · next h =>
    have hn : c.num ≤ 0 := by have := mt Rat.num_nonneg.mp h; omega
    rw [Int.ofNat_natAbs_of_nonpos hn, ← Rat.neg_mkRat, Rat.mkRat_self]

theorem mass_valuation {c : Rat} (hc : c ≠ 0) {ps : List Prime} (hs : Complete ps c) :
    mass ps (valuation c) = c.abs := by
  have he : valuation c = fun p =>
      (order p c.num.natAbs : Int) + -(order p c.den : Int) := by
    funext p
    simp only [valuation, Int.sub_eq_add_neg]
  rw [he, mass_add, mass_neg, reconstruct (numerator_pos hc) hs.1 hs.2.1,
      reconstruct c.den_pos hs.1 hs.2.2, abs_fraction, Rat.div_def]

/-- The product uses the signed apex coordinates, hence the inverse absolute value. -/
theorem product_formula {c : Rat} (hc : c ≠ 0) {ps : List Prime} (hs : Complete ps c) :
    mass ps (apex c) * c.abs = 1 := by
  unfold apex
  rw [mass_neg, mass_valuation hc hs, Rat.inv_mul_cancel _ (mt Rat.abs_eq_zero_iff.mp hc)]

/-- Logarithms take values in any additive target. This avoids choosing a
real-number construction. Each local term is log(p ^ k₀(p)). -/
def finiteLog {A : Type} [Zero A] [Add A] (log : Rat → A) (f : Prime → Int) :
    List Prime → A
  | [] => 0
  | p::ps => log ((p.val : Rat) ^ (f p)) + finiteLog log f ps

theorem log_product_formula {A : Type} [Zero A] [Add A] (log : Rat → A) (h1 : log 1 = 0)
    (hm : ∀ x y, 0 < x → 0 < y → log (x*y) = log x + log y)
    {c : Rat} (hc : c ≠ 0) {ps : List Prime} (hs : Complete ps c) :
    finiteLog log (apex c) ps + log c.abs = 0 := by
  have aux (qs : List Prime) : finiteLog log (apex c) qs = log (mass qs (apex c)) := by
    induction qs with
    | nil => exact h1.symm
    | cons p qs ih =>
      rw [finiteLog, ih, mass, hm _ _ (Rat.zpow_pos (Rat.natCast_pos.mpr (prime_pos p)))
        (mass_pos ..)]
  rw [aux, ← hm _ _ (mass_pos ..) (Rat.abs_pos_iff.mpr hc), product_formula hc hs, h1]

attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

open Lean.Grind in
theorem log_power {A : Type} [Lean.Grind.CommRing A] (log : Rat → A) (h1 : log 1 = 0)
    (hm : ∀ x y, 0 < x → 0 < y → log (x*y) = log x + log y)
    {x : Rat} (hx : 0 < x) (k : Int) : log (x^k) = (k : A) * log x := by
  have hp (n : Nat) : log (x^n) = (n : A) * log x := by
    induction n with
    | zero => rw [Rat.pow_zero, h1, Semiring.natCast_zero, Semiring.zero_mul]
    | succ n ih =>
      rw [Rat.pow_succ,hm _ _ (Rat.pow_pos hx) hx,ih,Semiring.natCast_succ,
          Semiring.right_distrib,Semiring.one_mul]
  cases k with
  | ofNat n =>
    change log (x^n) = ((n : Int) : A) * log x
    rw [hp, Ring.intCast_natCast]
  | negSucc n =>
    have h := hm (x^(Int.negSucc n)) (x^((n+1 : Nat) : Int)) (Rat.zpow_pos hx) (Rat.zpow_pos hx)
    rw [← Rat.zpow_add (Rat.ne_of_gt hx), show Int.negSucc n + ((n+1 : Nat) : Int) = 0 by omega,
        Rat.zpow_zero,h1,Rat.zpow_natCast,hp] at h
    rw [Int.negSucc_eq, Ring.intCast_negSucc, Ring.neg_mul]
    rw [Semiring.natCast_succ] at h
    have cancel (a b : A) (he : 0 = a + b) : a = -b := by
      rw [← Semiring.add_zero (-b), he, ← Semiring.add_assoc, Semiring.add_comm (-b) a, Semiring.add_assoc,
        Ring.neg_add_cancel, Semiring.add_zero]
    exact cancel _ _ h

def weightedLog {A : Type} [Lean.Grind.CommRing A] (log : Rat → A) (c : Rat) :
    List Prime → A
  | [] => 0
  | p::ps => (apex c p : A) * log p.val + weightedLog log c ps

theorem artin_whaples {A : Type} [Lean.Grind.CommRing A] (log : Rat → A) (h1 : log 1 = 0)
    (hm : ∀ x y, 0 < x → 0 < y → log (x*y) = log x + log y)
    {c : Rat} (hc : c ≠ 0) {ps : List Prime} (hs : Complete ps c) :
    weightedLog log c ps + log c.abs = 0 := by
  have aux (qs : List Prime) : weightedLog log c qs = finiteLog log (apex c) qs := by
    induction qs with
    | nil => rfl
    | cons p qs ih =>
      rw [weightedLog, finiteLog, ih, log_power log h1 hm (Rat.natCast_pos.mpr (prime_pos p))]
  rw [aux, log_product_formula log h1 hm hc hs]

/-- Recover the generator scale from the negatives of its apex coordinates. -/
def scale (ps : List Prime) (c : Rat) := mass ps (fun p => -apex c p)

theorem scale_abs {c : Rat} (hc : c ≠ 0) {ps : List Prime} (hs : Complete ps c) :
    scale ps c = c.abs := by
  simp only [scale, apex, Int.neg_neg, mass_valuation hc hs]

theorem ratio {c : Rat} (hc : c ≠ 0) {n : Nat} (hn : 0 < n) {ps qs : List Prime}
    (hs : Complete ps c) (ht : Complete qs (n*c)) :
    scale qs (n*c) ^ 2 / scale ps c ^ 2 = (n : Rat) ^ 2 := by
  have hn' := Rat.natCast_pos.mpr hn
  have hnc : (n : Rat)*c ≠ 0 := fun e => (Rat.mul_eq_zero.mp e).elim (Rat.ne_of_gt hn') hc
  rw [scale_abs hc hs, scale_abs hnc ht]
  have sq (x : Rat) : x.abs ^ 2 = x ^ 2 := by
    unfold Rat.abs
    split <;> grind
  rw [sq, sq]
  have he : ((n : Rat)*c)^2 = (n : Rat)^2 * c^2 := by grind
  rw [he, Rat.mul_div_cancel (Rat.ne_of_gt (Rat.pow_pos (Rat.abs_pos_iff.mpr hc) |>
    fun h => (sq c) ▸ h))]

/-- The arithmetic input is precisely the quadratic height law on a rank-one line. -/
theorem height_ratio {c h₀ h : Rat} (hc : c ≠ 0) (hh : h₀ ≠ 0) {n : Nat} (hn : 0 < n)
    (law : h = (n : Rat)^2 * h₀) {ps qs : List Prime} (hs : Complete ps c)
    (ht : Complete qs (n*c)) :
    scale qs (n*c) ^ 2 / scale ps c ^ 2 = h/h₀ ∧ h/h₀ = (n : Rat)^2 := by
  rw [ratio hc hn hs ht, law, Rat.mul_div_cancel hh]
  exact ⟨rfl,rfl⟩

end ShtukaExtVisibility.Global
