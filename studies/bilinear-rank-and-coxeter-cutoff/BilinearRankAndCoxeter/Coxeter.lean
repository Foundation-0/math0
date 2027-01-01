import Init

/-! # Coxeter numbers, root lists and integer lattices -/

/-! ## Arithmetic -/

namespace BilinearRankAndCoxeter.Coxeter

inductive Family where
  | A | B | C | D | G | F | E
  deriving DecidableEq, Repr

structure TypeId where
  fam : Family
  n : Nat
  deriving DecidableEq, Repr

def Valid (g : TypeId) : Prop :=
  match g.fam with
  | .A => 1 ≤ g.n
  | .B | .C => 2 ≤ g.n
  | .D => 4 ≤ g.n
  | .G => g.n = 2
  | .F => g.n = 4
  | .E => g.n = 6 ∨ g.n = 7 ∨ g.n = 8

def h (g : TypeId) : Nat :=
  match g.fam with
  | .A => g.n + 1
  | .B | .C => 2 * g.n
  | .D => 2 * g.n - 2
  | .G => 6
  | .F => 12
  | .E => if g.n = 6 then 12 else if g.n = 7 then 18 else 30

def hv (g : TypeId) : Nat :=
  match g.fam with
  | .B => 2 * g.n - 1
  | .C => g.n + 1
  | .G => 4
  | .F => 9
  | _ => h g

def dual (g : TypeId) : TypeId :=
  match g.fam with
  | .B => ⟨.C, g.n⟩
  | .C => ⟨.B, g.n⟩
  | _ => g

def degree (g : TypeId) := g.n * h g

def Prime (q : Nat) : Prop :=
  2 ≤ q ∧ ∀ a b : Nat, q ∣ a*b → q ∣ a ∨ q ∣ b

def fac : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fac n

def prodN (l : List Nat) := l.foldr Nat.mul 1
def gcds (l : List Nat) := l.foldr Nat.gcd 0
def prodI (l : List Int) := l.foldr Int.mul 1
def sumI (l : List Int) := l.foldr Int.add 0
def wt (a : List Nat) := a.foldr Nat.add 0
def afac (a : List Nat) := prodN (a.map fac)

def exps (g : TypeId) : List Nat :=
  match g.fam with
  | .A => (List.range g.n).map (fun j => j + 1)
  | .B | .C => (List.range g.n).map (fun j => 2*j + 1)
  | .D => (g.n - 1) :: (List.range (g.n - 1)).map (fun j => 2*j + 1)
  | .G => [1,5]
  | .F => [1,5,7,11]
  | .E => if g.n = 6 then [1,4,5,7,8,11]
          else if g.n = 7 then [1,5,7,9,11,13,17]
          else [1,7,11,13,17,19,23,29]

def heightProd (g : TypeId) := afac (exps g)
def fixed (g : TypeId) :=
  fac (degree g) * 2^(degree g) * (heightProd g)^2

def comps : Nat → Nat → List (List Nat)
  | 0, s => if s = 0 then [[]] else []
  | r+1, s => (List.range (s+1)).flatMap fun i =>
      (comps r (s-i)).map (List.cons i)

def vpAux (q : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, x => if x % q = 0 then vpAux q k (x / q) + 1 else 0
def vp (q x : Nat) := vpAux q x x
def ExactAt (q k x : Nat) : Prop := q^k ∣ x ∧ ¬ q^(k+1) ∣ x

/-- The mixed integer in a chosen integral frame. The coefficient oracle is
    explicit, so the divisibility proof also applies to arbitrary forms. -/
def entry (c : List Nat → Int) (a : List Nat) := (c a).natAbs * afac a
def mixed (g : TypeId) (c : List Nat → Int) :=
  gcds ((comps g.n (degree g)).map (entry c))

@[simp] theorem wt_nil : wt [] = 0 := rfl
@[simp] theorem wt_cons (x : Nat) (xs : List Nat) : wt (x :: xs) = x + wt xs := rfl
@[simp] theorem afac_nil : afac [] = 1 := rfl
@[simp] theorem afac_cons (x : Nat) (xs : List Nat) :
    afac (x :: xs) = fac x * afac xs := rfl

theorem wt_replicate (n k : Nat) : wt (List.replicate n k) = n * k := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, wt_cons, ih, Nat.succ_mul, Nat.add_comm]

theorem afac_replicate (n k : Nat) : afac (List.replicate n k) = (fac k)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, afac_cons, ih, Nat.pow_succ, Nat.mul_comm]

theorem dvd_gcds_iff (b : Nat) (l : List Nat) :
    b ∣ gcds l ↔ ∀ x ∈ l, b ∣ x := by
  induction l with
  | nil => simp [gcds]
  | cons x xs ih =>
    change b ∣ Nat.gcd x (gcds xs) ↔ _
    constructor
    · intro hd y hy
      cases List.mem_cons.mp hy with
      | inl hxy => exact hxy.symm ▸ Nat.dvd_trans hd (Nat.gcd_dvd_left x (gcds xs))
      | inr hys => exact (ih.mp (Nat.dvd_trans hd (Nat.gcd_dvd_right x (gcds xs)))) y hys
    · intro ha
      exact Nat.dvd_gcd (ha x (by simp))
        (ih.mpr fun y hy => ha y (List.mem_cons.mpr (.inr hy)))

theorem mem_comps (r s : Nat) (a : List Nat) :
    a ∈ comps r s ↔ a.length = r ∧ wt a = s := by
  induction r generalizing a s with
  | zero =>
    cases a <;> by_cases h : s = 0 <;> simp [comps, h, Eq.comm]
  | succ r ih =>
    rw [comps, List.mem_flatMap]
    constructor
    · intro hm
      obtain ⟨i, hir, hmi⟩ := hm
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hmi
      have := List.mem_range.mp hir
      obtain ⟨hl, hw⟩ := (ih _ _).mp hb
      rw [List.length_cons, wt_cons]
      omega
    · intro ha
      cases a with
      | nil => simp at ha
      | cons i b =>
        rw [List.length_cons, wt_cons] at ha
        exact ⟨i, List.mem_range.mpr (by omega),
          List.mem_map.mpr ⟨b, (ih _ _).mpr (by omega), rfl⟩⟩

theorem prime_not_dvd_one {q : Nat} (hp : Prime q) : ¬ q ∣ 1 := by
  intro hd
  have := Nat.le_of_dvd (by decide : 0 < 1) hd
  have := hp.1
  omega

theorem prime_dvd_pow {q : Nat} (hp : Prime q) (a n : Nat) (hd : q ∣ a^n) :
    q ∣ a := by
  induction n with
  | zero => exact False.elim (prime_not_dvd_one hp hd)
  | succ n ih =>
    rw [Nat.pow_succ] at hd
    exact (hp.2 _ _ hd).elim ih id

theorem dvd_pow_pos {a b n : Nat} (hd : a ∣ b) (hn : 0 < n) : a ∣ b^n := by
  cases n with
  | zero => omega
  | succ n => rw [Nat.pow_succ]; exact Nat.dvd_mul_left_of_dvd hd _

theorem prime_fac_iff {q : Nat} (hp : Prime q) (s : Nat) :
    q ∣ fac s ↔ q ≤ s := by
  induction s with
  | zero =>
    have := hp.1
    exact ⟨fun hd => False.elim (prime_not_dvd_one hp hd), fun hs => by omega⟩
  | succ n ih =>
    rw [fac]
    constructor
    · intro hd
      exact (hp.2 _ _ hd).elim (Nat.le_of_dvd (Nat.succ_pos _))
        (fun ht => Nat.le_succ_of_le (ih.mp ht))
    · intro hs
      cases Nat.eq_or_lt_of_le hs with
      | inl he => rw [he]; exact Nat.dvd_mul_right _ _
      | inr hl => exact Nat.dvd_mul_left_of_dvd (ih.mpr (by omega)) _

theorem fac_dvd_fac {a b : Nat} (hab : a ≤ b) : fac a ∣ fac b := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    rw [this]
    exact Nat.dvd_refl _
  | succ b ih =>
    cases Nat.eq_or_lt_of_le hab with
    | inl he => rw [he]; exact Nat.dvd_refl _
    | inr hl => rw [fac]; exact Nat.dvd_mul_left_of_dvd (ih (by omega)) _

theorem fac_dvd_afac {a : List Nat} {i : Nat} (hi : i ∈ a) : fac i ∣ afac a := by
  induction a with
  | nil => simp at hi
  | cons j b ih =>
    rw [afac_cons]
    cases List.mem_cons.mp hi with
    | inl he => rw [he]; exact Nat.dvd_mul_right _ _
    | inr hb => exact Nat.dvd_mul_left_of_dvd (ih hb) _

theorem weight_lt (a : List Nat) (k : Nat) (hn : 0 < a.length)
    (hs : ∀ x ∈ a, x < k) : wt a < a.length * k := by
  induction a with
  | nil => simp at hn
  | cons x xs ih =>
    rw [wt_cons, List.length_cons, Nat.succ_mul]
    have hx := hs x (by simp)
    cases xs with
    | nil => simpa using hx
    | cons y ys =>
      have := ih (by simp) (fun i hi => hs i (List.mem_cons.mpr (.inr hi)))
      omega

theorem pigeonhole (a : List Nat) (k : Nat) (hn : 0 < a.length)
    (hw : wt a = a.length * k) : ∃ i ∈ a, k ≤ i := by
  apply Classical.byContradiction
  intro hæ
  have hs : ∀ x ∈ a, x < k := fun x hx =>
    Nat.lt_of_not_ge (fun hk => hæ ⟨x, hx, hk⟩)
  have := weight_lt a k hn hs
  omega

theorem forced (a : List Nat) (k : Nat) (hn : 0 < a.length)
    (hw : wt a = a.length * k) : fac k ∣ afac a := by
  obtain ⟨i, hi, hki⟩ := pigeonhole a k hn hw
  exact Nat.dvd_trans (fac_dvd_fac hki) (fac_dvd_afac hi)

/-- Positive rank is necessary for the existence assertion. -/
theorem pigeonhole_fin {r h : Nat} (a : Fin r → Nat) (hr : 0 < r)
    (hw : (List.ofFn a).sum = r * h) :
    (∃ i, h ≤ a i) ∧ fac h ∣ (List.ofFn fun i => fac (a i)).prod := by
  rw [List.sum_eq_foldr] at hw
  have hn : 0 < (List.ofFn a).length := by simpa using hr
  have he : wt (List.ofFn a) = (List.ofFn a).length * h := by
    rw [List.length_ofFn]
    exact hw
  obtain ⟨x, hx, hk⟩ := pigeonhole _ _ hn he
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  have hd := forced _ _ hn he
  rw [afac, List.map_ofFn] at hd
  rw [List.prod_eq_foldr]
  exact ⟨⟨i, hk⟩, hd⟩

theorem exact_vp_aux {q : Nat} (hq : Prime q) (k x : Nat) (hx : 0 < x) (hk : x ≤ k) :
    ExactAt q (vpAux q k x) x := by
  have hq' := hq.1
  induction k generalizing x with
  | zero => omega
  | succ k ih =>
    rw [vpAux]
    by_cases hz : x % q = 0
    · rw [ite_eq_left hz]
      have hd := Nat.dvd_iff_mod_eq_zero.mpr hz
      have ht := Nat.div_lt_self hx hq'
      have hp := Nat.div_pos (Nat.le_of_dvd hx hd) (by omega)
      obtain ⟨h1, h2⟩ := ih (x / q) hp (by omega)
      constructor
      · rw [Nat.pow_succ]
        have hmul := Nat.mul_dvd_mul_right h1 q
        rw [Nat.div_mul_cancel hd] at hmul
        exact hmul
      · intro hh
        rw [Nat.pow_succ] at hh
        have hd' : q ^ (vpAux q k (x / q) + 1) * q ∣ (x / q) * q := by
          rw [Nat.div_mul_cancel hd]
          exact hh
        exact h2 (Nat.dvd_of_mul_dvd_mul_right (by omega) hd')
    · rw [ite_eq_right hz]
      exact ⟨Nat.one_dvd _, by simpa [Nat.dvd_iff_mod_eq_zero] using hz⟩

theorem exact_vp {q x : Nat} (hq : Prime q) (hx : 0 < x) :
    ExactAt q (vp q x) x :=
  exact_vp_aux hq x x hx (Nat.le_refl _)

theorem valid_rank (g : TypeId) (hg : Valid g) : 0 < g.n := by
  cases g with
  | mk f n => cases f <;> simp [Valid] at hg ⊢ <;> omega

theorem dvd_mixed_iff (g : TypeId) (c : List Nat → Int) (d : Nat) :
    d ∣ mixed g c ↔ ∀ a ∈ comps g.n (degree g), d ∣ entry c a := by
  rw [mixed, dvd_gcds_iff]
  constructor
  · exact fun hh a ha => hh _ (List.mem_map.mpr ⟨a, ha, rfl⟩)
  · intro hh x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact hh a ha

theorem mixed_dvd_entry (g : TypeId) (c : List Nat → Int) (a : List Nat)
    (hl : a.length = g.n) (hw : wt a = degree g) : mixed g c ∣ entry c a :=
  (dvd_mixed_iff g c _).mp (Nat.dvd_refl _) a ((mem_comps _ _ _).mpr ⟨hl, hw⟩)

theorem height_forced (g : TypeId) (hg : Valid g) (c : List Nat → Int) :
    fac (h g) ∣ mixed g c := by
  apply (dvd_mixed_iff g c _).mpr
  intro a ha
  obtain ⟨hl, hw⟩ := (mem_comps _ _ _).mp ha
  have hn : 0 < a.length := by rw [hl]; exact valid_rank g hg
  have hw' : wt a = a.length * h g := by rw [hl]; exact hw
  exact Nat.dvd_mul_left_of_dvd (forced a _ hn hw') _

theorem mixed_lower (g : TypeId) (hg : Valid g) (c : List Nat → Int)
    {q : Nat} (hp : Prime q) (hl : q ≤ h g) : q ∣ mixed g c :=
  Nat.dvd_trans ((prime_fac_iff hp _).mpr hl) (height_forced g hg c)

theorem valuation_test (g : TypeId) (c : List Nat → Int) (q k : Nat) :
    q^k ∣ mixed g c ↔ ∀ a ∈ comps g.n (degree g), q^k ∣ entry c a :=
  dvd_mixed_iff g c (q^k)

end BilinearRankAndCoxeter.Coxeter

/- End Arithmetic -/

/-! ## Coxeter -/

namespace BilinearRankAndCoxeter.Coxeter

def Classical (g : TypeId) : Prop :=
  g.fam = .A ∨ g.fam = .B ∨ g.fam = .C ∨ g.fam = .D

/-- The index parameter for the ambient-coordinate sum congruence. -/
def scale (g : TypeId) : Nat :=
  match g.fam with
  | .A => g.n + 1
  | .B | .D => 2
  | _ => 1

def K (g : TypeId) : Nat := if g.fam = .C then 2^g.n else 1

/-- Exponents in the classical alternant, indexed from zero.
    These differ from the height exponents in type D. -/
def exponent (g : TypeId) (j : Nat) : Nat :=
  match g.fam with
  | .A => j + 1
  | .B | .C => 2*j + 1
  | .D => 2*j
  | _ => 0

def balancedNat (g : TypeId) :=
  (K g)^2 * (scale g)^(degree g) * fac g.n * (fac (h g))^g.n

theorem classical_A (n : Nat) :
    (K ⟨.A,n⟩, scale ⟨.A,n⟩, h ⟨.A,n⟩) = (1, n+1, n+1) := rfl
theorem classical_B (n : Nat) :
    (K ⟨.B,n⟩, scale ⟨.B,n⟩, h ⟨.B,n⟩) = (1, 2, 2*n) := rfl
theorem classical_C (n : Nat) :
    (K ⟨.C,n⟩, scale ⟨.C,n⟩, h ⟨.C,n⟩) = (2^n, 1, 2*n) := rfl
theorem classical_D (n : Nat) :
    (K ⟨.D,n⟩, scale ⟨.D,n⟩, h ⟨.D,n⟩) = (1, 2, 2*n-2) := rfl

theorem valid_dual (g : TypeId) (hg : Valid g) : Valid (dual g) := by
  cases g with
  | mk f n => cases f <;> exact hg

theorem h_dual (g : TypeId) : h (dual g) = h g := by
  cases g with
  | mk f n => cases f <;> rfl

theorem valid_bounds (g : TypeId) (hg : Valid g) :
    2 ≤ h g ∧ g.n ≤ h g ∧ 0 < scale g ∧ scale g ≤ h g := by
  cases g with
  | mk f n =>
    cases f <;> simp [h, Valid, scale] at hg ⊢ <;> try omega
    rcases hg with rfl | rfl | rfl <;> decide

theorem degree_bound (g : TypeId) (hg : Valid g) : h g ≤ degree g := by
  have ht : 1 ≤ g.n := valid_rank g hg
  have hm := Nat.mul_le_mul_right (h g) ht
  rw [Nat.one_mul] at hm
  exact hm

theorem exponent_matching (g : TypeId) (hc : Classical g)
    (i j : Nat) (hi : i < g.n) (hj : j < g.n) :
    exponent g i + exponent g j = h g ↔ j = g.n - 1 - i := by
  cases g with
  | mk f n =>
    cases f <;> simp [Classical, exponent, h] at hc hi hj ⊢ <;> omega

theorem exponent_lt_h (g : TypeId) (hg : Valid g) {b : Nat} (hb : b ∈ exps g) :
    b < h g := by
  cases g with
  | mk f n =>
    cases f with
    | A | B | C =>
      simp [exps, h] at hb ⊢
      obtain ⟨i, hi, rfl⟩ := hb
      omega
    | D =>
      simp [exps, h, Valid] at hg hb ⊢
      cases hb with
      | inl he => omega
      | inr hm => obtain ⟨i, hi, rfl⟩ := hm; omega
    | G | F =>
      simp [exps, h] at hb ⊢
      omega
    | E =>
      simp [Valid] at hg
      rcases hg with rfl | rfl | rfl <;> simp [exps, h] at hb ⊢ <;> omega

theorem prime_afac_iff {q : Nat} (hp : Prime q) (a : List Nat) :
    q ∣ afac a ↔ ∃ i ∈ a, q ≤ i := by
  constructor
  · induction a with
    | nil => exact fun hd => False.elim (prime_not_dvd_one hp hd)
    | cons i xs ih =>
      intro hd
      cases hp.2 (fac i) (afac xs) hd with
      | inl hl => exact ⟨i, by simp, (prime_fac_iff hp i).mp hl⟩
      | inr hr =>
        obtain ⟨j, hj, hq⟩ := ih hr
        exact ⟨j, List.mem_cons.mpr (.inr hj), hq⟩
  · intro he
    obtain ⟨i, hi, hq⟩ := he
    exact Nat.dvd_trans ((prime_fac_iff hp i).mpr hq) (fac_dvd_afac hi)

theorem height_prime_lt (g : TypeId) (hg : Valid g) {q : Nat} (hp : Prime q)
    (hd : q ∣ heightProd g) : q < h g := by
  obtain ⟨i, hi, hq⟩ := (prime_afac_iff hp (exps g)).mp hd
  exact Nat.lt_of_le_of_lt hq (exponent_lt_h g hg hi)

theorem fixed_support (g : TypeId) (hg : Valid g) {q : Nat} (hp : Prime q) :
    q ∣ fixed g ↔ q ≤ degree g := by
  have hb := degree_bound g hg
  have hh := (valid_bounds g hg).1
  constructor
  · intro hd
    cases hp.2 _ _ hd with
    | inl hd =>
      cases hp.2 _ _ hd with
      | inl hd => exact (prime_fac_iff hp _).mp hd
      | inr hd =>
        have := Nat.le_of_dvd (by decide : 0 < 2) (prime_dvd_pow hp _ _ hd)
        omega
    | inr hd =>
      have := height_prime_lt g hg hp (prime_dvd_pow hp _ _ hd)
      omega
  · intro hl
    exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right_of_dvd
      ((prime_fac_iff hp _).mpr hl) _) _

theorem K_prime_le_two (g : TypeId) {q : Nat} (hp : Prime q) (hd : q ∣ K g) :
    q ≤ 2 := by
  unfold K at hd
  split at hd
  · exact Nat.le_of_dvd (by decide) (prime_dvd_pow hp _ _ hd)
  · exact False.elim (prime_not_dvd_one hp hd)

theorem balanced_support (g : TypeId) (hg : Valid g) (_hc : Classical g)
    {q : Nat} (hp : Prime q) : q ∣ balancedNat g ↔ q ≤ h g := by
  obtain ⟨hh, hn, hs, hd⟩ := valid_bounds g hg
  constructor
  · intro ht
    cases hp.2 _ _ ht with
    | inl ht =>
      cases hp.2 _ _ ht with
      | inl ht =>
        cases hp.2 _ _ ht with
        | inl ht => exact Nat.le_trans (K_prime_le_two g hp (prime_dvd_pow hp _ _ ht)) hh
        | inr ht => exact Nat.le_trans (Nat.le_of_dvd hs (prime_dvd_pow hp _ _ ht)) hd
      | inr ht => exact Nat.le_trans ((prime_fac_iff hp _).mp ht) hn
    | inr ht => exact (prime_fac_iff hp _).mp (prime_dvd_pow hp _ _ ht)
  · intro hl
    exact Nat.dvd_mul_left_of_dvd
      (dvd_pow_pos ((prime_fac_iff hp _).mpr hl) (valid_rank g hg)) _

/-- Applicable to any frame where the balanced value has been exhibited as
    a multiple of the mixed integer, including the scaled axis frame. -/
theorem classical_support_of_dvd (g : TypeId) (hg : Valid g) (hc : Classical g)
    (c : List Nat → Int) (hd : mixed g c ∣ balancedNat g)
    {q : Nat} (hp : Prime q) : q ∣ mixed g c ↔ q ≤ h g :=
  ⟨fun hq => (balanced_support g hg hc hp).mp (Nat.dvd_trans hq hd),
    mixed_lower g hg c hp⟩

end BilinearRankAndCoxeter.Coxeter

/- End Coxeter -/

/-! ## Alternant -/

namespace BilinearRankAndCoxeter.Coxeter

/-! The classical alternating determinant, expanded on scaled axes.
    Each permutation is represented by its list of zero-based column indices.
    Inserting the new largest index into every position gives the entire list. -/

def permutations : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (permutations n).flatMap fun p =>
      (List.range (n+1)).map fun i => p.insertIdx i n

theorem permutations_length (n : Nat) : (permutations n).length = fac n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [permutations, List.length_flatMap]
    simp only [List.length_map, List.length_range, List.map_const', ih, List.sum_eq_foldr]
    change wt (List.replicate (fac n) (n + 1)) = _
    rw [wt_replicate, Nat.mul_comm]; rfl

theorem prepend_largest (n : Nat) : (n :: List.range n).Perm (List.range (n+1)) := by
  rw [List.range_succ]
  exact List.perm_append_comm (l₁ := [n]) (l₂ := List.range n)

theorem insert_at_split (n : Nat) (s t : List Nat) :
    (s ++ t).insertIdx s.length n = s ++ n :: t := by
  induction s with
  | nil => simp
  | cons x s ih => rw [List.length_cons, List.cons_append, List.insertIdx_succ_cons, ih,
      List.cons_append]

theorem mem_permutations (n : Nat) (p : List Nat) :
    p ∈ permutations n ↔ p.Perm (List.range n) := by
  induction n generalizing p with
  | zero =>
    rw [permutations, List.mem_singleton, List.range_zero]
    exact ⟨fun he => he ▸ List.Perm.refl _, fun hp => hp.eq_nil⟩
  | succ n ih =>
    rw [permutations, List.mem_flatMap]
    constructor
    · intro hm
      obtain ⟨q, hq, him⟩ := hm
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp him
      have hperm := (ih q).mp hq
      have hl := hperm.length_eq
      rw [List.length_range] at hl
      have : i ≤ q.length := by rw [hl]; exact Nat.le_of_lt_succ (List.mem_range.mp hi)
      exact (List.perm_insertIdx n q this).trans
        ((hperm.cons n).trans (prepend_largest n))
    · intro hp
      have hm : n ∈ p := hp.mem_iff.mpr (List.mem_range.mpr (Nat.lt_succ_self n))
      obtain ⟨s, t, rfl⟩ := List.mem_iff_append.mp hm
      have hl := hp.length_eq
      rw [List.length_append, List.length_cons, List.length_range] at hl
      have hi : s.length ≤ (s ++ t).length := by simp
      have hr := List.perm_insertIdx n (s ++ t) hi
      rw [insert_at_split] at hr
      have hq := (hr.symm.trans (hp.trans (prepend_largest n).symm)).cons_inv
      exact ⟨s ++ t, (ih _).mpr hq, List.mem_map.mpr ⟨s.length,
        List.mem_range.mpr (by omega), insert_at_split n s t⟩⟩

theorem insert_largest_injective (n i j : Nat) (p q : List Nat)
    (hp : n ∉ p) (hq : n ∉ q) (hi : i ≤ p.length) (hj : j ≤ q.length)
    (he : p.insertIdx i n = q.insertIdx j n) : i = j ∧ p = q := by
  induction i generalizing p q j with
  | zero =>
    cases j with
    | zero => simpa using he
    | succ j =>
      cases q with
      | nil => simp at hj
      | cons y ys =>
        rw [List.insertIdx_zero, List.insertIdx_succ_cons, List.cons.injEq] at he
        exact False.elim (hq (List.mem_cons.mpr (.inl he.1)))
  | succ i ih =>
    cases p with
    | nil => simp at hi
    | cons x xs =>
      rw [List.insertIdx_succ_cons] at he
      cases j with
      | zero =>
        rw [List.insertIdx_zero, List.cons.injEq] at he
        exact False.elim (hp (List.mem_cons.mpr (.inl he.1.symm)))
      | succ j =>
        cases q with
        | nil => simp at hj
        | cons y ys =>
          rw [List.insertIdx_succ_cons, List.cons.injEq] at he
          have hxs : n ∉ xs := fun hh => hp (List.mem_cons.mpr (.inr hh))
          have hys : n ∉ ys := fun hh => hq (List.mem_cons.mpr (.inr hh))
          obtain ⟨rfl, rfl⟩ := ih j xs ys hxs hys (by simpa using hi)
            (by simpa using hj) he.2
          rw [he.1]
          simp

theorem permutation_facts {n : Nat} {p : List Nat} (hp : p ∈ permutations n) :
    p.length = n ∧ p.Nodup ∧ ∀ i ∈ p, i < n := by
  have hperm := (mem_permutations _ _).mp hp
  exact ⟨hperm.length_eq.trans List.length_range, hperm.symm.nodup List.nodup_range,
    fun _ hi => List.mem_range.mp (hperm.mem_iff.mp hi)⟩

theorem nodup_permutations (n : Nat) : (permutations n).Nodup := by
  induction n with
  | zero => simp [permutations]
  | succ n ih =>
    rw [permutations]
    apply List.pairwise_flatMap.mpr
    constructor
    · intro p hp
      obtain ⟨hl, _, hb⟩ := permutation_facts hp
      have hnp : n ∉ p := fun h => Nat.lt_irrefl n (hb n h)
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem _ List.nodup_range
      intro i j hi hj hij he
      rw [List.mem_range] at hi hj
      exact hij (insert_largest_injective n i j p p hnp hnp (by omega) (by omega) he).1
    · apply List.Pairwise.imp_of_mem _ ih
      intro p q hp hq hpq x hx y hy he
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
      obtain ⟨hpl, _, hpb⟩ := permutation_facts hp
      obtain ⟨hql, _, hqb⟩ := permutation_facts hq
      rw [List.mem_range] at hi hj
      exact hpq (insert_largest_injective n i j p q
        (fun h => Nat.lt_irrefl n (hpb n h)) (fun h => Nat.lt_irrefl n (hqb n h))
        (by omega) (by omega) he).2

def reflected (n : Nat) (p : List Nat) := p.map (fun i => n - 1 - i)

theorem reflected_permutation {n : Nat} {p : List Nat} (hp : p ∈ permutations n) :
    reflected n p ∈ permutations n := by
  have hr : reflected n (List.range n) = (List.range n).reverse := by
    unfold reflected
    apply List.ext_getElem (by simp)
    intro i hi hi'
    rw [List.getElem_map, List.getElem_range, List.getElem_reverse, List.getElem_range,
      List.length_range]
  apply (mem_permutations n _).mpr
  have ht := ((mem_permutations n p).mp hp).map (fun i => n - 1 - i)
  change (reflected n p).Perm (reflected n (List.range n)) at ht
  rw [hr] at ht
  exact ht.trans (List.reverse_perm _)

/-- Count inversions for the determinant sign. -/
def below (x : Nat) : List Nat → Nat
  | [] => 0
  | y :: ys => (if y < x then 1 else 0) + below x ys

def inversions : List Nat → Nat
  | [] => 0
  | x :: xs => below x xs + inversions xs

def pairs : Nat → Nat
  | 0 => 0
  | n+1 => n + pairs n

theorem below_reflected (n x : Nat) (xs : List Nat) (hx : x < n)
    (hn : x ∉ xs) (hb : ∀ i ∈ xs, i < n) :
    below x xs + below (n-1-x) (reflected n xs) = xs.length := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    have hxy : x ≠ y := fun he => hn (List.mem_cons.mpr (.inl he))
    have hy := hb y (by simp)
    have ht := ih (fun h => hn (List.mem_cons.mpr (.inr h)))
      (fun i h => hb i (List.mem_cons.mpr (.inr h)))
    change below x (y :: ys) + below (n-1-x) ((n-1-y) :: reflected n ys) = _
    rw [below, below, List.length_cons]
    split <;> split <;> omega

theorem inversions_reflected (n : Nat) (p : List Nat) (hn : p.Nodup)
    (hb : ∀ i ∈ p, i < n) :
    inversions p + inversions (reflected n p) = pairs p.length := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hn
    have hbs : ∀ i ∈ xs, i < n := fun i h => hb i (List.mem_cons.mpr (.inr h))
    have ht := ih hxs hbs
    have hr := below_reflected n x xs (hb x (by simp)) hx hbs
    change inversions (x :: xs) + inversions ((n-1-x) :: reflected n xs) = _
    rw [inversions, inversions, List.length_cons, pairs]
    omega

def sign (p : List Nat) : Int := (-1)^(inversions p)

theorem reflected_sign {n : Nat} {p : List Nat} (hp : p ∈ permutations n) :
    sign p * sign (reflected n p) = (-1)^(pairs n) := by
  obtain ⟨hl, hn, hb⟩ := permutation_facts hp
  rw [sign, sign, ← Int.pow_add, inversions_reflected n p hn hb, hl]

/-- Exponent vector in a product of two determinant terms. -/
def termPowers (g : TypeId) (p q : List Nat) : List Nat :=
  List.zipWith (fun i j => exponent g i + exponent g j) p q

theorem balanced_partner (g : TypeId) (hc : Classical g) {p q : List Nat}
    (hp : p ∈ permutations g.n) (hq : q ∈ permutations g.n) :
    termPowers g p q = List.replicate g.n (h g) ↔ q = reflected g.n p := by
  obtain ⟨hpl, _, hpb⟩ := permutation_facts hp
  obtain ⟨hql, _, hqb⟩ := permutation_facts hq
  unfold termPowers reflected
  constructor
  · intro he
    apply List.ext_getElem (by simp [hpl, hql])
    intro i hi hj
    have hw := (List.ext_getElem_iff.mp he).2 i
      (by simp only [List.length_zipWith, hpl, hql, Nat.min_self]; omega)
      (by rw [List.length_replicate]; omega)
    rw [List.getElem_zipWith, List.getElem_replicate] at hw
    rw [List.getElem_map]
    exact (exponent_matching g hc _ _ (hpb _ (List.getElem_mem (by omega)))
      (hqb _ (List.getElem_mem hi))).mp hw
  · intro he
    apply List.ext_getElem (by simp [hpl, hql])
    intro i hi hj
    rw [List.getElem_zipWith, List.getElem_replicate]
    rw [List.length_replicate] at hj
    apply (exponent_matching g hc _ _ (hpb _ (List.getElem_mem (by omega)))
      (hqb _ (List.getElem_mem (by omega)))).mpr
    have hw := (List.ext_getElem_iff.mp he).2 i (by omega)
      (by rw [List.length_map]; omega)
    rw [List.getElem_map] at hw
    exact hw

def summand (g : TypeId) (a p q : List Nat) : Int :=
  if termPowers g p q = a then sign p * sign q else 0

/-- Signed coefficient of the square of det(y_i ^ e_j), expanded by Leibniz. -/
def determinantCoeff (g : TypeId) (a : List Nat) : Int :=
  sumI ((permutations g.n).map fun p =>
    sumI ((permutations g.n).map (summand g a p)))

theorem sumI_zero {α : Type} (l : List α) (f : α → Int)
    (hf : ∀ x ∈ l, f x = 0) : sumI (l.map f) = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    change f x + sumI (xs.map f) = _
    rw [hf x (by simp), ih (fun i hi => hf i (List.mem_cons.mpr (.inr hi)))]
    rfl

theorem sumI_single {α : Type} (l : List α) (f : α → Int) (x : α)
    (hn : l.Nodup) (hx : x ∈ l) (hf : ∀ y ∈ l, y ≠ x → f y = 0) :
    sumI (l.map f) = f x := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    change f y + sumI (ys.map f) = _
    obtain ⟨hy, hn'⟩ := List.nodup_cons.mp hn
    cases List.mem_cons.mp hx with
    | inl he =>
      subst x
      have hz : ∀ z ∈ ys, f z = 0 := fun z hz =>
        hf z (List.mem_cons.mpr (.inr hz)) (fun he => hy (he ▸ hz))
      rw [sumI_zero ys f hz, Int.add_zero]
    | inr ht =>
      have hne : y ≠ x := fun he => hy (he.symm ▸ ht)
      rw [hf y (by simp) hne, Int.zero_add]
      exact ih hn' ht (fun z hz => hf z (List.mem_cons.mpr (.inr hz)))

theorem sumI_const {α : Type} (l : List α) (f : α → Int) (b : Int)
    (hf : ∀ x ∈ l, f x = b) : sumI (l.map f) = (l.length : Int) * b := by
  induction l with
  | nil => exact (Int.zero_mul b).symm
  | cons x xs ih =>
    change f x + sumI (xs.map f) = _
    rw [hf x (by simp), ih (fun i hi => hf i (List.mem_cons.mpr (.inr hi))),
      List.length_cons, Int.natCast_succ, Int.add_mul, Int.one_mul, Int.add_comm]

theorem balanced_determinant (g : TypeId) (hc : Classical g) :
    determinantCoeff g (List.replicate g.n (h g)) =
      (fac g.n : Int) * (-1)^(pairs g.n) := by
  rw [determinantCoeff, ← permutations_length]
  apply sumI_const
  intro p hp
  have hr := reflected_permutation hp
  rw [sumI_single _ _ _ (nodup_permutations _) hr]
  · rw [summand, ite_eq_left ((balanced_partner g hc hp hr).mpr rfl), reflected_sign hp]
  · intro q hq hne
    rw [summand, ite_eq_right (fun he => hne ((balanced_partner g hc hp hq).mp he))]

/-- Scaling all axes by d multiplies a homogeneous term of weight s by d^s. -/
def scaledCoeff (g : TypeId) (a : List Nat) : Int :=
  (((K g)^2 * (scale g)^(wt a) : Nat) : Int) * determinantCoeff g a

theorem balanced_entry (g : TypeId) (hc : Classical g) :
    entry (scaledCoeff g) (List.replicate g.n (h g)) = balancedNat g := by
  rw [entry, scaledCoeff, balanced_determinant g hc, wt_replicate, afac_replicate,
    Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow]
  have ho : (-1 : Int).natAbs = 1 := rfl
  rw [ho, Nat.one_pow, Nat.mul_one]
  rfl

theorem scaled_dvd_balanced (g : TypeId) (hc : Classical g) :
    mixed g (scaledCoeff g) ∣ balancedNat g := by
  rw [← balanced_entry g hc]
  exact mixed_dvd_entry g _ _ (List.length_replicate) (wt_replicate _ _)

theorem scaled_support (g : TypeId) (hg : Valid g) (hc : Classical g)
    {q : Nat} (hp : Prime q) : q ∣ mixed g (scaledCoeff g) ↔ q ≤ h g :=
  classical_support_of_dvd g hg hc _ (scaled_dvd_balanced g hc) hp

end BilinearRankAndCoxeter.Coxeter

/- End Alternant -/

/-! ## RootCheck -/

/-!
## A finite reflection-closure criterion

The table is a list of *positive* roots. The completeness test works in
both directions. A lower parent provides a path to a simple root, and
closure checks that no root on any reflection path can be missing.
-/
namespace BilinearRankAndCoxeter.Coxeter.Roots
abbrev V := List Int
abbrev Rows := List V

def simple (r i : Nat) : V :=
  (List.range r).map fun j => if i = j then 1 else 0

def neg (x : V) : V := x.map Int.neg

def refl (A : Rows) (i : Nat) (x : V) : V :=
  let p := (List.zipWith Int.mul (A[i]?.getD []) x).sum
  x.set i (x[i]?.getD 0 - p)

/-- Reachability under the simple reflections, starting with positive
simple roots. A negative unit is one reflection away. -/
inductive Generated (A : Rows) : V → Prop where
  | base (i : Nat) (hi : i < A.length) : Generated A (simple A.length i)
  | step {x : V} (i : Nat) (hi : i < A.length) :
      Generated A x → Generated A (refl A i x)

def ht (x : V) : Nat := x.sum.natAbs

abbrev Certified (A R : Rows) : Prop :=
  (∀ i ∈ List.range A.length, simple A.length i ∈ R ∧
    refl A i (simple A.length i) = neg (simple A.length i)) ∧
  (∀ x ∈ R, x.length = A.length ∧ 0 < x.sum ∧ (∀ a ∈ x, 0 ≤ a)) ∧
  (∀ x ∈ R, ∀ i ∈ List.range A.length,
    (refl A i x ∈ R ∨ neg (refl A i x) ∈ R) ∧
    refl A i (neg x) = neg (refl A i x)) ∧
  (∀ x ∈ R, ∃ i ∈ List.range A.length,
    x = simple A.length i ∨
    (ht (refl A i x) < ht x ∧ refl A i x ∈ R ∧ refl A i (refl A i x) = x))

theorem signed_generated {A R : Rows} (hc : Certified A R) {x : V} (hx : x ∈ R) :
    Generated A x ∧ Generated A (neg x) := by
  obtain ⟨i, hi, h⟩ := hc.2.2.2 x hx
  have hi' := List.mem_range.mp hi
  cases h with
  | inl he =>
    rw [he, ← (hc.1 i hi).2]
    exact ⟨.base i hi', .step i hi' (.base i hi')⟩
  | inr h =>
    obtain ⟨hl, hy, he⟩ := h
    obtain ⟨p, n⟩ := signed_generated hc hy
    have a := Generated.step i hi' p
    have b := Generated.step i hi' n
    rw [(hc.2.2.1 _ hy i hi).2, he] at b
    rw [he] at a
    exact ⟨a,b⟩
termination_by ht x

theorem neg_neg (x : V) : neg (neg x) = x := by
  induction x with
  | nil => rfl
  | cons a xs ih =>
    change (- -a) :: neg (neg xs) = _
    rw [Int.neg_neg, ih]

theorem generated_iff {A R : Rows} (hc : Certified A R) (x : V) :
    Generated A x ↔ x ∈ R ∨ neg x ∈ R := by
  constructor
  · intro hx
    induction hx with
    | base i hi => exact .inl (hc.1 i (List.mem_range.mpr hi)).1
    | @step y i hi _ ih =>
      have hi' := List.mem_range.mpr hi
      cases ih with
      | inl h => exact (hc.2.2.1 _ h i hi').1
      | inr h =>
        obtain ⟨p, q⟩ := hc.2.2.1 _ h i hi'
        rw [neg_neg] at q
        rw [q, neg_neg]
        exact p.symm
  · intro hx
    cases hx with
    | inl h => exact (signed_generated hc h).1
    | inr h =>
      have := (signed_generated hc h).2
      rw [neg_neg] at this
      exact this

/-- Marks of the highest root dominate all positive roots coordinatewise.
Multiplying the dual marks by the root-length ratios gives these marks. -/
abbrev HeightCheck (g : TypeId) (A R : Rows) (theta ratios coroot : V) : Prop :=
  A.length = g.n ∧ (∀ a ∈ A, a.length = g.n) ∧
  R.Nodup ∧ R.length * 2 = degree g ∧
  theta ∈ R ∧
  (∀ x ∈ R, (List.zipWith (fun a b : Int => decide (a ≤ b)) x theta).all id = true) ∧
  ht theta + 1 = h g ∧ ht coroot + 1 = hv g ∧
  ratios.length = g.n ∧ coroot.length = g.n ∧
  (∀ a ∈ ratios, 0 < a) ∧ List.zipWith Int.mul ratios coroot = theta ∧
  (R.map ht).prod = heightProd g

end BilinearRankAndCoxeter.Coxeter.Roots

/- End RootCheck -/

/-! ## Heights -/

/-! Every listed root must have a reflection path. -/
namespace BilinearRankAndCoxeter.Coxeter.Roots
set_option maxHeartbeats 100000000
set_option maxRecDepth 8192

def cartanG2 : Rows := [
    [2, -3],
    [-1, 2]]
def positiveG2 : Rows := [
    [0, 1],
    [1, 0],
    [1, 1],
    [2, 1],
    [3, 1],
    [3, 2]]
theorem certifiedG2 : Certified cartanG2 positiveG2 := by decide +kernel

theorem rootsG2 (x : V) :
    Generated cartanG2 x ↔ x ∈ positiveG2 ∨ neg x ∈ positiveG2 :=
  generated_iff certifiedG2 x

theorem heightsG2 : HeightCheck ⟨.G,2⟩ cartanG2 positiveG2
    [3, 2] [3, 1] [1, 2] := by decide +kernel

theorem tableG2 :
    let g : TypeId := ⟨.G,2⟩
    h g = 6 ∧ hv g = 4 ∧ degree g = 12 ∧ degree g = g.n * h g ∧
    heightProd g = 2^3 * 3^1 * 5^1 := by decide +kernel

def cartanF4 : Rows := [
    [2, -1, 0, 0],
    [-1, 2, -1, 0],
    [0, -2, 2, -1],
    [0, 0, -1, 2]]
def positiveF4 : Rows := [
    [0, 0, 0, 1],
    [0, 0, 1, 0],
    [0, 1, 0, 0],
    [1, 0, 0, 0],
    [0, 0, 1, 1],
    [0, 1, 1, 0],
    [1, 1, 0, 0],
    [0, 1, 1, 1],
    [0, 1, 2, 0],
    [1, 1, 1, 0],
    [0, 1, 2, 1],
    [1, 1, 1, 1],
    [1, 1, 2, 0],
    [0, 1, 2, 2],
    [1, 1, 2, 1],
    [1, 2, 2, 0],
    [1, 1, 2, 2],
    [1, 2, 2, 1],
    [1, 2, 2, 2],
    [1, 2, 3, 1],
    [1, 2, 3, 2],
    [1, 2, 4, 2],
    [1, 3, 4, 2],
    [2, 3, 4, 2]]
theorem certifiedF4 : Certified cartanF4 positiveF4 := by decide +kernel

theorem rootsF4 (x : V) :
    Generated cartanF4 x ↔ x ∈ positiveF4 ∨ neg x ∈ positiveF4 :=
  generated_iff certifiedF4 x

theorem heightsF4 : HeightCheck ⟨.F,4⟩ cartanF4 positiveF4
    [2, 3, 4, 2] [1, 1, 2, 2] [2, 3, 2, 1] := by decide +kernel

theorem tableF4 :
    let g : TypeId := ⟨.F,4⟩
    h g = 12 ∧ hv g = 9 ∧ degree g = 48 ∧ degree g = g.n * h g ∧
    heightProd g = 2^15 * 3^7 * 5^4 * 7^2 * 11^1 := by decide +kernel

def cartanE6 : Rows := [
    [2, 0, -1, 0, 0, 0],
    [0, 2, 0, -1, 0, 0],
    [-1, 0, 2, -1, 0, 0],
    [0, -1, -1, 2, -1, 0],
    [0, 0, 0, -1, 2, -1],
    [0, 0, 0, 0, -1, 2]]
def positiveE6 : Rows := [
    [0, 0, 0, 0, 0, 1],
    [0, 0, 0, 0, 1, 0],
    [0, 0, 0, 1, 0, 0],
    [0, 0, 1, 0, 0, 0],
    [0, 1, 0, 0, 0, 0],
    [1, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, 1],
    [0, 0, 0, 1, 1, 0],
    [0, 0, 1, 1, 0, 0],
    [0, 1, 0, 1, 0, 0],
    [1, 0, 1, 0, 0, 0],
    [0, 0, 0, 1, 1, 1],
    [0, 0, 1, 1, 1, 0],
    [0, 1, 0, 1, 1, 0],
    [0, 1, 1, 1, 0, 0],
    [1, 0, 1, 1, 0, 0],
    [0, 0, 1, 1, 1, 1],
    [0, 1, 0, 1, 1, 1],
    [0, 1, 1, 1, 1, 0],
    [1, 0, 1, 1, 1, 0],
    [1, 1, 1, 1, 0, 0],
    [0, 1, 1, 1, 1, 1],
    [0, 1, 1, 2, 1, 0],
    [1, 0, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 0],
    [0, 1, 1, 2, 1, 1],
    [1, 1, 1, 1, 1, 1],
    [1, 1, 1, 2, 1, 0],
    [0, 1, 1, 2, 2, 1],
    [1, 1, 1, 2, 1, 1],
    [1, 1, 2, 2, 1, 0],
    [1, 1, 1, 2, 2, 1],
    [1, 1, 2, 2, 1, 1],
    [1, 1, 2, 2, 2, 1],
    [1, 1, 2, 3, 2, 1],
    [1, 2, 2, 3, 2, 1]]
theorem certifiedE6 : Certified cartanE6 positiveE6 := by decide +kernel

theorem rootsE6 (x : V) :
    Generated cartanE6 x ↔ x ∈ positiveE6 ∨ neg x ∈ positiveE6 :=
  generated_iff certifiedE6 x

theorem heightsE6 : HeightCheck ⟨.E,6⟩ cartanE6 positiveE6
    [1, 2, 2, 3, 2, 1] [1, 1, 1, 1, 1, 1] [1, 2, 2, 3, 2, 1] := by decide +kernel

theorem tableE6 :
    let g : TypeId := ⟨.E,6⟩
    h g = 12 ∧ hv g = 12 ∧ degree g = 72 ∧ degree g = g.n * h g ∧
    heightProd g = 2^25 * 3^10 * 5^5 * 7^3 * 11^1 := by decide +kernel

def cartanE7 : Rows := [
    [2, 0, -1, 0, 0, 0, 0],
    [0, 2, 0, -1, 0, 0, 0],
    [-1, 0, 2, -1, 0, 0, 0],
    [0, -1, -1, 2, -1, 0, 0],
    [0, 0, 0, -1, 2, -1, 0],
    [0, 0, 0, 0, -1, 2, -1],
    [0, 0, 0, 0, 0, -1, 2]]
def positiveE7 : Rows := [
    [0, 0, 0, 0, 0, 0, 1],
    [0, 0, 0, 0, 0, 1, 0],
    [0, 0, 0, 0, 1, 0, 0],
    [0, 0, 0, 1, 0, 0, 0],
    [0, 0, 1, 0, 0, 0, 0],
    [0, 1, 0, 0, 0, 0, 0],
    [1, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 1, 1],
    [0, 0, 0, 0, 1, 1, 0],
    [0, 0, 0, 1, 1, 0, 0],
    [0, 0, 1, 1, 0, 0, 0],
    [0, 1, 0, 1, 0, 0, 0],
    [1, 0, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, 1, 1],
    [0, 0, 0, 1, 1, 1, 0],
    [0, 0, 1, 1, 1, 0, 0],
    [0, 1, 0, 1, 1, 0, 0],
    [0, 1, 1, 1, 0, 0, 0],
    [1, 0, 1, 1, 0, 0, 0],
    [0, 0, 0, 1, 1, 1, 1],
    [0, 0, 1, 1, 1, 1, 0],
    [0, 1, 0, 1, 1, 1, 0],
    [0, 1, 1, 1, 1, 0, 0],
    [1, 0, 1, 1, 1, 0, 0],
    [1, 1, 1, 1, 0, 0, 0],
    [0, 0, 1, 1, 1, 1, 1],
    [0, 1, 0, 1, 1, 1, 1],
    [0, 1, 1, 1, 1, 1, 0],
    [0, 1, 1, 2, 1, 0, 0],
    [1, 0, 1, 1, 1, 1, 0],
    [1, 1, 1, 1, 1, 0, 0],
    [0, 1, 1, 1, 1, 1, 1],
    [0, 1, 1, 2, 1, 1, 0],
    [1, 0, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 1, 0],
    [1, 1, 1, 2, 1, 0, 0],
    [0, 1, 1, 2, 1, 1, 1],
    [0, 1, 1, 2, 2, 1, 0],
    [1, 1, 1, 1, 1, 1, 1],
    [1, 1, 1, 2, 1, 1, 0],
    [1, 1, 2, 2, 1, 0, 0],
    [0, 1, 1, 2, 2, 1, 1],
    [1, 1, 1, 2, 1, 1, 1],
    [1, 1, 1, 2, 2, 1, 0],
    [1, 1, 2, 2, 1, 1, 0],
    [0, 1, 1, 2, 2, 2, 1],
    [1, 1, 1, 2, 2, 1, 1],
    [1, 1, 2, 2, 1, 1, 1],
    [1, 1, 2, 2, 2, 1, 0],
    [1, 1, 1, 2, 2, 2, 1],
    [1, 1, 2, 2, 2, 1, 1],
    [1, 1, 2, 3, 2, 1, 0],
    [1, 1, 2, 2, 2, 2, 1],
    [1, 1, 2, 3, 2, 1, 1],
    [1, 2, 2, 3, 2, 1, 0],
    [1, 1, 2, 3, 2, 2, 1],
    [1, 2, 2, 3, 2, 1, 1],
    [1, 1, 2, 3, 3, 2, 1],
    [1, 2, 2, 3, 2, 2, 1],
    [1, 2, 2, 3, 3, 2, 1],
    [1, 2, 2, 4, 3, 2, 1],
    [1, 2, 3, 4, 3, 2, 1],
    [2, 2, 3, 4, 3, 2, 1]]
theorem certifiedE7 : Certified cartanE7 positiveE7 := by decide +kernel

theorem rootsE7 (x : V) :
    Generated cartanE7 x ↔ x ∈ positiveE7 ∨ neg x ∈ positiveE7 :=
  generated_iff certifiedE7 x

theorem heightsE7 : HeightCheck ⟨.E,7⟩ cartanE7 positiveE7
    [2, 2, 3, 4, 3, 2, 1] [1, 1, 1, 1, 1, 1, 1] [2, 2, 3, 4, 3, 2, 1] := by decide +kernel

theorem tableE7 :
    let g : TypeId := ⟨.E,7⟩
    h g = 18 ∧ hv g = 18 ∧ degree g = 126 ∧ degree g = g.n * h g ∧
    heightProd g = 2^47 * 3^22 * 5^10 * 7^6 * 11^3 * 13^2 * 17^1 := by decide +kernel

def cartanE8 : Rows := [
    [2, 0, -1, 0, 0, 0, 0, 0],
    [0, 2, 0, -1, 0, 0, 0, 0],
    [-1, 0, 2, -1, 0, 0, 0, 0],
    [0, -1, -1, 2, -1, 0, 0, 0],
    [0, 0, 0, -1, 2, -1, 0, 0],
    [0, 0, 0, 0, -1, 2, -1, 0],
    [0, 0, 0, 0, 0, -1, 2, -1],
    [0, 0, 0, 0, 0, 0, -1, 2]]
def positiveE8 : Rows := [
    [0, 0, 0, 0, 0, 0, 0, 1],
    [0, 0, 0, 0, 0, 0, 1, 0],
    [0, 0, 0, 0, 0, 1, 0, 0],
    [0, 0, 0, 0, 1, 0, 0, 0],
    [0, 0, 0, 1, 0, 0, 0, 0],
    [0, 0, 1, 0, 0, 0, 0, 0],
    [0, 1, 0, 0, 0, 0, 0, 0],
    [1, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 1, 1],
    [0, 0, 0, 0, 0, 1, 1, 0],
    [0, 0, 0, 0, 1, 1, 0, 0],
    [0, 0, 0, 1, 1, 0, 0, 0],
    [0, 0, 1, 1, 0, 0, 0, 0],
    [0, 1, 0, 1, 0, 0, 0, 0],
    [1, 0, 1, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 1, 1, 1],
    [0, 0, 0, 0, 1, 1, 1, 0],
    [0, 0, 0, 1, 1, 1, 0, 0],
    [0, 0, 1, 1, 1, 0, 0, 0],
    [0, 1, 0, 1, 1, 0, 0, 0],
    [0, 1, 1, 1, 0, 0, 0, 0],
    [1, 0, 1, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, 1, 1, 1],
    [0, 0, 0, 1, 1, 1, 1, 0],
    [0, 0, 1, 1, 1, 1, 0, 0],
    [0, 1, 0, 1, 1, 1, 0, 0],
    [0, 1, 1, 1, 1, 0, 0, 0],
    [1, 0, 1, 1, 1, 0, 0, 0],
    [1, 1, 1, 1, 0, 0, 0, 0],
    [0, 0, 0, 1, 1, 1, 1, 1],
    [0, 0, 1, 1, 1, 1, 1, 0],
    [0, 1, 0, 1, 1, 1, 1, 0],
    [0, 1, 1, 1, 1, 1, 0, 0],
    [0, 1, 1, 2, 1, 0, 0, 0],
    [1, 0, 1, 1, 1, 1, 0, 0],
    [1, 1, 1, 1, 1, 0, 0, 0],
    [0, 0, 1, 1, 1, 1, 1, 1],
    [0, 1, 0, 1, 1, 1, 1, 1],
    [0, 1, 1, 1, 1, 1, 1, 0],
    [0, 1, 1, 2, 1, 1, 0, 0],
    [1, 0, 1, 1, 1, 1, 1, 0],
    [1, 1, 1, 1, 1, 1, 0, 0],
    [1, 1, 1, 2, 1, 0, 0, 0],
    [0, 1, 1, 1, 1, 1, 1, 1],
    [0, 1, 1, 2, 1, 1, 1, 0],
    [0, 1, 1, 2, 2, 1, 0, 0],
    [1, 0, 1, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 1, 1, 0],
    [1, 1, 1, 2, 1, 1, 0, 0],
    [1, 1, 2, 2, 1, 0, 0, 0],
    [0, 1, 1, 2, 1, 1, 1, 1],
    [0, 1, 1, 2, 2, 1, 1, 0],
    [1, 1, 1, 1, 1, 1, 1, 1],
    [1, 1, 1, 2, 1, 1, 1, 0],
    [1, 1, 1, 2, 2, 1, 0, 0],
    [1, 1, 2, 2, 1, 1, 0, 0],
    [0, 1, 1, 2, 2, 1, 1, 1],
    [0, 1, 1, 2, 2, 2, 1, 0],
    [1, 1, 1, 2, 1, 1, 1, 1],
    [1, 1, 1, 2, 2, 1, 1, 0],
    [1, 1, 2, 2, 1, 1, 1, 0],
    [1, 1, 2, 2, 2, 1, 0, 0],
    [0, 1, 1, 2, 2, 2, 1, 1],
    [1, 1, 1, 2, 2, 1, 1, 1],
    [1, 1, 1, 2, 2, 2, 1, 0],
    [1, 1, 2, 2, 1, 1, 1, 1],
    [1, 1, 2, 2, 2, 1, 1, 0],
    [1, 1, 2, 3, 2, 1, 0, 0],
    [0, 1, 1, 2, 2, 2, 2, 1],
    [1, 1, 1, 2, 2, 2, 1, 1],
    [1, 1, 2, 2, 2, 1, 1, 1],
    [1, 1, 2, 2, 2, 2, 1, 0],
    [1, 1, 2, 3, 2, 1, 1, 0],
    [1, 2, 2, 3, 2, 1, 0, 0],
    [1, 1, 1, 2, 2, 2, 2, 1],
    [1, 1, 2, 2, 2, 2, 1, 1],
    [1, 1, 2, 3, 2, 1, 1, 1],
    [1, 1, 2, 3, 2, 2, 1, 0],
    [1, 2, 2, 3, 2, 1, 1, 0],
    [1, 1, 2, 2, 2, 2, 2, 1],
    [1, 1, 2, 3, 2, 2, 1, 1],
    [1, 1, 2, 3, 3, 2, 1, 0],
    [1, 2, 2, 3, 2, 1, 1, 1],
    [1, 2, 2, 3, 2, 2, 1, 0],
    [1, 1, 2, 3, 2, 2, 2, 1],
    [1, 1, 2, 3, 3, 2, 1, 1],
    [1, 2, 2, 3, 2, 2, 1, 1],
    [1, 2, 2, 3, 3, 2, 1, 0],
    [1, 1, 2, 3, 3, 2, 2, 1],
    [1, 2, 2, 3, 2, 2, 2, 1],
    [1, 2, 2, 3, 3, 2, 1, 1],
    [1, 2, 2, 4, 3, 2, 1, 0],
    [1, 1, 2, 3, 3, 3, 2, 1],
    [1, 2, 2, 3, 3, 2, 2, 1],
    [1, 2, 2, 4, 3, 2, 1, 1],
    [1, 2, 3, 4, 3, 2, 1, 0],
    [1, 2, 2, 3, 3, 3, 2, 1],
    [1, 2, 2, 4, 3, 2, 2, 1],
    [1, 2, 3, 4, 3, 2, 1, 1],
    [2, 2, 3, 4, 3, 2, 1, 0],
    [1, 2, 2, 4, 3, 3, 2, 1],
    [1, 2, 3, 4, 3, 2, 2, 1],
    [2, 2, 3, 4, 3, 2, 1, 1],
    [1, 2, 2, 4, 4, 3, 2, 1],
    [1, 2, 3, 4, 3, 3, 2, 1],
    [2, 2, 3, 4, 3, 2, 2, 1],
    [1, 2, 3, 4, 4, 3, 2, 1],
    [2, 2, 3, 4, 3, 3, 2, 1],
    [1, 2, 3, 5, 4, 3, 2, 1],
    [2, 2, 3, 4, 4, 3, 2, 1],
    [1, 3, 3, 5, 4, 3, 2, 1],
    [2, 2, 3, 5, 4, 3, 2, 1],
    [2, 2, 4, 5, 4, 3, 2, 1],
    [2, 3, 3, 5, 4, 3, 2, 1],
    [2, 3, 4, 5, 4, 3, 2, 1],
    [2, 3, 4, 6, 4, 3, 2, 1],
    [2, 3, 4, 6, 5, 3, 2, 1],
    [2, 3, 4, 6, 5, 4, 2, 1],
    [2, 3, 4, 6, 5, 4, 3, 1],
    [2, 3, 4, 6, 5, 4, 3, 2]]
theorem certifiedE8 : Certified cartanE8 positiveE8 := by decide +kernel

theorem rootsE8 (x : V) :
    Generated cartanE8 x ↔ x ∈ positiveE8 ∨ neg x ∈ positiveE8 :=
  generated_iff certifiedE8 x

theorem heightsE8 : HeightCheck ⟨.E,8⟩ cartanE8 positiveE8
    [2, 3, 4, 6, 5, 4, 3, 2] [1, 1, 1, 1, 1, 1, 1, 1] [2, 3, 4, 6, 5, 4, 3, 2] := by decide +kernel

theorem tableE8 :
    let g : TypeId := ⟨.E,8⟩
    h g = 30 ∧ hv g = 30 ∧ degree g = 240 ∧ degree g = g.n * h g ∧
    heightProd g = 2^97 * 3^47 * 5^21 * 7^14 * 11^8 * 13^6 * 17^4 * 19^3 * 23^2 * 29^1 := by decide +kernel

end BilinearRankAndCoxeter.Coxeter.Roots

/- End Heights -/

/-! ## Packing -/

namespace BilinearRankAndCoxeter.Coxeter.Packing

/-! Coefficient extraction for a product of nonnegative linear forms.
    The formal expansion stores a full exponent vector and a multiplicity
    per term. The proof below permits evaluating two large integers instead
    of constructing that expansion. -/

abbrev Term := List Nat × Nat

def dot (xs ys : List Nat) : Nat := (List.zipWith (· * ·) xs ys).sum

def linear : List Nat → List Term
  | [] => []
  | x :: xs => (1 :: List.replicate xs.length 0, x) ::
      (linear xs).map (fun t => (0 :: t.1, t.2))

def mulTerm (t u : Term) : Term :=
  (List.zipWith (· + ·) t.1 u.1, t.2 * u.2)

def convolve (ts us : List Term) : List Term :=
  ts.flatMap fun t => us.map (mulTerm t)

def expand (n : Nat) : List (List Nat) → List Term
  | [] => [(List.replicate n 0, 1)]
  | r :: rs => convolve (linear r) (expand n rs)

def coeff (a : List Nat) (ts : List Term) : Nat :=
  (ts.map fun t => if t.1 = a then t.2 else 0).sum

def eval (w : List Nat) (b : Nat) (ts : List Term) : Nat :=
  (ts.map fun t => t.2 * b^(dot t.1 w)).sum

def pack (w : List Nat) (b : Nat) (rs : List (List Nat)) : Nat :=
  (rs.map fun r => dot r (w.map (b ^ ·))).prod

theorem dot_zero (n : Nat) (w : List Nat) : dot (List.replicate n 0) w = 0 := by
  induction n generalizing w with
  | zero => simp [dot]
  | succ n ih =>
    cases w with
    | nil => simp [dot]
    | cons x xs =>
      rw [List.replicate_succ, dot, List.zipWith_cons_cons, List.sum_cons, Nat.zero_mul,
        Nat.zero_add]
      exact ih xs

theorem dot_add (x y w : List Nat) (h : x.length = y.length) :
    dot (List.zipWith (· + ·) x y) w = dot x w + dot y w := by
  induction x generalizing y w with
  | nil =>
    cases y with
    | nil => simp [dot]
    | cons => simp at h
  | cons a x ih =>
    cases y with
    | nil => simp at h
    | cons b y =>
      cases w with
      | nil => simp [dot]
      | cons c w =>
        change (a + b) * c + dot (List.zipWith (· + ·) x y) w =
          (a * c + dot x w) + (b * c + dot y w)
        rw [ih y w (by simpa using h), Nat.add_mul]
        omega

theorem wt_add (x y : List Nat) (h : x.length = y.length) :
    wt (List.zipWith (· + ·) x y) = wt x + wt y := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => rfl
    | cons => simp at h
  | cons a x ih =>
    cases y with
    | nil => simp at h
    | cons b y =>
      rw [List.zipWith_cons_cons, wt_cons, wt_cons, wt_cons, ih y (by simpa using h)]
      omega

theorem linear_shape (r : List Nat) (t : Term) (ht : t ∈ linear r) :
    t.1.length = r.length ∧ wt t.1 = 1 := by
  induction r generalizing t with
  | nil => simp [linear] at ht
  | cons x xs ih =>
    rw [linear, List.mem_cons] at ht
    cases ht with
    | inl he => simp [he, wt_replicate]
    | inr hm =>
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm
      obtain ⟨hl, hw⟩ := ih u hu
      simp [hl, hw]

theorem expand_shape (rs : List (List Nat)) (n : Nat)
    (hrs : ∀ r ∈ rs, r.length = n) (t : Term) (ht : t ∈ expand n rs) :
    t.1.length = n ∧ wt t.1 = rs.length := by
  induction rs generalizing t with
  | nil =>
    rw [expand, List.mem_singleton] at ht
    simp [ht, wt_replicate]
  | cons r rs ih =>
    rw [expand, convolve, List.mem_flatMap] at ht
    obtain ⟨v, hv, hvu⟩ := ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hvu
    obtain ⟨hl, hw⟩ := ih (fun s hs => hrs s (List.mem_cons.mpr (.inr hs))) u hu
    obtain ⟨hl', hw'⟩ := linear_shape r v hv
    rw [hrs r (by simp)] at hl'
    change (List.zipWith (· + ·) v.1 u.1).length = n ∧
      wt (List.zipWith (· + ·) v.1 u.1) = _
    rw [List.length_zipWith, wt_add _ _ (hl'.trans hl.symm), hl, hl', hw, hw',
      List.length_cons]
    omega

theorem eval_linear (r w : List Nat) (b : Nat) (hr : r.length = w.length) :
    eval w b (linear r) = dot r (w.map (b ^ ·)) := by
  induction r generalizing w with
  | nil => simp [linear, eval, dot]
  | cons x xs ih =>
    cases w with
    | nil => simp at hr
    | cons y ys =>
      rw [linear, eval, List.map_cons, List.sum_cons, List.map_map]
      have hl := ih ys (by simpa using hr)
      change x * b ^ (1*y + dot (List.replicate xs.length 0) ys) +
        (List.map (fun t => t.2 * b^(0*y + dot t.1 ys)) (linear xs)).sum =
        x * b ^ y + dot xs (ys.map (b ^ ·))
      simp only [dot_zero, Nat.zero_mul, Nat.zero_add, Nat.one_mul, Nat.add_zero]
      rw [← hl]
      rfl

theorem eval_mul_term (t : Term) (us : List Term) (w : List Nat) (b : Nat)
    (hl : ∀ u ∈ us, t.1.length = u.1.length) :
    eval w b (us.map (mulTerm t)) = (t.2 * b^(dot t.1 w)) * eval w b us := by
  induction us with
  | nil => simp [eval]
  | cons u us ih =>
    rw [List.map_cons]
    change (t.2 * u.2) * b ^ dot (List.zipWith (· + ·) t.1 u.1) w +
      eval w b (us.map (mulTerm t)) =
      (t.2 * b ^ dot t.1 w) * (u.2 * b ^ dot u.1 w + eval w b us)
    rw [ih (fun v hv => hl v (List.mem_cons.mpr (.inr hv))),
      dot_add _ _ _ (hl u (by simp)), Nat.pow_add, Nat.mul_add]
    simp only [Nat.mul_assoc, Nat.mul_left_comm]

theorem eval_convolve (ts us : List Term) (w : List Nat) (b : Nat)
    (hl : ∀ t ∈ ts, ∀ u ∈ us, t.1.length = u.1.length) :
    eval w b (convolve ts us) = eval w b ts * eval w b us := by
  induction ts with
  | nil => simp [convolve, eval]
  | cons t ts ih =>
    rw [convolve, List.flatMap_cons, eval, List.map_append, List.sum_append]
    change eval w b (us.map (mulTerm t)) + eval w b (convolve ts us) =
      (t.2 * b ^ dot t.1 w + eval w b ts) * eval w b us
    rw [eval_mul_term _ _ _ _ (hl t (by simp)),
      ih (fun v hv => hl v (List.mem_cons.mpr (.inr hv))), Nat.add_mul]

theorem eval_expand (rs : List (List Nat)) (w : List Nat) (b n : Nat)
    (hw : w.length = n) (hrs : ∀ r ∈ rs, r.length = n) :
    eval w b (expand n rs) = pack w b rs := by
  induction rs with
  | nil => simp [eval, expand, pack, dot_zero]
  | cons r rs ih =>
    have hr := hrs r (by simp)
    have htail : ∀ s ∈ rs, s.length = n :=
      fun s hs => hrs s (List.mem_cons.mpr (.inr hs))
    rw [expand, eval_convolve, ih htail, eval_linear _ _ _ (hr.trans hw.symm)]
    · rfl
    · intro t ht u hu
      exact (linear_shape r t ht).1.trans (hr.trans (expand_shape rs n htail u hu).1.symm)

/-- Split the radix-b integer before and after the selected digit.
    At base 1 the evaluation bounds the mass of *all* terms, including
    any coincident monomials. This controls carries into and out of k. -/
theorem split_eval (w a : List Nat) (b k : Nat) (ts : List Term)
    (hb : 0 < b) (hx : ∀ t ∈ ts, dot t.1 w = k ↔ t.1 = a) :
    ∃ u v : Nat,
      eval w b ts = u + b^k * (coeff a ts + b*v) ∧
      u * b ≤ eval w 1 ts * b^k ∧ coeff a ts ≤ eval w 1 ts := by
  induction ts with
  | nil => exact ⟨0, 0, by simp [eval, coeff]⟩
  | cons t ts ih =>
    obtain ⟨u, v, he, hu, hc⟩ := ih (fun s hs => hx s (List.mem_cons.mpr (.inr hs)))
    have ht := hx t (by simp)
    change ∃ u' v', t.2 * b^dot t.1 w + eval w b ts =
        u' + b^k * ((if t.1 = a then t.2 else 0) + coeff a ts + b*v') ∧
      u' * b ≤ (t.2 * 1^dot t.1 w + eval w 1 ts) * b^k ∧
      (if t.1 = a then t.2 else 0) + coeff a ts ≤
        t.2 * 1^dot t.1 w + eval w 1 ts
    simp only [Nat.one_pow, Nat.mul_one, he]
    by_cases hk : dot t.1 w = k
    · rw [hk, ite_eq_left (ht.mp hk)]
      refine ⟨u, v, ?_, ?_, ?_⟩
      · rw [Nat.add_assoc t.2, Nat.mul_add (b^k) t.2, Nat.mul_comm (b^k) t.2]
        omega
      · rw [Nat.add_mul]
        omega
      · omega
    · rw [ite_eq_right (fun ht' => hk (ht.mpr ht')), Nat.zero_add]
      cases Nat.lt_or_gt_of_ne hk with
      | inl hl =>
        refine ⟨t.2 * b^(dot t.1 w) + u, v, (Nat.add_assoc _ _ _).symm, ?_, by omega⟩
        rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc t.2, ← Nat.pow_succ]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb hl)) hu
      | inr hg =>
        have hd : b^(k+1) ∣ t.2 * b^dot t.1 w :=
          Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow b hg) _
        obtain ⟨z, hz⟩ := hd
        refine ⟨u, z+v, ?_, ?_, by omega⟩
        · rw [hz, Nat.pow_succ, Nat.mul_assoc (b^k), Nat.mul_add b z,
            Nat.add_left_comm (coeff a ts) (b*z), Nat.mul_add (b^k) (b*z)]
          omega
        · rw [Nat.add_mul]
          omega

theorem coeff_digit (w a : List Nat) (b k : Nat) (ts : List Term)
    (hb : eval w 1 ts < b) (hx : ∀ t ∈ ts, dot t.1 w = k ↔ t.1 = a) :
    coeff a ts = (eval w b ts / b^k) % b := by
  have hpos : 0 < b := by omega
  obtain ⟨u, v, he, hu, hc⟩ := split_eval w a b k ts hpos hx
  have hpow : 0 < b^k := Nat.pow_pos hpos
  have hlo : u < b^k := by
    apply Nat.lt_of_mul_lt_mul_right (a := b)
    rw [Nat.mul_comm (b^k)]
    exact Nat.lt_of_le_of_lt hu (Nat.mul_lt_mul_of_pos_right hb hpow)
  rw [he, Nat.add_mul_div_left _ _ hpow, Nat.div_eq_of_lt hlo, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hc hb)]

theorem extract (rs : List (List Nat)) (w a : List Nat) (b n : Nat)
    (hw : w.length = n) (hrs : ∀ r ∈ rs, r.length = n)
    (hb : pack w 1 rs < b)
    (hx : ∀ x : List Nat, x.length = n → wt x = rs.length →
      dot x w = dot a w → x = a) :
    coeff a (expand n rs) = (pack w b rs / b^(dot a w)) % b := by
  rw [← eval_expand rs w b n hw hrs]
  apply coeff_digit
  · rw [eval_expand _ _ _ _ hw hrs]
    exact hb
  · intro t ht
    obtain ⟨hl, hd⟩ := expand_shape rs n hrs t ht
    exact ⟨hx t.1 hl hd, fun he => by rw [he]⟩

theorem pack_append (w : List Nat) (b : Nat) (rs ss : List (List Nat)) :
    pack w b (rs ++ ss) = pack w b rs * pack w b ss := by
  rw [pack, List.map_append, List.prod_append]
  rfl

theorem extract_square (rs : List (List Nat)) (w a : List Nat) (b n : Nat)
    (hw : w.length = n) (hrs : ∀ r ∈ rs, r.length = n)
    (hb : pack w 1 rs ^ 2 < b)
    (hx : ∀ x : List Nat, x.length = n → wt x = rs.length + rs.length →
      dot x w = dot a w → x = a) :
    coeff a (expand n (rs ++ rs)) = (pack w b rs ^ 2 / b^(dot a w)) % b := by
  have d : ∀ r ∈ rs ++ rs, r.length = n := by
    intro r hr
    rw [List.mem_append] at hr
    exact hrs r (hr.elim id id)
  rw [extract _ _ _ b _ hw d, pack_append, Nat.pow_two]
  · rw [pack_append, ← Nat.pow_two]
    exact hb
  · rw [List.length_append]
    exact hx

end BilinearRankAndCoxeter.Coxeter.Packing

/- End Packing -/

/-! ## Small -/

namespace BilinearRankAndCoxeter.Coxeter

/-! The two exceptional Cartan matrices of determinant one, in fundamental
    coweight coordinates. Rows are the positive roots in simple coordinates,
    sorted by height and then lexicographically as in the source verifier. -/

def rootsG : List (List Nat) :=
  [[0,1],[1,0],[1,1],[2,1],[3,1],[3,2]]

def rootsF : List (List Nat) :=
  [[0,0,0,1],[0,0,1,0],[0,1,0,0],[1,0,0,0],
   [0,0,1,1],[0,1,1,0],[1,1,0,0],[0,1,1,1],
   [0,1,2,0],[1,1,1,0],[0,1,2,1],[1,1,1,1],
   [1,1,2,0],[0,1,2,2],[1,1,2,1],[1,2,2,0],
   [1,1,2,2],[1,2,2,1],[1,2,2,2],[1,2,3,1],
   [1,2,3,2],[1,2,4,2],[1,3,4,2],[2,3,4,2]]

def smallRoots (g : TypeId) : List (List Nat) :=
  match g.fam with
  | .G => rootsG
  | .F => rootsF
  | _ => []

/-- Ordinary integer coefficient of the squared product, defined by
    convolution. In particular the definition contains no packed digits. -/
def smallCoeff (g : TypeId) (a : List Nat) : Int :=
  (Packing.coeff a (Packing.expand g.n (smallRoots g ++ smallRoots g)) : Int)

theorem small_height_G :
    (rootsG.map wt).prod = heightProd ⟨.G,2⟩ ∧
    rootsG.length * 2 = degree ⟨.G,2⟩ := by decide

theorem small_height_F :
    (rootsF.map wt).prod = heightProd ⟨.F,4⟩ ∧
    rootsF.length * 2 = degree ⟨.F,4⟩ := by decide

theorem small_entry_packed (g : TypeId) (w a : List Nat) (b : Nat)
    (hw : w.length = g.n) (hrs : ∀ r ∈ smallRoots g, r.length = g.n)
    (hb : Packing.pack w 1 (smallRoots g) ^ 2 < b)
    (hx : ∀ x : List Nat, x.length = g.n →
      wt x = (smallRoots g).length + (smallRoots g).length →
      Packing.dot x w = Packing.dot a w → x = a) :
    entry (smallCoeff g) a =
      ((Packing.pack w b (smallRoots g) ^ 2 / b^(Packing.dot a w)) % b) * afac a := by
  rw [entry, smallCoeff, Int.natAbs_natCast,
    Packing.extract_square _ _ _ _ _ hw hrs hb hx]

theorem small_entry_G (i j : Nat) (hw : i+j=12) :
    entry (smallCoeff ⟨.G,2⟩) [i,j] =
      ((Packing.pack [1,0] (2^16) rootsG ^ 2 / (2^16)^(Packing.dot [i,j] [1,0])) %
        (2^16)) * afac [i,j] := by
  apply small_entry_packed ⟨.G,2⟩ [1,0] [i,j] (2^16) rfl (by decide) (by decide +kernel)
  intro x hl hd hx
  change x.length = 2 at hl
  change wt x = 12 at hd
  match x with
  | [a,b] =>
    simp [Packing.dot] at hd hx
    simp
    omega
  | [] | [_] | _ :: _ :: _ :: _ => simp at hl

/-- Radix 49 is larger than the total degree. Three digits determine
    the fourth exponent as the difference from 48. -/
theorem small_entry_F (i j k l : Nat) (hw : i+j+k+l=48) :
    entry (smallCoeff ⟨.F,4⟩) [i,j,k,l] =
      ((Packing.pack [1,49,2401,0] (2^90) rootsF ^ 2 /
        (2^90)^(Packing.dot [i,j,k,l] [1,49,2401,0])) % (2^90)) * afac [i,j,k,l] := by
  apply small_entry_packed ⟨.F,4⟩ [1,49,2401,0] [i,j,k,l] (2^90) rfl
    (by decide) (by decide +kernel)
  intro x hl hd hx
  change x.length = 4 at hl
  change wt x = 48 at hd
  match x with
  | [a,b,c,d] =>
    simp [Packing.dot] at hd hx
    have : c = k := by omega
    simp
    omega
  | [] | [_] | [_,_] | [_,_,_] | _ :: _ :: _ :: _ :: _ :: _ => simp at hl

theorem small_g1 : entry (smallCoeff ⟨.G,2⟩) [6,6] = 1566604800 := by
  rw [small_entry_G 6 6 rfl]
  decide +kernel

theorem small_g2 : entry (smallCoeff ⟨.G,2⟩) [5,7] = 834624000 := by
  rw [small_entry_G 5 7 rfl]
  decide +kernel

theorem small_f1 : entry (smallCoeff ⟨.F,4⟩) [12,12,12,12] =
    5844681556700408542607126251261170960572897820672000000000 := by
  rw [small_entry_F 12 12 12 12 rfl]
  decide +kernel

theorem small_f2 : entry (smallCoeff ⟨.F,4⟩) [11,11,11,15] =
    1893768145521848540994593058558481182524732080128000000000 := by
  rw [small_entry_F 11 11 11 15 rfl]
  decide +kernel

end BilinearRankAndCoxeter.Coxeter

/- End Small -/

/-! ## Frame -/

/-!
## Integral change of frame

In coordinates the polar tensor of a degree-m form has the value a! cₐ
on any ordered word of basis vectors with histogram a. Expand every
other vector in the ambient basis, one slot at a time. This construction
uses no division and allows arbitrary integer coordinates in every slot.
-/
namespace BilinearRankAndCoxeter.Coxeter.Frame

abbrev Vec (n : Nat) := Fin n → Int
abbrev Hist (n : Nat) := Fin n → Nat
abbrev Coeff := List Nat → Int

variable {n : Nat}

def bump (a : Hist n) (i j : Fin n) := a j + if i = j then 1 else 0
def axis (d : Nat) (i : Fin n) : Vec n := fun j => if i = j then d else 0
def emptyHist (n : Nat) : Hist n := fun _ => 0

def total {α : Type} (l : List α) (f : α → Int) : Int := sumI (l.map f)

def polarAt (c : Coeff) (a : Hist n) : List (Vec n) → Int
  | [] => c (List.ofFn a) * (afac (List.ofFn a) : Int)
  | x :: xs =>
    total (List.finRange n) fun i => x i * polarAt c (bump a i) xs

def polar (c : Coeff) (w : List (Vec n)) := polarAt c (emptyHist n) w

def Common (g : TypeId) (c : Coeff) (S : Vec g.n → Prop) (d : Nat) :=
  ∀ w : List (Vec g.n), w.length = degree g → (∀ x ∈ w, S x) →
    d ∣ (polar c w).natAbs

theorem total_add {α : Type} (l : List α) (f h : α → Int) :
    total l (fun i => f i + h i) = total l f + total l h := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    change f x + h x + total xs (fun i => f i + h i) =
      f x + total xs f + (h x + total xs h)
    rw [ih]
    omega

theorem total_mul {α : Type} (l : List α) (d : Int) (f : α → Int) :
    total l (fun i => d * f i) = d * total l f := by
  induction l with
  | nil => exact (Int.mul_zero d).symm
  | cons x xs ih =>
    change d * f x + total xs (fun i => d * f i) = d * (f x + total xs f)
    rw [ih, Int.mul_add]

theorem total_dvd {α : Type} (l : List α) (d : Int) (f : α → Int)
    (hd : ∀ x ∈ l, d ∣ f x) : d ∣ total l f := by
  induction l with
  | nil => exact Int.dvd_zero d
  | cons x xs ih =>
    exact Int.dvd_add (hd x (by simp)) (ih fun i hi => hd i (List.mem_cons.mpr (.inr hi)))

theorem total_exchange {α β : Type} (l : List α) (m : List β) (f : α → β → Int) :
    total l (fun i => total m (f i)) = total m (fun j => total l (fun i => f i j)) := by
  induction l with
  | nil => exact (sumI_zero m (fun _ => 0) (by simp)).symm
  | cons x xs ih =>
    change total m (f x) + total xs (fun i => total m (f i)) =
      total m (fun j => f x j + total xs (fun i => f i j))
    rw [total_add, ih]

theorem bump_comm (a : Hist n) (i j : Fin n) : bump (bump a i) j = bump (bump a j) i := by
  funext k
  exact Nat.add_right_comm _ _ _

/-- Invariance under all permutations of the ordered slots. -/
theorem polarAt_perm (c : Coeff) (a : Hist n) {u v : List (Vec n)} (h : u.Perm v) :
    polarAt c a u = polarAt c a v := by
  induction h generalizing a with
  | nil => rfl
  | cons x _ ih =>
    rw [polarAt, polarAt]
    simp only [ih]
  | trans _ _ ih₁ ih₂ => exact (ih₁ a).trans (ih₂ a)
  | swap x y l =>
    simp only [polarAt, ← total_mul]
    rw [total_exchange]
    apply congrArg (total _)
    funext i
    apply congrArg (total _)
    funext j
    rw [bump_comm, Int.mul_left_comm]

theorem polar_perm (c : Coeff) {u v : List (Vec n)} (h : u.Perm v) :
    polar c u = polar c v := polarAt_perm c _ h

theorem polarAt_add (c : Coeff) (a : Hist n) (x y : Vec n) (w : List (Vec n)) :
    polarAt c a ((fun i => x i + y i) :: w) =
    polarAt c a (x :: w) + polarAt c a (y :: w) := by
  simp only [polarAt, Int.add_mul, total_add]

theorem polarAt_mul (c : Coeff) (a : Hist n) (k : Int) (x : Vec n) (w : List (Vec n)) :
    polarAt c a ((fun i => k * x i) :: w) = k * polarAt c a (x :: w) := by
  simp only [polarAt, Int.mul_assoc, total_mul]

theorem wt_bump (a : Hist n) (i : Fin n) :
    wt (List.ofFn (bump a i)) = wt (List.ofFn a) + 1 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, wt_cons, wt_cons]
    cases i using Fin.cases with
    | zero =>
      have ht : (fun j : Fin n => bump a 0 j.succ) = fun j => a j.succ := by
        funext j
        simp [bump, Ne.symm (Fin.succ_ne_zero j)]
      rw [ht]
      simp only [bump, ite_true]
      omega
    | succ i =>
      have ht : (fun j : Fin n => bump a i.succ j.succ) =
          bump (fun j => a j.succ) i := by
        funext j
        simp [bump]
      rw [ht, ih]
      simp [bump, Nat.add_assoc, Fin.succ_ne_zero]

theorem wt_empty (n : Nat) : wt (List.ofFn (emptyHist n)) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, wt_cons]
    exact (Nat.zero_add _).trans ih

theorem nat_dvd_abs (d : Nat) (x : Int) : d ∣ x.natAbs ↔ (d : Int) ∣ x :=
  Int.natAbs_dvd_natAbs (a := (d : Int)) (b := x)

theorem mixed_dvd_polarAt (g : TypeId) (c : Coeff) (a : Hist g.n) (w : List (Vec g.n))
    (hw : wt (List.ofFn a) + w.length = degree g) :
    (mixed g c : Int) ∣ polarAt c a w := by
  induction w generalizing a with
  | nil =>
    rw [polarAt, ← nat_dvd_abs, Int.natAbs_mul, Int.natAbs_natCast]
    exact mixed_dvd_entry g c _ List.length_ofFn hw
  | cons x xs ih =>
    rw [polarAt]
    apply total_dvd
    intro i _
    apply Int.dvd_mul_of_dvd_right
    apply ih
    rw [wt_bump]
    rw [List.length_cons] at hw
    omega

theorem mixed_dvd_polar (g : TypeId) (c : Coeff) (w : List (Vec g.n))
    (hw : w.length = degree g) : mixed g c ∣ (polar c w).natAbs := by
  rw [polar, nat_dvd_abs]
  apply mixed_dvd_polarAt
  rw [wt_empty, Nat.zero_add, hw]

theorem height_forced_frame (g : TypeId) (hg : Valid g) (c : Coeff)
    (w : List (Vec g.n)) (hw : w.length = degree g) : fac (h g) ∣ (polar c w).natAbs :=
  Nat.dvd_trans (height_forced g hg c) (mixed_dvd_polar g c w hw)

def word (a : Hist n) : List (Fin n) :=
  (List.finRange n).flatMap fun i => List.replicate (a i) i

theorem count_aux (a : Hist n) (i : Fin n) (l : List (Fin n)) :
    (l.flatMap fun j => List.replicate (a j) j).count i = l.count i * a i := by
  induction l with
  | nil => simp
  | cons j js ih =>
    rw [List.flatMap_cons, List.count_append, ih, List.count_replicate, List.count_cons]
    by_cases he : j = i
    · subst j
      simp [Nat.add_mul, Nat.add_comm]
    · simp [he]

theorem count_word (a : Hist n) (i : Fin n) : (word a).count i = a i := by
  have hl := List.nodup_iff_count.mp (List.nodup_finRange n) i
  have hp := List.count_pos_iff.mpr (List.mem_finRange i)
  rw [word, count_aux, show (List.finRange n).count i = 1 by omega, Nat.one_mul]

theorem folded_count (a : Hist n) (l : List (Fin n)) (i : Fin n) :
    l.foldl bump a i = a i + l.count i := by
  induction l generalizing a with
  | nil => simp
  | cons j js ih =>
    rw [List.foldl_cons, ih, List.count_cons, bump]
    simp only [beq_iff_eq]
    omega

theorem folded_word (a : Hist n) : (word a).foldl bump (emptyHist n) = a := by
  funext i
  rw [folded_count, count_word]
  exact Nat.zero_add _

theorem wt_folded (a : Hist n) (l : List (Fin n)) :
    wt (List.ofFn (l.foldl bump a)) = wt (List.ofFn a) + l.length := by
  induction l generalizing a with
  | nil => rfl
  | cons j js ih =>
    rw [List.foldl_cons, ih, wt_bump, List.length_cons]
    omega

theorem word_length (a : Hist n) : (word a).length = wt (List.ofFn a) := by
  have hw := wt_folded (emptyHist n) (word a)
  rw [folded_word, wt_empty, Nat.zero_add] at hw
  exact hw.symm

theorem polar_axis (c : Coeff) (a : Hist n) (d : Nat) (i : Fin n) (w : List (Vec n)) :
    polarAt c a (axis d i :: w) = (d : Int) * polarAt c (bump a i) w := by
  rw [polarAt, total, sumI_single _ _ i (List.nodup_finRange n) (List.mem_finRange i)]
  · simp [axis]
  · intro j _ hne
    simp [axis, Ne.symm hne]

theorem polar_axes (c : Coeff) (a : Hist n) (d : Nat) (l : List (Fin n)) :
    polarAt c a (l.map (axis d)) =
      (d : Int)^l.length * polarAt c (l.foldl bump a) [] := by
  induction l generalizing a with
  | nil => rw [List.length_nil, Int.pow_zero, Int.one_mul]; rfl
  | cons j js ih =>
    rw [List.map_cons, polar_axis, ih, List.foldl_cons, List.length_cons, Int.pow_succ',
      Int.mul_assoc]

theorem polar_word (c : Coeff) (a : Hist n) (d : Nat) :
    (polar c ((word a).map (axis d))).natAbs =
      d^(wt (List.ofFn a)) * entry c (List.ofFn a) := by
  rw [polar, polar_axes, folded_word, word_length, polarAt, Int.natAbs_mul,
    Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast]
  rfl

theorem hist_exists (a : List Nat) (hl : a.length = n) : ∃ b : Hist n, List.ofFn b = a := by
  subst n
  exact ⟨fun i => a[i.val], List.ofFn_getElem⟩

theorem common_axes (g : TypeId) (c : Coeff) (S : Vec g.n → Prop) (d m : Nat)
    (hs : ∀ i : Fin g.n, S (axis d i)) (hm : Common g c S m) (a : List Nat)
    (hl : a.length = g.n) (hw : wt a = degree g) : m ∣ d^(degree g) * entry c a := by
  obtain ⟨v, rfl⟩ := hist_exists a hl
  have ht : ((word v).map (axis d)).length = degree g := by
    rw [List.length_map, word_length, hw]
  have hv := hm _ ht (by
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact hs i)
  rw [polar_word, hw] at hv
  exact hv

theorem common_iff_mixed (g : TypeId) (c : Coeff) (d : Nat) :
    Common g c (fun _ => True) d ↔ d ∣ mixed g c := by
  constructor
  · intro hc
    apply (dvd_mixed_iff g c d).mpr
    intro a ha
    obtain ⟨hl, hw⟩ := (mem_comps _ _ _).mp ha
    have ht := common_axes g c _ 1 d (fun _ => trivial) hc a hl hw
    rwa [Nat.one_pow, Nat.one_mul] at ht
  · intro hd w hw _
    exact Nat.dvd_trans hd (mixed_dvd_polar g c w hw)

theorem good_prime (g : TypeId) (c : Coeff) (S : Vec g.n → Prop) (d : Nat)
    (hs : ∀ i : Fin g.n, S (axis d i)) {q : Nat} (hp : Prime q) (hq : ¬ q ∣ d) :
    Common g c S q ↔ q ∣ mixed g c := by
  constructor
  · intro hc
    apply (dvd_mixed_iff g c q).mpr
    intro a ha
    obtain ⟨hl, hw⟩ := (mem_comps _ _ _).mp ha
    have ht := common_axes g c S d q hs hc a hl hw
    exact (hp.2 _ _ ht).elim (fun hh => False.elim (hq (prime_dvd_pow hp _ _ hh))) id
  · intro hd w hw _
    exact Nat.dvd_trans hd (mixed_dvd_polar g c w hw)

/-! A finite gcd for a finitely generated integral lattice. The number of
    generators need not equal the dimension, and the frame may be singular. -/

variable {r : Nat}

def combine (F : Fin r → Vec n) (a : Vec r) : Vec n :=
  fun j => total (List.finRange r) fun i => a i * F i j

def Span (F : Fin r → Vec n) (x : Vec n) : Prop := ∃ a, combine F a = x

def tuples (F : Fin r → Vec n) : Nat → List (List (Vec n))
  | 0 => [[]]
  | k+1 => (List.finRange r).flatMap fun i => (tuples F k).map (List.cons (F i))

def frameGcd (g : TypeId) (c : Coeff) (F : Fin r → Vec g.n) : Nat :=
  gcds ((tuples F (degree g)).map fun w => (polar c w).natAbs)

theorem generator_span (F : Fin r → Vec n) (i : Fin r) : Span F (F i) := by
  refine ⟨axis 1 i, ?_⟩
  funext j
  rw [combine, total, sumI_single _ _ i (List.nodup_finRange r) (List.mem_finRange i)]
  · simp [axis]
  · intro k _ hne
    simp [axis, Ne.symm hne]

theorem polar_combine (c : Coeff) (F : Fin r → Vec n) (a : Vec r) (w : List (Vec n)) :
    polar c (combine F a :: w) =
      total (List.finRange r) (fun i => a i * polar c (F i :: w)) := by
  simp only [polar, polarAt, combine]
  have hm {α : Type} (l : List α) (h : α → Int) (k : Int) :
      total l h * k = total l (fun i => h i * k) := by
    rw [Int.mul_comm, ← total_mul]
    simp only [Int.mul_comm]
  simp only [hm]
  rw [total_exchange]
  simp only [Int.mul_assoc, total_mul]

theorem mem_tuples (F : Fin r → Vec n) (k : Nat) (w : List (Vec n)) :
    w ∈ tuples F k ↔ w.length = k ∧ ∀ x ∈ w, ∃ i, F i = x := by
  induction k generalizing w with
  | zero =>
    cases w <;> simp [tuples]
  | succ k ih =>
    rw [tuples, List.mem_flatMap]
    constructor
    · intro hw
      obtain ⟨i, _, hi⟩ := hw
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hi
      obtain ⟨hl, ht⟩ := (ih u).mp hu
      refine ⟨by simp [hl], ?_⟩
      intro x hx
      cases List.mem_cons.mp hx with
      | inl he => exact ⟨i, he.symm⟩
      | inr he => exact ht x he
    · intro hw
      cases w with
      | nil => simp at hw
      | cons x xs =>
        obtain ⟨i, rfl⟩ := hw.2 x (by simp)
        exact ⟨i, List.mem_finRange i, List.mem_map.mpr
          ⟨xs, (ih xs).mpr ⟨by simpa using hw.1,
            fun y hy => hw.2 y (List.mem_cons.mpr (.inr hy))⟩, rfl⟩⟩

theorem frameGcd_dvd_prefix (g : TypeId) (c : Coeff) (F : Fin r → Vec g.n)
    (u v : List (Vec g.n)) (hu : ∀ x ∈ u, Span F x)
    (hv : ∀ x ∈ v, ∃ i, F i = x) (hl : u.length + v.length = degree g) :
    (frameGcd g c F : Int) ∣ polar c (u ++ v) := by
  induction u generalizing v with
  | nil =>
    rw [List.nil_append, ← nat_dvd_abs]
    have hv' := (mem_tuples F (degree g) v).mpr ⟨by simpa using hl, hv⟩
    exact (dvd_gcds_iff _ _).mp (Nat.dvd_refl (frameGcd g c F)) _
      (List.mem_map.mpr ⟨v, hv', rfl⟩)
  | cons x xs ih =>
    obtain ⟨a, rfl⟩ := hu x (by simp)
    rw [List.cons_append, polar_combine]
    apply total_dvd
    intro i _
    apply Int.dvd_mul_of_dvd_right
    rw [← polar_perm c (List.perm_middle (l₁ := xs) (l₂ := v) (a := F i))]
    apply ih _ (fun y hy => hu y (List.mem_cons.mpr (.inr hy)))
    · intro y hy
      cases List.mem_cons.mp hy with
      | inl he => exact ⟨i, he.symm⟩
      | inr he => exact hv _ he
    · rw [List.length_cons] at hl ⊢
      omega

theorem frameGcd_common (g : TypeId) (c : Coeff) (F : Fin r → Vec g.n) :
    Common g c (Span F) (frameGcd g c F) := by
  intro w hw hh
  have hd := frameGcd_dvd_prefix g c F w [] hh (by simp) hw
  rw [List.append_nil] at hd
  exact (nat_dvd_abs _ _).mpr hd

theorem frameGcd_iff (g : TypeId) (c : Coeff) (F : Fin r → Vec g.n) (d : Nat) :
    d ∣ frameGcd g c F ↔ Common g c (Span F) d := by
  constructor
  · intro hd w hw hh
    exact Nat.dvd_trans hd (frameGcd_common g c F _ hw hh)
  · intro hc
    rw [frameGcd, dvd_gcds_iff]
    intro z hz
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
    obtain ⟨hl, hh⟩ := (mem_tuples _ _ _).mp hw
    apply hc w hl
    intro x hx
    obtain ⟨i, rfl⟩ := hh x hx
    exact generator_span F i

theorem mixed_dvd_frameGcd (g : TypeId) (c : Coeff) (F : Fin r → Vec g.n) :
    mixed g c ∣ frameGcd g c F :=
  (frameGcd_iff _ _ _ _).mpr fun w hw _ => mixed_dvd_polar g c w hw

theorem frameGcd_good_prime (g : TypeId) (c : Coeff) (F : Fin r → Vec g.n) (d : Nat)
    (hs : ∀ i : Fin g.n, Span F (axis d i)) {q : Nat} (hp : Prime q) (hq : ¬ q ∣ d) :
    q ∣ frameGcd g c F ↔ q ∣ mixed g c :=
  (frameGcd_iff _ _ _ _).trans (good_prime g c _ d hs hp hq)

theorem frameGcd_eq (g : TypeId) (c : Coeff) (F : Fin r → Vec g.n)
    (hs : ∀ i : Fin g.n, Span F (axis 1 i)) : frameGcd g c F = mixed g c := by
  apply Nat.dvd_antisymm _ (mixed_dvd_frameGcd g c F)
  apply (dvd_mixed_iff _ _ _).mpr
  intro a ha
  obtain ⟨hl, hw⟩ := (mem_comps _ _ _).mp ha
  have ht := common_axes g c _ 1 _ hs (frameGcd_common g c F) a hl hw
  rwa [Nat.one_pow, Nat.one_mul] at ht

end BilinearRankAndCoxeter.Coxeter.Frame

/- End Frame -/

/-! ## Lattice -/

/-!
## Classical coroot lattices and the two unimodular exceptional frames

Use the sum-congruence model in §3.1 and the standard coordinates of
the fundamental coweights in G₂, F₄. The gcd in this file uses the full
set of lattice tuples, via its finite generator description.
-/
namespace BilinearRankAndCoxeter.Coxeter.Frame

variable {n : Nat}

def coordSum (v : Vec n) := total (List.finRange n) v

theorem sum_axis (d : Nat) (i : Fin n) : coordSum (axis d i) = d := by
  rw [coordSum, total, sumI_single _ _ i (List.nodup_finRange _) (List.mem_finRange i)]
  · simp [axis]
  · intro j _ hne
    simp [axis, Ne.symm hne]

theorem sum_kronecker (a : Vec n) (j : Fin n) :
    total (List.finRange n) (fun i => a i * axis 1 i j) = a j := by
  rw [total, sumI_single _ _ j (List.nodup_finRange _) (List.mem_finRange j)]
  · simp [axis]
  · intro i _ hne
    simp [axis, hne]

theorem total_mul_right {α : Type} (l : List α) (f : α → Int) (d : Int) :
    total l (fun i => f i * d) = total l f * d := by
  rw [Int.mul_comm, ← total_mul]
  simp only [Int.mul_comm]

theorem total_sub {α : Type} (l : List α) (f h : α → Int) :
    total l (fun i => f i - h i) = total l f - total l h := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    change f x - h x + total xs (fun i => f i - h i) =
      f x + total xs f - (h x + total xs h)
    rw [ih]
    omega

theorem total_fin_succ (f : Fin (n+1) → Int) :
    total (List.finRange (n+1)) f = f 0 + total (List.finRange n) (fun i => f i.succ) := by
  rw [List.finRange_succ, total, List.map_cons, List.map_map]
  rfl

/-- Generators d eₖ and eᵢ−eₖ. Keeping i=k adds a harmless zero generator. -/
def congruenceFrame (d : Nat) (k : Fin n) : Fin (n+1) → Vec n :=
  Fin.cases (axis d k) fun i j => axis 1 i j - axis 1 k j

theorem congruence_formula (d : Nat) (k : Fin n) (a : Vec (n+1)) (j : Fin n) :
    combine (congruenceFrame d k) a j =
      a 0 * axis d k j + (a j.succ - coordSum (fun i => a i.succ) * axis 1 k j) := by
  rw [combine, total_fin_succ]
  simp only [congruenceFrame, Fin.cases_zero, Fin.cases_succ, Int.mul_sub]
  rw [total_sub, sum_kronecker, total_mul_right]
  rfl

theorem congruence_span (d : Nat) (k : Fin n) (x : Vec n) :
    Span (congruenceFrame d k) x ↔ (d : Int) ∣ coordSum x := by
  constructor
  · intro hs
    obtain ⟨a, rfl⟩ := hs
    let z : Vec n := fun i => a i.succ
    have he : combine (congruenceFrame d k) a =
        fun j => a 0 * axis d k j + (z j - coordSum z * axis 1 k j) :=
      funext (congruence_formula d k a)
    rw [he, coordSum, total_add, total_sub, total_mul, total_mul]
    change (d : Int) ∣ a 0 * coordSum (axis d k) +
      (coordSum z - coordSum z * coordSum (axis 1 k))
    rw [sum_axis, sum_axis, Int.natCast_one, Int.mul_one, Int.sub_self, Int.add_zero]
    exact Int.dvd_mul_left _ _
  · intro hd
    obtain ⟨z, hz⟩ := hd
    refine ⟨Fin.cases z x, ?_⟩
    funext j
    rw [congruence_formula]
    simp only [Fin.cases_zero, Fin.cases_succ]
    rw [hz, Int.mul_comm (d : Int) z]
    by_cases he : k = j
    · simp [axis, he]
      omega
    · simp [axis, he]

def ambientCoeff (g : TypeId) (a : List Nat) : Int :=
  (((K g)^2 : Nat) : Int) * determinantCoeff g a

def classicalLattice (g : TypeId) (x : Vec g.n) : Prop :=
  (scale g : Int) ∣ coordSum x

def classicalGcd (g : TypeId) (hg : Valid g) : Nat :=
  frameGcd g (ambientCoeff g) (congruenceFrame (scale g) ⟨0, valid_rank g hg⟩)

theorem classicalGcd_iff (g : TypeId) (hg : Valid g) (d : Nat) :
    d ∣ classicalGcd g hg ↔ Common g (ambientCoeff g) (classicalLattice g) d := by
  rw [classicalGcd, frameGcd_iff]
  have he : Span (congruenceFrame (scale g) ⟨0, valid_rank g hg⟩) = classicalLattice g :=
    funext fun x => propext (congruence_span _ _ x)
  rw [he]

theorem classical_axes (g : TypeId) (i : Fin g.n) :
    classicalLattice g (axis (scale g) i) := by
  rw [classicalLattice, sum_axis]
  exact Int.dvd_refl _

theorem scale_entry (g : TypeId) (a : List Nat) :
    entry (scaledCoeff g) a = scale g ^ wt a * entry (ambientCoeff g) a := by
  simp only [entry, scaledCoeff, ambientCoeff, Int.natAbs_mul, Int.natAbs_natCast]
  simp only [Nat.mul_assoc, Nat.mul_left_comm]

theorem classicalGcd_dvd_scaled (g : TypeId) (hg : Valid g) :
    classicalGcd g hg ∣ mixed g (scaledCoeff g) := by
  rw [dvd_mixed_iff]
  intro a ha
  obtain ⟨hl, hw⟩ := (mem_comps _ _ _).mp ha
  rw [scale_entry, hw]
  exact common_axes g _ _ _ _ (classical_axes g) ((classicalGcd_iff g hg _).mp
    (Nat.dvd_refl _)) _ hl hw

theorem classical_lattice_support (g : TypeId) (hg : Valid g) (hc : Classical g)
    {q : Nat} (hp : Prime q) : q ∣ classicalGcd g hg ↔ q ≤ h g := by
  constructor
  · intro hd
    exact (scaled_support g hg hc hp).mp (Nat.dvd_trans hd (classicalGcd_dvd_scaled g hg))
  · intro hl
    apply (classicalGcd_iff _ _ _).mpr
    intro w hw _
    exact Nat.dvd_trans ((prime_fac_iff hp _).mpr hl) (height_forced_frame g hg _ w hw)

theorem classical_common_support (g : TypeId) (hg : Valid g) (hc : Classical g)
    {q : Nat} (hp : Prime q) :
    Common g (ambientCoeff g) (classicalLattice g) q ↔ q ≤ h g :=
  (classicalGcd_iff g hg q).symm.trans (classical_lattice_support g hg hc hp)

/-- The all-slot polar magnitude at h copies of each scaled axis. -/
theorem classical_balanced (g : TypeId) (hc : Classical g) :
    let w := (word (fun _ : Fin g.n => h g)).map (axis (scale g))
    w.length = degree g ∧ (∀ x ∈ w, classicalLattice g x) ∧
      (polar (ambientCoeff g) w).natAbs = balancedNat g := by
  have hrep : List.ofFn (fun _ : Fin g.n => h g) = List.replicate g.n (h g) := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    rw [List.getElem_ofFn, List.getElem_replicate]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.length_map, word_length, hrep, wt_replicate]
    rfl
  · intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact classical_axes g i
  · rw [polar_word, hrep, ← scale_entry, balanced_entry g hc]

/-- In fundamental coweight coordinates the simple coroots are exactly
    the rows of the Cartan matrix. -/
def rows (n : Nat) (A : Roots.Rows) : Fin n → Vec n :=
  fun i j => ((A[i.val]?).getD [])[j.val]?.getD 0

def inverseG : Roots.Rows := [[2,3],[1,2]]
def inverseF : Roots.Rows := [[2,3,2,1],[3,6,4,2],[4,8,6,3],[2,4,3,2]]

theorem inverseG_ok : ∀ i j : Fin 2,
    combine (rows 2 Roots.cartanG2) (rows 2 inverseG i) j = axis 1 i j := by decide +kernel
theorem inverseF_ok : ∀ i j : Fin 4,
    combine (rows 4 Roots.cartanF4) (rows 4 inverseF i) j = axis 1 i j := by decide +kernel

theorem corootG_eq (c : Coeff) :
    frameGcd ⟨.G,2⟩ c (rows 2 Roots.cartanG2) = mixed ⟨.G,2⟩ c :=
  frameGcd_eq _ _ _ (fun i => ⟨rows 2 inverseG i, funext (inverseG_ok i)⟩)
theorem corootF_eq (c : Coeff) :
    frameGcd ⟨.F,4⟩ c (rows 4 Roots.cartanF4) = mixed ⟨.F,4⟩ c :=
  frameGcd_eq _ _ _ (fun i => ⟨rows 4 inverseF i, funext (inverseF_ok i)⟩)

end BilinearRankAndCoxeter.Coxeter.Frame

/- End Lattice -/
