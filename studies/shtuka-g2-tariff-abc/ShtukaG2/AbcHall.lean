import Init

/-!
Integer certificates for the rational projective bound and Hall.
The analytical input is an explicit proposition. The certificate optimizer has no analytical dependencies.
-/
set_option autoImplicit false

namespace ShtukaG2.AbcHall

def degree : Nat := 211815584
def D (l : Nat) := 3200*l + 6900
def target (n : Nat) := (n+2)*11799
def numerator (n l : Nat) := 8*D l*(n+2)
def base (l r : Nat) :=
  2*(2^l+1)*(((20*(r+2^l)+1)*r + D l - 1) / D l)*(2*D l+11799)+2
def cost (l r b : Nat) :=
  degree * 25 * (15*r+18) * (2^l+1) * (1+(2^l+2)*b)

/-- Exactly the five side conditions of the sharp projective port. -/
def Cert (n l r b e : Nat) : Prop :=
  6 ≤ l ∧ 2 ≤ r ∧ target n < D l ∧
  numerator n l ≤ r*(D l-target n) ∧ base l r ≤ 2^b ∧ cost l r b ≤ 2^e

def Achieved (n e : Nat) := ∃ l r b, Cert n l r b e

def bitCeil (x : Nat) := (x-1).log2+1
def width (n l : Nat) :=
  max 2 ((numerator n l + (D l-target n) - 1)/(D l-target n))
def price (n l : Nat) := bitCeil (cost l (width n l) (bitCeil (base l (width n l))))

theorem range_accounting : degree = 3232 + 101*2^21 ∧
    2^7 * degree ≤ 2^35 ∧ 2^35 < 2^8 * degree ∧ 6464 = 2*3232 := by decide

theorem bitCeil_spec {x : Nat} (hx : 1 < x) : x ≤ 2^bitCeil x ∧
    ∀ e, x ≤ 2^e → bitCeil x ≤ e := by
  unfold bitCeil
  constructor
  · have h := Nat.lt_log2_self (n := x-1)
    omega
  · intro e he
    exact (Nat.log2_lt (by omega : x-1 ≠ 0)).mpr (by omega)

theorem width_spec {n l : Nat} (hd : target n < D l) :
    2 ≤ width n l ∧ numerator n l ≤ width n l * (D l-target n) ∧
    ∀ r, 2 ≤ r → numerator n l ≤ r*(D l-target n) → width n l ≤ r := by
  let g := D l-target n
  have hg : 0 < g := by unfold g; omega
  let p := numerator n l
  let v := (p+g-1)/g
  have spec (r : Nat) : v ≤ r ↔ p ≤ r*g := by
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hg, Nat.succ_mul]
    omega
  exact ⟨Nat.le_max_left .., (spec _).mp (Nat.le_max_right ..),
    fun r hr h => Nat.max_le.mpr ⟨hr, (spec r).mpr h⟩⟩

theorem base_mono {l r s : Nat} (h : r ≤ s) : base l r ≤ base l s := by
  unfold base
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_left
  apply Nat.div_le_div_right
  have w := Nat.mul_le_mul (show 20*(r+2^l)+1 ≤ 20*(s+2^l)+1 by omega) h
  omega

theorem cost_mono {l r s b t : Nat} (hr : r ≤ s) (hb : b ≤ t) :
    cost l r b ≤ cost l s t := by
  unfold cost
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ hb) _)

theorem cost_floor (l r b : Nat) : 2^l+1 ≤ cost l r b := by
  unfold cost
  have ht : 1 ≤ degree * 25 * (15*r+18) := by unfold degree; omega
  simpa only [Nat.one_mul, Nat.mul_one] using
    Nat.mul_le_mul (Nat.mul_le_mul_right (2^l+1) ht)
      (show 1 ≤ 1+(2^l+2)*b by omega)

theorem price_optimal (n l : Nat) (hl : 6 ≤ l) (hd : target n < D l) :
    Cert n l (width n l) (bitCeil (base l (width n l))) (price n l) ∧
    ∀ r b e, Cert n l r b e → price n l ≤ e := by
  obtain ⟨hr,hs,least⟩ := width_spec hd
  have hb := bitCeil_spec (x := base l (width n l)) (by unfold base; omega)
  have hc := bitCeil_spec (x := cost l (width n l) (bitCeil (base l (width n l))))
    (Nat.lt_of_lt_of_le (by have := Nat.two_pow_pos l; omega) (cost_floor ..))
  refine ⟨⟨hl,hr,hd,hs,hb.1,hc.1⟩, ?_⟩
  rintro r b e ⟨_,hr',_,hs',hb',he⟩
  have h := least r hr' hs'
  exact hc.2 e (Nat.le_trans (cost_mono h (hb.2 b (Nat.le_trans (base_mono h) hb'))) he)

/-- Closed upper bound used only to limit the exhaustive search. -/
def cap (n : Nat) := 11799*n/1600 + 3*(n+2).log2 + 67

theorem coarse_base {l q r : Nat} (hq : 2 ≤ q) (hl : 2*q+2 ≤ l)
    (hd : D l ≤ 2^(q+14)) (hr : r = 2^(2*q+6)) :
    base l r ≤ 2^(2*l+3*q+35) := by
  let m := 2^l
  have hm : 1 ≤ m := Nat.two_pow_pos _
  have h16 : r ≤ 16*m := by
    rw [hr, show 16*m = 2^(4+l) by rw [Nat.pow_add]]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h1 : 2*(m+1) ≤ 2^(l+2) := by rw [Nat.pow_add]; change _ ≤ m*4; omega
  have h2 : 20*(r+m)+1 ≤ 2^(l+9) := by rw [Nat.pow_add]; change _ ≤ m*512; omega
  have h3 : 11799 ≤ 2^(q+14) :=
    Nat.le_trans (by decide : 11799 ≤ 2^16) (Nat.pow_le_pow_right (by decide) (by omega))
  have h4 : 2*D l + 11799 ≤ 2^(q+16) := by
    rw [show q+16 = q+14+2 by omega, Nat.pow_add]; omega
  let a := (20*(r+m)+1)*r
  have ha : a ≤ 2^(l+9+(2*q+6)) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul h2 (Nat.le_of_eq hr)
  have hd' : 0 < D l := by unfold D; omega
  have hdiv : (a+D l-1)/D l ≤ a := by
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hd', Nat.succ_mul]
    have : a ≤ a * D l := Nat.le_mul_of_pos_right _ hd'
    omega
  have hw := Nat.mul_le_mul (Nat.mul_le_mul h1 (Nat.le_trans hdiv ha)) h4
  rw [← Nat.pow_add, ← Nat.pow_add] at hw
  change 2*(m+1)*((a+D l-1)/D l)*(2*D l+11799)+2 ≤ _
  have hp : 2 ≤ 2^(l+2+(l+9+(2*q+6))+(q+16)) :=
    Nat.pow_le_pow_right (n := 2) (i := 1) (by decide) (by omega)
  rw [show 2*l+3*q+35 = l+2+(l+9+(2*q+6))+(q+16)+2 by omega, Nat.pow_add]
  exact Nat.le_trans (Nat.add_le_add hw hp) (by rw [← Nat.mul_two]; exact Nat.mul_le_mul_left _ (by decide))

theorem coarse_cost {l q r b : Nat} (hq : 2 ≤ q) (hl : 2 ≤ l)
    (hr : r = 2^(2*q+6)) (hb : b ≤ 2^(q+5)) :
    cost l r b ≤ 2^(2*l+3*q+49) := by
  have h18 : 18 ≤ r := by
    rw [hr]
    exact Nat.le_trans (by decide : 18 ≤ 2^5) (Nat.pow_le_pow_right (by decide) (by omega))
  have h1 : 15*r+18 ≤ 2^(2*q+10) := by
    rw [show 2*q+10 = 2*q+6+4 by omega, Nat.pow_add, ← hr]; omega
  have hm : 4 ≤ 2^l := Nat.pow_le_pow_right (n := 2) (i := 2) (by decide) hl
  have h2 : degree*25*(2^l+1) ≤ 2^(33+l) := by
    rw [Nat.pow_add]; unfold degree
    omega
  have h3 : 1+(2^l+2)*b ≤ 2^(l+q+6) := by
    have h := Nat.mul_le_mul_left (2^l+2) hb
    have h' := Nat.mul_le_mul_right (2^(q+5)) (show 2^l+2+1 ≤ 2^l*2 by omega)
    rw [Nat.add_mul, Nat.one_mul] at h'
    have := Nat.two_pow_pos (q+5)
    rw [show l+q+6 = l+1+(q+5) by omega, Nat.pow_add, Nat.pow_succ]
    omega
  have h := Nat.mul_le_mul (Nat.mul_le_mul h2 h1) h3
  rw [← Nat.pow_add, ← Nat.pow_add, Nat.mul_right_comm (degree*25)] at h
  exact Nat.le_trans h (Nat.pow_le_pow_right (by decide) (by omega))

theorem cap_achieved (n : Nat) : Achieved n (cap n) := by
  let l := 11799*(n+2)/3200
  let q := (n+2).log2+1
  let r := 2^(2*q+6)
  let b := 2*l+3*q+35
  have hq : 2 ≤ q := Nat.succ_le_succ ((Nat.le_log2 (by omega : n+2 ≠ 0)).mpr (by omega))
  have hq' : q ≤ n+2 := by
    have h := Nat.log2_self_le (by omega : n+2 ≠ 0)
    have h' := Nat.lt_two_pow_self (n := (n+2).log2)
    unfold q; omega
  have ht : n+2 ≤ 2^q := Nat.le_of_lt Nat.lt_log2_self
  have hl : 2*q+2 ≤ l := by unfold l; omega
  have hd : D l ≤ 2^(q+14) := by rw [Nat.pow_add]; unfold D l; omega
  have hg : 3701 ≤ D l - target n := by unfold D target l; omega
  have hr : 2 ≤ r := Nat.pow_le_pow_right (n := 2) (i := 1) (by decide) (by omega)
  have hs : numerator n l ≤ r*(D l-target n) := by
    have u := Nat.mul_le_mul hd ht
    rw [← Nat.pow_add, show q+14+q = 2*q+6+8 by omega, Nat.pow_add] at u
    unfold numerator
    rw [Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left 8 u) (by
      change 8*(r*256) ≤ _
      have := Nat.mul_le_mul_left r hg
      omega)
  have hb : b ≤ 2^(q+5) := by
    have h4 : 4 ≤ 2^q := Nat.pow_le_pow_right (n := 2) (i := 2) (by decide) hq
    unfold b l
    rw [Nat.pow_add]
    omega
  refine ⟨l,r,b,by omega,hr,by omega,hs,coarse_base hq hl hd rfl,?_⟩
  apply Nat.le_trans (coarse_cost hq (by omega) rfl hb)
  apply Nat.pow_le_pow_right (by decide)
  unfold cap l q
  omega

def update (n l z : Nat) :=
  if 6 ≤ l then
    if target n < D l then min z (price n l) else z
  else z

def scan (n : Nat) : Nat → Nat
  | 0 => cap n
  | l+1 => update n l (scan n l)

def optimum (n : Nat) := scan n (cap n)

/-- The two-coordinate quadratic estimate has no positive-index branch. -/
def sharp (n : Nat) := if n = 0 then min 59 (optimum n) else optimum n

theorem update_le (n l z : Nat) : update n l z ≤ z := by
  unfold update
  split
  · split <;> omega
  · omega

theorem scan_spec (n i : Nat) :
    Achieved n (scan n i) ∧ scan n i ≤ cap n ∧
    ∀ l r b e, l < i → Cert n l r b e → scan n i ≤ e := by
  induction i with
  | zero => exact ⟨cap_achieved n, Nat.le_refl _, fun _ _ _ _ h => by omega⟩
  | succ i ih =>
    rw [scan]
    have h := update_le n i (scan n i)
    refine ⟨?_, Nat.le_trans h ih.2.1, ?_⟩
    · unfold update
      split
      · next hl =>
        split
        · next hd =>
          rw [Nat.min_def]
          split
          · exact ih.1
          · exact ⟨_,_,_,(price_optimal n i hl hd).1⟩
        · exact ih.1
      · exact ih.1
    · intro l r b e hli hc
      by_cases he : l = i
      · subst l
        have hh := hc.2.2.1
        simp only [update, hc.1, hh, ↓reduceIte]
        exact Nat.le_trans (Nat.min_le_right ..) ((price_optimal n i hc.1 hh).2 r b e hc)
      · exact Nat.le_trans h (ih.2.2 l r b e (by omega) hc)

theorem optimum_spec (n : Nat) :
    Achieved n (optimum n) ∧ ∀ e, Achieved n e → optimum n ≤ e := by
  obtain ⟨ok,ub,low⟩ := scan_spec n (cap n)
  refine ⟨ok, ?_⟩
  rintro e ⟨l,r,b,h⟩
  by_cases hl : l < cap n
  · exact low l r b e hl h
  · have hw := Nat.le_trans (cost_floor l r b) h.2.2.2.2.2
    have hle : l ≤ e := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by omega)
    unfold optimum
    omega

theorem sharp_le_optimum (n : Nat) : sharp n ≤ optimum n := by
  unfold sharp; split <;> omega

theorem sharp_le_cap (n : Nat) : sharp n ≤ cap n :=
  Nat.le_trans (sharp_le_optimum n) (scan_spec n (cap n)).2.1

theorem zero_price : optimum 0 = 61 ∧ sharp 0 = 59 := by decide +kernel

def baseline (n : Nat) := 23*n/2 + 84
def step16 (n : Nat) := min (23*n/2+82) (91*n/8+84)
def step32 (n : Nat) := min (23*n/2+82) (181*n/16+362)
def gibbsDepth (n : Nat) := (24466*(n+2)-16000+6399)/6400
def gibbs (n : Nat) :=
  2*gibbsDepth n + ((gibbsDepth n+23)*(gibbsDepth n+3)).log2 + 69
def stepNum (s : Nat) := 2*((24466*s+6399)/6400)+2
def stepOffset (s : Nat) := 2*((24466*(s+2)+6399)/6400)+2*(4*s+30).log2+71
def parametric (s n : Nat) := stepNum s*n/s + stepOffset s
def projective (n : Nat) := 11799*n/1600 + 3*(n+2).log2 + 74
def tuned : Nat → Nat
  | 0 => 75 | 1 => 87 | 2 => 99 | 3 => 111 | 4 => 123 | 5 => 135
  | 6 => 147 | 7 => 158 | 8 => 170 | 9 => 182 | 10 => 193 | 11 => 205
  | 12 => 216 | n+13 => baseline (n+13)

inductive Point : Nat → Nat → Prop where
  | n0 : Point 0 68
  | n1 : Point 1 77
  | n3 : Point 3 94
  | n5 : Point 5 110
  | n11 : Point 11 157
  | n15 : Point 15 187
  | n41 : Point 41 383
  | n42 : Point 42 390

inductive Published (n : Nat) : Nat → Prop where
  | main : Published n (baseline n)
  | a : Published n (step16 n)
  | b : Published n (step32 n)
  | g : Published n (gibbs n)
  | g1 : Published n (153*n/20+120)
  | g2 : Published n (8*n+100)
  | family (s : Nat) (hs : 0 < s) : Published n (parametric s n)
  | p : Published n (projective n)
  | p1 : Published n (59*n/8+108)
  | p2 : Published n (37*n/5+92)
  | p3 : Published n (15*n/2+85)
  | point {e : Nat} (h : Point n e) : Published n e
  | table : Published n (tuned n)
  | plain (h : n = 0) : Published n 59

def sourceMin (n : Nat) :=
  if n = 0 then 59 else if n = 1 then 77 else if n = 3 then 94 else
  if n = 5 then 110 else if n = 11 then 157 else if n = 15 then 187 else
  if n = 41 then 383 else if n = 42 then 390 else projective n

theorem source_cases (n : Nat) :
    (n = 0 ∧ sourceMin n = 59) ∨
    (Point n (sourceMin n) ∧ sourceMin n ≤ projective n) ∨
    sourceMin n = projective n := by
  unfold sourceMin
  split
  · subst n; exact Or.inl ⟨rfl,rfl⟩
  split
  · subst n; exact Or.inr (Or.inl ⟨.n1,by decide⟩)
  split
  · subst n; exact Or.inr (Or.inl ⟨.n3,by decide⟩)
  split
  · subst n; exact Or.inr (Or.inl ⟨.n5,by decide⟩)
  split
  · subst n; exact Or.inr (Or.inl ⟨.n11,by decide⟩)
  split
  · subst n; exact Or.inr (Or.inl ⟨.n15,by decide⟩)
  split
  · subst n; exact Or.inr (Or.inl ⟨.n41,by decide⟩)
  split
  · subst n; exact Or.inr (Or.inl ⟨.n42,by decide⟩)
  exact Or.inr (Or.inr rfl)

theorem step32_switch (n : Nat) (h : 4462 ≤ n) : step32 n < step16 n := by
  unfold step32 step16
  by_cases big : 4464 ≤ n
  · omega
  · have t : n = 4462 ∨ n = 4463 := by omega
    cases t <;> subst n <;> decide

theorem switch_is_sharp : step16 4461 ≤ step32 4461 ∧ step32 4451 < step16 4451 := by
  decide

theorem tangent (q : Nat) :
    4800*q+2 ≤ 2^q+54400 ∧ 4800*q+82 ≤ 41*2^q+28800 ∧
    4800*q+402 ≤ 201*2^q+17600+370 := by
  match q with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 => decide
  | q+14 =>
    induction q with
    | zero => decide
    | succ q ih =>
      have hp : 4800 ≤ 2^(q+14) :=
        Nat.le_trans (by decide : 4800 ≤ 2^14) (Nat.pow_le_pow_right (by decide) (by omega))
      rw [show q.succ+14 = (q+14)+1 by omega, Nat.pow_succ]
      omega

theorem projective_linear (n : Nat) :
    projective n ≤ 59*n/8+108 ∧ projective n ≤ 37*n/5+92 ∧ projective n ≤ 15*n/2+85 := by
  obtain ⟨h1,h2,h3⟩ := tangent (n+2).log2
  have hp := Nat.log2_self_le (by omega : n+2 ≠ 0)
  unfold projective
  refine ⟨by omega, by omega, ?_⟩
  by_cases hs : (n+2).log2 = 5
  · rw [hs]
    omega
  · have tight (q : Nat) (hne : q ≠ 5) : 4800*q+402 ≤ 201*2^q+17600 := by
      match q with
      | 0 | 1 | 2 | 3 | 4 => decide
      | 5 => contradiction
      | q+6 =>
        induction q with
        | zero => decide
        | succ q ih =>
          have : 64 ≤ 2^(q+6) := Nat.pow_le_pow_right (n := 2) (i := 6) (by decide) (by omega)
          have := ih (by omega)
          rw [show q.succ+6 = (q+6)+1 by omega, Nat.pow_succ]
          omega
    have := tight _ hs
    omega

theorem projective_gibbs (n : Nat) : projective n < gibbs n := by
  have h := (projective_linear n).2.2
  have hd : 6 ≤ gibbsDepth n := by unfold gibbsDepth; omega
  have hlog : 8 ≤ ((gibbsDepth n+23)*(gibbsDepth n+3)).log2 := by
    have ht := Nat.mul_le_mul (show 29 ≤ gibbsDepth n+23 by omega)
      (show 9 ≤ gibbsDepth n+3 by omega)
    exact (Nat.le_log2 (by omega)).mpr (by omega)
  have hh : 12233*n+16466 ≤ 3200*(gibbsDepth n) := by unfold gibbsDepth; omega
  unfold gibbs
  omega

theorem projective_steps (n : Nat) :
    projective n < baseline n ∧ projective n ≤ step16 n ∧ projective n ≤ step32 n := by
  by_cases hz : n = 0
  · subst n; decide
  have := (projective_linear n).2.2
  unfold baseline step16 step32
  omega

theorem projective_parametric {s : Nat} (hs : 0 < s) (n : Nat) :
    projective n ≤ parametric s n := by
  have h : 15*s ≤ 2*stepNum s := by unfold stepNum; omega
  have h' := Nat.mul_le_mul_right n h
  rw [Nat.mul_right_comm 15 s n, Nat.mul_assoc 2] at h'
  have hle : 15*n/2 ≤ stepNum s*n/s := by
    apply (Nat.le_div_iff_mul_le hs).mpr
    have hdiv := Nat.mul_le_mul_right s (Nat.div_mul_le_self (15*n) 2)
    rw [Nat.mul_right_comm, Nat.mul_comm _ 2] at hdiv
    omega
  have hoff : 85 ≤ stepOffset s := by unfold stepOffset; omega
  exact Nat.le_trans (projective_linear n).2.2 (Nat.add_le_add hle hoff)

theorem source_table (n : Nat) : sourceMin n ≤ tuned n := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => decide
  | n+13 =>
    rw [tuned]
    have := (projective_steps (n+13)).1
    rcases source_cases (n+13) with h|h|h <;> omega

theorem source_minimal (n : Nat) :
    Published n (sourceMin n) ∧ ∀ e, Published n e → sourceMin n ≤ e := by
  have le : sourceMin n ≤ projective n := by
    rcases source_cases n with ⟨h,_⟩|h|h
    · subst n; decide
    · exact h.2
    · omega
  constructor
  · rcases source_cases n with ⟨hz,h⟩|h|h
    · rw [h]; exact .plain hz
    · exact .point h.1
    · rw [h]; exact .p
  intro e he
  obtain ⟨hb,h16,h32⟩ := projective_steps n
  obtain ⟨h1,h2,h3⟩ := projective_linear n
  cases he with
  | point hp => cases hp <;> decide
  | plain hz => subst n; decide
  | family s hs => exact Nat.le_trans le (projective_parametric hs n)
  | table => exact source_table n
  | g => exact Nat.le_trans le (Nat.le_of_lt (projective_gibbs n))
  | _ => omega

theorem better_points {n e : Nat} (hp : Point n e) : optimum n + 7 ≤ e := by
  have improve {i l r b j : Nat} (h : Cert i l r b (j-7)) (hj : 7 ≤ j) :
      optimum i + 7 ≤ j := by
    have := (optimum_spec i).2 _ ⟨_,_,_,h⟩
    omega
  cases hp with
  | n0 => exact improve (l := 6) (r := 167) (b := 28) (by unfold Cert; decide +kernel) (by decide)
  | n1 => exact improve (l := 10) (r := 267) (b := 35) (by unfold Cert; decide +kernel) (by decide)
  | n3 => exact improve (l := 17) (r := 1064) (b := 51) (by unfold Cert; decide +kernel) (by decide)
  | n5 => exact improve (l := 24) (r := 4235) (b := 67) (by unfold Cert; decide +kernel) (by decide)
  | n11 => exact improve (l := 46) (r := 22478) (b := 113) (by unfold Cert; decide +kernel) (by decide)
  | n15 => exact improve (l := 61) (r := 18119) (b := 143) (by unfold Cert; decide +kernel) (by decide)
  | n41 => exact improve (l := 157) (r := 90170) (b := 337) (by unfold Cert; decide +kernel) (by decide)
  | n42 => exact improve (l := 161) (r := 62425) (b := 345) (by unfold Cert; decide +kernel) (by decide)

theorem gain (n : Nat) (hn : n ≠ 0) : sharp n + 7 ≤ sourceMin n := by
  rcases source_cases n with h|h|h
  · omega
  · have := better_points h.1
    have := sharp_le_optimum n
    omega
  · have := sharp_le_cap n
    unfold projective at h
    unfold cap at this
    omega

theorem sharp_minimal (n : Nat) :
    (Achieved n (sharp n) ∨ (n = 0 ∧ sharp n = 59)) ∧
    ∀ e, Published n e ∨ Achieved n e → sharp n ≤ e := by
  constructor
  · by_cases hz : n = 0
    · subst n; exact .inr ⟨rfl,zero_price.2⟩
    · simp only [sharp,hz,↓reduceIte]; exact .inl (optimum_spec n).1
  · rintro e (h|h)
    · refine Nat.le_trans ?_ ((source_minimal n).2 _ h)
      by_cases hz : n = 0
      · subst n; rw [zero_price.2]; decide
      · have := gain n hz; omega
    · exact Nat.le_trans (sharp_le_optimum n) ((optimum_spec n).2 e h)

theorem sharp_strict (n : Nat) : sharp n < baseline n := by
  have h := sharp_le_cap n
  have hh := (projective_steps n).1
  unfold cap at h
  unfold projective at hh
  omega

theorem sharp_lower (n : Nat) : n+27 ≤ sharp n := by
  rcases (sharp_minimal n).1 with ⟨l,r,b,_,_,h,_,_,hc⟩|h
  · have hl : n ≤ l := by unfold D target at h; omega
    have lower : 2^(27+l) ≤ cost l r b := by
      unfold cost
      rw [Nat.pow_add]
      have hh : 2^27 ≤ degree*25*(15*r+18) := by unfold degree; omega
      exact Nat.le_trans (Nat.mul_le_mul hh (Nat.le_succ _))
        (Nat.le_mul_of_pos_right _ (by omega))
    have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_trans lower hc)
    omega
  · omega

/-- Group the exponential into blocks of 128, with exp(128) < 2^185. -/
def bits (e : Nat) := 185 * 2^(2^e-7)
def integer (e : Nat) := 2^bits e
def K (n : Nat) := integer (sharp n)
def old (n : Nat) := 3^2^2^baseline n
def tower : Nat → Nat → Nat
  | 0, x => x
  | h+1, x => 2^tower h x
def top (n : Nat) := 2^15 * (n+2)
def displayed (n : Nat) := tower 10 (top n)

theorem block_identity {e : Nat} (he : 3 ≤ e) : 128 * 2^(2^e-7) = 2^2^e := by
  have h : 8 ≤ 2^e := Nat.pow_le_pow_right (n := 2) (i := 3) (by decide) he
  change 2^7 * _ = _
  rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]

theorem bits_interval {e : Nat} (he : 3 ≤ e) :
    2^2^e < bits e ∧ bits e < 2^(2^e+1) := by
  have h := block_identity he
  have := Nat.two_pow_pos (2^e-7)
  unfold bits
  rw [Nat.pow_succ 2 (2^e)]
  omega

theorem bits_strict {e f : Nat} (he : 3 ≤ e) (h : e < f) : bits e < bits f := by
  have p := Nat.pow_lt_pow_right (by decide : 1 < 2) h
  exact Nat.lt_trans (bits_interval he).2 (Nat.lt_of_le_of_lt
    (Nat.pow_le_pow_right (by decide) p) (bits_interval (by omega : 3 ≤ f)).1)

theorem integer_mono {e f : Nat} (h : e ≤ f) : integer e ≤ integer f :=
  Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) h) 7)))

theorem K_minimal (n e : Nat) (h : Published n e ∨ Achieved n e) : K n ≤ integer e :=
  integer_mono ((sharp_minimal n).2 _ h)

theorem K_below_old (n : Nat) : K n < integer (baseline n) ∧ integer (baseline n) < old n := by
  have he := sharp_lower n
  refine ⟨Nat.pow_lt_pow_right (by decide) (bits_strict (by omega) (sharp_strict n)), ?_⟩
  have h : 3 ≤ baseline n := by unfold baseline; omega
  unfold integer bits old
  rw [← block_identity h, Nat.pow_mul, Nat.pow_mul]
  exact Nat.pow_lt_pow_left (by decide) (Nat.ne_of_gt (Nat.two_pow_pos _))

theorem tower_rises (x a b : Nat) (h : a < b) : tower a x < tower b x := by
  induction b with
  | zero => omega
  | succ b ih =>
    rw [tower]
    by_cases he : a = b
    · subst a; exact Nat.lt_two_pow_self
    · exact Nat.lt_trans (ih (by omega)) Nat.lt_two_pow_self

theorem exact_height (n : Nat) :
    tower 2 (top n) < K n ∧ K n < tower 3 (top n) ∧ K n < displayed n := by
  have he := sharp_lower n
  have hb := bits_interval (by omega : 3 ≤ sharp n)
  have lo : top n ≤ 2^sharp n := by
    have h : n+2 ≤ 2^(n+2) := Nat.le_of_lt Nat.lt_two_pow_self
    unfold top
    apply Nat.le_trans (Nat.mul_le_mul_left _ h)
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hi : sharp n < top n := by
    have := sharp_strict n
    unfold baseline top at *
    omega
  have low : 2^top n < bits (sharp n) :=
    Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) lo) hb.1
  have high : bits (sharp n) < 2^2^top n :=
    Nat.lt_of_lt_of_le hb.2 (Nat.pow_le_pow_right (by decide)
      (Nat.pow_lt_pow_right (by decide) hi))
  have hh : K n < tower 3 (top n) := Nat.pow_lt_pow_right (by decide : 1 < 2) high
  exact ⟨Nat.pow_lt_pow_right (by decide : 1 < 2) low, hh, Nat.lt_trans hh
    (tower_rises _ _ _ (by decide : 3 < 10))⟩

def saved (n : Nat) := tower 9 (top n) - bits (sharp n)

theorem exact_factor (n : Nat) : 0 < saved n ∧ displayed n = K n * 2^saved n := by
  have h : 2^bits (sharp n) < 2^tower 9 (top n) := (exact_height n).2.2
  have ht : bits (sharp n) < tower 9 (top n) := by
    apply Nat.lt_of_not_ge
    intro hle
    exact Nat.not_le_of_gt h (Nat.pow_le_pow_right (by decide) hle)
  unfold saved
  refine ⟨by omega, ?_⟩
  change 2^tower 9 (top n) = 2^bits (sharp n) * _
  rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt ht)]

/-- Integer abc at denominator m. The support witness u may contain extra primes. -/
def NatAt (m B : Nat) : Prop :=
  ∀ a b c u j : Nat, 0 < a → 0 < b → a.Coprime b → a+b = c →
    0 < u → 0 < j → a*b*c ∣ u^j → c^m ≤ B^m*u^(m+1)

def ProjectiveInput := ∀ n l r b e, Cert n l r b e → NatAt (n+1) (integer e)
def PlainInput := NatAt 1 (integer 59)

theorem effective (p : ProjectiveInput) (q : PlainInput) (n : Nat) : NatAt (n+1) (K n) := by
  rcases (sharp_minimal n).1 with ⟨l,r,b,h⟩|⟨hz,he⟩
  · exact p n l r b _ h
  · unfold K; rw [he,hz]; exact q

theorem positive_quotients {u g : Nat} (hu : 0 < u*g) : 0 < u := by
  cases u with
  | zero => rw [Nat.zero_mul] at hu; omega
  | succ => omega

/-- Remove the common divisor before invoking abc. One power of g survives. -/
theorem scaled_gap {m B a c d v : Nat} (abc : NatAt m B)
    (ha : 0 < a) (hd : 0 < d) (hv : 0 < v) (eq : a+d = c)
    (cover : a*c ∣ v^3) :
    c^m * Nat.gcd a d ≤ B^m * (v*d)^(m+1) := by
  obtain ⟨a',d',co,ha',hd'⟩ := Nat.exists_coprime a d
  let g := Nat.gcd a d
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ ha
  let c' := a'+d'
  have hc' : c = c'*g := by
    rw [← eq]; exact (congrArg (· + d) ha').trans ((congrArg (a'*g + ·) hd').trans (Nat.add_mul ..).symm)
  have ha0 : 0 < a' := positive_quotients (ha' ▸ ha : 0 < a'*g)
  have hd0 : 0 < d' := positive_quotients (hd' ▸ hd : 0 < d'*g)
  have dvd : a'*c' ∣ v^3 := Nat.dvd_trans
    (Nat.mul_dvd_mul (show a' ∣ a from ⟨g,ha'⟩) (show c' ∣ c from ⟨g,hc'⟩)) cover
  have dvd' : a'*d'*c' ∣ (v*d')^3 := by
    rw [Nat.mul_right_comm, Nat.mul_pow]
    exact Nat.mul_dvd_mul dvd (by simpa using Nat.pow_dvd_pow d' (by decide : 1 ≤ 3))
  have step := abc a' d' c' (v*d') 3 ha0 hd0 co rfl (Nat.mul_pos hv hd0) (by decide) dvd'
  calc
    _ = c'^m * g^(m+1) := by rw [hc',Nat.mul_pow, Nat.pow_succ, Nat.mul_assoc]
    _ ≤ (B^m*(v*d')^(m+1))*g^(m+1) := Nat.mul_le_mul_right _ step
    _ = _ := by rw [Nat.mul_assoc, ← Nat.mul_pow, Nat.mul_assoc v, ← hd']

def Gap (x y d : Nat) := x^3+d = y^2 ∨ y^2+d = x^3
def common (x y d : Nat) := Nat.gcd (min (x^3) (y^2)) d
def hallC (k : Nat) := (K (k+4)^(k+5))^6
def X0 (k : Nat) := (K (k+4)^(k+5))^2

theorem hall_step {m B x y d : Nat} (abc : NatAt m B)
    (hx : 0 < x) (hy : 0 < y) (hd : 0 < d) (gap : Gap x y d) :
    (max (x^3) (y^2))^m * common x y d ≤ B^m*(x*y*d)^(m+1) := by
  have h : x^3*y^2 ∣ (x*y)^3 := by
    rw [Nat.mul_pow]
    exact Nat.mul_dvd_mul (Nat.dvd_refl _) (Nat.pow_dvd_pow _ (by decide))
  unfold common
  rcases gap with h₁|h₂
  · rw [Nat.max_eq_right (by omega),Nat.min_eq_left (by omega)]
    exact scaled_gap abc (Nat.pow_pos hx) hd (Nat.mul_pos hx hy) h₁ h
  · rw [Nat.max_eq_left (by omega),Nat.min_eq_right (by omega)]
    rw [Nat.mul_comm (x^3)] at h
    exact scaled_gap abc (Nat.pow_pos hy) hd (Nat.mul_pos hx hy) h₂ h

theorem hall_of_natAt {k B x y d : Nat} (abc : NatAt (k+5) B)
    (hx : 0 < x) (hy : 0 < y) (hd : 0 < d) (gap : Gap x y d) :
    (max (x^3) (y^2))^k * common x y d ^ 6 ≤ (B^(k+5))^6 * d^(6*(k+6)) := by
  let c := max (x^3) (y^2)
  let g := common x y d
  have x3 : x^3 ≤ c := Nat.le_max_left ..
  have y2 : y^2 ≤ c := Nat.le_max_right ..
  have hc := Nat.lt_of_lt_of_le (Nat.pow_pos hx) x3
  have h := hall_step abc hx hy hd gap
  have h6 : (x*y*d)^6 ≤ c^5*d^6 := by
    rw [Nat.mul_pow, Nat.mul_pow]
    have hxy : x^6*y^6 ≤ c^5 := by
      change x^(3*2)*y^(2*3) ≤ c^(2+3)
      rw [Nat.pow_mul, Nat.pow_mul, Nat.pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left x3 _) (Nat.pow_le_pow_left y2 _)
    exact Nat.mul_le_mul_right _ hxy
  apply Nat.le_of_mul_le_mul_left _ (show 0 < c^(5*(k+6)) from Nat.pow_pos hc)
  change c^(5*(k+6)) * (c^k*g^6) ≤ _
  calc
    _ = (c^(k+5)*g)^6 := by
      rw [Nat.mul_pow, ← Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_mul,
        show 5*(k+6)+k = (k+5)*6 by omega]
    _ ≤ (B^(k+5)*(x*y*d)^(k+6))^6 := Nat.pow_le_pow_left h _
    _ = (B^(k+5))^6 * ((x*y*d)^6)^(k+6) := by
      rw [Nat.mul_pow, ← Nat.pow_mul (x*y*d), Nat.mul_comm (k+6), Nat.pow_mul]
    _ ≤ (B^(k+5))^6 * (c^5*d^6)^(k+6) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h6 _)
    _ = _ := by rw [Nat.mul_pow, ← Nat.pow_mul c, ← Nat.pow_mul d, Nat.mul_left_comm]

theorem hall_both {k x y d : Nat} (p : ProjectiveInput)
    (hx : 0 < x) (hy : 0 < y) (hd : 0 < d) (gap : Gap x y d) :
    (max (x^3) (y^2))^k * common x y d ^ 6 ≤ hallC k * d^(6*(k+6)) := by
  obtain ⟨l,r,b,h⟩ := (optimum_spec (k+4)).1
  unfold hallC K
  simp only [sharp, show k+4 ≠ 0 by omega, ↓reduceIte]
  exact hall_of_natAt (p (k+4) l r b _ h) hx hy hd gap

theorem hall_unweighted {k x y d : Nat} (p : ProjectiveInput)
    (hx : 0 < x) (hy : 0 < y) (hd : 0 < d) (gap : Gap x y d) :
    (max (x^3) (y^2))^k ≤ hallC k * d^(6*(k+6)) :=
  Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.gcd_pos_of_pos_right _ hd)))
    (hall_both p hx hy hd gap)

theorem hall_threshold {k x y d : Nat} (p : ProjectiveInput) (hk : 1 ≤ k)
    (hx : X0 k < x) (hy : 0 < y) (hd : 0 < d) (gap : Gap x y d) :
    x^(k-1) < d^(2*(k+6)) := by
  have hx' : 0 < x := by omega
  have h := hall_unweighted (k := k) p hx' hy hd gap
  have h1 : x^k ≤ X0 k * d^(2*(k+6)) := by
    apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
    rw [Nat.mul_pow, ← Nat.pow_mul x, Nat.mul_comm k 3, Nat.pow_mul,
      ← Nat.pow_mul d, show 2*(k+6)*3 = 6*(k+6) by omega]
    unfold X0
    rw [← Nat.pow_mul (K (k+4)^(k+5))]
    exact Nat.le_trans (Nat.pow_le_pow_left (Nat.le_max_left ..) _) h
  have h2 := Nat.lt_of_le_of_lt h1 (Nat.mul_lt_mul_of_pos_right hx (Nat.pow_pos hd))
  rw [show x^k = x*x^(k-1) by rw [← Nat.pow_succ', show (k-1).succ = k by omega]] at h2
  exact Nat.lt_of_mul_lt_mul_left h2

theorem hall_factor (k : Nat) :
    (displayed (k+4)^(k+5))^6 = hallC k * 2^(saved (k+4)*(k+5)*6) := by
  rw [(exact_factor _).2, Nat.mul_pow, Nat.mul_pow, Nat.pow_mul 2, Nat.pow_mul 2]; rfl

theorem hall_minimum (k e : Nat) (h : Published (k+4) e ∨ Achieved (k+4) e) :
    hallC k ≤ (integer e^(k+5))^6 ∧ X0 k ≤ (integer e^(k+5))^2 :=
  ⟨Nat.pow_le_pow_left (Nat.pow_le_pow_left (K_minimal _ _ h) _) _,
   Nat.pow_le_pow_left (Nat.pow_le_pow_left (K_minimal _ _ h) _) _⟩

/-- Substituting the inverse tariff gain in the degree bound fails at the
    very first Hall index, even allowing the search to change l, r and b. -/
theorem tariff_obstruction :
    7*cost 21 1076 59 ≤ 16*2^93 ∧ 2^94 < cost 21 1076 59 ∧
    sharp 4 = 95 ∧ ¬ ∃ e, e ≤ 94 ∧ (Published 4 e ∨ Achieved 4 e) := by
  have hv : sharp 4 = 95 := by decide +kernel
  refine ⟨by decide, by decide, hv, ?_⟩
  rintro ⟨e,le,h⟩
  have := (sharp_minimal 4).2 e h
  omega

theorem hall_index_samples : sharp 5 = 103 ∧ sharp 11 = 150 ∧ sharp 15 = 180 ∧
    sharp 41 = 376 ∧ sharp 42 = 383 := by decide +kernel


def stockCost (l r b : Nat) :=
  2^35 * 25 * (15*r+18) * (2^l+1) * (1+(2^l+2)*b)

def StockAchieved (n e : Nat) := ∃ l r b, 6 ≤ l ∧ 2 ≤ r ∧ target n < D l ∧
    numerator n l ≤ r*(D l-target n) ∧ base l r ≤ 2^b ∧ stockCost l r b ≤ 2^e

theorem cost_ratio (l r b : Nat) : 2^7*cost l r b ≤ stockCost l r b ∧
    stockCost l r b ≤ 2^8*cost l r b := by
  unfold stockCost cost
  simp only [← Nat.mul_assoc]
  constructor
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ range_accounting.2.1)))
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.le_of_lt range_accounting.2.2.1))))

theorem stock_window (n : Nat) :
    StockAchieved n (optimum n+8) ∧ ∀ e, StockAchieved n e → optimum n+7 ≤ e := by
  constructor
  · obtain ⟨l,r,b,hl,hr,hd,hs,hb,hc⟩ := (optimum_spec n).1
    refine ⟨l,r,b,hl,hr,hd,hs,hb,Nat.le_trans (cost_ratio ..).2 ?_⟩
    rw [Nat.add_comm (optimum n),Nat.pow_add]
    exact Nat.mul_le_mul_left _ hc
  · rintro e ⟨l,r,b,hl,hr,hd,hs,hb,hc⟩
    have hw := Nat.le_trans (cost_ratio ..).1 hc
    have hp := Nat.le_trans (Nat.le_mul_of_pos_right (2^7)
      (Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) (cost_floor l r b))) hw
    have he := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hp
    have hh : cost l r b ≤ 2^(e-7) := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos 7)
      rw [← Nat.pow_add, Nat.add_sub_of_le he]
      exact hw
    have := (optimum_spec n).2 _ ⟨l,r,b,hl,hr,hd,hs,hb,hh⟩
    omega

/-- An estimate at a larger index also works at a smaller index. -/
theorem cert_down {n j l r b e : Nat} (hn : n ≤ j) (h : Cert j l r b e) :
    Cert n l r b e := by
  obtain ⟨hl,hr,hd,hs,hb,hc⟩ := h
  have t : target n ≤ target j := by unfold target; omega
  have w : numerator n l ≤ numerator j l := Nat.mul_le_mul_left _ (by omega)
  exact ⟨hl,hr,Nat.lt_of_le_of_lt t hd,Nat.le_trans w
    (Nat.le_trans hs (Nat.mul_le_mul_left _ (by omega))),hb,hc⟩

theorem sharp_mono {n j : Nat} (hn : n ≤ j) : sharp n ≤ sharp j := by
  rcases (sharp_minimal j).1 with ⟨l,r,b,h⟩|⟨h,_⟩
  · exact (sharp_minimal n).2 _ (.inr ⟨l,r,b,cert_down hn h⟩)
  · exact Nat.le_of_eq (congrArg sharp (show n = j by omega))

/-- Include every stronger source index and all stock parameter choices. -/
theorem index_minimum {n j e : Nat} (hn : n ≤ j)
    (h : Published j e ∨ Achieved j e ∨ StockAchieved j e) : sharp n ≤ e := by
  refine Nat.le_trans (sharp_mono hn) ?_
  rcases h with hp|ha|hs
  · exact (sharp_minimal j).2 e (.inl hp)
  · exact (sharp_minimal j).2 e (.inr ha)
  · have := (stock_window j).2 e hs
    have := sharp_le_optimum j
    omega

theorem hall_all_indices {k j e : Nat} (hk : k+4 ≤ j)
    (h : Published j e ∨ Achieved j e ∨ StockAchieved j e) :
    hallC k ≤ (integer e^(k+5))^6 ∧ X0 k ≤ (integer e^(k+5))^2 := by
  have le : K (k+4) ≤ integer e := integer_mono (index_minimum hk h)
  exact ⟨Nat.pow_le_pow_left (Nat.pow_le_pow_left le _) _,
    Nat.pow_le_pow_left (Nat.pow_le_pow_left le _) _⟩

/-! Two Witt coordinates. For a form of order D with index j, the coefficient
of p in the count of allowed monomials is the sum of min(D+j-i,2*D+j-2*i).
On 0 ≤ i ≤ D this sums j through D+j. The remaining slopes are j-2,j-4,...
Each of two centres imposes D(D+1)/2 conditions per p. -/
def initialSlopes : Nat → Nat → Nat
  | 0,j => j
  | d+1,j => initialSlopes d j + (d+1+j)
def tailSlopes : Nat → Nat
  | 0 | 1 => 0
  | j+2 => j + tailSlopes j

theorem initial_sum (d j : Nat) :
    2*initialSlopes d j = d*(d+1)+2*j*(d+1) := by
  induction d with
  | zero => simp [initialSlopes]
  | succ d ih => rw [initialSlopes]; grind

theorem tail_bound (j : Nat) : 4*tailSlopes j ≤ j*j := by
  match j with
  | 0 | 1 => decide
  | x+2 =>
    have := tail_bound x
    rw [tailSlopes]
    grind

theorem count_forces_index {d j : Nat}
    (h : d*(d+1) ≤ initialSlopes d j + tailSlopes j) : 4*d ≤ 9*j := by
  have hh := initial_sum d j
  have ht := tail_bound j
  have bound : 2*(d*(d+1)) ≤ 4*(j*(d+1)) + j*j := by
    rw [Nat.mul_assoc 2 j] at hh
    omega
  apply Classical.byContradiction; intro h'
  have h1 : 9*j < 4*d := by omega
  have h2 := Nat.mul_lt_mul_of_pos_right h1 (Nat.succ_pos d)
  have h3 := Nat.mul_le_mul (Nat.le_of_lt h1) (Nat.le_of_lt h1)
  have h4 := Nat.mul_le_mul_left d (Nat.le_succ d)
  rw [Nat.mul_assoc, Nat.mul_assoc] at h2
  rw [Nat.mul_mul_mul_comm, Nat.mul_mul_mul_comm 4] at h3
  change 9*(j*(d+1)) < 4*(d*(d+1)) at h2
  change d*d ≤ d*(d+1) at h4
  clear h hh ht
  omega

/-- Leading-term feasibility is necessary for a count at unbounded primes.
    This even allows more indices than the strict finite surplus test. -/
def PlainCert (d j r b e : Nat) : Prop :=
  d*(d+1) ≤ initialSlopes d j + tailSlopes j ∧
  2*(r*j + 48*(d+j) + 2) ≤ r*d ∧
  64*(r+1+(d+j)) ≤ 2^b ∧ b*9*degree*25*160*r*2 ≤ 2^e

theorem plain_optimal :
    PlainCert 24 11 1682 17 59 ∧ ∀ d j r b e, PlainCert d j r b e → 59 ≤ e := by
  refine ⟨by unfold PlainCert; decide +kernel, ?_⟩
  rintro d j r b e ⟨h,hs,hb,he⟩
  have hj := count_forces_index h
  have hr : 1248 ≤ r := by
    have h1 := Nat.mul_le_mul_left r hj
    apply Classical.byContradiction; intro h'
    have h2 := Nat.mul_le_mul_right d (show r ≤ 1248 by omega)
    rw [Nat.mul_left_comm r 4, Nat.mul_left_comm r 9] at h1
    omega
  have bc : 17 ≤ b := by
    apply Classical.byContradiction; intro h'
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show b ≤ 16 by omega)
    omega
  have hw := Nat.mul_le_mul_right 2 (Nat.mul_le_mul
    (Nat.mul_le_mul_right 160 (Nat.mul_le_mul_right 25
      (Nat.mul_le_mul_right degree (Nat.mul_le_mul_right 9 bc)))) hr)
  have bound : 2^58 < 2^e := Nat.lt_of_lt_of_le
    (show 2^58 < 17*9*degree*25*160*1248*2 by decide) (Nat.le_trans hw he)
  exact Nat.lt_of_not_ge fun he' => Nat.not_le_of_lt bound
    (Nat.pow_le_pow_right (by decide) he')

end ShtukaG2.AbcHall


/-! Squared distance and one-digit tests over the rationals. -/
set_option autoImplicit false

namespace ShtukaG2.AbcHall.Cone

def distSq (xx yy xy : Rat) := xx+yy-2*xy

/-- Algebraic part of the signed curvature formula, before any identification
    of the distance with a profile distance. -/
theorem signed (xx yy zz xy xz yz ww xw : Rat)
    (sum : ww = yy+zz+2*yz) (super : xy+xz ≤ xw) :
    0 ≤ xw-(xy+xz) ∧
    distSq xx ww xw + 2*(xw-(xy+xz)) = distSq xx yy xy + zz - 2*(xz-yz) := by
  unfold distSq
  grind

/-- P is profile energy, T is the energy of the limit, R the energy of the
    nearest point. Its pairing with the limit is R. -/
theorem two_losses (P T R : Rat) (hT : T ≤ P) (hd : 0 ≤ distSq T R R) :
    R ≤ T ∧ R ≤ P ∧ P-R = (P-T)+distSq T R R ∧
    (P = R ↔ T = P ∧ distSq T R R = 0) := by
  unfold distSq at *
  grind

theorem range_criterion (P T R : Rat) (hT : T ≤ P) (hd : 0 ≤ distSq T R R)
    (lift : T = P → distSq T R R = 0) : R = P ↔ T = P := by
  have := two_losses P T R hT hd
  grind

/-- Tripod in polar coordinates. All tags at radius zero denote the same apex. -/
structure Ray where
  tag : Fin 3
  r : Rat
  pos : 0 ≤ r

def pair (x y : Ray) := if x.tag = y.tag then x.r*y.r else -(x.r*y.r)
def energy (x : Ray) := x.r*x.r
def sq (x y : Ray) := distSq (energy x) (energy y) (pair x y)
def unit (i : Fin 3) : Ray := ⟨i,1,by decide +kernel⟩

def join (x y : Ray) : Ray :=
  if x.tag = y.tag then ⟨x.tag,x.r+y.r,Rat.add_nonneg x.pos y.pos⟩
  else if h : y.r ≤ x.r then ⟨x.tag,x.r-y.r,by grind⟩
  else ⟨y.tag,y.r-x.r,by grind⟩

theorem join_energy (y z : Ray) :
    energy (join y z) = energy y+energy z+2*pair y z := by
  unfold energy join pair
  split
  · simp only; grind
  · split <;> simp only <;> grind

theorem support (x y z : Ray) : pair x y + pair x z ≤ pair x (join y z) := by
  have hx := x.pos
  have hy := y.pos
  have hz := z.pos
  have hxy := Rat.mul_nonneg hx hy
  have hxz := Rat.mul_nonneg hx hz
  unfold join
  split
  · simp only [pair]; grind
  · split
    · simp only [pair]; grind
    · simp only [pair]; grind

theorem tripod_law (x y z : Ray) :
    let δ := pair x (join y z) - (pair x y + pair x z)
    0 ≤ δ ∧ sq x (join y z) + 2*δ = sq x y + energy z - 2*(pair x z-pair y z) :=
  signed _ _ _ _ _ _ _ _ (join_energy ..) (support ..)

def gramRow (x : Ray) := pair x (unit 0)+pair x (unit 1)+pair x (unit 2)
theorem gram_control :
    gramRow (unit 0)+gramRow (unit 1)+gramRow (unit 2) = -3 ∧
    pair (unit 0) (join (unit 1) (unit 2)) -
      (pair (unit 0) (unit 1)+pair (unit 0) (unit 2)) = 2 := by decide +kernel

/-- Nearest point in the closed subcone consisting of ray zero. -/
def project (x : Ray) : Ray :=
  if x.tag = 0 then x else ⟨0,0,by decide +kernel⟩

theorem nearest (x y : Ray) (hy : y.tag = 0) :
    (project x).tag = 0 ∧ sq x (project x) ≤ sq x y ∧
    pair x (project x) = energy (project x) := by
  have := Rat.mul_nonneg x.pos y.pos
  have := Rat.mul_nonneg y.pos y.pos
  have h : 0 ≤ (x.r-y.r)*(x.r-y.r) := by
    rcases Rat.le_total (a := 0) (b := x.r-y.r) with w|w
    · exact Rat.mul_nonneg w w
    · have : 0 ≤ y.r-x.r := by grind
      have := Rat.mul_nonneg this this
      grind
  unfold project
  split <;> simp only [sq,distSq,energy,pair] <;> grind

theorem projection_loss (x : Ray) :
    energy x = energy (project x) + sq x (project x) ∧ energy (project x) ≤ energy x := by
  have := Rat.mul_nonneg x.pos x.pos
  unfold project
  split <;> simp only [sq,distSq,energy,pair] <;> grind

theorem nonexpansive (x y : Ray) : sq (project x) (project y) ≤ sq x y := by
  have := Rat.mul_nonneg x.pos y.pos
  have := Rat.mul_nonneg x.pos x.pos
  have := Rat.mul_nonneg y.pos y.pos
  have diff : 0 ≤ (x.r-y.r)*(x.r-y.r) := by
    rcases Rat.le_total (a := x.r) (b := y.r) with w|w
    · have h : 0 ≤ y.r-x.r := by grind
      have := Rat.mul_nonneg h h
      grind
    · have h : 0 ≤ x.r-y.r := by grind
      exact Rat.mul_nonneg h h
  unfold project
  split <;> split <;> simp only [sq,distSq,energy,pair] <;> grind

theorem tripod_extremes :
    energy (unit 1) = 1 ∧ energy (project (unit 1)) = 0 ∧
    energy (project (unit 0)) = 1 := by decide +kernel

theorem tripod_best (c : Rat) :
    (∀ x : Ray, energy (project x) ≤ c*energy x) ↔ 1 ≤ c := by
  constructor
  · intro h
    have hh := h (unit 0)
    rw [tripod_extremes.2.2, show energy (unit 0) = 1 by decide +kernel, Rat.mul_one] at hh
    exact hh
  · intro h x
    have hw := Rat.mul_le_mul_of_nonneg_right h (Rat.mul_nonneg x.pos x.pos)
    rw [Rat.one_mul] at hw
    exact Rat.le_trans (projection_loss x).2 hw

end ShtukaG2.AbcHall.Cone

namespace ShtukaG2.AbcHall.Digit

/-- A normalized single digit has squared energy one. A constant source is
    independent of itself, so any centered point on it is self-orthogonal.
    This record separates the independence and pairing laws from existence. -/
structure DigitLaw (ι : Type) where
  inner : ι → ι → Rat
  indep : ι → ι → Prop
  orthogonal : ∀ i j, indep i j → inner i j = 0
  short : ∀ i, inner i i ≤ 1
  nonneg : ∀ i, 0 ≤ inner i i

theorem constant_drop {ι : Type} (a : DigitLaw ι) (v : ι) (h : a.indep v v) :
    a.inner v v = 0 ∧ a.inner v v < 1 := by
  have := a.orthogonal v v h
  grind

/-- The two values encode a constant observation and the full fair bit.
    The centered outputs at outcomes false and true are (0,0) and (-1,1)
    respectively, with normalized counting measure. -/
def bit (observes outcome : Bool) : Rat :=
  if observes then (if outcome then 1 else -1) else 0

def bitPair (u v : Bool) :=
  (bit u false*bit v false + bit u true*bit v true)/2

def law : DigitLaw Bool where
  inner := bitPair
  indep u v := u = false ∨ v = false
  orthogonal := by intro i j; cases i <;> cases j <;> decide +kernel
  short := by intro i; cases i <;> decide +kernel
  nonneg := by intro i; cases i <;> decide +kernel

theorem bit_centered (u : Bool) : bit u false + bit u true = 0 := by
  cases u <;> decide +kernel

theorem minimal_drop :
    law.inner false false = 0 ∧ law.inner false false < 1 ∧ law.inner true true = 1 :=
  ⟨(constant_drop law false (.inl rfl)).1, (constant_drop law false (.inl rfl)).2,
    by decide +kernel⟩

theorem least_digit_count (n : Nat) (loss : ∃ e : Rat, 0 ≤ e ∧ e < (n : Rat)) : 1 ≤ n := by
  cases n with
  | zero => obtain ⟨e,h,z⟩ := loss; simp at z; grind
  | succ => omega

theorem sharp_contraction (c : Rat) :
    (∀ (ι : Type) (a : DigitLaw ι) (i : ι), a.inner i i ≤ c) ↔ 1 ≤ c := by
  constructor
  · intro h; rw [← minimal_drop.2.2]; exact h Bool law true
  · intro h ι a i; exact Rat.le_trans (a.short i) h

/-- On the equiprobable two-point space every observation either separates
    the points or identifies them. The latter averages the two entries. -/
def observe (separates : Bool) (x y : Rat) : Rat × Rat :=
  if separates then (x,y) else ((x+y)/2,(x+y)/2)
def energy (u : Rat × Rat) := (u.1*u.1+u.2*u.2)/2

theorem observation_loss (s : Bool) (x y : Rat) :
    energy (x,y) - energy (observe s x y) = (if s then 0 else (x-y)*(x-y)/4) ∧
    energy (observe s x y) ≤ energy (x,y) := by
  have h : 0 ≤ (x-y)*(x-y) := by
    rcases Rat.le_total (a := x) (b := y) with w|w
    · have h : 0 ≤ y-x := by grind
      have := Rat.mul_nonneg h h
      grind
    · have h : 0 ≤ x-y := by grind
      exact Rat.mul_nonneg h h
  cases s <;> simp only [energy,observe,Bool.false_eq_true,↓reduceIte] <;> grind

theorem bit_is_observation (s : Bool) :
    observe s (-1) 1 = (bit s false,bit s true) ∧
    energy (observe s (-1) 1) = law.inner s s := by
  cases s <;> decide +kernel

theorem observation_extremes (lo hi : Rat) :
    (∀ s x y, lo * energy (x,y) ≤ energy (observe s x y) ∧
       energy (observe s x y) ≤ hi * energy (x,y)) ↔ lo ≤ 0 ∧ 1 ≤ hi := by
  constructor
  · intro h
    have h1 := (h false (-1) 1).1
    have h2 := (h true (-1) 1).2
    rw [show energy ((-1),1) = 1 by decide +kernel,
      show energy (observe false (-1) 1) = 0 by decide +kernel, Rat.mul_one] at h1
    rw [show energy ((-1),1) = 1 by decide +kernel,
      show energy (observe true (-1) 1) = 1 by decide +kernel, Rat.mul_one] at h2
    exact ⟨h1,h2⟩
  · rintro ⟨hl,hu⟩ s x y
    have pos (u : Rat × Rat) : 0 ≤ energy u := by
      have sq (z : Rat) : 0 ≤ z*z := by
        rcases Rat.le_total (a := 0) (b := z) with w|w
        · exact Rat.mul_nonneg w w
        · have hz : 0 ≤ -z := by grind
          have := Rat.mul_nonneg hz hz
          grind
      have := sq u.1
      have := sq u.2
      unfold energy
      grind
    have h1 := Rat.mul_le_mul_of_nonneg_right hl (pos (x,y))
    have h2 := Rat.mul_le_mul_of_nonneg_right hu (pos (x,y))
    rw [Rat.zero_mul] at h1
    rw [Rat.one_mul] at h2
    exact ⟨Rat.le_trans h1 (pos _),Rat.le_trans (observation_loss s x y).2 h2⟩

end ShtukaG2.AbcHall.Digit
