import CliffordT.PathSum

/-!
# Boolean polynomials and the phase check

A Boolean polynomial is a list of monomial masks, read as an exclusive or of products.
`phaseCheck` decides that a weighted parity sum equals `4 Q` modulo eight.  It uses the
discrete derivative form of `x ⊕ y = x + y - 2xy`: adding variable `k` changes
`Σ w·parity` by `Σ_{k ∈ m} w - 2 Σ_{k ∈ m} w·parity`, so each derivative halves the
modulus and after two derivatives only an affine comparison modulo two remains.
-/

namespace CliffordT

/-- Value of the monomial `m`, zero if `m` mentions a variable at or above `K`. -/
def mon : Nat → Nat → Env → Bool
  | 0, m, _ => Nat.beq m 0
  | k + 1, m, e => if m.testBit k then e k && mon k (m ^^^ 2 ^ k) e else mon k m e

theorem mon_iff {K : Nat} {e : Env} :
    ∀ {m : Nat}, mon K m e = true ↔ ∀ i, m.testBit i = true → i < K ∧ e i = true := by
  induction K with
  | zero =>
    intro m
    simp only [mon, Nat.beq_eq]
    constructor
    · intro h i hi; subst h; simp at hi
    · intro h
      apply Nat.eq_of_testBit_eq
      intro i
      cases hb : m.testBit i with
      | false => simp
      | true => exact absurd (h i hb).1 (by omega)
  | succ k ih =>
    intro m
    simp only [mon]
    split
    · rename_i hk
      rw [Bool.and_eq_true, ih]
      constructor
      · intro ⟨h1, h2⟩ i hi
        by_cases hik : i = k
        · subst hik; exact ⟨by omega, h1⟩
        · have := h2 i (by
            rw [Nat.testBit_xor, Nat.testBit_two_pow, hi]
            have : ¬ k = i := fun h => hik h.symm
            simp [this])
          exact ⟨by omega, this.2⟩
      · intro h
        refine ⟨(h k hk).2, ?_⟩
        intro i hi
        rw [Nat.testBit_xor, Nat.testBit_two_pow] at hi
        by_cases hik : k = i
        · subst hik; simp [hk] at hi
        · simp only [hik, decide_false, Bool.xor_false] at hi
          have := h i hi
          exact ⟨by omega, this.2⟩
    · rename_i hk
      rw [ih]
      constructor
      · intro h i hi; have := h i hi; exact ⟨by omega, this.2⟩
      · intro h i hi
        have := h i hi
        have hne : i ≠ k := fun h' => hk (h' ▸ hi)
        exact ⟨by omega, this.2⟩

theorem mon_congr {K m : Nat} {e e' : Env}
    (h : ∀ i, m.testBit i = true → e i = e' i) : mon K m e = mon K m e' := by
  rw [Bool.eq_iff_iff, mon_iff, mon_iff]
  constructor
  · intro H i hi; rw [← h i hi]; exact H i hi
  · intro H i hi; rw [h i hi]; exact H i hi

theorem mon_or (K a b e) : mon K (a ||| b) e = (mon K a e && mon K b e) := by
  rw [Bool.eq_iff_iff, Bool.and_eq_true, mon_iff, mon_iff, mon_iff]
  simp only [Nat.testBit_or, Bool.or_eq_true]
  constructor
  · intro h; exact ⟨fun i hi => h i (Or.inl hi), fun i hi => h i (Or.inr hi)⟩
  · intro ⟨h1, h2⟩ i hi; rcases hi with hi | hi
    · exact h1 i hi
    · exact h2 i hi

theorem mon_pow (K k e) : mon K (2 ^ k) e = (decide (k < K) && e k) := by
  rw [Bool.eq_iff_iff, Bool.and_eq_true, mon_iff, decide_eq_true_iff]
  constructor
  · intro h; exact h k (by rw [Nat.testBit_two_pow]; simp)
  · intro h i hi
    rw [Nat.testBit_two_pow] at hi
    have : k = i := by simpa using hi
    subst this; exact h

theorem mon_zero (K e) : mon K 0 e = true := by
  rw [mon_iff]; intro i hi; simp at hi

theorem mon_high {K m k : Nat} {e} (h : m.testBit k = true) (hk : K ≤ k) :
    mon K m e = false := by
  cases hm : mon K m e with
  | false => rfl
  | true => have := (mon_iff.mp hm k h).1; omega

/-- Value of a Boolean polynomial. -/
def poly : Nat → List Nat → Env → Bool
  | _, [], _ => false
  | K, m :: Q, e => mon K m e ^^ poly K Q e

theorem poly_append (K P Q e) : poly K (P ++ Q) e = (poly K P e ^^ poly K Q e) := by
  induction P with
  | nil => simp [poly]
  | cons m P ih => simp [poly, ih]

theorem poly_congr {K : Nat} {e e' : Env} {Q : List Nat}
    (h : ∀ m ∈ Q, ∀ i, m.testBit i = true → e i = e' i) : poly K Q e = poly K Q e' := by
  induction Q with
  | nil => rfl
  | cons m Q ih =>
    simp only [poly]
    rw [mon_congr (h m (by simp)), ih (fun q hq => h q (by simp [hq]))]

theorem poly_map_or (K a Q e) :
    poly K (Q.map (a ||| ·)) e = (mon K a e && poly K Q e) := by
  induction Q with
  | nil => simp [poly]
  | cons m Q ih =>
    simp only [List.map_cons, poly, ih, mon_or]
    cases mon K a e <;> simp

/-! ## Derivatives -/

/-- Fast bit test on literals. -/
def bit (m k : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight m k) 1) 1

theorem bit_eq (m k : Nat) : bit m k = m.testBit k := by
  have h : Nat.land (Nat.shiftRight m k) 1 = (m >>> k) &&& 1 := rfl
  have h2 : (m >>> k) &&& 1 = (m >>> k) % 2 := Nat.and_one_is_mod _
  rw [Bool.eq_iff_iff, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff, bit, h, h2,
    Nat.beq_eq, Nat.shiftRight_eq_div_pow]

def sumW : List (Nat × Nat) → Nat
  | [] => 0
  | (_, w) :: R => w + sumW R

/-- Weighted parities whose mask contains variable `k`. -/
def withVar (k : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (m, w) :: R => if bit m k then (m, w) :: withVar k R else withVar k R

/-- Derivative of a Boolean polynomial in variable `k`. -/
def deriv (k : Nat) : List Nat → List Nat
  | [] => []
  | m :: Q => if bit m k then Nat.xor m (2 ^ k) :: deriv k Q else deriv k Q

theorem phaseSum_succ (k R e) :
    phaseSum (k + 1) R e + (if e k then 2 * phaseSum k (withVar k R) e else 0)
      = phaseSum k R e + (if e k then sumW (withVar k R) else 0) := by
  induction R with
  | nil => simp [phaseSum, withVar, sumW]
  | cons p R ih =>
    obtain ⟨m, w⟩ := p
    simp only [phaseSum, withVar, dot, bit_eq]
    cases he : e k <;> cases hb : m.testBit k <;> cases hd : dot k m e <;>
      simp_all [phaseSum, sumW] <;> omega

theorem poly_succ (k Q e) :
    poly (k + 1) Q e = (poly k Q e ^^ (e k && poly k (deriv k Q) e)) := by
  induction Q with
  | nil => simp [poly, deriv]
  | cons m Q ih =>
    simp only [poly, deriv, mon, bit_eq, ih]
    cases hb : m.testBit k with
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      cases mon k m e <;> cases poly k Q e <;> cases e k <;>
        cases poly k (deriv k Q) e <;> rfl
    | true =>
      have h0 : mon k m e = false := mon_high hb (Nat.le_refl _)
      have hx : Nat.xor m (2 ^ k) = m ^^^ 2 ^ k := rfl
      simp only [ite_true, poly, h0, hx]
      cases mon k (m ^^^ 2 ^ k) e <;> cases poly k Q e <;> cases e k <;>
        cases poly k (deriv k Q) e <;> rfl

/-! ## Affine comparison modulo two -/

def oddMask : List (Nat × Nat) → Nat
  | [] => 0
  | (m, w) :: R => if Nat.beq (w % 2) 1 then Nat.xor m (oddMask R) else oddMask R

theorem phaseSum_mod_two (k R e) :
    phaseSum k R e % 2 = (dot k (oddMask R) e).toNat := by
  induction R with
  | nil => simp [phaseSum, oddMask, dot_zero_mask]
  | cons p R ih =>
    obtain ⟨m, w⟩ := p
    have hx : Nat.xor m (oddMask R) = m ^^^ oddMask R := rfl
    simp only [phaseSum, oddMask, hx]
    cases hw : Nat.beq (w % 2) 1 with
    | true =>
      have hw' := Nat.eq_of_beq_eq_true hw
      simp only [ite_true, dot_xor]
      cases h1 : dot k m e <;> cases h2 : dot k (oddMask R) e <;> simp_all <;> omega
    | false =>
      have hw' := Nat.ne_of_beq_eq_false hw
      simp only [Bool.false_eq_true, ite_false]
      cases h1 : dot k m e <;> cases h2 : dot k (oddMask R) e <;> simp_all <;> omega
where
  dot_zero_mask : dot k 0 e = false := by
    induction k with
    | zero => rfl
    | succ k ih => simp [dot, ih]

/-- Parity mask of a Boolean polynomial of degree at most one below `K`.  Monomials at or
above `2^K` vanish there; the constant monomial is read as variable `0`. -/
def linMask (K : Nat) : List Nat → Option Nat
  | [] => some 0
  | m :: Q =>
    match linMask K Q with
    | none => none
    | some r =>
      if Nat.beq m 0 then some (Nat.xor 1 r)
      else if Nat.ble (2 ^ K) m then some r
      else if Nat.beq (2 ^ Nat.log2 m) m then some (Nat.xor m r)
      else none

theorem dot_one {K e} (hK : 0 < K) (he : e 0 = true) : dot K 1 e = true := by
  have := dot_pow K 0 e
  rw [Nat.pow_zero] at this
  simp [this, hK, he]

theorem linMask_sound {K : Nat} {e : Env} (hK : 0 < K) (he : e 0 = true) :
    ∀ {Q r}, linMask K Q = some r → poly K Q e = dot K r e := by
  intro Q
  induction Q with
  | nil =>
    intro r h
    simp only [linMask, Option.some.injEq] at h
    subst h
    exact (phaseSum_mod_two.dot_zero_mask K e).symm
  | cons m Q ih =>
    intro r h
    simp only [linMask] at h
    split at h
    case h_1 => cases h
    rename_i r' hr'
    have ih' := ih hr'
    have hx : ∀ a b : Nat, Nat.xor a b = a ^^^ b := fun _ _ => rfl
    simp only [hx] at h
    split at h
    · rename_i h0
      have h0 := Nat.eq_of_beq_eq_true h0
      cases h
      simp only [poly, h0, mon_zero, ih', dot_xor, dot_one hK he]
    · split at h
      · rename_i h1
        have h1 := Nat.le_of_ble_eq_true h1
        cases h
        obtain ⟨i, hi, hb⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow h1
        simp only [poly, mon_high hb hi, Bool.false_xor, ih']
      · split at h
        · rename_i h1 h2
          have h1 : m < 2 ^ K := by
            rcases Nat.lt_or_ge m (2 ^ K) with h' | h'
            · exact h'
            · exact absurd (Nat.ble_eq_true_of_le h') h1
          have h2 := Nat.eq_of_beq_eq_true h2
          cases h
          have hl : Nat.log2 m < K := by
            apply (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).mp
            rw [h2]; exact h1
          have hm : mon K m e = dot K m e := by
            rw [← h2, mon_pow, dot_pow]
          simp only [poly, ih', dot_xor, hm]
        · cases h

/-- `c + Σ w·parity ≡ Q (mod 2)` below variable `K`. -/
def check2 (K c : Nat) (R : List (Nat × Nat)) (Q : List Nat) : Bool :=
  match linMask K Q with
  | none => false
  | some r => Nat.beq (Nat.xor (Nat.xor (c % 2) (oddMask R)) r % 2 ^ K) 0

theorem check2_sound {K c R Q} {e : Env} (hK : 0 < K) (he : e 0 = true)
    (h : check2 K c R Q = true) :
    (c + phaseSum K R e) % 2 = (poly K Q e).toNat := by
  unfold check2 at h
  split at h
  case h_1 => cases h
  rename_i r hr
  have hx : ∀ a b : Nat, Nat.xor a b = a ^^^ b := fun _ _ => rfl
  have h := Nat.eq_of_beq_eq_true h
  simp only [hx] at h
  have hz : dot K (c % 2 ^^^ oddMask R ^^^ r) e = false := by
    have : ∀ k, k ≤ K → dot k (c % 2 ^^^ oddMask R ^^^ r) e = false := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have hb := Nat.testBit_mod_two_pow (c % 2 ^^^ oddMask R ^^^ r) K k
        rw [h] at hb
        have hkK : k < K := hk
        simp only [Nat.zero_testBit, hkK, decide_true, Bool.true_and] at hb
        simp only [dot, ← hb, ih (by omega), Bool.false_and, Bool.xor_self]
    exact this K (Nat.le_refl _)
  rw [dot_xor, dot_xor, ← linMask_sound hK he hr] at hz
  have h2 := phaseSum_mod_two K R e
  have hc : (dot K (c % 2) e).toNat = c % 2 := by
    rcases Nat.mod_two_eq_zero_or_one c with h' | h' <;> rw [h']
    · rw [phaseSum_mod_two.dot_zero_mask]; rfl
    · rw [dot_one hK he]; rfl
  rw [Nat.add_mod, h2, ← hc]
  revert hz
  cases dot K (c % 2) e <;> cases dot K (oddMask R) e <;> cases poly K Q e <;> simp

/-! ## Modulo four and eight -/

/-- Parity of the number of monomials below variable `1`. -/
def cnt : List Nat → Bool
  | [] => false
  | m :: Q => Nat.ble m 1 ^^ cnt Q

theorem poly_one {e : Env} (he : e 0 = true) (Q) : poly 1 Q e = cnt Q := by
  induction Q with
  | nil => rfl
  | cons m Q ih =>
    simp only [poly, cnt, ih]
    congr 1
    rw [Bool.eq_iff_iff, mon_iff, Nat.ble_eq]
    constructor
    · intro h
      have : m < 2 ^ 1 := by
        apply Nat.lt_pow_two_of_testBit
        intro i hi
        cases hb : m.testBit i with
        | false => rfl
        | true => have := (h i hb).1; omega
      omega
    · intro h i hi
      by_cases h0 : i = 0
      · subst h0; exact ⟨by omega, he⟩
      · have : m < 2 ^ i := Nat.lt_of_lt_of_le (by omega : m < 2 ^ 1)
          (Nat.pow_le_pow_right (by decide) (by omega))
        rw [Nat.testBit_lt_two_pow this] at hi; cases hi

theorem phaseSum_one {e : Env} (he : e 0 = true) (R) :
    phaseSum 1 R e = sumW (withVar 0 R) := by
  have h : phaseSum 1 R e + _ = _ := phaseSum_succ 0 R e
  have h0 : ∀ R, phaseSum 0 R e = 0 := by
    intro R; induction R with
    | nil => rfl
    | cons p R ih => simp [phaseSum, dot, ih]
  simp only [he, ite_true, h0] at h
  omega

/-- All `k` with `1 ≤ k < K` satisfy `f`. -/
def allVars : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | k + 1, f => (Nat.beq k 0 || f k) && allVars k f

theorem allVars_sound {f : Nat → Bool} :
    ∀ {K}, allVars K f = true → ∀ k, 1 ≤ k → k < K → f k = true := by
  intro K
  induction K with
  | zero => intro _ k _ h; omega
  | succ K ih =>
    intro h k h1 h2
    simp only [allVars, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at h
    by_cases hk : k = K
    · subst hk; rcases h.1 with h' | h'
      · omega
      · exact h'
    · exact ih h.2 k h1 (by omega)

/-- `c - Σ w·parity ≡ 2 Q (mod 4)` below variable `K`. -/
def check4 (K c : Nat) (R : List (Nat × Nat)) (Q : List Nat) : Bool :=
  Nat.beq ((c + 3 * sumW (withVar 0 R)) % 4) (2 * (cnt Q).toNat) &&
  allVars K fun k =>
    let R' := withVar k R
    let W := sumW R'
    Nat.beq (W % 2) 0 && check2 k (W / 2) R' (deriv k Q)

theorem check4_sound {K c R Q} {e : Env} (hK : 0 < K) (he : e 0 = true)
    (h : check4 K c R Q = true) :
    (c + 3 * phaseSum K R e) % 4 = 2 * (poly K Q e).toNat := by
  simp only [check4, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨h1, h2⟩ := h
  have hs := allVars_sound h2
  have : ∀ k, 1 ≤ k → k ≤ K → (c + 3 * phaseSum k R e) % 4 = 2 * (poly k Q e).toNat := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro _ hkK
      by_cases hk0 : k = 0
      · subst hk0
        rw [show 0 + 1 = 1 from rfl, phaseSum_one he, poly_one he]; exact h1
      have hk : 1 ≤ k := by omega
      have ih := ih hk (by omega)
      have hs := hs k hk (by omega)
      simp only [Bool.and_eq_true, Nat.beq_eq] at hs
      have h2 := check2_sound (e := e) hk he hs.2
      have h3 := phaseSum_succ k R e
      rw [poly_succ]
      cases hek : e k <;> cases hq : poly k Q e <;> cases hd : poly k (deriv k Q) e <;>
        simp_all <;> omega
  exact this K hK (Nat.le_refl _)

/-- The derivative in variable `k` matches modulo eight. -/
def check8Var (R : List (Nat × Nat)) (Q : List Nat) (k : Nat) : Bool :=
  let R' := withVar k R
  let W := sumW R'
  Nat.beq (W % 2) 0 && check4 k (W / 2) R' (deriv k Q)

def check8Base (R : List (Nat × Nat)) (Q : List Nat) : Bool :=
  Nat.beq (sumW (withVar 0 R) % 8) (4 * (cnt Q).toNat)

/-- **Phase-polynomial soundness.**  The base value and every derivative determine the
weighted parity sum: it equals `4 Q` modulo eight on every assignment. -/
theorem check8_sound {K R Q} {e : Env} (hK : 0 < K) (he : e 0 = true)
    (h1 : check8Base R Q = true) (hs : ∀ k, 1 ≤ k → k < K → check8Var R Q k = true) :
    phaseSum K R e % 8 = 4 * (poly K Q e).toNat := by
  have h1 := Nat.eq_of_beq_eq_true h1
  have : ∀ k, 1 ≤ k → k ≤ K → phaseSum k R e % 8 = 4 * (poly k Q e).toNat := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro _ hkK
      by_cases hk0 : k = 0
      · subst hk0
        rw [show 0 + 1 = 1 from rfl, phaseSum_one he, poly_one he]; exact h1
      have hk : 1 ≤ k := by omega
      have ih := ih hk (by omega)
      have hs := hs k hk (by omega)
      simp only [check8Var, Bool.and_eq_true, Nat.beq_eq] at hs
      have h2 := check4_sound (e := e) hk he hs.2
      have h3 := phaseSum_succ k R e
      rw [poly_succ]
      cases hek : e k <;> cases hq : poly k Q e <;> cases hd : poly k (deriv k Q) e <;>
        simp_all <;> omega
  exact this K hK (Nat.le_refl _)

/-! ## Normal forms and substitution -/

/-- Insert a monomial into a sorted list, cancelling a duplicate. -/
def ins (m : Nat) : List Nat → List Nat
  | [] => [m]
  | x :: xs => if Nat.blt m x then m :: x :: xs else if Nat.beq m x then xs else x :: ins m xs

theorem poly_ins (K m Q e) : poly K (ins m Q) e = (mon K m e ^^ poly K Q e) := by
  induction Q with
  | nil => rfl
  | cons x Q ih =>
    simp only [ins]
    split
    · rfl
    · split
      · rename_i h
        have h := Nat.eq_of_beq_eq_true h
        subst h
        simp [poly]
      · simp only [poly, ih]
        cases mon K x e <;> cases mon K m e <;> cases poly K Q e <;> rfl

/-- Exclusive or of polynomials. -/
def addP : List Nat → List Nat → List Nat
  | [], Q => Q
  | m :: P, Q => ins m (addP P Q)

theorem poly_addP (K P Q e) : poly K (addP P Q) e = (poly K P e ^^ poly K Q e) := by
  induction P with
  | nil => simp [addP, poly]
  | cons m P ih => simp [addP, poly, poly_ins, ih]

/-- Product of polynomials. -/
def mulP : List Nat → List Nat → List Nat
  | [], _ => []
  | m :: P, Q => addP (Q.map (Nat.lor m)) (mulP P Q)

theorem poly_mulP (K P Q e) : poly K (mulP P Q) e = (poly K P e && poly K Q e) := by
  induction P with
  | nil => simp [mulP, poly]
  | cons m P ih =>
    have : Q.map (Nat.lor m) = Q.map (m ||| ·) := rfl
    simp only [mulP, poly, poly_addP, ih, this, poly_map_or]
    cases mon K m e <;> cases poly K P e <;> cases poly K Q e <;> rfl

/-- The table `A` gives, for each path variable, its polynomial in the coordinates `X`. -/
def Rep (N : Nat) (A : List (List Nat)) (X e : Env) : Prop :=
  ∀ i, e i = poly N (A.getD i []) X

/-- Substitute the table into one monomial. -/
def substMon : List (List Nat) → Nat → Option (List Nat)
  | [], m => if Nat.beq m 0 then some [0] else none
  | a :: as, m =>
    if Nat.beq m 0 then some [0] else
    match substMon as (m / 2) with
    | none => none
    | some p => some (if Nat.beq (m % 2) 1 then mulP a p else p)

theorem substMon_sound {N : Nat} {X : Env} :
    ∀ {A : List (List Nat)} {m : Nat} {p : List Nat},
    substMon A m = some p → ∀ {e : Env}, Rep N A X e → ∀ {K}, m < 2 ^ K →
    mon K m e = poly N p X := by
  intro A
  induction A with
  | nil =>
    intro m p h e _ K _
    simp only [substMon] at h
    split at h
    · rename_i h0
      have h0 := Nat.eq_of_beq_eq_true h0
      cases h; subst h0; simp [mon_zero, poly]
    · cases h
  | cons a A ih =>
    intro m p h e hr K hm
    simp only [substMon] at h
    split at h
    · rename_i h0
      have h0 := Nat.eq_of_beq_eq_true h0
      cases h; subst h0; simp [mon_zero, poly]
    · rename_i hm0
      split at h
      case h_1 => cases h
      rename_i q hq
      cases h
      have hr' : Rep N A X (fun i => e (i + 1)) := by
        intro i; have := hr (i + 1); simpa using this
      cases K with
      | zero =>
        exfalso; apply hm0
        have : m = 0 := by simpa using hm
        subst this; rfl
      | succ K =>
        have ih' := ih hq hr' (K := K) (by rw [Nat.pow_succ] at hm; omega)
        have e0 : e 0 = poly N a X := by simpa using hr 0
        have split0 : mon (K + 1) m e
            = ((!m.testBit 0 || e 0) && mon K (m / 2) (fun i => e (i + 1))) := by
          rw [Bool.eq_iff_iff, Bool.and_eq_true, mon_iff, mon_iff]
          constructor
          · intro h
            constructor
            · cases hb : m.testBit 0 with
              | false => rfl
              | true => simp [(h 0 hb).2]
            · intro i hi
              have := h (i + 1) (by rw [Nat.testBit_succ]; exact hi)
              exact ⟨by omega, this.2⟩
          · intro ⟨h1, h2⟩ i hi
            cases i with
            | zero => exact ⟨by omega, by simpa [hi] using h1⟩
            | succ i =>
              rw [Nat.testBit_succ] at hi
              have := h2 i hi
              exact ⟨by omega, this.2⟩
        rw [split0, ih', e0, Nat.testBit_zero]
        by_cases hb : m % 2 = 1
        · simp [hb, poly_mulP]
        · have : Nat.beq (m % 2) 1 = false := by
            cases h' : Nat.beq (m % 2) 1 with
            | false => rfl
            | true => exact absurd (Nat.eq_of_beq_eq_true h') hb
          simp only [this, hb]; simp

/-- Substitute the table into a polynomial. -/
def substPoly (A : List (List Nat)) : List Nat → Option (List Nat)
  | [] => some []
  | m :: Q =>
    match substMon A m, substPoly A Q with
    | some p, some q => some (addP p q)
    | _, _ => none

theorem substPoly_sound {N : Nat} {X e : Env} {A : List (List Nat)} (hr : Rep N A X e)
    {K : Nat} : ∀ {Q q}, substPoly A Q = some q → (∀ m ∈ Q, m < 2 ^ K) →
    poly K Q e = poly N q X := by
  intro Q
  induction Q with
  | nil => intro q h _; cases h; rfl
  | cons m Q ih =>
    intro q h hK
    simp only [substPoly] at h
    split at h
    case h_2 => cases h
    rename_i p q' hp hq
    cases h
    simp only [poly, poly_addP, ih hq (fun m hm => hK m (by simp [hm])),
      substMon_sound hp hr (hK m (by simp))]

/-- Substitute the table into an affine row. -/
def substRow : List (List Nat) → Nat → Option (List Nat)
  | [], m => if Nat.beq m 0 then some [] else none
  | a :: as, m =>
    match substRow as (m / 2) with
    | none => none
    | some p => some (if Nat.beq (m % 2) 1 then addP a p else p)

theorem dot_low (K m e) :
    dot (K + 1) m e = ((m.testBit 0 && e 0) ^^ dot K (m / 2) (fun i => e (i + 1))) := by
  induction K with
  | zero => simp [dot]
  | succ k ih =>
    rw [dot, ih, dot, Nat.testBit_succ]
    cases (m / 2).testBit k <;> cases m.testBit 0 <;> cases e 0 <;> cases e (k + 1) <;>
      cases dot k (m / 2) (fun i => e (i + 1)) <;> rfl

theorem substRow_sound {N : Nat} {X : Env} :
    ∀ {A : List (List Nat)} {m : Nat} {p : List Nat},
    substRow A m = some p → ∀ {e : Env}, Rep N A X e → ∀ {K}, m < 2 ^ K →
    dot K m e = poly N p X := by
  intro A
  induction A with
  | nil =>
    intro m p h e _ K _
    simp only [substRow] at h
    split at h
    · rename_i h0
      have h0 := Nat.eq_of_beq_eq_true h0
      cases h; subst h0; exact phaseSum_mod_two.dot_zero_mask K e
    · cases h
  | cons a A ih =>
    intro m p h e hr K hm
    simp only [substRow] at h
    split at h
    case h_1 => cases h
    rename_i q hq
    cases h
    have hr' : Rep N A X (fun i => e (i + 1)) := by
      intro i; have := hr (i + 1); simpa using this
    have e0 : e 0 = poly N a X := by simpa using hr 0
    cases K with
    | zero =>
      have : m = 0 := by simpa using hm
      subst this
      have := ih hq hr' (K := 0) (by simp)
      simp only [dot] at this ⊢
      simpa using this
    | succ K =>
      have ih' := ih hq hr' (K := K) (by rw [Nat.pow_succ] at hm; omega)
      rw [dot_low, ih', e0, Nat.testBit_zero]
      by_cases hb : m % 2 = 1
      · simp [hb, poly_addP]
      · have : Nat.beq (m % 2) 1 = false := by
          cases h' : Nat.beq (m % 2) 1 with
          | false => rfl
          | true => exact absurd (Nat.eq_of_beq_eq_true h') hb
        simp only [this, hb]; simp

end CliffordT
