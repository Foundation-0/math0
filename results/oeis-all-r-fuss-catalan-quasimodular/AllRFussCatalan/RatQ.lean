/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.

  Exact normalized rationals `RatQ`, abstract commutative ℚ-algebras `CommQAlg`,
  and exact rational binomial / Fuss-Catalan combinatorics.

  Pure Lean 4 `Init` only — ZERO Mathlib, ZERO `Classical.choice`, ZERO `Quot.sound`.
-/

module


@[expose] public section

namespace AllRFussCatalan

/-! ### Fuel-recursive Extended Euclidean Algorithm (zero `Quot.sound`, zero `Classical.choice`) -/

def gcdFuel : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | _ + 1, a, 0 => a
  | fuel + 1, a, b => gcdFuel fuel b (a % b)

def egcdFuel : Nat → Nat → Nat → Nat × Int × Int
  | 0, a, _ => (a, 1, 0)
  | _ + 1, a, 0 => (a, 1, 0)
  | fuel + 1, a, b =>
    let r := egcdFuel fuel b (a % b)
    (r.1, r.2.2, r.2.1 - r.2.2 * ((a / b : Nat) : Int))

/-- Fuel-bounded Euclidean GCD with purely structural induction proofs. -/
def myGcd (a b : Nat) : Nat := gcdFuel (b + 1) a b

theorem egcdFuel_fst (fuel a b : Nat) : (egcdFuel fuel a b).1 = gcdFuel fuel a b := by
  induction fuel generalizing a b with
  | zero => rfl
  | succ f ih =>
    cases b with
    | zero => rfl
    | succ b' => exact ih (b' + 1) (a % (b' + 1))

theorem gcdFuel_dvd (fuel a b : Nat) (h : b < fuel) :
    gcdFuel fuel a b ∣ a ∧ gcdFuel fuel a b ∣ b := by
  induction fuel generalizing a b with
  | zero => exact False.elim (Nat.not_lt_zero b h)
  | succ f ih =>
    cases b with
    | zero => exact ⟨Nat.dvd_refl a, Nat.dvd_zero a⟩
    | succ b' =>
      have hmod : a % (b' + 1) < b' + 1 := Nat.mod_lt a (Nat.succ_pos b')
      have hlt : a % (b' + 1) < f := Nat.lt_of_lt_of_le hmod (Nat.le_of_lt_succ h)
      have ⟨hdb, hdm⟩ := ih (b' + 1) (a % (b' + 1)) hlt
      have hda : gcdFuel f (b' + 1) (a % (b' + 1)) ∣ a := by
        have hdiv := Nat.div_add_mod a (b' + 1)
        have hsum : gcdFuel f (b' + 1) (a % (b' + 1)) ∣ (b' + 1) * (a / (b' + 1)) + a % (b' + 1) :=
          Nat.dvd_add (Nat.dvd_mul_right_of_dvd hdb (a / (b' + 1))) hdm
        rwa [hdiv] at hsum
      exact ⟨hda, hdb⟩

theorem dvd_gcdFuel (fuel a b d : Nat) (h : b < fuel) (ha : d ∣ a) (hb : d ∣ b) :
    d ∣ gcdFuel fuel a b := by
  induction fuel generalizing a b with
  | zero => exact False.elim (Nat.not_lt_zero b h)
  | succ f ih =>
    cases b with
    | zero => exact ha
    | succ b' =>
      have hmod : a % (b' + 1) < b' + 1 := Nat.mod_lt a (Nat.succ_pos b')
      have hlt : a % (b' + 1) < f := Nat.lt_of_lt_of_le hmod (Nat.le_of_lt_succ h)
      have hdm : d ∣ a % (b' + 1) := by
        have hdiv := Nat.div_add_mod a (b' + 1)
        have hmul : d ∣ (b' + 1) * (a / (b' + 1)) := Nat.dvd_mul_right_of_dvd hb (a / (b' + 1))
        exact (Nat.dvd_add_right hmul).mp (by rw [hdiv]; exact ha)
      exact ih (b' + 1) (a % (b' + 1)) hlt hb hdm

theorem egcdFuel_bezout (fuel a b : Nat) (h : b < fuel) :
    ((egcdFuel fuel a b).1 : Int) =
      (egcdFuel fuel a b).2.1 * (a : Int) + (egcdFuel fuel a b).2.2 * (b : Int) := by
  induction fuel generalizing a b with
  | zero => exact False.elim (Nat.not_lt_zero b h)
  | succ f ih =>
    cases b with
    | zero =>
      change (a : Int) = 1 * (a : Int) + 0 * (0 : Int)
      rw [Int.one_mul, Int.zero_mul, Int.add_zero]
    | succ b' =>
      have hmod : a % (b' + 1) < b' + 1 := Nat.mod_lt a (Nat.succ_pos b')
      have hlt : a % (b' + 1) < f := Nat.lt_of_lt_of_le hmod (Nat.le_of_lt_succ h)
      have hih := ih (b' + 1) (a % (b' + 1)) hlt
      let r := egcdFuel f (b' + 1) (a % (b' + 1))
      have hdiv_nat : (b' + 1) * (a / (b' + 1)) + a % (b' + 1) = a := Nat.div_add_mod a (b' + 1)
      have hdiv_int : ((a % (b' + 1) : Nat) : Int) =
          (a : Int) - ((a / (b' + 1) : Nat) : Int) * ((b' + 1 : Nat) : Int) := by
        have h1 : ((b' + 1 : Nat) : Int) * ((a / (b' + 1) : Nat) : Int) + ((a % (b' + 1) : Nat) : Int) = (a : Int) := by
          rw [← Int.natCast_mul, ← Int.natCast_add, hdiv_nat]
        have h2 : ((a / (b' + 1) : Nat) : Int) * ((b' + 1 : Nat) : Int) =
            ((b' + 1 : Nat) : Int) * ((a / (b' + 1) : Nat) : Int) := Int.mul_comm _ _
        rw [h2, ← h1, Int.add_comm, Int.add_sub_cancel]
      change (r.1 : Int) = r.2.2 * (a : Int) + (r.2.1 - r.2.2 * ((a / (b' + 1) : Nat) : Int)) * ((b' + 1 : Nat) : Int)
      have hih' : (r.1 : Int) = r.2.1 * ((b' + 1 : Nat) : Int) + r.2.2 * ((a % (b' + 1) : Nat) : Int) := hih
      rw [hih', hdiv_int, Int.mul_sub, Int.sub_mul]
      have hassoc : r.2.2 * (((a / (b' + 1) : Nat) : Int) * ((b' + 1 : Nat) : Int)) =
          r.2.2 * ((a / (b' + 1) : Nat) : Int) * ((b' + 1 : Nat) : Int) := (Int.mul_assoc _ _ _).symm
      rw [hassoc]
      simp only [Int.sub_eq_add_neg, Int.add_left_comm]

theorem myGcd_dvd_left (a b : Nat) : myGcd a b ∣ a :=
  (gcdFuel_dvd (b + 1) a b (Nat.lt_succ_self b)).1

theorem myGcd_dvd_right (a b : Nat) : myGcd a b ∣ b :=
  (gcdFuel_dvd (b + 1) a b (Nat.lt_succ_self b)).2

theorem dvd_myGcd {a b d : Nat} (ha : d ∣ a) (hb : d ∣ b) : d ∣ myGcd a b :=
  dvd_gcdFuel (b + 1) a b d (Nat.lt_succ_self b) ha hb

theorem myGcd_pos_of_pos_right (a b : Nat) (hb : 0 < b) : 0 < myGcd a b := by
  have hdvd : myGcd a b ∣ b := myGcd_dvd_right a b
  cases hg : myGcd a b with
  | zero =>
    rw [hg] at hdvd
    have hb0 : b = 0 := Nat.zero_dvd.mp hdvd
    rw [hb0] at hb
    exact False.elim (Nat.not_lt_zero 0 hb)
  | succ k => exact Nat.succ_pos k

theorem myGcd_one_right (a : Nat) : myGcd a 1 = 1 := by
  have hdvd : myGcd a 1 ∣ 1 := myGcd_dvd_right a 1
  exact Nat.eq_one_of_dvd_one hdvd

theorem myGcd_bezout (a b : Nat) :
    ∃ x y : Int, (myGcd a b : Int) = x * (a : Int) + y * (b : Int) := by
  refine ⟨(egcdFuel (b + 1) a b).2.1, (egcdFuel (b + 1) a b).2.2, ?_⟩
  have h1 := egcdFuel_bezout (b + 1) a b (Nat.lt_succ_self b)
  rw [egcdFuel_fst] at h1
  exact h1

theorem myGcd_div_eq_one (a b : Nat) (hb : 0 < b) :
    myGcd (a / myGcd a b) (b / myGcd a b) = 1 := by
  let g := myGcd a b
  have hg : 0 < g := myGcd_pos_of_pos_right a b hb
  have h1 : g ∣ a := myGcd_dvd_left a b
  have h2 : g ∣ b := myGcd_dvd_right a b
  let d := myGcd (a / g) (b / g)
  have hd1 : d ∣ a / g := myGcd_dvd_left (a / g) (b / g)
  have hd2 : d ∣ b / g := myGcd_dvd_right (a / g) (b / g)
  have hga : g * d ∣ a := by
    rcases hd1 with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have ha : g * (a / g) = a := Nat.mul_div_cancel' h1
    rw [← ha, hk, Nat.mul_assoc]
  have hgb : g * d ∣ b := by
    rcases hd2 with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hbv : g * (b / g) = b := Nat.mul_div_cancel' h2
    rw [← hbv, hk, Nat.mul_assoc]
  have hgd : g * d ∣ g := dvd_myGcd hga hgb
  rcases hgd with ⟨k, hk⟩
  have hdk : d * k = 1 := by
    have hmul : g * (d * k) = g * 1 := by
      rw [← Nat.mul_assoc, ← hk, Nat.mul_one]
    exact Nat.eq_of_mul_eq_mul_left hg hmul
  exact Nat.eq_one_of_mul_eq_one_right hdk

theorem dvd_of_coprime_dvd_mul {a b c : Nat} (hcop : myGcd a b = 1) (hdvd : b ∣ a * c) :
    b ∣ c := by
  rcases myGcd_bezout a b with ⟨x, y, hbez⟩
  rw [hcop] at hbez
  rcases hdvd with ⟨k, hk⟩
  have hki : (a : Int) * (c : Int) = (b : Int) * (k : Int) := by
    rw [← Int.natCast_mul, ← Int.natCast_mul, hk]
  have hc_int : (c : Int) = (b : Int) * (x * (k : Int) + y * (c : Int)) := by
    calc
      (c : Int) = ((1 : Nat) : Int) * (c : Int) := (Int.one_mul _).symm
      _ = (x * (a : Int) + y * (b : Int)) * (c : Int) := by rw [← hbez]
      _ = x * ((a : Int) * (c : Int)) + y * (b : Int) * (c : Int) := by
          rw [Int.add_mul, Int.mul_assoc]
      _ = x * ((b : Int) * (k : Int)) + y * (b : Int) * (c : Int) := by rw [hki]
      _ = (b : Int) * (x * (k : Int) + y * (c : Int)) := by
          rw [Int.mul_add]
          simp only [Int.mul_assoc, Int.mul_left_comm]
  have hb_dvd_int : (b : Int) ∣ (c : Int) := ⟨x * (k : Int) + y * (c : Int), hc_int⟩
  exact Int.ofNat_dvd.mp hb_dvd_int

/-- Exact reduced rational number `num / den` with `den > 0` and `myGcd |num| den = 1`. -/
structure RatQ where
  num : Int
  den : Nat
  den_pos : 0 < den
  reduced : myGcd num.natAbs den = 1
  deriving DecidableEq, Repr

namespace RatQ

theorem natAbs_ediv_nat (n : Int) (g : Nat) (h : g ∣ n.natAbs) :
    (n / (g : Int)).natAbs = n.natAbs / g := by
  cases n with
  | ofNat m =>
    change ((m : Int) / (g : Int)).natAbs = m / g
    rw [← Int.natCast_ediv]
    rfl
  | negSucc m =>
    have hg0 : g ≠ 0 := by
      intro h0
      subst h0
      have : (Int.negSucc m).natAbs = 0 := Nat.zero_dvd.mp h
      simp [Int.natAbs] at this
    have hmul : g * ((m + 1) / g) = m + 1 := Nat.mul_div_cancel' h
    have hdiv : Int.negSucc m / (g : Int) = -(((m + 1) / g : Nat) : Int) := by
      have hneg : Int.negSucc m = -((m + 1 : Nat) : Int) := rfl
      rw [hneg]
      have h1 : ((m + 1 : Nat) : Int) = (g : Int) * (((m + 1) / g : Nat) : Int) := by
        rw [← Int.natCast_mul, hmul]
      have hfactor : -((m + 1 : Nat) : Int) = (g : Int) * (-(((m + 1) / g : Nat) : Int)) := by
        rw [h1, Int.mul_neg]
      rw [hfactor]
      have hg_int : (g : Int) ≠ 0 := fun h0 => hg0 (Int.ofNat.inj h0)
      rw [Int.mul_comm, Int.mul_ediv_cancel _ hg_int]
    rw [hdiv, Int.natAbs_neg, Int.natAbs_natCast]
    rfl

theorem mul_div_gcd_int (n : Int) (g : Nat) (h : g ∣ n.natAbs) :
    (n / (g : Int)) * (g : Int) = n := by
  cases n with
  | ofNat m =>
    have hm : (m / g) * g = m := Nat.div_mul_cancel h
    change ((m : Int) / (g : Int)) * (g : Int) = (m : Int)
    rw [← Int.natCast_ediv, ← Int.natCast_mul, hm]
  | negSucc m =>
    have hm : ((m + 1) / g) * g = m + 1 := Nat.div_mul_cancel h
    have hneg : Int.negSucc m = -((m + 1 : Nat) : Int) := rfl
    have hg0 : g ≠ 0 := by
      intro h0
      subst h0
      have : (Int.negSucc m).natAbs = 0 := Nat.zero_dvd.mp h
      simp [Int.natAbs] at this
    have h1 : ((m + 1 : Nat) : Int) = (((m + 1) / g : Nat) : Int) * (g : Int) := by
      rw [← Int.natCast_mul, hm]
    have hfactor : -((m + 1 : Nat) : Int) = (-(((m + 1) / g : Nat) : Int)) * (g : Int) := by
      rw [h1, Int.neg_mul]
    rw [hneg, hfactor]
    have hg_int : (g : Int) ≠ 0 := fun h0 => hg0 (Int.ofNat.inj h0)
    rw [Int.mul_ediv_cancel _ hg_int]

/-- Construct a reduced rational from `(n, d)` with `d > 0`. -/
def mkNorm (n : Int) (d : Nat) (hd : 0 < d) : RatQ :=
  let g := myGcd n.natAbs d
  { num := n / (g : Int)
    den := d / g
    den_pos := by
      have hg : 0 < g := myGcd_pos_of_pos_right n.natAbs d hd
      have hle : g ≤ d := Nat.le_of_dvd hd (myGcd_dvd_right n.natAbs d)
      exact Nat.div_pos hle hg
    reduced := by
      have h1 : g ∣ n.natAbs := myGcd_dvd_left n.natAbs d
      rw [natAbs_ediv_nat n g h1]
      exact myGcd_div_eq_one n.natAbs d hd }

theorem mkNorm_cross (n : Int) (d : Nat) (hd : 0 < d) :
    (mkNorm n d hd).num * (d : Int) = n * ((mkNorm n d hd).den : Int) := by
  let g := myGcd n.natAbs d
  have h1 : g ∣ n.natAbs := myGcd_dvd_left n.natAbs d
  have h2 : g ∣ d := myGcd_dvd_right n.natAbs d
  have hn : (n / (g : Int)) * (g : Int) = n := mul_div_gcd_int n g h1
  have hdn : (d / g) * g = d := Nat.div_mul_cancel h2
  have hdi : ((d / g : Nat) : Int) * (g : Int) = (d : Int) := by
    rw [← Int.natCast_mul, hdn]
  change (n / (g : Int)) * (d : Int) = n * ((d / g : Nat) : Int)
  calc
    (n / (g : Int)) * (d : Int)
        = (n / (g : Int)) * (((d / g : Nat) : Int) * (g : Int)) := by rw [hdi]
    _ = ((n / (g : Int)) * (g : Int)) * ((d / g : Nat) : Int) := by
        rw [Int.mul_comm ((d / g : Nat) : Int) (g : Int), ← Int.mul_assoc]
    _ = n * ((d / g : Nat) : Int) := by rw [hn]

/-- Two reduced rationals with equal cross-products are literally equal (`=`). -/
theorem ext_equiv {a b : RatQ} (h : a.num * (b.den : Int) = b.num * (a.den : Int)) : a = b := by
  have habs : a.num.natAbs * b.den = b.num.natAbs * a.den := by
    have h1 := congrArg Int.natAbs h
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at h1
    exact h1
  have hda : a.den ∣ b.den := by
    have hdvd : a.den ∣ a.num.natAbs * b.den := by
      rw [habs]
      exact Nat.dvd_mul_left a.den b.num.natAbs
    exact dvd_of_coprime_dvd_mul a.reduced hdvd
  have hdb : b.den ∣ a.den := by
    have hdvd : b.den ∣ b.num.natAbs * a.den := by
      rw [← habs]
      exact Nat.dvd_mul_left b.den a.num.natAbs
    exact dvd_of_coprime_dvd_mul b.reduced hdvd
  have hden : a.den = b.den := Nat.dvd_antisymm hda hdb
  have hnum : a.num = b.num := by
    rw [hden] at h
    have hb0 : (b.den : Int) ≠ 0 := fun h0 => Nat.ne_of_gt b.den_pos (Int.ofNat.inj h0)
    exact Int.eq_of_mul_eq_mul_right hb0 h
  cases a
  cases b
  simp only [mk.injEq]
  exact ⟨hnum, hden⟩

theorem natAbs_pos_of_ne_zero {x : Int} (hx : x ≠ 0) : 0 < x.natAbs := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => exact False.elim (hx rfl)
    | succ m => exact Nat.succ_pos m
  | negSucc m => exact Nat.succ_pos m

theorem natCast_natAbs_of_pos {x : Int} (hx : 0 < x) : (x.natAbs : Int) = x := by
  cases x with
  | ofNat n => rfl
  | negSucc m => exact False.elim (Int.not_lt.mpr (Int.le_of_lt (Int.negSucc_lt_zero m)) hx)

theorem natCast_natAbs_of_neg {x : Int} (hx0 : x ≠ 0) (hnpos : ¬ 0 < x) :
    (x.natAbs : Int) = -x := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => exact False.elim (hx0 rfl)
    | succ m =>
      have hpos : (0 : Int) < ((m + 1 : Nat) : Int) := Int.ofNat_lt.mpr (Nat.succ_pos m)
      exact False.elim (hnpos hpos)
  | negSucc m => rfl

/-- Construct `n / d` safely; defaults to `0` if `d = 0`. -/
def ofFrac (n : Int) (d : Nat) : RatQ :=
  if h : 0 < d then mkNorm n d h else ⟨0, 1, Nat.zero_lt_one, by decide⟩

def zero : RatQ := ⟨0, 1, Nat.zero_lt_one, by decide⟩
def one : RatQ := ⟨1, 1, Nat.zero_lt_one, by decide⟩
def ofInt (n : Int) : RatQ := ⟨n, 1, Nat.zero_lt_one, myGcd_one_right n.natAbs⟩
def ofNat (n : Nat) : RatQ := ofInt (n : Int)

def neg (a : RatQ) : RatQ :=
  { num := -a.num
    den := a.den
    den_pos := a.den_pos
    reduced := by rw [Int.natAbs_neg]; exact a.reduced }

def add (a b : RatQ) : RatQ :=
  mkNorm (a.num * (b.den : Int) + b.num * (a.den : Int)) (a.den * b.den)
    (Nat.mul_pos a.den_pos b.den_pos)

def sub (a b : RatQ) : RatQ := add a (neg b)

def mul (a b : RatQ) : RatQ :=
  mkNorm (a.num * b.num) (a.den * b.den)
    (Nat.mul_pos a.den_pos b.den_pos)

def inv (a : RatQ) : RatQ :=
  if h : a.num = 0 then zero
  else if _hpos : 0 < a.num then
    mkNorm (a.den : Int) a.num.natAbs (natAbs_pos_of_ne_zero h)
  else
    mkNorm (-(a.den : Int)) a.num.natAbs (natAbs_pos_of_ne_zero h)

def div (a b : RatQ) : RatQ := mul a (inv b)

def pow (a : RatQ) : Nat → RatQ
  | 0 => one
  | n + 1 => mul a (pow a n)

instance : Zero RatQ := ⟨zero⟩
instance : One RatQ := ⟨one⟩
instance : Add RatQ := ⟨add⟩
instance : Neg RatQ := ⟨neg⟩
instance : Sub RatQ := ⟨sub⟩
instance : Mul RatQ := ⟨mul⟩
instance : Div RatQ := ⟨div⟩
instance : Pow RatQ Nat := ⟨pow⟩
instance (n : Nat) : OfNat RatQ n := ⟨ofNat n⟩

theorem mkNorm_eq_iff (n : Int) (d : Nat) (hd : 0 < d) (x : RatQ) :
    mkNorm n d hd = x ↔ n * (x.den : Int) = x.num * (d : Int) := by
  constructor
  · intro h
    have hc := mkNorm_cross n d hd
    rw [h] at hc
    exact hc.symm
  · intro h
    apply ext_equiv
    have hc := mkNorm_cross n d hd
    have hd0 : (d : Int) ≠ 0 := fun h0 => Nat.ne_of_gt hd (Int.ofNat.inj h0)
    have hmul : (mkNorm n d hd).num * (x.den : Int) * (d : Int) =
        x.num * ((mkNorm n d hd).den : Int) * (d : Int) := by
      calc
        (mkNorm n d hd).num * (x.den : Int) * (d : Int)
            = ((mkNorm n d hd).num * (d : Int)) * (x.den : Int) := by
              rw [Int.mul_right_comm]
        _ = (n * ((mkNorm n d hd).den : Int)) * (x.den : Int) := by rw [hc]
        _ = (n * (x.den : Int)) * ((mkNorm n d hd).den : Int) := by
              rw [Int.mul_right_comm]
        _ = (x.num * (d : Int)) * ((mkNorm n d hd).den : Int) := by rw [h]
        _ = x.num * ((mkNorm n d hd).den : Int) * (d : Int) := by
              rw [Int.mul_right_comm]
    exact Int.eq_of_mul_eq_mul_right hd0 hmul

theorem cancel_pos_int {x y : Int} {k : Nat} (hk : 0 < k)
    (h : x * (k : Int) = y * (k : Int)) : x = y :=
  Int.eq_of_mul_eq_mul_right (fun h0 => Nat.ne_of_gt hk (Int.ofNat.inj h0)) h

theorem add_cross (a b : RatQ) :
    (a + b).num * ((a.den * b.den : Nat) : Int) =
    (a.num * (b.den : Int) + b.num * (a.den : Int)) * ((a + b).den : Int) :=
  mkNorm_cross _ _ (Nat.mul_pos a.den_pos b.den_pos)

theorem mul_cross (a b : RatQ) :
    (a * b).num * ((a.den * b.den : Nat) : Int) =
    (a.num * b.num) * ((a * b).den : Int) :=
  mkNorm_cross _ _ (Nat.mul_pos a.den_pos b.den_pos)

theorem add_comm (a b : RatQ) : a + b = b + a := by
  apply ext_equiv
  have h1 := add_cross a b
  have h2 := add_cross b a
  have hab : 0 < a.den * b.den := Nat.mul_pos a.den_pos b.den_pos
  apply cancel_pos_int hab
  have hcomm : ((b.den * a.den : Nat) : Int) = ((a.den * b.den : Nat) : Int) := by
    rw [Nat.mul_comm]
  rw [hcomm] at h2
  calc
    (a + b).num * ((b + a).den : Int) * ((a.den * b.den : Nat) : Int)
        = ((a + b).num * ((a.den * b.den : Nat) : Int)) * ((b + a).den : Int) := by
          rw [Int.mul_right_comm]
    _ = (a.num * (b.den : Int) + b.num * (a.den : Int)) * ((a + b).den : Int) * ((b + a).den : Int) := by
          rw [h1]
    _ = ((b.num * (a.den : Int) + a.num * (b.den : Int)) * ((b + a).den : Int)) * ((a + b).den : Int) := by
          rw [Int.add_comm (a.num * _), Int.mul_right_comm]
    _ = ((b + a).num * ((a.den * b.den : Nat) : Int)) * ((a + b).den : Int) := by rw [← h2]
    _ = (b + a).num * ((a + b).den : Int) * ((a.den * b.den : Nat) : Int) := by
          rw [Int.mul_right_comm]

theorem zero_add (a : RatQ) : (0 : RatQ) + a = a := by
  apply (mkNorm_eq_iff _ _ (Nat.mul_pos (0 : RatQ).den_pos a.den_pos) a).mpr
  change (0 * (a.den : Int) + a.num * (1 : Int)) * (a.den : Int) = a.num * ((1 * a.den : Nat) : Int)
  simp [Int.zero_mul, Int.zero_add, Int.mul_one, Nat.one_mul]

theorem add_zero (a : RatQ) : a + (0 : RatQ) = a := by
  rw [add_comm, zero_add]

theorem add_neg_cancel (a : RatQ) : a + (-a) = 0 := by
  apply (mkNorm_eq_iff _ _ (Nat.mul_pos a.den_pos (-a).den_pos) 0).mpr
  change (a.num * (a.den : Int) + (-a.num) * (a.den : Int)) * (1 : Int) = 0 * ((a.den * a.den : Nat) : Int)
  rw [Int.neg_mul, Int.add_right_neg, Int.zero_mul, Int.zero_mul]

theorem neg_add_cancel (a : RatQ) : (-a) + a = 0 := by
  rw [add_comm, add_neg_cancel]

theorem add_assoc (a b c : RatQ) : (a + b) + c = a + (b + c) := by
  apply ext_equiv
  have h1 := add_cross a b
  have h2 := add_cross (a + b) c
  have h3 := add_cross b c
  have h4 := add_cross a (b + c)
  have hpos : 0 < a.den * b.den * c.den * (a + b).den * (b + c).den :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos a.den_pos b.den_pos) c.den_pos) (a + b).den_pos) (b + c).den_pos
  apply cancel_pos_int hpos
  let ad : Int := a.den
  let bd : Int := b.den
  let cd : Int := c.den
  let abd : Int := (a + b).den
  let bcd : Int := (b + c).den
  let lhsd : Int := ((a + b) + c).den
  let rhsd : Int := (a + (b + c)).den
  have h1' : (a + b).num * (ad * bd) = (a.num * bd + b.num * ad) * abd := by
    simpa [ad, bd, abd, Int.natCast_mul] using h1
  have h2' : ((a + b) + c).num * (abd * cd) = ((a + b).num * cd + c.num * abd) * lhsd := by
    simpa [abd, cd, lhsd, Int.natCast_mul] using h2
  have h3' : (b + c).num * (bd * cd) = (b.num * cd + c.num * bd) * bcd := by
    simpa [bd, cd, bcd, Int.natCast_mul] using h3
  have h4' : (a + (b + c)).num * (ad * bcd) = (a.num * bcd + (b + c).num * ad) * rhsd := by
    simpa [ad, bcd, rhsd, Int.natCast_mul] using h4
  have hL : ((a + b) + c).num * (ad * bd * cd * abd) =
      (a.num * bd * cd + b.num * ad * cd + c.num * ad * bd) * lhsd * abd := by
    calc
      ((a + b) + c).num * (ad * bd * cd * abd)
          = (((a + b) + c).num * (abd * cd)) * (ad * bd) := by
            simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      _ = ((a + b).num * cd + c.num * abd) * lhsd * (ad * bd) := by rw [h2']
      _ = ((a + b).num * (ad * bd)) * (cd * lhsd) + c.num * abd * lhsd * (ad * bd) := by
            rw [Int.add_mul, Int.add_mul]
            simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      _ = ((a.num * bd + b.num * ad) * abd) * (cd * lhsd) + c.num * abd * lhsd * (ad * bd) := by rw [h1']
      _ = (a.num * bd * cd + b.num * ad * cd + c.num * ad * bd) * lhsd * abd := by
            rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
            simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  have hR : (a + (b + c)).num * (ad * bd * cd * bcd) =
      (a.num * bd * cd + b.num * ad * cd + c.num * ad * bd) * rhsd * bcd := by
    calc
      (a + (b + c)).num * (ad * bd * cd * bcd)
          = ((a + (b + c)).num * (ad * bcd)) * (bd * cd) := by
            simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      _ = (a.num * bcd + (b + c).num * ad) * rhsd * (bd * cd) := by rw [h4']
      _ = a.num * bcd * rhsd * (bd * cd) + ((b + c).num * (bd * cd)) * (ad * rhsd) := by
            rw [Int.add_mul, Int.add_mul]
            simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      _ = a.num * bcd * rhsd * (bd * cd) + ((b.num * cd + c.num * bd) * bcd) * (ad * rhsd) := by rw [h3']
      _ = (a.num * bd * cd + b.num * ad * cd + c.num * ad * bd) * rhsd * bcd := by
            rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_assoc]
            simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  change ((a + b) + c).num * rhsd * ((a.den * b.den * c.den * (a + b).den * (b + c).den : Nat) : Int) =
      (a + (b + c)).num * lhsd * ((a.den * b.den * c.den * (a + b).den * (b + c).den : Nat) : Int)
  have hcast : ((a.den * b.den * c.den * (a + b).den * (b + c).den : Nat) : Int) =
      ad * bd * cd * abd * bcd := by
    simp only [ad, bd, cd, abd, bcd, Int.natCast_mul]
  rw [hcast]
  calc
    ((a + b) + c).num * rhsd * (ad * bd * cd * abd * bcd)
        = (((a + b) + c).num * (ad * bd * cd * abd)) * (rhsd * bcd) := by
          simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    _ = ((a.num * bd * cd + b.num * ad * cd + c.num * ad * bd) * lhsd * abd) * (rhsd * bcd) := by
          rw [hL]
    _ = ((a.num * bd * cd + b.num * ad * cd + c.num * ad * bd) * rhsd * bcd) * (lhsd * abd) := by
          simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    _ = ((a + (b + c)).num * (ad * bd * cd * bcd)) * (lhsd * abd) := by rw [← hR]
    _ = (a + (b + c)).num * lhsd * (ad * bd * cd * abd * bcd) := by
          simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

theorem mul_comm (a b : RatQ) : a * b = b * a := by
  apply ext_equiv
  have h1 := mul_cross a b
  have h2 := mul_cross b a
  have hab : 0 < a.den * b.den := Nat.mul_pos a.den_pos b.den_pos
  apply cancel_pos_int hab
  have hcomm : ((b.den * a.den : Nat) : Int) = ((a.den * b.den : Nat) : Int) := by
    rw [Nat.mul_comm]
  rw [hcomm] at h2
  calc
    (a * b).num * ((b * a).den : Int) * ((a.den * b.den : Nat) : Int)
        = ((a * b).num * ((a.den * b.den : Nat) : Int)) * ((b * a).den : Int) := by
          rw [Int.mul_right_comm]
    _ = (a.num * b.num) * ((a * b).den : Int) * ((b * a).den : Int) := by rw [h1]
    _ = ((b.num * a.num) * ((b * a).den : Int)) * ((a * b).den : Int) := by
          rw [Int.mul_comm a.num b.num, Int.mul_right_comm]
    _ = ((b * a).num * ((a.den * b.den : Nat) : Int)) * ((a * b).den : Int) := by rw [← h2]
    _ = (b * a).num * ((a * b).den : Int) * ((a.den * b.den : Nat) : Int) := by
          rw [Int.mul_right_comm]

theorem one_mul (a : RatQ) : (1 : RatQ) * a = a := by
  apply (mkNorm_eq_iff _ _ (Nat.mul_pos (1 : RatQ).den_pos a.den_pos) a).mpr
  change (1 * a.num) * (a.den : Int) = a.num * ((1 * a.den : Nat) : Int)
  simp [Int.one_mul, Nat.one_mul]

theorem mul_one (a : RatQ) : a * (1 : RatQ) = a := by
  rw [mul_comm, one_mul]

theorem zero_mul (a : RatQ) : (0 : RatQ) * a = 0 := by
  apply (mkNorm_eq_iff _ _ (Nat.mul_pos (0 : RatQ).den_pos a.den_pos) 0).mpr
  change (0 * a.num) * (1 : Int) = 0 * ((1 * a.den : Nat) : Int)
  simp [Int.zero_mul]

theorem mul_zero (a : RatQ) : a * (0 : RatQ) = 0 := by
  rw [mul_comm, zero_mul]

theorem mul_assoc (a b c : RatQ) : (a * b) * c = a * (b * c) := by
  apply ext_equiv
  have h1 := mul_cross a b
  have h2 := mul_cross (a * b) c
  have h3 := mul_cross b c
  have h4 := mul_cross a (b * c)
  have hpos : 0 < a.den * b.den * c.den * (a * b).den * (b * c).den :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos a.den_pos b.den_pos) c.den_pos) (a * b).den_pos) (b * c).den_pos
  apply cancel_pos_int hpos
  let ad : Int := a.den
  let bd : Int := b.den
  let cd : Int := c.den
  let abd : Int := (a * b).den
  let bcd : Int := (b * c).den
  let lhsd : Int := ((a * b) * c).den
  let rhsd : Int := (a * (b * c)).den
  have h1' : (a * b).num * (ad * bd) = a.num * b.num * abd := by
    simpa [ad, bd, abd, Int.natCast_mul] using h1
  have h2' : ((a * b) * c).num * (abd * cd) = (a * b).num * c.num * lhsd := by
    simpa [abd, cd, lhsd, Int.natCast_mul] using h2
  have h3' : (b * c).num * (bd * cd) = b.num * c.num * bcd := by
    simpa [bd, cd, bcd, Int.natCast_mul] using h3
  have h4' : (a * (b * c)).num * (ad * bcd) = a.num * (b * c).num * rhsd := by
    simpa [ad, bcd, rhsd, Int.natCast_mul] using h4
  have hcast : ((a.den * b.den * c.den * (a * b).den * (b * c).den : Nat) : Int) =
      ad * bd * cd * abd * bcd := by
    simp only [ad, bd, cd, abd, bcd, Int.natCast_mul]
  change ((a * b) * c).num * rhsd * ((a.den * b.den * c.den * (a * b).den * (b * c).den : Nat) : Int) =
      (a * (b * c)).num * lhsd * ((a.den * b.den * c.den * (a * b).den * (b * c).den : Nat) : Int)
  rw [hcast]
  calc
    ((a * b) * c).num * rhsd * (ad * bd * cd * abd * bcd)
        = (((a * b) * c).num * (abd * cd)) * (ad * bd * rhsd * bcd) := by
          simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    _ = ((a * b).num * (ad * bd)) * (c.num * lhsd * rhsd * bcd) := by
          rw [h2']; simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    _ = (a.num * b.num * abd) * (c.num * lhsd * rhsd * bcd) := by rw [h1']
    _ = (b.num * c.num * bcd) * (a.num * lhsd * rhsd * abd) := by
          simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    _ = ((b * c).num * (bd * cd)) * (a.num * lhsd * rhsd * abd) := by rw [← h3']
    _ = (a.num * (b * c).num * rhsd) * (bd * cd * lhsd * abd) := by
          simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    _ = ((a * (b * c)).num * (ad * bcd)) * (bd * cd * lhsd * abd) := by rw [← h4']
    _ = (a * (b * c)).num * lhsd * (ad * bd * cd * abd * bcd) := by
          simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

theorem mul_left_comm (a b c : RatQ) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc, mul_comm a b, mul_assoc]

theorem left_distrib (a b c : RatQ) : a * (b + c) = a * b + a * c := by
  apply ext_equiv
  have hbc := add_cross b c
  have hL := mul_cross a (b + c)
  have hab := mul_cross a b
  have hac := mul_cross a c
  have hR := add_cross (a * b) (a * c)
  have hpos : 0 < a.den * a.den * b.den * c.den * (b + c).den * (a * b).den * (a * c).den :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos a.den_pos a.den_pos) b.den_pos) c.den_pos) (b + c).den_pos) (a * b).den_pos) (a * c).den_pos
  apply cancel_pos_int hpos
  let ad : Int := a.den
  let bd : Int := b.den
  let cd : Int := c.den
  let bcd : Int := (b + c).den
  let abd : Int := (a * b).den
  let acd : Int := (a * c).den
  let lhsd : Int := (a * (b + c)).den
  let rhsd : Int := (a * b + a * c).den
  have hbc' : (b + c).num * (bd * cd) = (b.num * cd + c.num * bd) * bcd := by
    simpa [bd, cd, bcd, Int.natCast_mul] using hbc
  have hL' : (a * (b + c)).num * (ad * bcd) = a.num * (b + c).num * lhsd := by
    simpa [ad, bcd, lhsd, Int.natCast_mul] using hL
  have hab' : (a * b).num * (ad * bd) = a.num * b.num * abd := by
    simpa [ad, bd, abd, Int.natCast_mul] using hab
  have hac' : (a * c).num * (ad * cd) = a.num * c.num * acd := by
    simpa [ad, cd, acd, Int.natCast_mul] using hac
  have hR' : (a * b + a * c).num * (abd * acd) = ((a * b).num * acd + (a * c).num * abd) * rhsd := by
    simpa [abd, acd, rhsd, Int.natCast_mul] using hR
  have hcast : ((a.den * a.den * b.den * c.den * (b + c).den * (a * b).den * (a * c).den : Nat) : Int) =
      ad * ad * bd * cd * bcd * abd * acd := by
    simp only [ad, bd, cd, bcd, abd, acd, Int.natCast_mul]
  change (a * (b + c)).num * rhsd * ((a.den * a.den * b.den * c.den * (b + c).den * (a * b).den * (a * c).den : Nat) : Int) =
      (a * b + a * c).num * lhsd * ((a.den * a.den * b.den * c.den * (b + c).den * (a * b).den * (a * c).den : Nat) : Int)
  rw [hcast]
  have hLeft : (a * (b + c)).num * rhsd * (ad * ad * bd * cd * bcd * abd * acd) =
      (a.num * b.num * cd + a.num * c.num * bd) * (ad * bcd * abd * acd * lhsd * rhsd) := by
    calc
      (a * (b + c)).num * rhsd * (ad * ad * bd * cd * bcd * abd * acd)
          = ((a * (b + c)).num * (ad * bcd)) * (ad * bd * cd * abd * acd * rhsd) := by
            simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      _ = ((b + c).num * (bd * cd)) * (a.num * ad * abd * acd * lhsd * rhsd) := by
            rw [hL']; simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      _ = ((b.num * cd + c.num * bd) * bcd) * (a.num * ad * abd * acd * lhsd * rhsd) := by rw [hbc']
      _ = (a.num * b.num * cd + a.num * c.num * bd) * (ad * bcd * abd * acd * lhsd * rhsd) := by
            rw [Int.add_mul, Int.add_mul, Int.add_mul]
            simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  have hRight : (a * b + a * c).num * lhsd * (ad * ad * bd * cd * bcd * abd * acd) =
      (a.num * b.num * cd + a.num * c.num * bd) * (ad * bcd * abd * acd * lhsd * rhsd) := by
    calc
      (a * b + a * c).num * lhsd * (ad * ad * bd * cd * bcd * abd * acd)
          = ((a * b + a * c).num * (abd * acd)) * (ad * ad * bd * cd * bcd * lhsd) := by
            simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      _ = (((a * b).num * (ad * bd)) * (ad * cd * acd) +
           ((a * c).num * (ad * cd)) * (ad * bd * abd)) * (bcd * lhsd * rhsd) := by
            rw [hR', Int.add_mul, Int.add_mul, Int.add_mul]
            simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      _ = ((a.num * b.num * abd) * (ad * cd * acd) +
           (a.num * c.num * acd) * (ad * bd * abd)) * (bcd * lhsd * rhsd) := by rw [hab', hac']
      _ = (a.num * b.num * cd + a.num * c.num * bd) * (ad * bcd * abd * acd * lhsd * rhsd) := by
            rw [Int.add_mul, Int.add_mul]
            simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  rw [hLeft, hRight]

theorem right_distrib (a b c : RatQ) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem neg_mul (a b : RatQ) : (-a) * b = -(a * b) := by
  have h : (-a) * b + a * b = 0 := by
    rw [← right_distrib, neg_add_cancel, zero_mul]
  calc
    (-a) * b = (-a) * b + (a * b + -(a * b)) := by rw [add_neg_cancel, add_zero]
    _ = ((-a) * b + a * b) + -(a * b) := by rw [add_assoc]
    _ = 0 + -(a * b) := by rw [h]
    _ = -(a * b) := zero_add _

theorem mul_neg (a b : RatQ) : a * (-b) = -(a * b) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem neg_zero : -(0 : RatQ) = 0 := by
  apply ext_equiv; rfl

theorem neg_neg (a : RatQ) : -(-a) = a := by
  apply ext_equiv
  change (-(-a.num)) * (a.den : Int) = a.num * (a.den : Int)
  rw [Int.neg_neg]

theorem num_eq_zero_iff (a : RatQ) : a.num = 0 ↔ a = 0 := by
  constructor
  · intro h
    apply ext_equiv
    change a.num * (1 : Int) = 0 * (a.den : Int)
    rw [h]; simp
  · intro h
    rw [h]; rfl

theorem mul_inv_cancel (a : RatQ) (ha : a ≠ 0) : a * inv a = 1 := by
  have hn0 : a.num ≠ 0 := fun h => ha ((num_eq_zero_iff a).mp h)
  unfold inv
  rw [dite_eq_right hn0]
  split
  · rename_i hpos
    apply ext_equiv
    let x := mkNorm (a.den : Int) a.num.natAbs (natAbs_pos_of_ne_zero hn0)
    have hm := mul_cross a x
    have hc := mkNorm_cross (a.den : Int) a.num.natAbs (natAbs_pos_of_ne_zero hn0)
    have hpos_den : 0 < a.den * x.den * a.num.natAbs :=
      Nat.mul_pos (Nat.mul_pos a.den_pos x.den_pos) (natAbs_pos_of_ne_zero hn0)
    apply cancel_pos_int hpos_den
    have ha_abs : (a.num.natAbs : Int) = a.num := natCast_natAbs_of_pos hpos
    change (a * x).num * (1 : Int) * ((a.den * x.den * a.num.natAbs : Nat) : Int) =
        1 * ((a * x).den : Int) * ((a.den * x.den * a.num.natAbs : Nat) : Int)
    have hcast : ((a.den * x.den * a.num.natAbs : Nat) : Int) =
        ((a.den * x.den : Nat) : Int) * (a.num.natAbs : Int) := by
      rw [Int.natCast_mul]
    rw [Int.mul_one, Int.one_mul, hcast]
    calc
      (a * x).num * (((a.den * x.den : Nat) : Int) * (a.num.natAbs : Int))
          = ((a * x).num * ((a.den * x.den : Nat) : Int)) * (a.num.natAbs : Int) := by
            rw [Int.mul_assoc]
      _ = (a.num * x.num) * ((a * x).den : Int) * (a.num.natAbs : Int) := by rw [hm]
      _ = a.num * (x.num * (a.num.natAbs : Int)) * ((a * x).den : Int) := by
            simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      _ = a.num * ((a.den : Int) * (x.den : Int)) * ((a * x).den : Int) := by rw [hc]
      _ = ((a * x).den : Int) * (((a.den * x.den : Nat) : Int) * (a.num.natAbs : Int)) := by
            rw [ha_abs, Int.natCast_mul]
            simp only [Int.mul_assoc, Int.mul_comm]
  · rename_i hnpos
    apply ext_equiv
    let x := mkNorm (-(a.den : Int)) a.num.natAbs (natAbs_pos_of_ne_zero hn0)
    have hm := mul_cross a x
    have hc := mkNorm_cross (-(a.den : Int)) a.num.natAbs (natAbs_pos_of_ne_zero hn0)
    have hpos_den : 0 < a.den * x.den * a.num.natAbs :=
      Nat.mul_pos (Nat.mul_pos a.den_pos x.den_pos) (natAbs_pos_of_ne_zero hn0)
    apply cancel_pos_int hpos_den
    have ha_abs : (a.num.natAbs : Int) = -a.num := natCast_natAbs_of_neg hn0 hnpos
    change (a * x).num * (1 : Int) * ((a.den * x.den * a.num.natAbs : Nat) : Int) =
        1 * ((a * x).den : Int) * ((a.den * x.den * a.num.natAbs : Nat) : Int)
    have hcast : ((a.den * x.den * a.num.natAbs : Nat) : Int) =
        ((a.den * x.den : Nat) : Int) * (a.num.natAbs : Int) := by
      rw [Int.natCast_mul]
    rw [Int.mul_one, Int.one_mul, hcast]
    calc
      (a * x).num * (((a.den * x.den : Nat) : Int) * (a.num.natAbs : Int))
          = ((a * x).num * ((a.den * x.den : Nat) : Int)) * (a.num.natAbs : Int) := by
            rw [Int.mul_assoc]
      _ = (a.num * x.num) * ((a * x).den : Int) * (a.num.natAbs : Int) := by rw [hm]
      _ = a.num * (x.num * (a.num.natAbs : Int)) * ((a * x).den : Int) := by
            simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      _ = a.num * ((-(a.den : Int)) * (x.den : Int)) * ((a * x).den : Int) := by rw [hc]
      _ = ((a * x).den : Int) * (((a.den * x.den : Nat) : Int) * (a.num.natAbs : Int)) := by
            rw [ha_abs, Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_mul, Int.mul_neg, Int.mul_neg]
            simp only [Int.mul_assoc, Int.mul_comm]

theorem inv_mul_cancel (a : RatQ) (ha : a ≠ 0) : inv a * a = 1 := by
  rw [mul_comm, mul_inv_cancel a ha]

theorem ofNat_add (m n : Nat) : ofNat (m + n) = ofNat m + ofNat n := by
  apply Eq.symm
  apply (mkNorm_eq_iff _ _ (Nat.mul_pos (ofNat m).den_pos (ofNat n).den_pos) (ofNat (m + n))).mpr
  change ((m : Int) * 1 + (n : Int) * 1) * 1 = ((m + n : Nat) : Int) * 1
  simp only [Int.mul_one, Int.natCast_add]

theorem ofNat_mul (m n : Nat) : ofNat (m * n) = ofNat m * ofNat n := by
  apply Eq.symm
  apply (mkNorm_eq_iff _ _ (Nat.mul_pos (ofNat m).den_pos (ofNat n).den_pos) (ofNat (m * n))).mpr
  change ((m : Int) * (n : Int)) * 1 = ((m * n : Nat) : Int) * ((1 * 1 : Nat) : Int)
  simp [Int.natCast_mul]

theorem ofNat_ne_zero {n : Nat} (hn : 0 < n) : ofNat n ≠ 0 := by
  intro h
  have := (num_eq_zero_iff (ofNat n)).mpr h
  change (n : Int) = 0 at this
  exact Nat.ne_of_gt hn (Int.ofNat.inj this)

theorem ofNat_inv_mul (n : Nat) (hn : 0 < n) : inv (ofNat n) * ofNat n = 1 :=
  inv_mul_cancel (ofNat n) (ofNat_ne_zero hn)

theorem ofNat_mul_inv (n : Nat) (hn : 0 < n) : ofNat n * inv (ofNat n) = 1 :=
  mul_inv_cancel (ofNat n) (ofNat_ne_zero hn)

end RatQ

/-- Commutative ℚ-algebra with exact `RatQ` scalar multiplication. -/
class CommQAlg (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  smulQ : RatQ → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_neg : ∀ a : R, add a (neg a) = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
  one_smulQ : ∀ a : R, smulQ 1 a = a
  zero_smulQ : ∀ a : R, smulQ 0 a = zero
  smulQ_add : ∀ q : RatQ, ∀ a b : R, smulQ q (add a b) = add (smulQ q a) (smulQ q b)
  add_smulQ : ∀ p q : RatQ, ∀ a : R, smulQ (p + q) a = add (smulQ p a) (smulQ q a)
  mul_smulQ : ∀ p q : RatQ, ∀ a : R, smulQ (p * q) a = smulQ p (smulQ q a)
  smulQ_mul_left : ∀ q : RatQ, ∀ a b : R, mul (smulQ q a) b = smulQ q (mul a b)

namespace CommQAlg

variable {R : Type} [CommQAlg R]

def sub (a b : R) : R := add a (neg b)

theorem add_zero (a : R) : add a zero = a := by
  rw [add_comm, zero_add]

theorem neg_add (a : R) : add (neg a) a = zero := by
  rw [add_comm, add_neg]

theorem mul_one (a : R) : mul a one = a := by
  rw [mul_comm, one_mul]

theorem right_distrib (a b c : R) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem zero_mul (a : R) : mul zero a = zero := by
  have h : mul (smulQ 0 one) a = smulQ 0 (mul one a) := smulQ_mul_left 0 one a
  rw [zero_smulQ, zero_smulQ] at h
  exact h

theorem mul_zero (a : R) : mul a zero = zero := by
  rw [mul_comm, zero_mul]

theorem smulQ_zero (q : RatQ) : smulQ q (zero : R) = zero := by
  have h : smulQ q (smulQ 0 (zero : R)) = smulQ (q * 0) zero := (mul_smulQ q 0 zero).symm
  rw [zero_smulQ, RatQ.mul_zero, zero_smulQ] at h
  exact h

theorem smulQ_mul_right (q : RatQ) (a b : R) : mul a (smulQ q b) = smulQ q (mul a b) := by
  rw [mul_comm, smulQ_mul_left, mul_comm]

theorem neg_eq_smulQ (a : R) : neg a = smulQ (-1) a := by
  have h1 : add a (smulQ (-1) a) = zero := by
    calc
      add a (smulQ (-1) a) = add (smulQ 1 a) (smulQ (-1) a) := by rw [one_smulQ]
      _ = smulQ (1 + (-1)) a := (add_smulQ 1 (-1) a).symm
      _ = smulQ 0 a := by rw [RatQ.add_neg_cancel]
      _ = zero := zero_smulQ a
  calc
    neg a = add (neg a) zero := (add_zero _).symm
    _ = add (neg a) (add a (smulQ (-1) a)) := by rw [h1]
    _ = add (add (neg a) a) (smulQ (-1) a) := (add_assoc _ _ _).symm
    _ = add zero (smulQ (-1) a) := by rw [neg_add]
    _ = smulQ (-1) a := zero_add _

theorem neg_mul (a b : R) : mul (neg a) b = neg (mul a b) := by
  rw [neg_eq_smulQ, smulQ_mul_left, ← neg_eq_smulQ]

theorem mul_neg (a b : R) : mul a (neg b) = neg (mul a b) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem neg_add_distrib (a b : R) : neg (add a b) = add (neg a) (neg b) := by
  rw [neg_eq_smulQ, smulQ_add, ← neg_eq_smulQ, ← neg_eq_smulQ]

theorem neg_neg (a : R) : neg (neg a) = a := by
  rw [neg_eq_smulQ, neg_eq_smulQ, ← mul_smulQ]
  have h : (-1 : RatQ) * (-1 : RatQ) = 1 := by decide
  rw [h, one_smulQ]

theorem smulQ_neg (q : RatQ) (a : R) : smulQ (-q) a = neg (smulQ q a) := by
  have h : (-q : RatQ) = (-1 : RatQ) * q := by
    rw [RatQ.neg_mul, RatQ.one_mul]
  rw [h, mul_smulQ, ← neg_eq_smulQ]

theorem add_left_cancel {a b c : R} (h : add a b = add a c) : b = c := by
  have h1 := congrArg (add (neg a)) h
  rw [← add_assoc, ← add_assoc, neg_add, zero_add, zero_add] at h1
  exact h1

def pow (a : R) : Nat → R
  | 0 => one
  | n + 1 => mul a (pow a n)

theorem pow_zero (a : R) : pow a 0 = one := rfl
theorem pow_succ (a : R) (n : Nat) : pow a (n + 1) = mul a (pow a n) := rfl

theorem pow_add (a : R) (m n : Nat) : pow a (m + n) = mul (pow a m) (pow a n) := by
  induction m with
  | zero => rw [Nat.zero_add, pow_zero, one_mul]
  | succ m ih =>
    rw [Nat.succ_add, pow_succ, ih, pow_succ, mul_assoc]

/-- Finite sum `∑_{i=0}^{n-1} f i`. -/
def finSum (n : Nat) (f : Nat → R) : R :=
  match n with
  | 0 => zero
  | k + 1 => add (finSum k f) (f k)

theorem finSum_zero (f : Nat → R) : finSum 0 f = zero := rfl

theorem finSum_succ (n : Nat) (f : Nat → R) :
    finSum (n + 1) f = add (finSum n f) (f n) := rfl

theorem finSum_congr {n : Nat} {f g : Nat → R} (h : ∀ i, i < n → f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [finSum_succ, finSum_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem finSum_zero_fn (n : Nat) : finSum n (fun _ => (zero : R)) = zero := by
  induction n with
  | zero => rfl
  | succ k ih => rw [finSum_succ, ih, zero_add]

theorem finSum_add (n : Nat) (f g : Nat → R) :
    finSum n (fun i => add (f i) (g i)) = add (finSum n f) (finSum n g) := by
  induction n with
  | zero => rw [finSum_zero, finSum_zero, finSum_zero, zero_add]
  | succ k ih =>
    rw [finSum_succ, finSum_succ, finSum_succ, ih]
    calc
      add (add (finSum k f) (finSum k g)) (add (f k) (g k))
          = add (finSum k f) (add (finSum k g) (add (f k) (g k))) := add_assoc _ _ _
      _ = add (finSum k f) (add (add (finSum k g) (f k)) (g k)) := by
          rw [add_assoc (finSum k g) (f k) (g k)]
      _ = add (finSum k f) (add (add (f k) (finSum k g)) (g k)) := by rw [add_comm (finSum k g) (f k)]
      _ = add (finSum k f) (add (f k) (add (finSum k g) (g k))) := by rw [add_assoc]
      _ = add (add (finSum k f) (f k)) (add (finSum k g) (g k)) := (add_assoc _ _ _).symm

theorem finSum_smulQ (q : RatQ) (n : Nat) (f : Nat → R) :
    finSum n (fun i => smulQ q (f i)) = smulQ q (finSum n f) := by
  induction n with
  | zero => rw [finSum_zero, finSum_zero, smulQ_zero]
  | succ k ih => rw [finSum_succ, finSum_succ, ih, smulQ_add]

theorem mul_finSum (a : R) (n : Nat) (f : Nat → R) :
    mul a (finSum n f) = finSum n (fun i => mul a (f i)) := by
  induction n with
  | zero => rw [finSum_zero, finSum_zero, mul_zero]
  | succ k ih => rw [finSum_succ, finSum_succ, left_distrib, ih]

theorem finSum_mul (n : Nat) (f : Nat → R) (a : R) :
    mul (finSum n f) a = finSum n (fun i => mul (f i) a) := by
  induction n with
  | zero => rw [finSum_zero, finSum_zero, zero_mul]
  | succ k ih => rw [finSum_succ, finSum_succ, right_distrib, ih]

theorem finSum_split (a b : Nat) (f : Nat → R) :
    finSum (a + b) f = add (finSum a f) (finSum b (fun j => f (a + j))) := by
  induction b with
  | zero => rw [Nat.add_zero, finSum_zero, add_zero]
  | succ b ih =>
    rw [Nat.add_succ, finSum_succ, finSum_succ, ih, add_assoc]

theorem finSum_single {n m : Nat} (hm : m < n) (f : Nat → R)
    (hzero : ∀ i, i < n → i ≠ m → f i = zero) :
    finSum n f = f m := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero m hm)
  | succ k ih =>
    rw [finSum_succ]
    by_cases hmk : m = k
    · subst hmk
      have h0 : finSum m f = zero := by
        rw [finSum_congr (fun i hi => hzero i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi))]
        exact finSum_zero_fn m
      rw [h0, zero_add]
    · have hm' : m < k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hm) hmk
      have hfk : f k = zero := hzero k (Nat.lt_succ_self k) (fun h => hmk h.symm)
      rw [hfk, add_zero]
      exact ih hm' (fun i hi hne => hzero i (Nat.lt_succ_of_lt hi) hne)

theorem finSum_swap (n m : Nat) (f : Nat → Nat → R) :
    finSum n (fun i => finSum m (fun j => f i j)) =
    finSum m (fun j => finSum n (fun i => f i j)) := by
  induction n with
  | zero =>
    rw [finSum_zero]
    exact (finSum_zero_fn m).symm
  | succ k ih =>
    rw [finSum_succ, ih]
    rw [← finSum_add]
    apply finSum_congr
    intro j _
    rw [finSum_succ]

end CommQAlg

instance : CommQAlg RatQ where
  zero := 0
  one := 1
  add := RatQ.add
  neg := RatQ.neg
  mul := RatQ.mul
  smulQ := RatQ.mul
  add_assoc := RatQ.add_assoc
  add_comm := RatQ.add_comm
  zero_add := RatQ.zero_add
  add_neg := RatQ.add_neg_cancel
  mul_assoc := RatQ.mul_assoc
  mul_comm := RatQ.mul_comm
  one_mul := RatQ.one_mul
  left_distrib := RatQ.left_distrib
  one_smulQ := RatQ.one_mul
  zero_smulQ := RatQ.zero_mul
  smulQ_add := RatQ.left_distrib
  add_smulQ := RatQ.right_distrib
  mul_smulQ := RatQ.mul_assoc
  smulQ_mul_left := RatQ.mul_assoc

/-! ### Exact Rational Binomials, Lagrange-Burgers Coefficients, and Fuss-Catalan Numbers -/

/-- Exact factorial `n!`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

/-- Falling factorial `x (x - 1) ⋯ (x - n + 1)`. -/
def fallingFact (x : RatQ) : Nat → RatQ
  | 0 => 1
  | n + 1 => fallingFact x n * (x - RatQ.ofNat n)

/-- Generalized binomial coefficient `C(x, n) = x(x-1)⋯(x-n+1) / n!`. -/
def binomQ (x : RatQ) (n : Nat) : RatQ :=
  fallingFact x n * RatQ.inv (RatQ.ofNat (fact n))

/-- Binomial negative-exponent coefficient `[u^k] (1 - u)^{-a} = C(a + k - 1, k)`. -/
def negBinomCoeff (a : RatQ) (k : Nat) : RatQ :=
  match k with
  | 0 => 1
  | m + 1 => binomQ (a + RatQ.ofNat m) (m + 1)

/-- Lagrange-Burgers binomial weight `c_j(a) = (1/j!) ∏_{s=0}^{j-2} (a - s)` for `j ≥ 1`. -/
def lagrangeWeight (a : RatQ) : Nat → RatQ
  | 0 => 0
  | j + 1 => fallingFact a j * RatQ.inv (RatQ.ofNat (fact (j + 1)))

/-- Fuss-Catalan number `C_k^{(r+1)} = (1/k) C((r+1)k, k-1)` for `k ≥ 1`, `C_0^{(r+1)} = 1`. -/
def fussCatalan (r : RatQ) : Nat → RatQ
  | 0 => 1
  | k + 1 =>
    RatQ.inv (RatQ.ofNat (k + 1)) * binomQ ((r + 1) * RatQ.ofNat (k + 1)) k

theorem inv_fact_succ (n : Nat) :
    RatQ.inv (RatQ.ofNat (fact (n + 1))) =
      RatQ.inv (RatQ.ofNat (n + 1)) * RatQ.inv (RatQ.ofNat (fact n)) := by
  have hfact : RatQ.ofNat (fact (n + 1)) = RatQ.ofNat (n + 1) * RatQ.ofNat (fact n) :=
    RatQ.ofNat_mul (n + 1) (fact n)
  have hprod_ne : RatQ.ofNat (fact (n + 1)) ≠ 0 := RatQ.ofNat_ne_zero (fact_pos (n + 1))
  have hn : RatQ.ofNat (n + 1) ≠ 0 := RatQ.ofNat_ne_zero (Nat.succ_pos n)
  have hf : RatQ.ofNat (fact n) ≠ 0 := RatQ.ofNat_ne_zero (fact_pos n)
  have hmul : RatQ.ofNat (fact (n + 1)) *
      (RatQ.inv (RatQ.ofNat (n + 1)) * RatQ.inv (RatQ.ofNat (fact n))) = 1 := by
    rw [hfact]
    calc
      RatQ.ofNat (n + 1) * RatQ.ofNat (fact n) *
          (RatQ.inv (RatQ.ofNat (n + 1)) * RatQ.inv (RatQ.ofNat (fact n)))
          = (RatQ.ofNat (n + 1) * RatQ.inv (RatQ.ofNat (n + 1))) *
            (RatQ.ofNat (fact n) * RatQ.inv (RatQ.ofNat (fact n))) := by
            simp only [RatQ.mul_assoc, RatQ.mul_comm, RatQ.mul_left_comm]
      _ = 1 * 1 := by rw [RatQ.mul_inv_cancel _ hn, RatQ.mul_inv_cancel _ hf]
      _ = 1 := RatQ.one_mul 1
  calc
    RatQ.inv (RatQ.ofNat (fact (n + 1)))
        = RatQ.inv (RatQ.ofNat (fact (n + 1))) * 1 := (RatQ.mul_one _).symm
    _ = RatQ.inv (RatQ.ofNat (fact (n + 1))) *
        (RatQ.ofNat (fact (n + 1)) * (RatQ.inv (RatQ.ofNat (n + 1)) * RatQ.inv (RatQ.ofNat (fact n)))) := by
        rw [hmul]
    _ = (RatQ.inv (RatQ.ofNat (fact (n + 1))) * RatQ.ofNat (fact (n + 1))) *
        (RatQ.inv (RatQ.ofNat (n + 1)) * RatQ.inv (RatQ.ofNat (fact n))) := by
        rw [← RatQ.mul_assoc]
    _ = 1 * (RatQ.inv (RatQ.ofNat (n + 1)) * RatQ.inv (RatQ.ofNat (fact n))) := by
        rw [RatQ.inv_mul_cancel _ hprod_ne]
    _ = RatQ.inv (RatQ.ofNat (n + 1)) * RatQ.inv (RatQ.ofNat (fact n)) := RatQ.one_mul _

theorem binomQ_succ_mul (x : RatQ) (n : Nat) :
    RatQ.ofNat (n + 1) * binomQ x (n + 1) = binomQ x n * (x - RatQ.ofNat n) := by
  change RatQ.ofNat (n + 1) * (fallingFact x n * (x - RatQ.ofNat n) * RatQ.inv (RatQ.ofNat (fact (n + 1)))) =
      (fallingFact x n * RatQ.inv (RatQ.ofNat (fact n))) * (x - RatQ.ofNat n)
  rw [inv_fact_succ n]
  have hcancel : RatQ.ofNat (n + 1) * RatQ.inv (RatQ.ofNat (n + 1)) = 1 :=
    RatQ.ofNat_mul_inv (n + 1) (Nat.succ_pos n)
  calc
    RatQ.ofNat (n + 1) * (fallingFact x n * (x - RatQ.ofNat n) *
        (RatQ.inv (RatQ.ofNat (n + 1)) * RatQ.inv (RatQ.ofNat (fact n))))
        = (RatQ.ofNat (n + 1) * RatQ.inv (RatQ.ofNat (n + 1))) *
          (fallingFact x n * RatQ.inv (RatQ.ofNat (fact n)) * (x - RatQ.ofNat n)) := by
          simp only [RatQ.mul_assoc, RatQ.mul_comm, RatQ.mul_left_comm]
    _ = 1 * (fallingFact x n * RatQ.inv (RatQ.ofNat (fact n)) * (x - RatQ.ofNat n)) := by
          rw [hcancel]
    _ = fallingFact x n * RatQ.inv (RatQ.ofNat (fact n)) * (x - RatQ.ofNat n) := RatQ.one_mul _

/-- Key telescoping identity (1): `(j + 1) * c_{j+1}(a) = C(a, j)` for all `a ∈ ℚ, j ∈ ℕ`. -/
theorem lagrangeWeight_mul_index (a : RatQ) (j : Nat) :
    RatQ.ofNat (j + 1) * lagrangeWeight a (j + 1) = binomQ a j := by
  change RatQ.ofNat (j + 1) * (fallingFact a j * RatQ.inv (RatQ.ofNat (fact (j + 1)))) =
      fallingFact a j * RatQ.inv (RatQ.ofNat (fact j))
  rw [inv_fact_succ j]
  have hcancel : RatQ.ofNat (j + 1) * RatQ.inv (RatQ.ofNat (j + 1)) = 1 :=
    RatQ.ofNat_mul_inv (j + 1) (Nat.succ_pos j)
  calc
    RatQ.ofNat (j + 1) * (fallingFact a j * (RatQ.inv (RatQ.ofNat (j + 1)) * RatQ.inv (RatQ.ofNat (fact j))))
        = (RatQ.ofNat (j + 1) * RatQ.inv (RatQ.ofNat (j + 1))) *
          (fallingFact a j * RatQ.inv (RatQ.ofNat (fact j))) := by
          simp only [RatQ.mul_assoc, RatQ.mul_comm, RatQ.mul_left_comm]
    _ = 1 * (fallingFact a j * RatQ.inv (RatQ.ofNat (fact j))) := by rw [hcancel]
    _ = fallingFact a j * RatQ.inv (RatQ.ofNat (fact j)) := RatQ.one_mul _

/-- Key telescoping identity (2): `(a - j) * c_{j+1}(a) = C(a, j+1)` for all `a ∈ ℚ, j ∈ ℕ`. -/
theorem lagrangeWeight_mul_rem (a : RatQ) (j : Nat) :
    (a - RatQ.ofNat j) * lagrangeWeight a (j + 1) = binomQ a (j + 1) := by
  change (a - RatQ.ofNat j) * (fallingFact a j * RatQ.inv (RatQ.ofNat (fact (j + 1)))) =
      fallingFact a j * (a - RatQ.ofNat j) * RatQ.inv (RatQ.ofNat (fact (j + 1)))
  simp only [RatQ.mul_assoc, RatQ.mul_left_comm]

/-- Derivative identity for `(1-u)^{-a}` coefficients:
    `(k + 1) * [u^{k+1}](1-u)^{-a} = a * [u^k](1-u)^{-(a+1)}`. -/
theorem negBinomCoeff_deriv (a : RatQ) (k : Nat) :
    RatQ.ofNat (k + 1) * negBinomCoeff a (k + 1) = a * negBinomCoeff (a + 1) k := by
  cases k with
  | zero =>
    change RatQ.ofNat 1 * (1 * ((a + RatQ.ofNat 0) - RatQ.ofNat 0) * RatQ.inv (RatQ.ofNat 1)) = a * 1
    have h0 : RatQ.ofNat 0 = 0 := rfl
    have h1 : RatQ.ofNat 1 = 1 := rfl
    have hinv1 : RatQ.inv (1 : RatQ) = 1 := by decide
    rw [h0, h1, hinv1, RatQ.one_mul, RatQ.one_mul, RatQ.mul_one, RatQ.mul_one]
    change a + 0 + (-0) = a
    rw [RatQ.add_zero, RatQ.neg_zero, RatQ.add_zero]
  | succ m =>
    change RatQ.ofNat (m + 2) * binomQ (a + RatQ.ofNat (m + 1)) (m + 2) =
        a * binomQ ((a + 1) + RatQ.ofNat m) (m + 1)
    have hstep := binomQ_succ_mul (a + RatQ.ofNat (m + 1)) (m + 1)
    have hsub : (a + RatQ.ofNat (m + 1)) - RatQ.ofNat (m + 1) = a := by
      change (a + RatQ.ofNat (m + 1)) + (-RatQ.ofNat (m + 1)) = a
      rw [RatQ.add_assoc, RatQ.add_neg_cancel, RatQ.add_zero]
    have hadd : a + RatQ.ofNat (m + 1) = (a + 1) + RatQ.ofNat m := by
      have hm : RatQ.ofNat (m + 1) = RatQ.ofNat 1 + RatQ.ofNat m := by
        rw [Nat.add_comm]; exact RatQ.ofNat_add 1 m
      have h1 : RatQ.ofNat 1 = 1 := rfl
      rw [hm, h1, RatQ.add_assoc]
    rw [hstep, hsub, hadd, RatQ.mul_comm]

/-- Fuss-Catalan identity: `C_k^{(r+1)} = (1/k) [u^{k-1}](1-u)^{-(rk+2)}` for `k ≥ 1`. -/
theorem fussCatalan_eq_negBinom (r : RatQ) (k : Nat) :
    fussCatalan r (k + 1) =
      RatQ.inv (RatQ.ofNat (k + 1)) * negBinomCoeff (r * RatQ.ofNat (k + 1) + 2) k := by
  cases k with
  | zero =>
    change RatQ.inv (RatQ.ofNat 1) * (1 * RatQ.inv (RatQ.ofNat 1)) = RatQ.inv (RatQ.ofNat 1) * 1
    have h1 : RatQ.inv (RatQ.ofNat 1) = 1 := by decide
    rw [h1, RatQ.one_mul]
  | succ m =>
    change RatQ.inv (RatQ.ofNat (m + 2)) * binomQ ((r + 1) * RatQ.ofNat (m + 2)) (m + 1) =
        RatQ.inv (RatQ.ofNat (m + 2)) * binomQ ((r * RatQ.ofNat (m + 2) + 2) + RatQ.ofNat m) (m + 1)
    have harg : (r + 1) * RatQ.ofNat (m + 2) =
        (r * RatQ.ofNat (m + 2) + 2) + RatQ.ofNat m := by
      rw [RatQ.right_distrib, RatQ.one_mul]
      have h2m : RatQ.ofNat (m + 2) = 2 + RatQ.ofNat m := by
        rw [Nat.add_comm]; exact RatQ.ofNat_add 2 m
      rw [h2m, RatQ.add_assoc]
    rw [harg]

end AllRFussCatalan

end
