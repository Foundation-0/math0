import Init

/-!
Exponent-aligned exact RNS dot products and tail enclosures, in pure `Init`.

Every integer below is the exact dyadic value scaled by a common power of two,
so the development never mentions `Real` or `Float`. Moduli are positive and
pairwise coprime. Centered recovery uses the strict capacity `|S| * 2 < P`.
-/

set_option maxHeartbeats 2000000

namespace AlignedRns

/-! ### Modulus products and pairwise coprimeness -/

def natProd : List Nat → Nat
  | [] => 1
  | m :: ms => m * natProd ms

def AllPos : List Nat → Prop
  | [] => True
  | m :: ms => 0 < m ∧ AllPos ms

def CoprimeToAll (m : Nat) : List Nat → Prop
  | [] => True
  | n :: ns => Nat.gcd m n = 1 ∧ CoprimeToAll m ns

def PairwiseCoprime : List Nat → Prop
  | [] => True
  | m :: ms => CoprimeToAll m ms ∧ PairwiseCoprime ms

theorem natProd_pos {ms : List Nat} (h : AllPos ms) : 0 < natProd ms := by
  induction ms with
  | nil => simp [natProd]
  | cons m ms ih =>
    rcases h with ⟨hm, hms⟩
    exact Nat.mul_pos hm (ih hms)

theorem gcd_natProd_of_coprimeToAll {m : Nat} {ms : List Nat}
    (h : CoprimeToAll m ms) : Nat.gcd m (natProd ms) = 1 := by
  induction ms with
  | nil => simp [natProd]
  | cons n ns ih =>
    rcases h with ⟨hn, hns⟩
    rw [natProd, Nat.gcd_mul_right_right_of_gcd_eq_one hn]
    exact ih hns

theorem nat_mul_dvd_of_coprime {m n k : Nat} (h : Nat.gcd m n = 1)
    (hm : m ∣ k) (hn : n ∣ k) : m * n ∣ k := by
  have hlcm : Nat.lcm m n ∣ k := Nat.lcm_dvd hm hn
  have heq : Nat.lcm m n = m * n :=
    Nat.lcm_eq_mul_iff.mpr (Or.inr (Or.inr h))
  rwa [heq] at hlcm

theorem int_mul_dvd_of_coprime {m n : Nat} {k : Int} (h : Nat.gcd m n = 1)
    (hm : (m : Int) ∣ k) (hn : (n : Int) ∣ k) : ((m * n : Nat) : Int) ∣ k := by
  have hm' : m ∣ k.natAbs := Int.ofNat_dvd_left.mp hm
  have hn' : n ∣ k.natAbs := Int.ofNat_dvd_left.mp hn
  exact Int.ofNat_dvd_left.mpr (nat_mul_dvd_of_coprime h hm' hn')

theorem mem_dvd_natProd {m : Nat} {ms : List Nat} (h : m ∈ ms) : m ∣ natProd ms := by
  induction ms with
  | nil => cases h
  | cons n ns ih =>
    rw [natProd]
    rcases List.mem_cons.mp h with rfl | hmem
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_mul_left_of_dvd (ih hmem) n

theorem prod_dvd_of_pairwise {ms : List Nat} {k : Int}
    (hpos : AllPos ms) (hcop : PairwiseCoprime ms)
    (hdiv : ∀ m, m ∈ ms → (m : Int) ∣ k) : ((natProd ms : Nat) : Int) ∣ k := by
  induction ms with
  | nil =>
    exact ⟨k, by simp [natProd]⟩
  | cons m ms ih =>
    rcases hpos with ⟨hm, hpos⟩
    rcases hcop with ⟨hcopm, hcop⟩
    have hmdiv : (m : Int) ∣ k := hdiv m List.mem_cons_self
    have htail : ((natProd ms : Nat) : Int) ∣ k :=
      ih hpos hcop (fun m' hmem => hdiv m' (List.mem_cons_of_mem _ hmem))
    have hgcd : Nat.gcd m (natProd ms) = 1 := gcd_natProd_of_coprimeToAll hcopm
    simpa [natProd] using int_mul_dvd_of_coprime hgcd hmdiv htail

/-! ### Centered uniqueness -/

theorem sub_natAbs_lt_of_centered_pair {a b : Int} {P : Nat}
    (ha : 2 * a.natAbs < P) (hb : 2 * b.natAbs < P) : (a - b).natAbs < P := by
  have hle : (a - b).natAbs ≤ a.natAbs + b.natAbs := Int.natAbs_sub_le a b
  have hsum : a.natAbs + b.natAbs < P := by
    have hadd : 2 * a.natAbs + 2 * b.natAbs < P + P := Nat.add_lt_add ha hb
    have htwice : 2 * (a.natAbs + b.natAbs) < 2 * P := by
      simpa [Nat.mul_add, Nat.two_mul] using hadd
    exact Nat.lt_of_mul_lt_mul_left htwice
  exact Nat.lt_of_le_of_lt hle hsum

/-- Two strictly centered residues of the same class modulo `P` are equal. -/
theorem centered_unique {a b : Int} {P : Nat}
    (ha : 2 * a.natAbs < P) (hb : 2 * b.natAbs < P)
    (hcong : a % (P : Int) = b % (P : Int)) : a = b := by
  have hdvd : (P : Int) ∣ a - b := by
    rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero]
    exact hcong
  have hlt : (a - b).natAbs < (P : Int).natAbs := by
    simpa using sub_natAbs_lt_of_centered_pair ha hb
  exact Int.eq_of_sub_eq_zero (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd hlt)

theorem centered_in_bmod_range {a : Int} {P : Nat}
    (hP : 0 < P) (ha : 2 * a.natAbs < P) :
    -((P : Int) / 2) ≤ a ∧ a < ((P : Int) + 1) / 2 := by
  have hP0 : (0 : Int) < P := by exact_mod_cast hP
  by_cases hsign : 0 ≤ a
  · have hco : (a.natAbs : Int) = a := Int.natAbs_of_nonneg hsign
    have haI : 2 * a < (P : Int) := by omega
    constructor
    · have hnn : (0 : Int) ≤ (P : Int) / 2 :=
        Int.ediv_nonneg (Int.natCast_nonneg _) (by decide)
      exact Int.le_trans (Int.neg_nonpos_of_nonneg hnn) hsign
    · omega
  · have hlt : a < 0 := Int.lt_of_not_ge hsign
    have hco : (a.natAbs : Int) = -a := Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hlt)
    have haI : 2 * (-a) < (P : Int) := by omega
    constructor <;> omega

theorem bmod_eq_self_of_centered {a : Int} {P : Nat}
    (hP : 0 < P) (ha : 2 * a.natAbs < P) : a.bmod P = a := by
  rw [Int.bmod_eq_iff hP]
  exact ⟨(centered_in_bmod_range hP ha).1, (centered_in_bmod_range hP ha).2, ⟨0, by simp⟩⟩

theorem bmod_eq_of_emod_eq {x y : Int} {m : Nat}
    (h : x % (m : Int) = y % (m : Int)) : x.bmod m = y.bmod m := by
  simp [Int.bmod_def, h]

theorem emod_eq_of_dvd_sub {a b d : Int} (h : d ∣ a - b) : a % d = b % d := by
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero]
  exact h

/-! ### Explicit CRT -/

def crtRaw (r y : Int) (m n : Nat) : Int :=
  r * (n : Int) * (Nat.extendedGcd m n).coeffB +
    y * (m : Int) * (Nat.extendedGcd m n).coeffA

theorem crtRaw_emod_mod (r y : Int) (m n : Nat) (hgcd : Nat.gcd m n = 1) :
    crtRaw r y m n % (m : Int) = r % (m : Int) := by
  have hbez0 := Nat.extendedGcd_bezout m n
  rw [hgcd] at hbez0
  generalize hs : (Nat.extendedGcd m n).coeffA = s
  generalize ht : (Nat.extendedGcd m n).coeffB = t
  have hbez : (1 : Int) = (m : Int) * s + (n : Int) * t := by simpa [hs, ht] using hbez0
  have hx : crtRaw r y m n = r * ((n : Int) * t) + (y * (m : Int)) * s := by
    simp [crtRaw, hs, ht, Int.mul_assoc]
  rw [hx]
  have hform : (y * (m : Int)) * s = (y * s) * (m : Int) := by grind
  rw [Int.add_emod, hform, Int.mul_emod_left, Int.add_zero, Int.emod_emod]
  have hnt : (n : Int) * t = 1 - (m : Int) * s := by grind
  rw [hnt]
  have hlin : r * (1 - (m : Int) * s) = r + (-(r * s)) * (m : Int) := by grind
  rw [hlin, Int.add_mul_emod_self_right]

theorem crtRaw_emod_prod (r y : Int) (m n : Nat) (hgcd : Nat.gcd m n = 1) :
    crtRaw r y m n % (n : Int) = y % (n : Int) := by
  have hbez0 := Nat.extendedGcd_bezout m n
  rw [hgcd] at hbez0
  generalize hs : (Nat.extendedGcd m n).coeffA = s
  generalize ht : (Nat.extendedGcd m n).coeffB = t
  have hbez : (1 : Int) = (m : Int) * s + (n : Int) * t := by simpa [hs, ht] using hbez0
  have hx : crtRaw r y m n = r * ((n : Int) * t) + y * ((m : Int) * s) := by
    simp [crtRaw, hs, ht, Int.mul_assoc]
  have hform : r * ((n : Int) * t) = (r * t) * (n : Int) := by
    calc
      r * ((n : Int) * t) = (r * (n : Int)) * t := by rw [Int.mul_assoc]
      _ = ((n : Int) * r) * t := by rw [Int.mul_comm r (n : Int)]
      _ = (n : Int) * (r * t) := by rw [Int.mul_assoc]
      _ = (r * t) * (n : Int) := by rw [Int.mul_comm]
  rw [hx, Int.add_emod, hform, Int.mul_emod_left, Int.zero_add, Int.emod_emod]
  have hms : (m : Int) * s = 1 - (n : Int) * t := by grind
  rw [hms]
  have hlin : y * (1 - (n : Int) * t) = y + (-(y * t)) * (n : Int) := by grind
  rw [hlin, Int.add_mul_emod_self_right]

def moduliOf : List (Int × Nat) → List Nat
  | [] => []
  | (_, m) :: rest => m :: moduliOf rest

def crt : List (Int × Nat) → Int
  | [] => 0
  | (r, m) :: rest =>
    (crtRaw r (crt rest) m (natProd (moduliOf rest))).bmod
      (m * natProd (moduliOf rest))

def residuePairs (S : Int) : List Nat → List (Int × Nat)
  | [] => []
  | m :: ms => (S % (m : Int), m) :: residuePairs S ms

theorem moduliOf_residuePairs (S : Int) (ms : List Nat) :
    moduliOf (residuePairs S ms) = ms := by
  induction ms with
  | nil => simp [moduliOf, residuePairs]
  | cons m ms ih => simp [moduliOf, residuePairs, ih]

theorem bmod_emod_factor_left (raw : Int) (m n : Nat) :
    (raw.bmod (m * n)) % (m : Int) = raw % (m : Int) := by
  have hd : (m : Int) ∣ ((m * n : Nat) : Int) := by
    exact_mod_cast Nat.dvd_mul_right m n
  calc
    (raw.bmod (m * n)) % (m : Int)
        = ((raw.bmod (m * n)) % ((m * n : Nat) : Int)) % (m : Int) := by
          rw [← Int.emod_emod_of_dvd (raw.bmod (m * n)) hd]
    _ = (raw % ((m * n : Nat) : Int)) % (m : Int) := by rw [Int.bmod_emod]
    _ = raw % (m : Int) := Int.emod_emod_of_dvd raw hd

theorem bmod_emod_factor_right (raw : Int) (m n : Nat) :
    (raw.bmod (m * n)) % (n : Int) = raw % (n : Int) := by
  have hd : (n : Int) ∣ ((m * n : Nat) : Int) := by
    exact_mod_cast Nat.dvd_mul_left n m
  calc
    (raw.bmod (m * n)) % (n : Int)
        = ((raw.bmod (m * n)) % ((m * n : Nat) : Int)) % (n : Int) := by
          rw [← Int.emod_emod_of_dvd (raw.bmod (m * n)) hd]
    _ = (raw % ((m * n : Nat) : Int)) % (n : Int) := by rw [Int.bmod_emod]
    _ = raw % (n : Int) := Int.emod_emod_of_dvd raw hd

theorem crt_agrees (S : Int) (ms : List Nat) (hpos : AllPos ms)
    (hcop : PairwiseCoprime ms) :
    ((natProd ms : Nat) : Int) ∣ S - crt (residuePairs S ms) := by
  induction ms with
  | nil =>
    simp [natProd, residuePairs, crt]
  | cons m ms ih =>
    rcases hpos with ⟨hm, hpos⟩
    rcases hcop with ⟨hcopm, hcop⟩
    have ih' := ih hpos hcop
    have hgcd : Nat.gcd m (natProd ms) = 1 := gcd_natProd_of_coprimeToAll hcopm
    let n := natProd ms
    let y := crt (residuePairs S ms)
    let raw := crtRaw (S % (m : Int)) y m n
    have hC : crt (residuePairs S (m :: ms)) = raw.bmod (m * n) := by
      simp [residuePairs, crt, moduliOf_residuePairs, raw, y, n]
    have hCm : crt (residuePairs S (m :: ms)) % (m : Int) = S % (m : Int) := by
      rw [hC, bmod_emod_factor_left, crtRaw_emod_mod _ _ _ _ hgcd, Int.emod_emod]
    have hCy : y % (n : Int) = S % (n : Int) := by
      symm
      exact emod_eq_of_dvd_sub ih'
    have hCn : crt (residuePairs S (m :: ms)) % (n : Int) = S % (n : Int) := by
      rw [hC, bmod_emod_factor_right, crtRaw_emod_prod _ _ _ _ hgcd, hCy]
    have hdm : (m : Int) ∣ S - crt (residuePairs S (m :: ms)) := by
      rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero]
      exact hCm.symm
    have hdn : (n : Int) ∣ S - crt (residuePairs S (m :: ms)) := by
      rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero]
      exact hCn.symm
    simpa [natProd, n] using int_mul_dvd_of_coprime hgcd hdm hdn

theorem crt_channel (S : Int) (ms : List Nat) (m : Nat)
    (hpos : AllPos ms) (hcop : PairwiseCoprime ms) (hm : m ∈ ms) :
    crt (residuePairs S ms) % (m : Int) = S % (m : Int) := by
  have hdiv : ((natProd ms : Nat) : Int) ∣ S - crt (residuePairs S ms) :=
    crt_agrees S ms hpos hcop
  have hmP : (m : Int) ∣ ((natProd ms : Nat) : Int) := by
    exact_mod_cast mem_dvd_natProd hm
  have hmS : (m : Int) ∣ S - crt (residuePairs S ms) := Int.dvd_trans hmP hdiv
  exact (emod_eq_of_dvd_sub hmS).symm

/-- If `2 * |S| < ∏ pᵢ`, the centered CRT of the residues `S % pᵢ` returns `S`. -/
theorem crt_recovers (S : Int) (ms : List Nat) (hpos : AllPos ms)
    (hcop : PairwiseCoprime ms) (hcent : 2 * S.natAbs < natProd ms) :
    crt (residuePairs S ms) = S := by
  have hP : 0 < natProd ms := natProd_pos hpos
  have hdiv := crt_agrees S ms hpos hcop
  have hmod : S % ((natProd ms : Nat) : Int) = crt (residuePairs S ms) % ((natProd ms : Nat) : Int) :=
    emod_eq_of_dvd_sub hdiv
  have hb : S.bmod (natProd ms) = (crt (residuePairs S ms)).bmod (natProd ms) :=
    bmod_eq_of_emod_eq hmod
  have hself : S.bmod (natProd ms) = S := bmod_eq_self_of_centered hP hcent
  have hfixed : (crt (residuePairs S ms)).bmod (natProd ms) = crt (residuePairs S ms) := by
    cases ms with
    | nil =>
      simp [natProd] at hcent
      have hS : S = 0 := Int.natAbs_eq_zero.mp (by omega)
      subst hS
      simp [crt, residuePairs]
    | cons m ms =>
      rw [natProd]
      simp only [residuePairs, crt, moduliOf_residuePairs]
      exact Int.bmod_bmod
  exact (hself.symm.trans (hb.trans hfixed)).symm

/-! ### Exact integer dot products -/

def dot : List (Int × Int) → Int
  | [] => 0
  | (a, b) :: xs => a * b + dot xs

def dotMod (xs : List (Int × Int)) (p : Nat) : Int :=
  match xs with
  | [] => 0
  | (a, b) :: xs => ((a % (p : Int)) * (b % (p : Int)) + dotMod xs p) % (p : Int)

theorem natAbs_dot_le (A B : Nat) (xs : List (Int × Int))
    (h : ∀ p ∈ xs, p.1.natAbs ≤ A ∧ p.2.natAbs ≤ B) :
    (dot xs).natAbs ≤ xs.length * A * B := by
  induction xs with
  | nil => simp [dot]
  | cons p xs ih =>
    rcases p with ⟨a, b⟩
    have hhead := h (a, b) List.mem_cons_self
    have htail : ∀ q ∈ xs, q.1.natAbs ≤ A ∧ q.2.natAbs ≤ B :=
      fun q hq => h q (List.mem_cons_of_mem _ hq)
    have hab : (a * b).natAbs ≤ A * B := by
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul hhead.1 hhead.2
    calc
      (dot ((a, b) :: xs)).natAbs = (a * b + dot xs).natAbs := by simp [dot]
      _ ≤ (a * b).natAbs + (dot xs).natAbs := Int.natAbs_add_le _ _
      _ ≤ A * B + xs.length * A * B := Nat.add_le_add hab (ih htail)
      _ = (xs.length + 1) * A * B := by
        have hlen : (xs.length + 1) * A * B = xs.length * A * B + A * B := by
          simp [Nat.succ_mul, Nat.add_mul, Nat.mul_assoc]
        omega

theorem dot_emod_eq_dotMod (xs : List (Int × Int)) (p : Nat) :
    dot xs % (p : Int) = dotMod xs p := by
  induction xs with
  | nil => simp [dot, dotMod, Int.zero_emod]
  | cons head xs ih =>
    rcases head with ⟨a, b⟩
    simp only [dot, dotMod]
    rw [Int.add_emod, Int.mul_emod, ih]
    exact Int.emod_add_emod ((a % (p : Int)) * (b % (p : Int))) (p : Int) (dotMod xs p)

def dotResiduePairs (xs : List (Int × Int)) : List Nat → List (Int × Nat)
  | [] => []
  | m :: ms => (dotMod xs m, m) :: dotResiduePairs xs ms

theorem dotResiduePairs_eq (xs : List (Int × Int)) (ms : List Nat) :
    dotResiduePairs xs ms = residuePairs (dot xs) ms := by
  induction ms with
  | nil => simp [dotResiduePairs, residuePairs]
  | cons m ms ih =>
    simp [dotResiduePairs, residuePairs, ih, dot_emod_eq_dotMod]

theorem dot_two_mul_lt_of_capacity (A B : Nat) (xs : List (Int × Int)) (ms : List Nat)
    (h : ∀ p ∈ xs, p.1.natAbs ≤ A ∧ p.2.natAbs ≤ B)
    (hcap : 2 * xs.length * A * B < natProd ms) :
    2 * (dot xs).natAbs < natProd ms := by
  have hle := natAbs_dot_le A B xs h
  have hmul := Nat.mul_le_mul_left 2 hle
  have hre : 2 * (xs.length * A * B) = 2 * xs.length * A * B := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc]
  exact Nat.lt_of_le_of_lt (hre ▸ hmul) hcap

/-- Capacity `2 * n * A * B < P` makes the RNS accumulation of `aₖ bₖ` exact. -/
theorem dot_crt_exact (A B : Nat) (xs : List (Int × Int)) (ms : List Nat)
    (h : ∀ p ∈ xs, p.1.natAbs ≤ A ∧ p.2.natAbs ≤ B)
    (hpos : AllPos ms) (hcop : PairwiseCoprime ms)
    (hcap : 2 * xs.length * A * B < natProd ms) :
    crt (dotResiduePairs xs ms) = dot xs := by
  rw [dotResiduePairs_eq]
  exact crt_recovers (dot xs) ms hpos hcop (dot_two_mul_lt_of_capacity A B xs ms h hcap)

/-! ### Exponent-aligned fixed-point split -/

def pow2 (k : Nat) : Int := (2 : Int) ^ k

theorem two_pow_pos (k : Nat) : 0 < 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    exact Nat.mul_pos ih (by decide)

theorem one_le_two_pow (k : Nat) : 1 ≤ 2 ^ k :=
  Nat.succ_le_of_lt (two_pow_pos k)

structure Dyad where
  mant : Int
  exp : Int
deriving Repr, DecidableEq

def scaled (t : Dyad) (emin : Int) : Int :=
  t.mant * pow2 (t.exp - emin).toNat

def quantum (anchor emin : Int) : Int :=
  pow2 (anchor - emin).toNat

def alignedTerm (t : Dyad) (emin anchor : Int) : Int :=
  (scaled t emin).tdiv (quantum anchor emin)

def tailTerm (t : Dyad) (emin anchor : Int) : Int :=
  (scaled t emin).tmod (quantum anchor emin)

def exactSum : List Dyad → Int → Int
  | [], _ => 0
  | t :: ts, emin => scaled t emin + exactSum ts emin

def alignedSum : List Dyad → Int → Int → Int
  | [], _, _ => 0
  | t :: ts, emin, anchor => alignedTerm t emin anchor + alignedSum ts emin anchor

def tailSum : List Dyad → Int → Int → Int
  | [], _, _ => 0
  | t :: ts, emin, anchor => tailTerm t emin anchor + tailSum ts emin anchor

/-- Discarded scaled weight of one term: `0` once the exponent clears the anchor,
otherwise `(2^δ - 1) * 2^(exp - emin)` for the right shift `δ`. -/
def shiftCap (t : Dyad) (emin anchor : Int) : Nat :=
  if anchor ≤ t.exp then 0
  else (2 ^ (anchor - t.exp).toNat - 1) * 2 ^ (t.exp - emin).toNat

def sharpTailBound : List Dyad → Int → Int → Nat
  | [], _, _ => 0
  | t :: ts, emin, anchor => shiftCap t emin anchor + sharpTailBound ts emin anchor

theorem pow2_pos (k : Nat) : 0 < pow2 k :=
  Int.pow_pos (by decide : 0 < (2 : Int))

theorem natAbs_two : Int.natAbs (2 : Int) = 2 := rfl

theorem natAbs_two_pow (k : Nat) : ((2 : Int) ^ k).natAbs = 2 ^ k := by
  rw [Int.natAbs_pow, natAbs_two]

theorem toNat_sub_split {a b c : Int} (hab : a ≤ b) (hbc : b ≤ c) :
    (c - a).toNat = (b - a).toNat + (c - b).toNat := by
  apply Int.ofNat_inj.mp
  rw [Int.natCast_add, Int.toNat_sub_of_le (Int.le_trans hab hbc),
    Int.toNat_sub_of_le hab, Int.toNat_sub_of_le hbc]
  omega

theorem quantum_pos {anchor emin : Int} (_h : emin ≤ anchor) : 0 < quantum anchor emin := by
  simpa [quantum, pow2] using pow2_pos (anchor - emin).toNat

theorem tmod_eq_zero_of_dvd {a b : Int} (h : b ∣ a) : Int.tmod a b = 0 :=
  Int.tmod_eq_zero_of_dvd h

theorem scaled_split (t : Dyad) (emin anchor : Int) :
    scaled t emin =
      alignedTerm t emin anchor * quantum anchor emin + tailTerm t emin anchor := by
  have h := Int.tmod_add_mul_tdiv (scaled t emin) (quantum anchor emin)
  calc
    scaled t emin
        = tailTerm t emin anchor + quantum anchor emin * alignedTerm t emin anchor := by
          simpa [tailTerm, alignedTerm] using h.symm
    _ = tailTerm t emin anchor + alignedTerm t emin anchor * quantum anchor emin := by
          rw [Int.mul_comm (quantum anchor emin)]
    _ = alignedTerm t emin anchor * quantum anchor emin + tailTerm t emin anchor := by
          rw [Int.add_comm]

theorem exact_eq_aligned_mul_add_tail (ts : List Dyad) (emin anchor : Int) :
    exactSum ts emin =
      alignedSum ts emin anchor * quantum anchor emin + tailSum ts emin anchor := by
  induction ts with
  | nil => simp [exactSum, alignedSum, tailSum]
  | cons t ts ih =>
    simp only [exactSum, alignedSum, tailSum]
    have hs := scaled_split t emin anchor
    calc
      scaled t emin + exactSum ts emin
          = alignedTerm t emin anchor * quantum anchor emin + tailTerm t emin anchor +
              (alignedSum ts emin anchor * quantum anchor emin + tailSum ts emin anchor) := by
            rw [hs, ih]
      _ = (alignedTerm t emin anchor + alignedSum ts emin anchor) * quantum anchor emin +
            (tailTerm t emin anchor + tailSum ts emin anchor) := by
        grind

theorem tmod_natAbs_le_pred {a q : Int} (hq : 0 < q) :
    (a.tmod q).natAbs ≤ q.natAbs - 1 := by
  have hlt : (a.tmod q).natAbs < q.natAbs := by
    rw [Int.natAbs_tmod]
    exact Nat.mod_lt _ (Int.natAbs_pos.mpr (Int.ne_of_gt hq))
  omega

theorem scaled_shift_mul (t : Dyad) (emin anchor : Int)
    (_hmin : emin ≤ t.exp) (hanch : emin ≤ anchor) (hle : anchor ≤ t.exp) :
    scaled t emin =
      (t.mant * pow2 (t.exp - anchor).toNat) * quantum anchor emin := by
  have hsplit := toNat_sub_split (a := emin) (b := anchor) (c := t.exp) hanch hle
  unfold scaled quantum pow2
  rw [hsplit, Int.pow_add, Int.mul_comm ((2 : Int) ^ (anchor - emin).toNat), ← Int.mul_assoc]

theorem quantum_dvd_scaled_of_anchor_le (t : Dyad) (emin anchor : Int)
    (hmin : emin ≤ t.exp) (hanch : emin ≤ anchor) (hle : anchor ≤ t.exp) :
    quantum anchor emin ∣ scaled t emin :=
  ⟨t.mant * pow2 (t.exp - anchor).toNat, by
    rw [Int.mul_comm]
    exact scaled_shift_mul t emin anchor hmin hanch hle⟩

theorem tail_zero_of_anchor_le (t : Dyad) (emin anchor : Int)
    (hmin : emin ≤ t.exp) (hanch : emin ≤ anchor) (hle : anchor ≤ t.exp) :
    tailTerm t emin anchor = 0 :=
  tmod_eq_zero_of_dvd (quantum_dvd_scaled_of_anchor_le t emin anchor hmin hanch hle)

theorem retained_eq_shift_of_anchor_le (t : Dyad) (emin anchor : Int)
    (hmin : emin ≤ t.exp) (hanch : emin ≤ anchor) (hle : anchor ≤ t.exp) :
    alignedTerm t emin anchor = t.mant * pow2 (t.exp - anchor).toNat := by
  have heq := scaled_shift_mul t emin anchor hmin hanch hle
  have hdvd := quantum_dvd_scaled_of_anchor_le t emin anchor hmin hanch hle
  have hQ : quantum anchor emin ≠ 0 := Int.ne_of_gt (quantum_pos hanch)
  rw [alignedTerm, Int.tdiv_eq_ediv_of_dvd hdvd]
  exact Int.ediv_eq_of_eq_mul_left hQ heq

theorem sharp_tail_le (t : Dyad) (emin anchor : Int)
    (hmin : emin ≤ t.exp) (hanch : emin ≤ anchor) :
    (tailTerm t emin anchor).natAbs ≤ shiftCap t emin anchor := by
  by_cases hle : anchor ≤ t.exp
  · simp [shiftCap, hle, tail_zero_of_anchor_le t emin anchor hmin hanch hle]
  · have hlt : t.exp < anchor := Int.lt_of_not_ge hle
    have hleExp : t.exp ≤ anchor := Int.le_of_lt hlt
    let α := (t.exp - emin).toNat
    let δ := (anchor - t.exp).toNat
    have hsum : (anchor - emin).toNat = α + δ := by
      simpa [α, δ] using toNat_sub_split hmin hleExp
    have hnat : (tailTerm t emin anchor).natAbs =
        (t.mant.natAbs * 2 ^ α) % 2 ^ (α + δ) := by
      unfold tailTerm scaled quantum pow2
      rw [Int.natAbs_tmod, Int.natAbs_mul, natAbs_two_pow, natAbs_two_pow,
        show (t.exp - emin).toNat = α from rfl, hsum]
    rw [hnat, Nat.pow_add, Nat.mul_comm (t.mant.natAbs) (2 ^ α),
      Nat.mul_mod_mul_left]
    have hmod : t.mant.natAbs % 2 ^ δ ≤ 2 ^ δ - 1 :=
      (Nat.lt_iff_le_pred (two_pow_pos δ)).mp (Nat.mod_lt _ (two_pow_pos δ))
    have hmul : 2 ^ α * (t.mant.natAbs % 2 ^ δ) ≤ 2 ^ α * (2 ^ δ - 1) :=
      Nat.mul_le_mul_left _ hmod
    simpa [shiftCap, hle, α, δ, Nat.mul_comm] using hmul

theorem tailSum_le_count (ts : List Dyad) (emin anchor : Int) (hanch : emin ≤ anchor)
    (hexp : ∀ t ∈ ts, emin ≤ t.exp) :
    (tailSum ts emin anchor).natAbs ≤
      ts.length * ((quantum anchor emin).natAbs - 1) := by
  have hQ : 0 < quantum anchor emin := quantum_pos hanch
  induction ts with
  | nil => simp [tailSum]
  | cons t ts ih =>
    have hhead : emin ≤ t.exp := hexp t List.mem_cons_self
    have htail : ∀ u ∈ ts, emin ≤ u.exp := fun u hu => hexp u (List.mem_cons_of_mem _ hu)
    have hone : (tailTerm t emin anchor).natAbs ≤ (quantum anchor emin).natAbs - 1 :=
      tmod_natAbs_le_pred hQ
    calc
      (tailSum (t :: ts) emin anchor).natAbs
          = (tailTerm t emin anchor + tailSum ts emin anchor).natAbs := by simp [tailSum]
      _ ≤ (tailTerm t emin anchor).natAbs + (tailSum ts emin anchor).natAbs :=
        Int.natAbs_add_le _ _
      _ ≤ (quantum anchor emin).natAbs - 1 + ts.length * ((quantum anchor emin).natAbs - 1) :=
        Nat.add_le_add hone (ih htail)
      _ = (ts.length + 1) * ((quantum anchor emin).natAbs - 1) := by
        rw [Nat.add_one_mul, Nat.add_comm]

theorem tailSum_le_sharp (ts : List Dyad) (emin anchor : Int) (hanch : emin ≤ anchor)
    (hexp : ∀ t ∈ ts, emin ≤ t.exp) :
    (tailSum ts emin anchor).natAbs ≤ sharpTailBound ts emin anchor := by
  induction ts with
  | nil => simp [tailSum, sharpTailBound]
  | cons t ts ih =>
    have hhead : emin ≤ t.exp := hexp t List.mem_cons_self
    have htail : ∀ u ∈ ts, emin ≤ u.exp := fun u hu => hexp u (List.mem_cons_of_mem _ hu)
    calc
      (tailSum (t :: ts) emin anchor).natAbs
          ≤ (tailTerm t emin anchor).natAbs + (tailSum ts emin anchor).natAbs := by
            simp [tailSum, Int.natAbs_add_le]
      _ ≤ shiftCap t emin anchor + sharpTailBound ts emin anchor :=
        Nat.add_le_add (sharp_tail_le t emin anchor hhead hanch) (ih htail)
      _ = sharpTailBound (t :: ts) emin anchor := by simp [sharpTailBound]

theorem exp_shift_le_window (t : Dyad) (anchor : Int) (W : Nat)
    (hle : anchor ≤ t.exp) (hmax : t.exp ≤ anchor + (W : Int)) :
    (t.exp - anchor).toNat ≤ W := by
  have h0 : 0 ≤ t.exp - anchor := by omega
  have hW : t.exp - anchor ≤ (W : Int) := by omega
  have hto : ((t.exp - anchor).toNat : Int) = t.exp - anchor := Int.toNat_of_nonneg h0
  have : ((t.exp - anchor).toNat : Int) ≤ (W : Int) := by rwa [hto]
  exact_mod_cast this

theorem alignedTerm_natAbs_le (t : Dyad) (emin anchor : Int) (W : Nat)
    (hmin : emin ≤ t.exp) (hanch : emin ≤ anchor) (hmax : t.exp ≤ anchor + (W : Int)) :
    (alignedTerm t emin anchor).natAbs ≤ t.mant.natAbs * 2 ^ W := by
  by_cases hle : anchor ≤ t.exp
  · rw [retained_eq_shift_of_anchor_le t emin anchor hmin hanch hle]
    unfold pow2
    rw [Int.natAbs_mul, natAbs_two_pow]
    exact Nat.mul_le_mul_left _ <|
      Nat.pow_le_pow_right (by decide : 0 < 2) (exp_shift_le_window t anchor W hle hmax)
  · have hlt : t.exp < anchor := Int.lt_of_not_ge hle
    let α := (t.exp - emin).toNat
    let δ := (anchor - t.exp).toNat
    have hsum : (anchor - emin).toNat = α + δ := by
      simpa [α, δ] using toNat_sub_split hmin (Int.le_of_lt hlt)
    have hdiv : (alignedTerm t emin anchor).natAbs ≤ t.mant.natAbs := by
      rw [alignedTerm, Int.natAbs_tdiv]
      unfold scaled quantum pow2
      rw [show (t.exp - emin).toNat = α from rfl, Int.natAbs_mul,
        natAbs_two_pow α, natAbs_two_pow (anchor - emin).toNat, hsum, Nat.pow_add,
        Nat.mul_comm (t.mant.natAbs)]
      exact Nat.le_trans
        (Nat.le_of_eq (Nat.mul_div_mul_left t.mant.natAbs (2 ^ δ) (two_pow_pos α)))
        (Nat.div_le_self _ _)
    have hone : t.mant.natAbs ≤ t.mant.natAbs * 2 ^ W := by
      have : t.mant.natAbs * 1 ≤ t.mant.natAbs * 2 ^ W :=
        Nat.mul_le_mul_left _ (one_le_two_pow W)
      simpa using this
    exact Nat.le_trans hdiv hone

theorem alignedSum_natAbs_le (ts : List Dyad) (emin anchor : Int) (W M : Nat)
    (hanch : emin ≤ anchor)
    (hexp : ∀ t ∈ ts, emin ≤ t.exp ∧ t.exp ≤ anchor + (W : Int))
    (hmant : ∀ t ∈ ts, t.mant.natAbs ≤ M) :
    (alignedSum ts emin anchor).natAbs ≤ ts.length * (M * 2 ^ W) := by
  induction ts with
  | nil => simp [alignedSum]
  | cons t ts ih =>
    have hhead := hexp t List.mem_cons_self
    have hmantHead := hmant t List.mem_cons_self
    have htailExp : ∀ u ∈ ts, emin ≤ u.exp ∧ u.exp ≤ anchor + (W : Int) :=
      fun u hu => hexp u (List.mem_cons_of_mem _ hu)
    have htailMant : ∀ u ∈ ts, u.mant.natAbs ≤ M :=
      fun u hu => hmant u (List.mem_cons_of_mem _ hu)
    have hone : (alignedTerm t emin anchor).natAbs ≤ M * 2 ^ W := by
      exact Nat.le_trans
        (alignedTerm_natAbs_le t emin anchor W hhead.1 hanch hhead.2)
        (Nat.mul_le_mul_right _ hmantHead)
    calc
      (alignedSum (t :: ts) emin anchor).natAbs
          ≤ (alignedTerm t emin anchor).natAbs + (alignedSum ts emin anchor).natAbs := by
            simp [alignedSum, Int.natAbs_add_le]
      _ ≤ M * 2 ^ W + ts.length * (M * 2 ^ W) :=
        Nat.add_le_add hone (ih htailExp htailMant)
      _ = (ts.length + 1) * (M * 2 ^ W) := by
        rw [Nat.add_one_mul, Nat.add_comm]

theorem sign_preserved_of_tail_lt {A T Q : Int}
    (hQ : 0 < Q) (h : T.natAbs < A.natAbs * Q.natAbs) :
    (A * Q + T).sign = A.sign := by
  have hQco : Q = (Q.natAbs : Int) := (Int.natAbs_of_nonneg (Int.le_of_lt hQ)).symm
  have hTle : T ≤ (T.natAbs : Int) := Int.le_natAbs
  have hTge : -(T.natAbs : Int) ≤ T := by
    have habs := Int.le_natAbs (a := -T)
    simpa using Int.neg_le_neg habs
  rcases Int.lt_trichotomy A 0 with hA | rfl | hA
  · have hsign := Int.sign_mul_natAbs A
    rw [Int.sign_eq_neg_one_of_neg hA] at hsign
    have hAeq : A = -(A.natAbs : Int) := by simpa using hsign.symm
    have hprod : A * Q = -((A.natAbs * Q.natAbs : Nat) : Int) := by
      rw [hAeq, hQco, Int.natCast_mul]
      grind
    have hneg : A * Q + T < 0 := by omega
    rw [Int.sign_eq_neg_one_of_neg hneg, Int.sign_eq_neg_one_of_neg hA]
  · simp at h
  · have hsign := Int.sign_mul_natAbs A
    rw [Int.sign_eq_one_of_pos hA] at hsign
    have hAeq : A = (A.natAbs : Int) := by simpa using hsign.symm
    have hprod : A * Q = ((A.natAbs * Q.natAbs : Nat) : Int) := by
      rw [hAeq, hQco]
      exact (Int.natCast_mul A.natAbs Q.natAbs).symm
    have hpos : 0 < A * Q + T := by omega
    rw [Int.sign_eq_one_of_pos hpos, Int.sign_eq_one_of_pos hA]

theorem sign_preserved_of_count {A T : Int} {Q : Int} {K : Nat}
    (hQ : 0 < Q) (hT : T.natAbs ≤ K * (Q.natAbs - 1)) (hA : K < A.natAbs) :
    (A * Q + T).sign = A.sign := by
  have hQn : 0 < Q.natAbs := Int.natAbs_pos.mpr (Int.ne_of_gt hQ)
  have hApos : 0 < A.natAbs := Nat.lt_of_le_of_lt (Nat.zero_le K) hA
  have hsucc : K + 1 ≤ A.natAbs := Nat.succ_le_of_lt hA
  have hKle : K ≤ A.natAbs - 1 := Nat.le_sub_of_add_le hsucc
  have hleft : K * (Q.natAbs - 1) ≤ (A.natAbs - 1) * (Q.natAbs - 1) :=
    Nat.mul_le_mul_right _ hKle
  have hsubQ : Q.natAbs - 1 ≤ Q.natAbs := (Nat.sub_le_iff_le_add).mpr (Nat.le_add_right _ _)
  have h1 : (A.natAbs - 1) * (Q.natAbs - 1) ≤ (A.natAbs - 1) * Q.natAbs :=
    Nat.mul_le_mul_left _ hsubQ
  have hAeq : (A.natAbs - 1) + 1 = A.natAbs := Nat.sub_add_cancel (Nat.succ_le_of_lt hApos)
  have hsplit : A.natAbs * Q.natAbs = (A.natAbs - 1) * Q.natAbs + Q.natAbs := by
    calc
      A.natAbs * Q.natAbs = ((A.natAbs - 1) + 1) * Q.natAbs := by rw [hAeq]
      _ = (A.natAbs - 1) * Q.natAbs + 1 * Q.natAbs := Nat.add_mul _ _ _
      _ = (A.natAbs - 1) * Q.natAbs + Q.natAbs := by rw [Nat.one_mul]
  have h2 : (A.natAbs - 1) * Q.natAbs < A.natAbs * Q.natAbs := by
    rw [hsplit]
    exact Nat.lt_add_of_pos_right hQn
  have hstep : K * (Q.natAbs - 1) < A.natAbs * Q.natAbs :=
    Nat.lt_of_le_of_lt (Nat.le_trans hleft h1) h2
  exact sign_preserved_of_tail_lt hQ (Nat.lt_of_le_of_lt hT hstep)

theorem sign_preserved_of_sharp {A T : Int} {Q : Int} {sharp : Nat}
    (hQ : 0 < Q) (hT : T.natAbs ≤ sharp) (hdom : sharp < A.natAbs * Q.natAbs) :
    (A * Q + T).sign = A.sign := by
  exact sign_preserved_of_tail_lt hQ (Nat.lt_of_le_of_lt hT hdom)

theorem aligned_two_mul_lt (ts : List Dyad) (emin anchor : Int) (W M : Nat)
    (ms : List Nat) (hanch : emin ≤ anchor)
    (hexp : ∀ t ∈ ts, emin ≤ t.exp ∧ t.exp ≤ anchor + (W : Int))
    (hmant : ∀ t ∈ ts, t.mant.natAbs ≤ M)
    (hcap : 2 * ts.length * M * 2 ^ W < natProd ms) :
    2 * (alignedSum ts emin anchor).natAbs < natProd ms := by
  have hle := alignedSum_natAbs_le ts emin anchor W M hanch hexp hmant
  have hmul := Nat.mul_le_mul_left 2 hle
  have hre : 2 * (ts.length * (M * 2 ^ W)) = 2 * ts.length * M * 2 ^ W := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc]
  exact Nat.lt_of_le_of_lt (hre ▸ hmul) hcap

/-- RNS recovers the aligned integer, and that integer's sign is the sign of the
exact scaled dyadic sum, once the aligned sum strictly dominates the tail count. -/
theorem aligned_rns_sign_certificate
    (ts : List Dyad) (emin anchor : Int) (W M : Nat) (ms : List Nat)
    (hanch : emin ≤ anchor)
    (hexp : ∀ t ∈ ts, emin ≤ t.exp ∧ t.exp ≤ anchor + (W : Int))
    (hmant : ∀ t ∈ ts, t.mant.natAbs ≤ M)
    (hpos : AllPos ms) (hcop : PairwiseCoprime ms)
    (hcap : 2 * ts.length * M * 2 ^ W < natProd ms)
    (hdom : ts.length < (alignedSum ts emin anchor).natAbs) :
    crt (residuePairs (alignedSum ts emin anchor) ms) = alignedSum ts emin anchor ∧
      (exactSum ts emin).sign = (alignedSum ts emin anchor).sign := by
  have hrec :=
    crt_recovers (alignedSum ts emin anchor) ms hpos hcop
      (aligned_two_mul_lt ts emin anchor W M ms hanch hexp hmant hcap)
  have hexpE : ∀ t ∈ ts, emin ≤ t.exp := fun t ht => (hexp t ht).1
  have htail := tailSum_le_count ts emin anchor hanch hexpE
  have hQ : 0 < quantum anchor emin := quantum_pos hanch
  have hsign :=
    sign_preserved_of_count (A := alignedSum ts emin anchor) (T := tailSum ts emin anchor)
      (Q := quantum anchor emin) (K := ts.length) hQ htail hdom
  have hdec := exact_eq_aligned_mul_add_tail ts emin anchor
  exact ⟨hrec, by simpa [hdec] using hsign⟩

/-! ### Gaussian channel splitting `Z[i]/(p) ≅ F_p × F_p` -/

def gaussPlus (t a b : Int) : Int := a + b * t
def gaussMinus (t a b : Int) : Int := a - b * t
def gaussRe (a b c d : Int) : Int := a * c - b * d
def gaussIm (a b c d : Int) : Int := a * d + b * c

theorem gauss_mul_defect (a b c d t : Int) :
    gaussPlus t a b * gaussPlus t c d -
        gaussPlus t (gaussRe a b c d) (gaussIm a b c d)
      = b * d * (t * t + 1) ∧
    gaussMinus t a b * gaussMinus t c d -
        gaussMinus t (gaussRe a b c d) (gaussIm a b c d)
      = b * d * (t * t + 1) := by
  constructor <;> simp [gaussPlus, gaussMinus, gaussRe, gaussIm] <;> grind

theorem gauss_channel_mul (p : Nat) (t a b c d : Int) (_hp : 0 < p)
    (hroot : (t * t + 1) % (p : Int) = 0) :
    (gaussPlus t a b * gaussPlus t c d) % (p : Int) =
        gaussPlus t (gaussRe a b c d) (gaussIm a b c d) % (p : Int) ∧
    (gaussMinus t a b * gaussMinus t c d) % (p : Int) =
        gaussMinus t (gaussRe a b c d) (gaussIm a b c d) % (p : Int) := by
  have hdef := gauss_mul_defect a b c d t
  have hδ : (p : Int) ∣ t * t + 1 := (Int.dvd_iff_emod_eq_zero).mpr hroot
  have hmul : (p : Int) ∣ b * d * (t * t + 1) := by
    have hleft : (p : Int) ∣ (t * t + 1) * (b * d) :=
      Int.dvd_mul_of_dvd_left (c := b * d) hδ
    rw [Int.mul_comm (t * t + 1)] at hleft
    exact hleft
  refine ⟨?_, ?_⟩
  · rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero]
    have : gaussPlus t a b * gaussPlus t c d -
        gaussPlus t (gaussRe a b c d) (gaussIm a b c d) = b * d * (t * t + 1) := hdef.1
    simpa [this] using hmul
  · rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero]
    have : gaussMinus t a b * gaussMinus t c d -
        gaussMinus t (gaussRe a b c d) (gaussIm a b c d) = b * d * (t * t + 1) := hdef.2
    simpa [this] using hmul

theorem gauss_norm_split (a b t : Int) :
    gaussPlus t a b * gaussMinus t a b - (a * a + b * b) = -(b * b) * (t * t + 1) := by
  simp [gaussPlus, gaussMinus]
  grind

theorem two_mul_half_odd (p : Nat) (h : p % 2 = 1) : (p + 1) / 2 * 2 = p + 1 := by
  omega

theorem two_inv_emod (p : Nat) (h : p % 2 = 1) (hp : 1 < p) :
    ((((p + 1) / 2 : Nat) : Int) * 2) % (p : Int) = 1 := by
  have hmul : ((((p + 1) / 2 * 2 : Nat) : Int)) = ((p + 1 : Nat) : Int) := by
    exact_mod_cast two_mul_half_odd p h
  have hmul' : (((p + 1) / 2 : Nat) : Int) * 2 = ((p + 1 : Nat) : Int) := by
    have hc : (((p + 1) / 2 : Nat) : Int) * ((2 : Nat) : Int) =
        (((p + 1) / 2 * 2 : Nat) : Int) := by
      simp [Int.natCast_mul]
    simpa using hc.trans hmul
  rw [hmul', show ((p + 1 : Nat) : Int) = (p : Int) + 1 by simp [Int.natCast_add],
    Int.add_emod_left]
  apply Int.emod_eq_of_lt
  · decide
  · exact_mod_cast hp

theorem neg_square_root_inv (p : Nat) (t : Int) (hp : 1 < p)
    (hroot : (t * t + 1) % (p : Int) = 0) :
    (t * (-t)) % (p : Int) = 1 := by
  have hd : (p : Int) ∣ t * t + 1 := (Int.dvd_iff_emod_eq_zero).mpr hroot
  have heq : t * (-t) - 1 = -(t * t + 1) := by grind
  have hd' : (p : Int) ∣ t * (-t) - 1 := by
    rw [heq]
    exact Int.dvd_neg.mpr hd
  have hcong : t * (-t) % (p : Int) = (1 : Int) % (p : Int) :=
    (Int.emod_eq_emod_iff_emod_sub_eq_zero).mpr ((Int.dvd_iff_emod_eq_zero).mp hd')
  have hone : (1 : Int) % (p : Int) = 1 := by
    apply Int.emod_eq_of_lt
    · decide
    · exact_mod_cast hp
  simpa [hone] using hcong

theorem gauss_roundtrip_poly (p inv2 t u v : Int) (h2 : inv2 * 2 = p + 1) :
    let a := (u + v) * inv2
    let b := (u - v) * inv2 * (-t)
    a + b * t - u = p * u - inv2 * (u - v) * (t * t + 1) ∧
    a - b * t - v = p * v + inv2 * (u - v) * (t * t + 1) := by
  grind

theorem gauss_right_poly (p inv2 t a b : Int) (h2 : inv2 * 2 = p + 1) :
    let u := a + b * t
    let v := a - b * t
    (u + v) * inv2 - a = p * a ∧
    (u - v) * inv2 * (-t) - b = p * b - b * (p + 1) * (t * t + 1) := by
  grind

theorem gauss_left_inverse (p : Nat) (t u v : Int) (hodd : p % 2 = 1) (_hp : 1 < p)
    (hroot : (t * t + 1) % (p : Int) = 0) :
    let inv2 : Int := ((p + 1) / 2 : Nat)
    let a := (u + v) * inv2
    let b := (u - v) * inv2 * (-t)
    (a + b * t) % (p : Int) = u % (p : Int) ∧
      (a - b * t) % (p : Int) = v % (p : Int) := by
  intro inv2 a b
  have h2 : inv2 * 2 = (p : Int) + 1 := by
    have hnat := two_mul_half_odd p hodd
    have : (((p + 1) / 2 : Nat) : Int) * ((2 : Nat) : Int) = ((p + 1 : Nat) : Int) := by
      exact_mod_cast hnat
    simpa [inv2, Int.natCast_add] using this
  have hpoly := gauss_roundtrip_poly (p : Int) inv2 t u v h2
  have hd : (p : Int) ∣ t * t + 1 := (Int.dvd_iff_emod_eq_zero).mpr hroot
  refine ⟨?_, ?_⟩
  · rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero, hpoly.1]
    refine Int.dvd_sub ?_ ?_
    · exact Int.dvd_mul_right _ _
    · exact Int.dvd_mul_of_dvd_right (b := inv2 * (u - v)) (c := t * t + 1) hd
  · rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero, hpoly.2]
    refine Int.dvd_add ?_ ?_
    · exact Int.dvd_mul_right _ _
    · exact Int.dvd_mul_of_dvd_right (b := inv2 * (u - v)) (c := t * t + 1) hd

theorem gauss_right_inverse (p : Nat) (t a b : Int) (hodd : p % 2 = 1) (_hp : 1 < p)
    (hroot : (t * t + 1) % (p : Int) = 0) :
    let inv2 : Int := ((p + 1) / 2 : Nat)
    let u := gaussPlus t a b
    let v := gaussMinus t a b
    let a' := (u + v) * inv2
    let b' := (u - v) * inv2 * (-t)
    a' % (p : Int) = a % (p : Int) ∧ b' % (p : Int) = b % (p : Int) := by
  intro inv2 u v a' b'
  have h2 : inv2 * 2 = (p : Int) + 1 := by
    have hnat := two_mul_half_odd p hodd
    have : (((p + 1) / 2 : Nat) : Int) * ((2 : Nat) : Int) = ((p + 1 : Nat) : Int) := by
      exact_mod_cast hnat
    simpa [inv2, Int.natCast_add] using this
  have hpoly := gauss_right_poly (p : Int) inv2 t a b h2
  have hd : (p : Int) ∣ t * t + 1 := (Int.dvd_iff_emod_eq_zero).mpr hroot
  have hu : u = a + b * t := rfl
  have hv : v = a - b * t := rfl
  refine ⟨?_, ?_⟩
  · rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero]
    have : a' - a = (p : Int) * a := by simpa [a', u, v, hu, hv] using hpoly.1
    rw [this]
    exact Int.dvd_mul_right _ _
  · rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero]
    have : b' - b = (p : Int) * b - b * ((p : Int) + 1) * (t * t + 1) := by
      simpa [b', u, v, hu, hv] using hpoly.2
    rw [this]
    refine Int.dvd_sub ?_ ?_
    · exact Int.dvd_mul_right _ _
    · exact Int.dvd_mul_of_dvd_right (b := b * ((p : Int) + 1)) (c := t * t + 1) hd

/-! ### Quaternion matrix representation -/

structure Quat where
  re : Int
  i : Int
  j : Int
  k : Int
deriving Repr, DecidableEq

def Quat.add (q r : Quat) : Quat where
  re := q.re + r.re
  i := q.i + r.i
  j := q.j + r.j
  k := q.k + r.k

def Quat.mul (q r : Quat) : Quat where
  re := q.re * r.re - q.i * r.i - q.j * r.j - q.k * r.k
  i := q.re * r.i + q.i * r.re + q.j * r.k - q.k * r.j
  j := q.re * r.j - q.i * r.k + q.j * r.re + q.k * r.i
  k := q.re * r.k + q.i * r.j - q.j * r.i + q.k * r.re

def Quat.iBasis : Quat := ⟨0, 1, 0, 0⟩
def Quat.jBasis : Quat := ⟨0, 0, 1, 0⟩
def Quat.kBasis : Quat := ⟨0, 0, 0, 1⟩

structure Mat2 where
  a11 : Int
  a12 : Int
  a21 : Int
  a22 : Int
deriving Repr, DecidableEq

def Mat2.add (M N : Mat2) : Mat2 where
  a11 := M.a11 + N.a11
  a12 := M.a12 + N.a12
  a21 := M.a21 + N.a21
  a22 := M.a22 + N.a22

def Mat2.mul (M N : Mat2) : Mat2 where
  a11 := M.a11 * N.a11 + M.a12 * N.a21
  a12 := M.a11 * N.a12 + M.a12 * N.a22
  a21 := M.a21 * N.a11 + M.a22 * N.a21
  a22 := M.a21 * N.a12 + M.a22 * N.a22

def Mat2.cong (M N : Mat2) (p : Nat) : Prop :=
  M.a11 % (p : Int) = N.a11 % (p : Int) ∧
  M.a12 % (p : Int) = N.a12 % (p : Int) ∧
  M.a21 % (p : Int) = N.a21 % (p : Int) ∧
  M.a22 % (p : Int) = N.a22 % (p : Int)

/-- `φ(a + bi + cj + dk)` for a root of `x² + y² + 1 = 0`. -/
def quatToMat (x y : Int) (q : Quat) : Mat2 where
  a11 := q.re + q.i * x + q.k * y
  a12 := q.i * y - q.j - q.k * x
  a21 := q.i * y + q.j - q.k * x
  a22 := q.re - q.i * x - q.k * y

theorem quat_hom_add (x y : Int) (q r : Quat) :
    quatToMat x y (Quat.add q r) = Mat2.add (quatToMat x y q) (quatToMat x y r) := by
  simp [quatToMat, Quat.add, Mat2.add]
  grind

theorem quat_mat_mul_defect (q r : Quat) (x y : Int) :
    let M := Mat2.mul (quatToMat x y q) (quatToMat x y r)
    let N := quatToMat x y (Quat.mul q r)
    M.a11 - N.a11 = (x * x + y * y + 1) * (q.i * r.i + q.k * r.k) ∧
    M.a12 - N.a12 = (x * x + y * y + 1) * (q.k * r.i - q.i * r.k) ∧
    M.a21 - N.a21 = (x * x + y * y + 1) * (q.i * r.k - q.k * r.i) ∧
    M.a22 - N.a22 = (x * x + y * y + 1) * (q.i * r.i + q.k * r.k) := by
  simp [Mat2.mul, quatToMat, Quat.mul]
  grind

theorem quat_hom_mul (p : Nat) (x y : Int) (q r : Quat) (_hp : 0 < p)
    (hrel : (x * x + y * y + 1) % (p : Int) = 0) :
    Mat2.cong (Mat2.mul (quatToMat x y q) (quatToMat x y r))
      (quatToMat x y (Quat.mul q r)) p := by
  have hdef := quat_mat_mul_defect q r x y
  have hd : (p : Int) ∣ x * x + y * y + 1 := (Int.dvd_iff_emod_eq_zero).mpr hrel
  have hdMul (c : Int) : (p : Int) ∣ (x * x + y * y + 1) * c :=
    Int.dvd_mul_of_dvd_left (c := c) hd
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero]
    simpa [hdef.1] using hdMul (q.i * r.i + q.k * r.k)
  · rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero]
    simpa [hdef.2.1] using hdMul (q.k * r.i - q.i * r.k)
  · rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero]
    simpa [hdef.2.2.1] using hdMul (q.i * r.k - q.k * r.i)
  · rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero]
    simpa [hdef.2.2.2] using hdMul (q.i * r.i + q.k * r.k)

theorem quat_ij : Quat.mul Quat.iBasis Quat.jBasis = Quat.kBasis := by
  decide

theorem quat_ji : Quat.mul Quat.jBasis Quat.iBasis = ⟨0, 0, 0, -1⟩ := by
  decide

theorem quat_ij_ne_ji : Quat.mul Quat.iBasis Quat.jBasis ≠ Quat.mul Quat.jBasis Quat.iBasis := by
  decide

/-- The matrix image keeps `ij = k` distinct from `ji = -k` whenever `p > 2`
and `(x, y)` splits the Hamilton relation. -/
theorem quat_images_noncommute (p : Nat) (x y : Int) (hp : 2 < p)
    (hrel : (x * x + y * y + 1) % (p : Int) = 0) :
    ¬ Mat2.cong (quatToMat x y (Quat.mul Quat.iBasis Quat.jBasis))
        (quatToMat x y (Quat.mul Quat.jBasis Quat.iBasis)) p := by
  intro hcong
  rw [quat_ij, quat_ji] at hcong
  have hyDiff :
      (quatToMat x y Quat.kBasis).a11 - (quatToMat x y ⟨0, 0, 0, -1⟩).a11 = 2 * y := by
    simp [quatToMat, Quat.kBasis]
    grind
  have hxDiff :
      (quatToMat x y Quat.kBasis).a12 - (quatToMat x y ⟨0, 0, 0, -1⟩).a12 = -(2 * x) := by
    simp [quatToMat, Quat.kBasis]
    grind
  have hdy : (p : Int) ∣ 2 * y := by
    have hd : (p : Int) ∣ (quatToMat x y Quat.kBasis).a11 -
        (quatToMat x y ⟨0, 0, 0, -1⟩).a11 := by
      rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero]
      exact hcong.1
    simpa [hyDiff] using hd
  have hdx : (p : Int) ∣ 2 * x := by
    have hd : (p : Int) ∣ (quatToMat x y Quat.kBasis).a12 -
        (quatToMat x y ⟨0, 0, 0, -1⟩).a12 := by
      rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero]
      exact hcong.2.1
    have hneg : (p : Int) ∣ -(2 * x) := by simpa [hxDiff] using hd
    exact Int.dvd_neg.mp hneg
  have hx2 : (p : Int) ∣ 2 * (x * x) := by
    have : (p : Int) ∣ (2 * x) * x := Int.dvd_mul_of_dvd_left (c := x) hdx
    simpa [Int.mul_assoc] using this
  have hy2 : (p : Int) ∣ 2 * (y * y) := by
    have : (p : Int) ∣ (2 * y) * y := Int.dvd_mul_of_dvd_left (c := y) hdy
    simpa [Int.mul_assoc] using this
  have hsum : (p : Int) ∣ 2 * (x * x + y * y) := by
    have : (p : Int) ∣ 2 * (x * x) + 2 * (y * y) := Int.dvd_add hx2 hy2
    simpa [Int.mul_add] using this
  have hrelDvd : (p : Int) ∣ x * x + y * y + 1 := (Int.dvd_iff_emod_eq_zero).mpr hrel
  have h2rel : (p : Int) ∣ 2 * (x * x + y * y + 1) :=
    Int.dvd_mul_of_dvd_right (b := (2 : Int)) hrelDvd
  have hgap : 2 * (x * x + y * y + 1) - 2 * (x * x + y * y) = 2 := by grind
  have h2 : (p : Int) ∣ (2 : Int) := by
    have : (p : Int) ∣ 2 * (x * x + y * y + 1) - 2 * (x * x + y * y) :=
      Int.dvd_sub h2rel hsum
    simpa [hgap] using this
  have h2nat : p ∣ 2 := (Int.ofNat_dvd (m := p) (n := 2)).mp h2
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) h2nat
  exact Nat.lt_irrefl p (Nat.lt_of_le_of_lt hle hp)


/-! ### Concrete witnesses -/

def exampleTerms : List Dyad := [⟨3, 4⟩, ⟨1, 1⟩]

theorem example_dyadic_decomposition :
    exactSum exampleTerms 0 = 50 ∧
    alignedSum exampleTerms 0 3 = 6 ∧
    tailSum exampleTerms 0 3 = 2 ∧
    (exactSum exampleTerms 0).sign = (alignedSum exampleTerms 0 3).sign := by
  decide

theorem example_crt_negative_boundary :
    crt (residuePairs (-52) [3, 5, 7]) = -52 := by
  have hpos : AllPos [3, 5, 7] := by
    simp [AllPos]
  have hcop : PairwiseCoprime [3, 5, 7] := by
    simp [PairwiseCoprime, CoprimeToAll]
  have hcent : 2 * ((-52 : Int).natAbs) < natProd [3, 5, 7] := by
    decide
  exact crt_recovers (-52) [3, 5, 7] hpos hcop hcent

theorem example_sign_dominates_tail :
    exampleTerms.length < (alignedSum exampleTerms 0 3).natAbs ∧
    (tailSum exampleTerms 0 3).natAbs ≤
      exampleTerms.length * ((quantum 3 0).natAbs - 1) := by
  decide

end AlignedRns
