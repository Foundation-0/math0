import DiophantineReciprocity.Pell
import DiophantineReciprocity.GaussianEisenstein

/-!
# Exact certificates

A certificate has a kind and a list of fields. `check` returns `none` when it accepts and
`some fault` otherwise. The soundness theorem turns acceptance into a statement about the
objects of the other modules.
-/

namespace DiophantineReciprocity

/-- One field of a certificate. `other` stands for any value that is neither an integer nor a
list of integers. -/
inductive Field where
  | int (z : Int)
  | ints (l : List Int)
  | other

inductive Kind where
  | cfConvergent
  | pellPositive
  | pellNegative
  | negPellObstruction
  | reciprocity
  | gaussianSplit
  | eisensteinSplit
  | squaresObstruction
  | unknown

/-- Reasons for refusal. -/
inductive Fault where
  | unknownKind
  | fieldCount
  | fieldType
  | cfLength
  | cfQuotient
  | cfNumerator
  | cfDenominator
  | cfSign
  | pellDiscriminant
  | pellBase
  | pellExponent
  | pellParity
  | pellPower
  | badMode
  | unusedField
  | obstructionFactor
  | obstructionResidue
  | obstructionDivisor
  | primeTooLarge
  | notPrime
  | trialBound
  | evenPrime
  | equalPrimes
  | latticeSumFirst
  | latticeSumSecond
  | symbolFirst
  | symbolSecond
  | splitNorm
  | formExponent
  | formValue
deriving DecidableEq

structure Certificate where
  kind : Kind
  fields : List Field

/-- The fault of the first failing condition, if any. -/
def firstFault : List (Bool × Fault) → Option Fault
  | [] => none
  | (c, f) :: l => bif c then firstFault l else some f

theorem firstFault_nil : (firstFault [] = none) ↔ True := by simp [firstFault]

theorem firstFault_cons (c : Bool) (f : Fault) (l : List (Bool × Fault)) :
    firstFault ((c, f) :: l) = none ↔ c = true ∧ firstFault l = none := by
  cases c <;> simp [firstFault]

theorem firstFault_append (l m : List (Bool × Fault)) :
    firstFault (l ++ m) = none ↔ firstFault l = none ∧ firstFault m = none := by
  induction l with
  | nil => simp [firstFault]
  | cons a l ih =>
    obtain ⟨c, f⟩ := a
    rw [List.cons_append, firstFault_cons, firstFault_cons, ih, and_assoc]

/-! ## Primality by trial division -/

/-- `p` is prime by trial division up to `s`, where `s < p < (s+1)²` and `s ≤ 2000`. -/
def primeConditions (p s : Int) : List (Bool × Fault) :=
  [(decide (2 ≤ p), .notPrime),
   (decide (0 ≤ s) && decide (s ≤ 2000) && decide (s < p) && decide (p < (s + 1) * (s + 1)),
     .trialBound),
   (noDivisorUpTo p.toNat s.toNat, .notPrime)]

theorem primeConditions_sound {p s : Int} (h : firstFault (primeConditions p s) = none) :
    Prime p.toNat ∧ (p.toNat : Int) = p := by
  simp only [primeConditions, firstFault_cons, firstFault_nil, Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨h1, ⟨⟨⟨h2, _⟩, _⟩, h5⟩, h6, _⟩ := h
  have e : (p.toNat : Int) = p := Int.toNat_of_nonneg (by omega)
  refine ⟨prime_of_trial (s := s.toNat) (by omega) ?_ h6, e⟩
  have e2 : (s.toNat : Int) = s := Int.toNat_of_nonneg h2
  have : (p.toNat : Int) < ((s.toNat + 1) * (s.toNat + 1) : Nat) := by
    rw [Int.natCast_mul, Int.natCast_add, e, e2]; exact h5
  omega

theorem dvd_of_noDivisor_false {p s : Nat} (h : noDivisorUpTo p s = false) :
    ∃ k, 2 ≤ k ∧ k ≤ s ∧ k ∣ p := by
  induction s with
  | zero => simp [noDivisorUpTo] at h
  | succ s ih =>
    match s, ih, h with
    | 0, _, h => simp [noDivisorUpTo] at h
    | s + 1, ih, h =>
      simp only [noDivisorUpTo, Bool.and_eq_false_iff, bne_eq_false_iff_eq] at h
      rcases h with h | h
      · exact ⟨s + 2, by omega, by omega, Nat.dvd_of_mod_eq_zero h⟩
      · obtain ⟨k, h1, h2, h3⟩ := ih h
        exact ⟨k, h1, by omega, h3⟩

/-- The refusal `notPrime` is truthful: the number is below two or has a proper divisor. -/
theorem notPrime_truthful {p s : Int}
    (h : firstFault (primeConditions p s) = some .notPrime) : ¬ Prime p.toNat := by
  intro hp
  have h2 := hp.two_le
  have e1 : decide (2 ≤ p) = true := decide_eq_true (by omega)
  cases e2 : (decide (0 ≤ s) && decide (s ≤ 2000) && decide (s < p) &&
      decide (p < (s + 1) * (s + 1))) with
  | false => simp [primeConditions, firstFault, e1, e2] at h
  | true =>
    cases e3 : noDivisorUpTo p.toNat s.toNat with
    | true => simp [primeConditions, firstFault, e1, e2, e3] at h
    | false =>
      obtain ⟨k, hk1, hk2, hk3⟩ := dvd_of_noDivisor_false e3
      simp only [Bool.and_eq_true, decide_eq_true_eq] at e2
      rcases hp.2 k hk3 with h4 | h4 <;> omega

/-! ## The checks for each kind -/

/-- `(-1)ⁿ` by parity. -/
def signOf (n : Nat) : Int := if n % 2 = 0 then 1 else -1

theorem signOf_eq (n : Nat) : signOf n = (-1) ^ n := by
  unfold signOf
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [neg_one_pow_even h]; simp only [h, ↓reduceIte]
  · rw [neg_one_pow_odd h]; simp only [h]; rfl

/-- Quotients, claimed `(pₙ, qₙ)` and claimed determinant sign. -/
def cfConditions (l : List Int) (p q sign : Int) : List (Bool × Fault) :=
  [(decide (1 ≤ l.length) && decide (l.length ≤ 64), .cfLength),
   (l.tail.all fun t => decide (1 ≤ t), .cfQuotient),
   (decide ((mat l).a = p), .cfNumerator),
   (decide ((mat l).c = q), .cfDenominator),
   (decide ((mat l).det = sign), .cfSign)]

/-- Discriminant, base solution of norm one, exponent and the claimed power. -/
def pellPositiveConditions (d u v n x y : Int) : List (Bool × Fault) :=
  [(decide (2 ≤ d), .pellDiscriminant),
   (decide (1 < u) && decide (0 < v) && decide (pellNorm d u v = 1), .pellBase),
   (decide (1 ≤ n) && decide (n ≤ 64), .pellExponent),
   (decide (pellPow d u v n.toNat = (x, y)), .pellPower)]

/-- The same with a base of norm minus one and an odd exponent. -/
def pellNegativeConditions (d u v n x y : Int) : List (Bool × Fault) :=
  [(decide (2 ≤ d), .pellDiscriminant),
   (decide (0 < u) && decide (0 < v) && decide (pellNorm d u v = -1), .pellBase),
   (decide (1 ≤ n) && decide (n ≤ 64), .pellExponent),
   (decide (n % 2 = 1), .pellParity),
   (decide (pellPow d u v n.toNat = (x, y)), .pellPower)]

/-- Mode `0`: `d = 4 w`. Mode `1`: the prime `w ≡ 3 (mod 4)` divides `d`. -/
def negPellConditions (d mode w s : Int) : List (Bool × Fault) :=
  if mode = 0 then [(decide (d = 4 * w), .obstructionFactor), (decide (s = 0), .unusedField)]
  else if mode = 1 then
    primeConditions w s ++
      [(decide (w % 4 = 3), .obstructionResidue), (decide (d % w = 0), .obstructionDivisor)]
  else [(false, .badMode)]

/-- Two odd primes with trial bounds, the symbols `(p/q)` and `(q/p)`, and the two lattice sums
`∑ ⌊q k / p⌋` and `∑ ⌊p j / q⌋`. -/
def reciprocityConditions (p s q t pq qp sum₁ sum₂ : Int) : List (Bool × Fault) :=
  (decide (p ≤ 2000) && decide (q ≤ 2000), .primeTooLarge) ::
    (primeConditions p s ++ (primeConditions q t ++
      [(decide (p ≠ 2) && decide (q ≠ 2), .evenPrime),
       (decide (p ≠ q), .equalPrimes),
       (decide ((eisensteinSum p.toNat q.toNat : Int) = sum₁), .latticeSumFirst),
       (decide ((eisensteinSum q.toNat p.toNat : Int) = sum₂), .latticeSumSecond),
       (decide (signOf sum₂.toNat = pq), .symbolFirst),
       (decide (signOf sum₁.toNat = qp), .symbolSecond)]))

/-- A prime with trial bound and `p = a² + b²`. -/
def gaussianConditions (p s a b : Int) : List (Bool × Fault) :=
  primeConditions p s ++ [(decide (a * a + b * b = p), .splitNorm)]

/-- A prime with trial bound and `p = a² + a b + b²`. -/
def eisensteinConditions (p s a b : Int) : List (Bool × Fault) :=
  primeConditions p s ++ [(decide (a * a + a * b + b * b = p), .splitNorm)]

/-- Mode `2`: `n = 4 a + 3`. Mode `3`: `n = 4^a (8 b + 7)`. -/
def squaresConditions (n mode a b : Int) : List (Bool × Fault) :=
  if mode = 2 then
    [(decide (0 ≤ a) && decide (n = 4 * a + 3), .obstructionResidue), (decide (b = 0), .unusedField)]
  else if mode = 3 then
    [(decide (0 ≤ a) && decide (a ≤ 64), .formExponent),
     (decide (0 ≤ b) && decide (n = 4 ^ a.toNat * (8 * b + 7)), .formValue)]
  else [(false, .badMode)]

/-- The integers in a field list, provided every field is an integer. -/
def allInts : List Field → Option (List Int)
  | [] => some []
  | .int z :: l => (allInts l).map (z :: ·)
  | _ :: _ => none

theorem allInts_eq {l : List Field} {m : List Int} (h : allInts l = some m) :
    l = m.map Field.int := by
  induction l generalizing m with
  | nil => simp only [allInts, Option.some.injEq] at h; subst h; rfl
  | cons a l ih =>
    cases a with
    | int z =>
      simp only [allInts, Option.map_eq_some_iff] at h
      obtain ⟨m', h1, h2⟩ := h
      subst h2; rw [ih h1]; rfl
    | ints _ => simp [allInts] at h
    | other => simp [allInts] at h

/-- Runs a check that expects `n` integer fields. -/
def withInts (n : Nat) (fields : List Field) (f : List Int → List (Bool × Fault)) :
    Option Fault :=
  if fields.length = n then
    match allInts fields with
    | none => some .fieldType
    | some l => firstFault (f l)
  else some .fieldCount

/-- The certificate checker. `none` means accepted. -/
def check (c : Certificate) : Option Fault :=
  match c.kind with
  | .unknown => some .unknownKind
  | .cfConvergent =>
    if c.fields.length = 4 then
      match c.fields with
      | [.ints l, .int p, .int q, .int sign] => firstFault (cfConditions l p q sign)
      | _ => some .fieldType
    else some .fieldCount
  | .pellPositive => withInts 6 c.fields fun
    | [d, u, v, n, x, y] => pellPositiveConditions d u v n x y
    | _ => [(false, .fieldCount)]
  | .pellNegative => withInts 6 c.fields fun
    | [d, u, v, n, x, y] => pellNegativeConditions d u v n x y
    | _ => [(false, .fieldCount)]
  | .negPellObstruction => withInts 4 c.fields fun
    | [d, mode, w, s] => negPellConditions d mode w s
    | _ => [(false, .fieldCount)]
  | .reciprocity => withInts 8 c.fields fun
    | [p, s, q, t, pq, qp, sum₁, sum₂] => reciprocityConditions p s q t pq qp sum₁ sum₂
    | _ => [(false, .fieldCount)]
  | .gaussianSplit => withInts 4 c.fields fun
    | [p, s, a, b] => gaussianConditions p s a b
    | _ => [(false, .fieldCount)]
  | .eisensteinSplit => withInts 4 c.fields fun
    | [p, s, a, b] => eisensteinConditions p s a b
    | _ => [(false, .fieldCount)]
  | .squaresObstruction => withInts 4 c.fields fun
    | [n, mode, a, b] => squaresConditions n mode a b
    | _ => [(false, .fieldCount)]

/-! ## What acceptance means -/

/-- `p/q` is a convergent of a regular sequence that starts with `l`, in lowest terms, with the
stated determinant. -/
def CfClaim (l : List Int) (p q sign : Int) : Prop :=
  (∃ a n, Regular a ∧ quotients a n = l ∧ numer a n = p ∧ denom a n = q ∧
    p * denomPrev a n - numerPrev a n * q = sign) ∧
  sign = (-1) ^ l.length ∧ Int.gcd p q = 1

/-- The base and its power solve the positive equation, and solutions are unbounded. -/
def PellPositiveClaim (d u v n x y : Int) : Prop :=
  pellNorm d u v = 1 ∧ pellNorm d x y = 1 ∧ pellPow d u v n.toNat = (x, y) ∧
    ∀ B : Nat, ∃ x' y' : Int, (B : Int) < x' ∧ (B : Int) < y' ∧ pellNorm d x' y' = 1

/-- The claimed pair solves the negative equation, its square solves the positive one, and
neither obstruction applies to `d`. -/
def PellNegativeClaim (d x y : Int) : Prop :=
  pellNorm d x y = -1 ∧ pellNorm d (x * x + d * (y * y)) (2 * (x * y)) = 1 ∧ ¬ 4 ∣ d ∧
    ∀ q : Nat, Prime q → (q : Int) ∣ d → q % 4 ≠ 3

/-- The negative equation has no integer solution. -/
def NegPellObstructionClaim (d : Int) : Prop := ∀ x y : Int, pellNorm d x y ≠ -1

/-- Both numbers are odd primes, both symbols are correct, and reciprocity holds for them. -/
def ReciprocityClaim (p q pq qp sum₁ sum₂ : Int) : Prop :=
  Prime p.toNat ∧ Prime q.toNat ∧ (p.toNat : Int) = p ∧ (q.toNat : Int) = q ∧
    legendre p q.toNat = pq ∧ legendre q p.toNat = qp ∧
    sum₁ + sum₂ = ((p.toNat - 1) / 2 * ((q.toNat - 1) / 2) : Nat) ∧
    pq * qp = (-1) ^ ((p.toNat - 1) / 2 * ((q.toNat - 1) / 2))

/-- `p` is a prime that factors as `(a + b i)(a - b i)`. -/
def GaussianClaim (p a b : Int) : Prop :=
  Prime p.toNat ∧ (Quad.ofInt p : GaussianInt) = ⟨a, b⟩ * Quad.conj ⟨a, b⟩ ∧
    ¬ Quad.Irreducible (Quad.ofInt p : GaussianInt) ∧ p.toNat % 4 ≠ 3

/-- `p` is a prime that factors as `(a - b ω)` times its conjugate. -/
def EisensteinClaim (p a b : Int) : Prop :=
  Prime p.toNat ∧ (Quad.ofInt p : EisensteinInt) = ⟨a, -b⟩ * Quad.conj ⟨a, -b⟩ ∧
    ¬ Quad.Irreducible (Quad.ofInt p : EisensteinInt) ∧ p.toNat % 3 ≠ 2

/-- `n` is not a sum of two squares (mode `2`) or of three squares (mode `3`). -/
def SquaresClaim (n mode : Int) : Prop :=
  0 ≤ n ∧ ((mode = 2 ∧ ¬ SumTwoSquares n.toNat) ∨ (mode = 3 ∧ ¬ SumThreeSquares n.toNat))

/-- The statement that an accepted certificate establishes. -/
def Claim (c : Certificate) : Prop :=
  match c.kind with
  | .unknown => False
  | .cfConvergent => ∃ l p q sign, c.fields = [.ints l, .int p, .int q, .int sign] ∧
      CfClaim l p q sign
  | .pellPositive => ∃ d u v n x y, c.fields = [d, u, v, n, x, y].map .int ∧
      PellPositiveClaim d u v n x y
  | .pellNegative => ∃ d u v n x y, c.fields = [d, u, v, n, x, y].map .int ∧
      PellNegativeClaim d x y
  | .negPellObstruction => ∃ d mode w s, c.fields = [d, mode, w, s].map .int ∧
      NegPellObstructionClaim d
  | .reciprocity => ∃ p s q t pq qp sum₁ sum₂,
      c.fields = [p, s, q, t, pq, qp, sum₁, sum₂].map .int ∧
      ReciprocityClaim p q pq qp sum₁ sum₂
  | .gaussianSplit => ∃ p s a b, c.fields = [p, s, a, b].map .int ∧ GaussianClaim p a b
  | .eisensteinSplit => ∃ p s a b, c.fields = [p, s, a, b].map .int ∧ EisensteinClaim p a b
  | .squaresObstruction => ∃ n mode a b, c.fields = [n, mode, a, b].map .int ∧
      SquaresClaim n mode

/-! ## Soundness -/

theorem cf_sound {l : List Int} {p q sign : Int}
    (h : firstFault (cfConditions l p q sign) = none) : CfClaim l p q sign := by
  simp only [cfConditions, firstFault_cons, firstFault_nil, Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨h1, _⟩, h2, h3, h4, h5, _⟩ := h
  have hreg : Regular fun n => (l[n]?).getD 1 := by
    intro n
    show 1 ≤ (l[n + 1]?).getD 1
    cases hn : l[n + 1]? with
    | none => simp
    | some t =>
      have ht : l.tail[n]? = some t := by rw [List.getElem?_tail]; exact hn
      have h6 := List.all_eq_true.mp h2 t (List.mem_of_getElem? ht)
      simpa using h6
  have hq : quotients (fun n => (l[n]?).getD 1) (l.length - 1) = l := by
    unfold quotients
    apply List.ext_getElem
    · simp; omega
    · intro i h6 h7
      simp [h7]
  have hm := mat_quotients (fun n => (l[n]?).getD 1) (l.length - 1)
  rw [hq] at hm
  have hd := det_mat l
  have e1 : numer (fun n => (l[n]?).getD 1) (l.length - 1) = p := by rw [← h3, hm]
  have e2 : denom (fun n => (l[n]?).getD 1) (l.length - 1) = q := by rw [← h4, hm]
  refine ⟨⟨_, l.length - 1, hreg, hq, e1, e2, ?_⟩, by rw [← h5, hd], ?_⟩
  · rw [← h5, hm]; simp only [M2.det]; rw [← e1, ← e2]
  · rw [← e1, ← e2]; exact convergent_coprime _ _

theorem pellPositive_sound {d u v n x y : Int}
    (h : firstFault (pellPositiveConditions d u v n x y) = none) :
    PellPositiveClaim d u v n x y := by
  simp only [pellPositiveConditions, firstFault_cons, firstFault_nil, Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨h1, ⟨⟨h2, h3⟩, h4⟩, _, h6, _⟩ := h
  refine ⟨h4, ?_, h6, pell_infinite (by omega) h2 h3 h4⟩
  have h7 := pellPow_solution h4 n.toNat
  rw [h6] at h7; exact h7

theorem pellNegative_sound {d u v n x y : Int}
    (h : firstFault (pellNegativeConditions d u v n x y) = none) :
    PellNegativeClaim d x y := by
  simp only [pellNegativeConditions, firstFault_cons, firstFault_nil, Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨_, ⟨_, h4⟩, ⟨h5, _⟩, h7, h6, _⟩ := h
  have h8 := pellPow_negative h4 n.toNat
  rw [h6, neg_one_pow_odd (by omega)] at h8
  exact ⟨h8, negative_square h8, fun h9 => no_negative_pell_of_four_dvd h9 x y h8,
    fun q hq hd h9 => no_negative_pell_of_prime hq h9 hd x y h8⟩

theorem negPell_sound {d mode w s : Int}
    (h : firstFault (negPellConditions d mode w s) = none) : NegPellObstructionClaim d := by
  unfold negPellConditions at h
  split at h
  · simp only [firstFault_cons, firstFault_nil, decide_eq_true_eq] at h
    exact no_negative_pell_of_four_dvd ⟨w, h.1⟩
  · split at h
    · rw [firstFault_append] at h
      obtain ⟨h1, h2⟩ := h
      obtain ⟨hp, e⟩ := primeConditions_sound h1
      simp only [firstFault_cons, firstFault_nil, decide_eq_true_eq] at h2
      exact no_negative_pell_of_prime hp (by omega)
        (by rw [e]; exact Int.dvd_of_emod_eq_zero h2.2.1)
    · simp [firstFault] at h

theorem reciprocity_sound {p s q t pq qp sum₁ sum₂ : Int}
    (h : firstFault (reciprocityConditions p s q t pq qp sum₁ sum₂) = none) :
    ReciprocityClaim p q pq qp sum₁ sum₂ := by
  unfold reciprocityConditions at h
  rw [firstFault_cons, firstFault_append, firstFault_append] at h
  obtain ⟨_, h1, h2, h3⟩ := h
  obtain ⟨hp, ep⟩ := primeConditions_sound h1
  obtain ⟨hq, eq⟩ := primeConditions_sound h2
  simp only [firstFault_cons, firstFault_nil, Bool.and_eq_true, decide_eq_true_eq] at h3
  obtain ⟨⟨hp2, hq2⟩, hne, h4, h5, h6, h7, _⟩ := h3
  have hp2' : p.toNat ≠ 2 := by omega
  have hq2' : q.toNat ≠ 2 := by omega
  have hne' : p.toNat ≠ q.toNat := by omega
  have e1 := eisenstein_lemma hq hq2' (not_dvd_prime hq hp (Ne.symm hne')) (odd_of_prime hp hp2')
  have e2 := eisenstein_lemma hp hp2' (not_dvd_prime hp hq hne') (odd_of_prime hq hq2')
  have e3 := quadratic_reciprocity hp hq hp2' hq2' hne'
  have e4 := lattice_count hp hq hp2' hq2' hne'
  rw [ep] at e1 e3; rw [eq] at e2 e3
  have e5 : legendre p q.toNat = pq := by
    rw [e1, ← h6, signOf_eq, ← h5, Int.toNat_natCast]
  have e6 : legendre q p.toNat = qp := by
    rw [e2, ← h7, signOf_eq, ← h4, Int.toNat_natCast]
  exact ⟨hp, hq, ep, eq, e5, e6, by omega, by rw [← e5, ← e6]; exact e3⟩

theorem gaussian_sound {p s a b : Int}
    (h : firstFault (gaussianConditions p s a b) = none) : GaussianClaim p a b := by
  unfold gaussianConditions at h
  rw [firstFault_append] at h
  obtain ⟨hp, e⟩ := primeConditions_sound h.1
  have h2 := h.2
  simp only [firstFault_cons, firstFault_nil, decide_eq_true_eq, and_true] at h2
  have hn : Quad.norm (⟨a, b⟩ : GaussianInt) = p := by rw [gaussian_norm, h2]
  have hi : ¬ Quad.Irreducible (Quad.ofInt p : GaussianInt) := by
    have h3 := not_irreducible_of_norm gaussian_euclidean hp (w := ⟨a, b⟩) (by rw [hn, e])
    rw [e] at h3; exact h3
  refine ⟨hp, by rw [Quad.mul_conj, hn], hi, fun h3 => hi ?_⟩
  have h4 := (gaussian_irreducible_iff hp).mpr h3
  rw [e] at h4; exact h4

theorem eisenstein_sound {p s a b : Int}
    (h : firstFault (eisensteinConditions p s a b) = none) : EisensteinClaim p a b := by
  unfold eisensteinConditions at h
  rw [firstFault_append] at h
  obtain ⟨hp, e⟩ := primeConditions_sound h.1
  have h2 := h.2
  simp only [firstFault_cons, firstFault_nil, decide_eq_true_eq, and_true] at h2
  have hn : Quad.norm (⟨a, -b⟩ : EisensteinInt) = p := by rw [loeschian_norm, h2]
  have hi : ¬ Quad.Irreducible (Quad.ofInt p : EisensteinInt) := by
    have h3 := not_irreducible_of_norm eisenstein_euclidean hp (w := ⟨a, -b⟩) (by rw [hn, e])
    rw [e] at h3; exact h3
  refine ⟨hp, by rw [Quad.mul_conj, hn], hi, fun h3 => hi ?_⟩
  have h4 := (eisenstein_irreducible_iff hp).mpr h3
  rw [e] at h4; exact h4

theorem squares_sound {n mode a b : Int}
    (h : firstFault (squaresConditions n mode a b) = none) : SquaresClaim n mode := by
  unfold squaresConditions at h
  split at h
  · rename_i hm
    simp only [firstFault_cons, firstFault_nil, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨by omega, Or.inl ⟨hm, two_square_obstruction (by omega)⟩⟩
  · split at h
    · rename_i hm
      simp only [firstFault_cons, firstFault_nil, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨_, ⟨hb, hn⟩, _⟩ := h
      have e1 : (b.toNat : Int) = b := Int.toNat_of_nonneg hb
      have e2 : n = ((4 ^ a.toNat * (8 * b.toNat + 7) : Nat) : Int) := by
        rw [hn, Int.natCast_mul, Int.natCast_pow, Int.natCast_add, Int.natCast_mul, e1]; rfl
      have e3 : n.toNat = 4 ^ a.toNat * (8 * b.toNat + 7) := by omega
      exact ⟨by omega, Or.inr ⟨hm, by rw [e3]; exact three_square_obstruction _ _⟩⟩
    · simp [firstFault] at h

theorem withInts_none {n : Nat} {fields : List Field} {f : List Int → List (Bool × Fault)}
    (h : withInts n fields f = none) :
    ∃ l : List Int, fields = l.map .int ∧ firstFault (f l) = none := by
  unfold withInts at h
  split at h
  · split at h
    · exact absurd h (by simp)
    · rename_i l hl; exact ⟨l, allInts_eq hl, h⟩
  · exact absurd h (by simp)

/-- **Soundness**: an accepted certificate proves its claim. -/
theorem check_sound (c : Certificate) (h : check c = none) : Claim c := by
  obtain ⟨kind, fields⟩ := c
  cases kind with
  | unknown => simp [check] at h
  | cfConvergent =>
    simp only [check] at h
    split at h
    · split at h
      · exact ⟨_, _, _, _, rfl, cf_sound h⟩
      · simp at h
    · simp at h
  | pellPositive =>
    obtain ⟨l, hl, hf⟩ := withInts_none h
    split at hf
    · exact ⟨_, _, _, _, _, _, hl, pellPositive_sound hf⟩
    · simp [firstFault] at hf
  | pellNegative =>
    obtain ⟨l, hl, hf⟩ := withInts_none h
    split at hf
    · exact ⟨_, _, _, _, _, _, hl, pellNegative_sound hf⟩
    · simp [firstFault] at hf
  | negPellObstruction =>
    obtain ⟨l, hl, hf⟩ := withInts_none h
    split at hf
    · exact ⟨_, _, _, _, hl, negPell_sound hf⟩
    · simp [firstFault] at hf
  | reciprocity =>
    obtain ⟨l, hl, hf⟩ := withInts_none h
    split at hf
    · exact ⟨_, _, _, _, _, _, _, _, hl, reciprocity_sound hf⟩
    · simp [firstFault] at hf
  | gaussianSplit =>
    obtain ⟨l, hl, hf⟩ := withInts_none h
    split at hf
    · exact ⟨_, _, _, _, hl, gaussian_sound hf⟩
    · simp [firstFault] at hf
  | eisensteinSplit =>
    obtain ⟨l, hl, hf⟩ := withInts_none h
    split at hf
    · exact ⟨_, _, _, _, hl, eisenstein_sound hf⟩
    · simp [firstFault] at hf
  | squaresObstruction =>
    obtain ⟨l, hl, hf⟩ := withInts_none h
    split at hf
    · exact ⟨_, _, _, _, hl, squares_sound hf⟩
    · simp [firstFault] at hf

/-- A list of certificates agrees with a list of expected verdicts. -/
def agrees (l : List (Certificate × Option Fault)) : Bool :=
  l.all fun e => decide (check e.1 = e.2)

/-- In a list that agrees, every entry marked accepted has a proved claim. -/
theorem claims_of_agrees {l : List (Certificate × Option Fault)} (h : agrees l = true)
    {c : Certificate} (hc : (c, none) ∈ l) : Claim c :=
  check_sound c (by simpa using List.all_eq_true.mp h _ hc)

end DiophantineReciprocity
