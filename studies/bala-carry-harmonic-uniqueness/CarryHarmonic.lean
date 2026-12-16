import Init

namespace CarryHarmonic

set_option maxHeartbeats 0
set_option maxRecDepth 32000

theorem restore (x y : Nat) (h : y ≤ x) : y + (x-y) = x := by
  induction y generalizing x with
  | zero => exact Nat.zero_add _
  | succ y ih =>
    cases x with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ x =>
      rw [Nat.succ_add, Nat.succ_sub_succ]
      exact congrArg Nat.succ (ih x (Nat.le_of_succ_le_succ h))

theorem bounds (p : Nat) (hp : 0 < p) (x : Nat) :
    p*(x/p) ≤ x ∧ x < p*(x/p)+p := by
  have go (f n : Nat) (hn : n < f) :
      p*Nat.div.go p hp f n hn ≤ n ∧ n < p*Nat.div.go p hp f n hn+p := by
    induction f generalizing n with
    | zero => exact False.elim (Nat.not_lt_zero _ hn)
    | succ f ih =>
      rw [Nat.div.go]
      split
      next h =>
        have t := ih (n-p) (Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.le_trans hp h) hp)
          (Nat.le_of_lt_succ hn))
        rw [Nat.mul_succ, Nat.add_comm _ p, Nat.add_assoc]
        exact ⟨Nat.le_trans (Nat.add_le_add_left t.1 p) (Nat.le_of_eq (restore n p h)),
          Nat.lt_of_le_of_lt (Nat.le_of_eq (restore n p h).symm) (Nat.add_lt_add_left t.2 p)⟩
      next h =>
        rw [Nat.mul_zero, Nat.zero_add]
        exact ⟨Nat.zero_le _, Nat.lt_of_not_ge h⟩
  change p*Nat.div x p ≤ x ∧ x < p*Nat.div x p+p
  unfold Nat.div
  rw [dite_eq_left hp]
  exact go _ _ _

def carry (s p k : Nat) := s*k/p

-- Euclid's characterization of primes, restricted to positive residues.
def Prime (p : Nat) := 1 < p ∧ ∀ s k, 0 < s → s < p → 0 < k → k < p →
  ∀ q, s*k ≠ p*q

theorem cancelLt {p a b : Nat} (h : p*a < p*b) : a < b :=
  Nat.lt_of_not_ge (fun e => Nat.not_le_of_lt h (Nat.mul_le_mul_left p e))

theorem reflection (p s k : Nat) (hp : Prime p) (hs : 0 < s) (sp : s < p)
    (hk : 0 < k) (kp : k < p) :
    carry (p-s) p k = k-1-carry s p k := by
  have pos := Nat.le_trans hs (Nat.le_of_lt sp)
  let u := carry s p k
  let v := carry (p-s) p k
  have a := bounds p pos (s*k)
  have b := bounds p pos ((p-s)*k)
  have strict : p*u < s*k := Nat.lt_of_le_of_ne a.1
    (fun e => hp.2 s k hs sp hk kp u e.symm)
  have sum : s*k+(p-s)*k = p*k := by
    rw [Nat.mul_comm s, Nat.mul_comm (p-s), ← Nat.mul_add, restore _ _ (Nat.le_of_lt sp),
      Nat.mul_comm]
  have lo : u+v < k := by
    have h := Nat.add_lt_add_of_lt_of_le strict b.1
    rw [sum, ← Nat.mul_add] at h
    exact cancelLt h
  have hi : k < (u+v+1)+1 := by
    have h := Nat.add_lt_add a.2 b.2
    rw [sum, Nat.add_assoc, Nat.add_left_comm p, ← Nat.add_assoc, ← Nat.add_assoc,
      ← Nat.mul_add, ← Nat.mul_succ, ← Nat.mul_succ] at h
    exact cancelLt h
  have e := Nat.le_antisymm (Nat.le_of_lt_succ hi) lo
  change v = k-1-u
  rw [e]
  change v = u+v-u
  induction u with
  | zero => rw [Nat.zero_add, Nat.sub_zero]
  | succ n ih => rw [Nat.succ_add, Nat.succ_sub_succ]; exact ih

theorem singleBucket (p s k : Nat) (hp : 0 < p) (hs : s ≤ 4) (hk : k+k < p) :
    carry s p k ≤ 1 := by
  have h := Nat.le_trans (bounds p hp (s*k)).1 (Nat.mul_le_mul_right k hs)
  have t : 4*k < p*2 := by
    rw [Nat.mul_comm 4, Nat.mul_succ, Nat.mul_succ, Nat.mul_succ, Nat.mul_one,
        Nat.mul_succ p, Nat.mul_one, Nat.add_assoc (k+k)]
    exact Nat.add_lt_add hk hk
  exact Nat.le_of_lt_succ (cancelLt (Nat.lt_of_le_of_lt h t))

-- Central binomial recurrence, with exact division before reduction.
def central : Nat → Nat
  | 0 => 1
  | n+1 => central n * (4*n+2) / (n+1)

-- Fermat inverse followed by one Newton step. q is p or p².
def inv (p q d : Nat) :=
  let x := (d%p)^(p-2)%p
  x*(q+2-d*x%q)%q

def weight (p q k : Nat) :=
  central k % q * inv p q (k * 4^(k-1) % q) % q

def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => sumTo f k + f (k+1)

def bucket (s p q v : Nat) :=
  sumTo (fun k => if carry s p k == v then weight p q k else 0) (p/2) % q

def trialPrime (p : Nat) :=
  decide (1 < p) && (List.range (p-2)).all (fun i => p % (i+2) != 0)

theorem prime3109 : trialPrime 3109 = true := by decide +kernel
theorem sporadic : bucket 3 3109 3109 1 = 0 := by decide +kernel
theorem simple3109 : bucket 3 3109 (3109^2) 1 = 3805416 ∧ 3805416 = 1224*3109 := by
  decide +kernel
theorem simple7 : bucket 4 7 49 1 = 42 ∧ 42 = 6*7 := by decide +kernel

def factorial : Nat → Nat
  | 0 => 1
  | n+1 => factorial n * (n+1)

-- Coefficient of X^j in (X+1)...(X+v).
def rising : Nat → Nat → Nat
  | 0, j => if j == 0 then 1 else 0
  | n+1, 0 => (n+1)*rising n 0
  | n+1, j+1 => rising n j + (n+1)*rising n (j+1)

def stirling : Nat → Nat → Nat
  | 0, j => if j == 0 then 1 else 0
  | _+1, 0 => 0
  | n+1, j+1 => stirling n j + n*stirling n (j+1)

theorem shift (v j : Nat) : rising v j = stirling (v+1) (j+1) := by
  induction v generalizing j with
  | zero => rw [stirling, Nat.zero_mul, Nat.add_zero]; rfl
  | succ n ih =>
    cases j with
    | zero => rw [rising, stirling, stirling, Nat.zero_add, ih]
    | succ j => rw [rising, stirling, ih, ih]

def normalize (p v : Nat) := if v ≤ 1 then 1 else inv p p (factorial v)

-- Subtracting the constant leaves only positive degrees.
def term (p v j : Nat) := if j == 0 then 0 else rising v j * normalize p v

def coeff (s p j : Nat) :=
  sumTo (fun k => weight p p k * term p (carry s p k) j) (p/2) % p

theorem sumCongr (n : Nat) (f g : Nat → Nat)
    (h : ∀ k, 0 < k → k ≤ n → f k = g k) : sumTo f n = sumTo g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumTo, sumTo, ih (fun k a b => h k a (Nat.le_succ_of_le b)),
      h _ (Nat.succ_pos _) (Nat.le_refl _)]

theorem binomialStirling (s p j : Nat) :
    coeff s p (j+1) = sumTo (fun k =>
      let v := carry s p k
      weight p p k * (stirling (v+1) (j+2) * normalize p v)) (p/2) % p := by
  apply congrArg (· % p)
  apply sumCongr
  intro k _ _
  change weight p p k * (rising (carry s p k) (j+1) * _) = _
  rw [shift]

theorem consecutive (s p : Nat)
    (h : ∀ k, 0 < k → k ≤ p/2 → carry s p k = carry (s+1) p k) (j : Nat) :
    coeff s p j = coeff (s+1) p j := by
  apply congrArg (· % p)
  apply sumCongr
  intro k a b
  rw [h k a b]

theorem linearTerm (p v w j : Nat) (h : v ≤ 1) :
    w * term p v j = if j == 1 then (if v == 1 then w else 0) else 0 := by
  cases v with
  | zero => cases j with
    | zero => rfl
    | succ j => cases j <;> rfl
  | succ v =>
    cases v with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        cases j with
        | zero => exact Nat.mul_one _
        | succ j => rfl
    | succ v => exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ h))

theorem sumZero (n : Nat) : sumTo (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumTo, ih]

theorem collapse (s p : Nat) (hs : s ≤ 4) (hp : 0 < p) (odd : p/2+p/2 < p)
    (j : Nat) : coeff s p j = if j == 1 then bucket s p p 1 else 0%p := by
  have h (k : Nat) (_ : 0 < k) (b : k ≤ p/2) :=
    linearTerm p (carry s p k) (weight p p k) j
      (singleBucket p s k hp hs (Nat.lt_of_le_of_lt (Nat.add_le_add b b) odd))
  unfold coeff
  split
  next e =>
    apply congrArg (· % p)
    apply sumCongr
    intro k a b
    exact (h k a b).trans (ite_eq_left e)
  next e =>
    apply congrArg (· % p)
    refine Eq.trans (sumCongr _ _ (fun _ => 0) ?_) (sumZero _)
    intro k a b
    exact (h k a b).trans (ite_eq_right e)

def product (m : Nat) : Nat → Nat
  | 0 => 1
  | i+1 => product m i * (m+i+1)

def P (s p m : Nat) :=
  sumTo (fun k =>
    let v := carry s p k
    weight p p k * (product m v / factorial v - 1)) (p/2) % p

def roots (s p : Nat) :=
  (List.range' 1 (p-1)).filter (fun m => P s p m == 0)

def halfTerm (p q k : Nat) := central k % q * inv p q (k * 4^k % q) % q

def W (s p q : Nat) :=
  (q - sumTo (fun k => carry s p k * halfTerm p q k) (p/2) % q) % q

def primes (hi : Nat) := (List.range' 5 (hi-4)).filter trialPrime

def grid (sMax pMax : Nat) :=
  (List.range' 3 (sMax-2)).flatMap (fun s => (primes pMax).map (fun p => (s,p)))

def uniform (s p : Nat) :=
  (List.range (s/2+1)).all (fun j => coeff s p j == 0)

theorem polynomialLaw :
    (grid 12 61).length = 160 ∧
    (grid 12 61).all (fun (s,p) => (P s p 1 + 4*W s p p)%p == 0) = true := by
  decide +kernel

theorem uniqueLift :
    (grid 12 61).filter (fun (s,p) => uniform s p) = [(4,7)] := by decide +kernel

theorem pointwise :
    (grid 12 61).filter (fun (s,p) => P s p 1 == 0) =
      [(4,7),(5,23),(6,13),(9,11),(10,11),(12,19)] ∧
    roots 4 7 = [1,2,3,4,5,6] ∧ roots 5 23 = [1] ∧ roots 6 13 = [1] ∧
    roots 9 11 = [1,7] ∧ roots 10 11 = [1,7] ∧ roots 12 19 = [1,5] ∧
    (List.range' 1 5).map (carry 9 11) = (List.range' 1 5).map (carry 10 11) := by
  decide +kernel

theorem noDouble :
    (grid 24 97).length = 506 ∧ W 4 7 7 = 0 ∧
    (grid 24 97).filter (fun (s,p) => W s p (p*p) == 0) = [] := by decide +kernel

theorem tauraso :
    (primes 100).all (fun p =>
      sumTo (halfTerm p p) (p/2) % p == 2*((2^(p-1)-1)/p)%p) = true := by
  decide +kernel

-- Sparse signed monomials c a^i p^j L^d, with L the backward shift.
structure Mono where
  c : Int
  i : Nat
  j : Nat
  d : Nat

def times (x y : Mono) : Mono :=
  ⟨x.c*y.c, x.i+y.i, x.j+y.j, x.d+y.d⟩

def convolution (x y : List Mono) :=
  x.flatMap (fun t => y.map (times t))

def Q (t : Nat) : List Mono :=
  [⟨1,0,0,0⟩, ⟨-1,1,t,1⟩, ⟨1,0,2*t+1,2⟩]

def stageB : List Mono := Q 1 ++ (Q 1).map (times ⟨-1,1,2,1⟩)

theorem twoStage :
    convolution (Q 2) (Q 1) = stageB ++ (Q 1).map (times ⟨1,0,5,2⟩) := by rfl

theorem expansion :
    convolution (Q 2) (Q 1) =
      [⟨1,0,0,0⟩, ⟨-1,1,1,1⟩, ⟨1,0,3,2⟩,
       ⟨-1,1,2,1⟩, ⟨1,2,3,2⟩, ⟨-1,1,5,3⟩,
       ⟨1,0,5,2⟩, ⟨-1,1,6,3⟩, ⟨1,0,8,4⟩] := by rfl

def choose (n k : Nat) := factorial n / (factorial k * factorial (n-k))

def V (n : Nat) : Int :=
  ((List.range (n+1)).map (fun k =>
    (choose n k : Int) * (-4 : Int)^(n-k) * central k * choose (n+3*k) (3*k))).sum

theorem obstruction : V 5 - V 1 = 18460 ∧ 18460 % 25 = 10 := by decide +kernel

-- Input differences modulo 5^16, generated from V by the integer verifier.
def D : Nat → Nat
  | 1 => 18460
  | 2 => 150912795750
  | 3 => 85856355000
  | 4 => 31705609375
  | 5 => 10856015625
  | 6 => 118830078125
  | _ => 0

def inertA (r : Nat) := D r + 5^3 * D (r-2)

def precise (x n : Nat) := x % 5^n == 0 && x % 5^(n+1) != 0

theorem leadingCancellation :
    [5,6].all (fun r =>
      let b := inertA r
      let tail := 5^5 * inertA (r-2)
      precise b (5*r/2-2) && precise tail (5*r/2-2) &&
        precise (b+tail) (3*r-4)) = true := by decide +kernel

theorem primeHalf (p : Nat) (hp : Prime p) (large : 2 < p) : p/2+p/2 < p := by
  have b := bounds 2 (by decide) p
  have pos : 0 < p/2 := by
    apply Nat.lt_of_not_ge
    intro h
    have e := Nat.le_antisymm h (Nat.zero_le _)
    have t := b.2
    rw [e, Nat.mul_zero, Nat.zero_add] at t
    exact Nat.not_le_of_lt t (Nat.le_of_lt large)
  have small : p/2 < p := by
    apply Nat.lt_of_not_ge
    intro h
    have t := Nat.le_trans (Nat.mul_le_mul_left 2 h) b.1
    rw [Nat.mul_comm, Nat.mul_succ, Nat.mul_one] at t
    have u := Nat.add_lt_add_left (Nat.lt_trans (by decide : 0 < 2) large) p
    exact Nat.not_le_of_lt u t
  have ne : 2*(p/2) ≠ p := by
    intro e
    exact hp.2 2 _ (by decide) large pos small 1 (e.trans (Nat.mul_one p).symm)
  have t := Nat.lt_of_le_of_ne b.1 ne
  rw [Nat.mul_comm, Nat.mul_succ, Nat.mul_one] at t
  exact t

theorem primeCollapse (s p : Nat) (hs : s ≤ 4) (hp : Prime p) (large : 2 < p)
    (j : Nat) : coeff s p j = if j == 1 then bucket s p p 1 else 0%p :=
  collapse s p hs (Nat.lt_trans (by decide : 0 < 2) large) (primeHalf p hp large) j
theorem risingDegree (v j : Nat) (h : v < j) : rising v j = 0 := by
  induction v generalizing j with
  | zero =>
    cases j with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ j => rfl
  | succ v ih =>
    cases j with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ j =>
      rw [rising, ih j (Nat.le_of_succ_le_succ h), ih (j+1) (Nat.lt_of_succ_lt h),
        Nat.mul_zero]

theorem uniform3109 (j : Nat) : coeff 3 3109 j = 0 := by
  rw [collapse _ _ (by decide) (by decide) (by decide), sporadic]
  split <;> rfl

theorem uniform7 (j : Nat) : coeff 4 7 j = 0 := by
  have e : bucket 4 7 7 1 = 0 := by decide +kernel
  rw [collapse _ _ (by decide) (by decide) (by decide), e]
  split <;> rfl

def agrees (s p : Nat) :=
  let d := (s-1)/2
  let c := (List.range (d+1)).map (coeff s p)
  (List.range' 1 (p/2)).all (fun k => decide (carry s p k ≤ d)) &&
  (List.range p).all (fun m => c.foldr (fun x y => (x+m*y)%p) 0 == P s p m)

theorem evaluationGrid :
    (grid 12 61).all (fun (s,p) => agrees s p) = true := by decide +kernel

#print axioms restore
#print axioms bounds
#print axioms cancelLt
#print axioms reflection
#print axioms singleBucket
#print axioms prime3109
#print axioms sporadic
#print axioms simple3109
#print axioms simple7
#print axioms shift
#print axioms sumCongr
#print axioms binomialStirling
#print axioms consecutive
#print axioms linearTerm
#print axioms sumZero
#print axioms collapse
#print axioms polynomialLaw
#print axioms uniqueLift
#print axioms pointwise
#print axioms noDouble
#print axioms tauraso
#print axioms twoStage
#print axioms expansion
#print axioms obstruction
#print axioms leadingCancellation
#print axioms primeHalf
#print axioms primeCollapse
#print axioms risingDegree
#print axioms uniform3109
#print axioms uniform7
#print axioms evaluationGrid
end CarryHarmonic
