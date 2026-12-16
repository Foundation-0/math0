import Init

namespace Morita
theorem restore {x y : Nat} (h : y ≤ x) : x - y + y = x := by
  induction y generalizing x with
  | zero => rfl
  | succ y ih =>
    cases x with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ x => rw [Nat.succ_sub_succ_eq_sub, Nat.add_succ, ih (Nat.le_of_succ_le_succ h)]


def Bounds (x p q : Nat) := q*p ≤ x ∧ x < (q+1)*p

theorem goBounds (p : Nat) (hp : 0 < p) (fuel x : Nat) (hf : x < fuel) :
    Bounds x p (Nat.div.go p hp fuel x hf) := by
  induction fuel generalizing x with
  | zero => exact False.elim (Nat.not_lt_zero x hf)
  | succ n ih =>
    have sub (h : p ≤ x) : x-p < n :=
      Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le hp h) hp) (Nat.le_of_lt_succ hf)
    change Bounds x p (if h : p ≤ x then Nat.div.go p hp n (x-p) (sub h) + 1 else 0)
    cases Nat.lt_or_ge x p with
    | inl h =>
      rw [dite_eq_right (Nat.not_le_of_lt h)]
      unfold Bounds
      rw [Nat.zero_mul, Nat.one_mul]
      exact ⟨Nat.zero_le _, h⟩
    | inr h =>
      rw [dite_eq_left h]
      have b := ih (x-p) (sub h)
      constructor
      · have t := Nat.add_le_add_right b.1 p
        rw [restore h, ← Nat.succ_mul] at t
        exact t
      · have t := Nat.add_lt_add_right b.2 p
        rw [restore h, ← Nat.succ_mul] at t
        exact t

theorem bounds (x : Nat) {p : Nat} (hp : 0 < p) : Bounds x p (x/p) := by
  change Bounds x p (Nat.div x p)
  unfold Nat.div
  rw [dite_eq_left hp]
  exact goBounds p hp _ _ _


theorem floorLt {x p a : Nat} (hp : 0 < p) : x/p < a ↔ x < a*p :=
  ⟨fun h => Nat.lt_of_lt_of_le (bounds x hp).2 (Nat.mul_le_mul_right p h),
   fun h => Nat.lt_of_not_le fun e => Nat.not_le_of_lt h
     (Nat.le_trans (Nat.mul_le_mul_right p e) (bounds x hp).1)⟩

theorem floorLe {x p a : Nat} (hp : 0 < p) : a ≤ x/p ↔ a*p ≤ x :=
  ⟨fun h => Nat.le_trans (Nat.mul_le_mul_right p h) (bounds x hp).1,
   fun h => Nat.le_of_not_lt fun e => Nat.not_le_of_lt ((floorLt hp).mp e) h⟩

theorem mulAssoc (a b c : Nat) : a*b*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, ih, Nat.mul_succ, Nat.mul_add]

variable {s d p k m v : Nat}

theorem carry_refinement (hd : 0 < d) (hp : 0 < p) :
    d*s*k/p/d = s*k/p := by
  have b := bounds (s*k) hp
  rw [mulAssoc]
  apply Nat.le_antisymm
  · apply Nat.le_of_lt_succ
    apply (floorLt hd).mpr
    apply (floorLt hp).mpr
    rw [Nat.mul_comm (_+1) d, mulAssoc]
    exact Nat.mul_lt_mul_of_pos_left b.2 hd
  · apply (floorLe hd).mpr
    apply (floorLe hp).mpr
    rw [Nat.mul_comm (_/_) d, mulAssoc]
    exact Nat.mul_le_mul_left d b.1

theorem carry_interval (hd : 0 < d) (hp : 0 < p) :
    d*v ≤ d*s*k/p ∧ d*s*k/p < d*(v+1) ↔ s*k/p = v := by
  rw [← carry_refinement (s := s) (d := d) hd hp, Nat.mul_comm d v, Nat.mul_comm d (v+1)]
  exact ⟨fun h => Nat.le_antisymm (Nat.le_of_lt_succ ((floorLt hd).mpr h.2))
    ((floorLe hd).mpr h.1), fun h => h ▸ bounds _ hd⟩

theorem degree_bound (hs : 0 < s) (hp : 0 < p) (hk : k < p) :
    s*k/p ≤ s-1 := by
  have h := (floorLt hp).mpr (Nat.mul_lt_mul_of_pos_left hk hs)
  apply Nat.le_of_succ_le_succ
  rw [← Nat.add_one (s-1), restore hs]
  exact h

theorem double_lt (hs : 0 < s) (hp : 0 < p) (hk : k ≤ (p-1)/2) :
    2*s*k/p < s := by
  apply (floorLt hp).mpr
  rw [Nat.mul_comm 2 s, mulAssoc]
  apply Nat.mul_lt_mul_of_pos_left _ hs
  rw [Nat.mul_comm]
  exact Nat.lt_of_le_of_lt ((floorLe (by decide : 0 < 2)).mp hk) (Nat.sub_lt hp (by decide))

theorem lower_degree (hs : 0 < s) (hp : 0 < p) (hk : k ≤ (p-1)/2) :
    s*k/p ≤ (s-1)/2 := by
  rw [← carry_refinement (d := 2) (by decide) hp]
  apply (floorLe (by decide)).mpr
  apply Nat.le_trans (bounds _ (by decide : 0 < 2)).1
  apply Nat.le_of_succ_le_succ
  rw [← Nat.add_one (s-1), restore hs]
  exact double_lt hs hp hk

theorem odd_doubling_upper_subbucket_empty (hp : 0 < p) (hk : k ≤ (p-1)/2) :
    2*(2*m+1)*k/p ≠ 2*m+1 :=
  Nat.ne_of_lt (double_lt (Nat.succ_pos _) hp hk)

theorem odd_doubling (hp : 0 < p) (hk : k ≤ (p-1)/2) :
    2*(2*m+1)*k/p = 2*m ↔ (2*m+1)*k/p = m := by
  have t := double_lt (s := 2*m+1) (Nat.succ_pos _) hp hk
  apply Iff.trans _ (carry_interval (by decide : 0 < 2) hp)
  exact ⟨fun h => ⟨Nat.le_of_eq h.symm, Nat.lt_of_lt_of_le t
    (by rw [Nat.mul_succ]; exact Nat.le_succ _)⟩,
    fun h => Nat.le_antisymm (Nat.le_of_lt_succ t) h.1⟩

structure SumOps (A : Type) where
  z : A
  add : A → A → A
  left : ∀ a, add z a = a
  right : ∀ a, add a z = a
  swap : ∀ a b c e, add (add a b) (add c e) = add (add a c) (add b e)

variable {A : Type} (o : SumOps A)

def total (f : Nat → A) : Nat → A
  | 0 => o.z
  | n+1 => o.add (total f n) (f n)

theorem totalAdd (f g : Nat → A) (n : Nat) :
    total o (fun i => o.add (f i) (g i)) n = o.add (total o f n) (total o g n) := by
  induction n with
  | zero => exact (o.left _).symm
  | succ n ih => exact (congrArg (fun x => o.add x _) ih).trans (o.swap _ _ _ _)

theorem totalZero (n : Nat) : total o (fun _ => o.z) n = o.z := by
  induction n with
  | zero => rfl
  | succ n ih => exact (o.right _).trans ih

theorem single (x b n : Nat) (a : A) :
    total o (fun j => if x = b+j then a else o.z) n =
      if b ≤ x ∧ x < b+n then a else o.z := by
  induction n with
  | zero => exact (ite_eq_right (fun h => Nat.not_lt_of_le h.1 h.2)).symm
  | succ n ih =>
    change o.add _ (if x = b+n then a else o.z) = _
    rw [ih]
    cases Nat.lt_or_ge x (b+n) with
    | inl h =>
      rw [ite_eq_right (Nat.ne_of_lt h), o.right]
      cases Nat.lt_or_ge x b with
      | inl e => rw [ite_eq_right (fun t => Nat.not_le_of_lt e t.1), ite_eq_right (fun t => Nat.not_le_of_lt e t.1)]
      | inr e => rw [ite_eq_left ⟨e,h⟩, ite_eq_left ⟨e,Nat.lt_succ_of_lt h⟩]
    | inr h =>
      rw [ite_eq_right (fun t => Nat.not_lt_of_le h t.2), o.left]
      cases Nat.lt_or_ge x (b+n+1) with
      | inl e => rw [ite_eq_left (Nat.le_antisymm (Nat.le_of_lt_succ e) h),
          ite_eq_left ⟨Nat.le_trans (Nat.le_add_right _ _) h,e⟩]
      | inr e => rw [ite_eq_right (Nat.ne_of_gt e), ite_eq_right (fun t => Nat.not_lt_of_le e t.2)]

def bucket (w : Nat → A) (s p v n : Nat) :=
  total o (fun i => if s*(i+1)/p = v then w (i+1) else o.z) n

theorem divisor_refinement_bucket_sum (w : Nat → A) (hd : 0 < d) (hp : 0 < p) (n : Nat) :
    bucket o w s p v n = total o (fun j => bucket o w (d*s) p (d*v+j) n) d := by
  induction n with
  | zero => exact (totalZero o d).symm
  | succ n ih =>
    let f := fun j => bucket o w (d*s) p (d*v+j) n
    let g := fun j => if d*s*(n+1)/p = d*v+j then w (n+1) else o.z
    change o.add (bucket o w s p v n) (if s*(n+1)/p = v then w (n+1) else o.z) =
      total o (fun j => o.add (f j) (g j)) d
    rw [totalAdd, ih]
    unfold g
    rw [single, ← Nat.mul_succ]
    cases Decidable.em (s*(n+1)/p = v) with
    | inl h => rw [ite_eq_left h, ite_eq_left ((carry_interval hd hp).mpr h)]
    | inr h => rw [ite_eq_right h, ite_eq_right (fun t => h ((carry_interval hd hp).mp t))]

theorem odd_doubling_top_bucket_eq (w : Nat → A) (hp : 0 < p)
    (n : Nat) (hn : n ≤ (p-1)/2) :
    bucket o w (2*(2*m+1)) p (2*m) n = bucket o w (2*m+1) p m n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold bucket at *
    rw [total, total, ih (Nat.le_trans (Nat.le_succ _) hn)]
    cases Decidable.em ((2*m+1)*(n+1)/p = m) with
    | inl h => rw [ite_eq_left ((odd_doubling hp hn).mpr h), ite_eq_left h]
    | inr h => rw [ite_eq_right (fun t => h ((odd_doubling hp hn).mp t)), ite_eq_right h]

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def inv (p x : Nat) := x^(p-2) % p

def harmonic (p : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (harmonic p n + inv p (n+1)) % p

def central : Nat → Nat
  | 0 => 1
  | n+1 => central n * (4*n+2) / (n+1)

def choose (n : Nat) : Nat → Nat
  | 0 => 1
  | j+1 => choose n j * (n-j) / (j+1)

-- Signed power represented by its least nonnegative residue.
def factor (p k : Nat) :=
  let r := 4^(p-k) % (p^3)
  if (p-k)%2 = 0 then r else p^3-r

def weight (p k : Nat) :=
  choose p k * factor p k * central k / p % (p*p)

def accum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => accum f n + f (n+1)

def lower (s p v : Nat) :=
  accum (fun k => if s*k/p = v then weight p k else 0) ((p-1)/2) % (p*p)

def digamma (s p v : Nat) :=
  accum (fun k => if s*k/p = v then weight p k * harmonic p (s*k%p) else 0) ((p-1)/2) % p

def upper (s p v : Nat) :=
  accum (fun j => if s*(p-j)/p = v then weight p (p-j) / p else 0) ((p-1)/2) % p

theorem lift3109 : lower 3 3109 1 = 386*3109 := by decide +kernel
theorem harm3109 : digamma 3 3109 0 = 2096 := by decide +kernel
theorem upper3109 : upper 3 3109 2 = 400 := by decide +kernel

-- Write s = 2*q + t with q the last possible carry and 1 ≤ t ≤ 2.
theorem top_bucket_preservation_dichotomy (t : Nat) (ht : 0 < t) (ht' : t ≤ 2)
    (hd : 0 < d) : d*t ≤ 2 ↔ d = 1 ∨ (t = 1 ∧ d = 2) := by
  constructor
  · intro h
    have l := Nat.mul_le_mul_left d ht
    rw [Nat.mul_one] at l
    cases Nat.lt_or_ge d 2 with
    | inl e => exact Or.inl (Nat.le_antisymm (Nat.le_of_lt_succ e) hd)
    | inr e =>
      have eq := Nat.le_antisymm (Nat.le_trans l h) e
      rw [eq] at h
      exact Or.inr ⟨Nat.le_antisymm (Nat.le_of_mul_le_mul_left
        (c := 2) (by rw [Nat.mul_one]; exact h) (by decide)) ht, eq⟩
  · intro h
    cases h with
    | inl e => rw [e, Nat.one_mul]; exact ht'
    | inr e => rw [e.1, e.2, Nat.mul_one]; exact Nat.le_refl _

theorem top_width (hs : 0 < s) :
    ∃ t, s = 2*((s-1)/2)+t ∧ 0 < t ∧ t ≤ 2 := by
  have b := bounds (s-1) (by decide : 0 < 2)
  unfold Bounds at b
  rw [Nat.succ_mul, Nat.mul_comm _ 2] at b
  have l := Nat.succ_le_succ b.1
  have u := b.2
  rw [← Nat.add_one (s-1), restore hs] at l
  change s-1+1 ≤ _ at u
  rw [restore hs] at u
  cases Nat.lt_or_ge s (2*((s-1)/2)+2) with
  | inl h => exact ⟨1, Nat.le_antisymm (Nat.le_of_lt_succ h) l, by decide, by decide⟩
  | inr h => exact ⟨2, Nat.le_antisymm u h, by decide, by decide⟩

-- Work with natural lifts of coefficients. Reduction is delayed until observation.
abbrev Poly := List Nat

def plus : Poly → Poly → Poly
  | [], b => b
  | a::as, [] => a::as
  | a::as, b::bs => (a+b)::plus as bs

def scale (c : Nat) : Poly → Poly
  | [] => []
  | a::as => (c*a)::scale c as

def eval (x : Nat) : Poly → Nat
  | [] => 0
  | a::as => a+x*eval x as

theorem plus_eval (x : Nat) (a b : Poly) :
    eval x (plus a b) = eval x a + eval x b := by
  induction a generalizing b with
  | nil => exact (Nat.zero_add _).symm
  | cons a as ih =>
    cases b with
    | nil => rfl
    | cons b bs =>
      rw [plus, eval, ih, Nat.mul_add, eval, eval, Nat.add_assoc, Nat.add_assoc,
        ← Nat.add_assoc b, Nat.add_comm b (x*_ ), Nat.add_assoc]

theorem scale_eval (x c : Nat) (a : Poly) : eval x (scale c a) = c*eval x a := by
  induction a with
  | nil => rfl
  | cons a as ih =>
    rw [scale, eval, ih, eval, Nat.mul_add, ← mulAssoc x, Nat.mul_comm x c, mulAssoc]

def rising : Nat → Poly
  | 0 => [1]
  | v+1 => plus (scale (v+1) (rising v)) (0::rising v)

theorem rising_conversion (v x : Nat) :
    eval x (rising (v+1)) = (v+1+x)*eval x (rising v) := by
  rw [rising, plus_eval, scale_eval, eval, Nat.zero_add,
    Nat.mul_comm (_+x), Nat.mul_add, Nat.mul_comm _ (v+1), Nat.mul_comm _ x]

theorem scale_length (c : Nat) (a : Poly) : (scale c a).length = a.length := by
  induction a with
  | nil => rfl
  | cons a as ih => exact congrArg Nat.succ ih

theorem plus_length (a b : Poly) (h : a.length ≤ b.length) :
    (plus a b).length = b.length := by
  induction a generalizing b with
  | nil => rfl
  | cons a as ih =>
    cases b with
    | nil => exact False.elim (Nat.not_succ_le_zero _ h)
    | cons b bs => exact congrArg Nat.succ (ih bs (Nat.le_of_succ_le_succ h))

theorem rising_degree (v : Nat) : (rising v).length = v+1 := by
  induction v with
  | zero => rfl
  | succ v ih =>
    rw [rising, plus_length _ _ (by rw [scale_length]; exact Nat.le_succ _)]
    exact congrArg Nat.succ ih

def three (a b c : Poly) := plus (plus a b) c

theorem three_source_linearity (a b c : Poly) (x p : Nat) :
    eval x (three a b c) % p = (eval x a + eval x b + eval x c) % p := by
  rw [three, plus_eval, plus_eval]

def binomial (p v : Nat) := scale (inv p (eval 0 (rising v))) (rising v)

def centered (p v : Nat) : Poly := 0 :: (binomial p v).tail

def reduce (p : Nat) (a : Poly) := a.map (fun c => c%p)

def collect (f : Nat → Poly) : Nat → Poly
  | 0 => []
  | n+1 => plus (collect f n) (f (n+1))

def liftSource (s p : Nat) :=
  collect (fun v => scale (lower s p v / p) (centered p v)) ((s-1)/2)

def harmonicSource (s p : Nat) :=
  0 :: collect (fun i => scale (digamma s p (i-1)) (binomial p (i-1))) ((s-1)/2+1)

def upperSource (s p : Nat) :=
  collect (fun v => scale (upper s p v) (centered p v)) (s-1)

def shadow (s p : Nat) :=
  three (liftSource s p) (harmonicSource s p) (upperSource s p)

def firstShadow (s p : Nat) :=
  collect (fun v => scale (lower s p v % p) (centered p v)) ((s-1)/2)

def secondDiff (p : Nat) (a : Poly) :=
  (eval 2 a + eval 0 a + 2*p - 2*(eval 1 a % p)) % p

theorem sources3109 :
    (reduce 3109 (liftSource 3 3109), reduce 3109 (harmonicSource 3 3109),
     reduce 3109 (upperSource 3 3109), reduce 3109 (shadow 3 3109)) =
    ([0,386], [0,1043,2056], [0,702,200], [0,2131,2256]) := by decide +kernel

theorem upper_bins3109 :
    (upper 3 3109 0, upper 3 3109 1, upper 3 3109 2) = (0,102,400) := by decide +kernel

theorem upper_sum3109 : (102+400)%3109 = 502 ∧ 8*840%3109 = 502 := by decide

theorem drop3109 :
    (lower 6 3109 1 % 3109, lower 6 3109 2 % 3109,
     reduce 3109 (firstShadow 6 3109), secondDiff 3109 (firstShadow 6 3109)) =
    (2631,0,[0,2631,0],0) := by decide +kernel

theorem control3119 :
    (lower 6 3119 2 % 3119, secondDiff 3119 (firstShadow 6 3119)) = (655,655) := by decide +kernel

theorem sources7 :
    (reduce 7 (liftSource 4 7), reduce 7 (harmonicSource 4 7),
     reduce 7 (upperSource 4 7), reduce 7 (shadow 4 7)) =
    ([0,2], [0,3,0], [0,2,3,3], [0,0,3,3]) := by decide +kernel

theorem upper_bins7 : (upper 4 7 0, upper 4 7 1, upper 4 7 2, upper 4 7 3) =
    (0,0,5,4) := by decide +kernel

theorem reflection7 : harmonic 7 5 = harmonic 7 1 ∧ lower 4 7 1 = 14 ∧
    digamma 4 7 1 = 0 := by decide

theorem minus_one :
    (eval 6 (shadow 4 7) % 7, eval 3108 (shadow 3 3109) % 3109) = (0,125) := by decide +kernel

theorem even_split : (lower 8 7 2 % 7, lower 8 7 3 % 7, lower 4 7 1 % 7) =
    (6,1,0) := by decide +kernel

theorem boundary : lower 8 5 2 = 0 ∧ lower 8 5 3 = lower 4 5 1 := by decide

-- 90 times the difference, using the three rational dual weights.
def times90 (j : Nat) := 90 * 2 * 4^j / (j*j*central j)

theorem rational_gap :
    (times90 1, times90 2, times90 3) = (360,120,64) ∧
    3*(times90 2 + times90 3) + 5*times90 1 = 12*196 ∧ 196 = 4*7^2 :=
  ⟨rfl,rfl,rfl⟩

def primes := [5,7,11,13,17,19,23,29,31,37,41,43]

def coeff : Poly → Nat → Nat
  | [], _ => 0
  | a::_, 0 => a
  | _::as, i+1 => coeff as i

-- Entry i is E_(2i), computed from cosh(x) sech(x) = 1.
def eulers (p : Nat) : Nat → List Nat
  | 0 => [1]
  | n+1 =>
    let prev := eulers p n
    let t := accum (fun i => choose (2*(n+1)) (2*(i-1)) * (coeff prev (i-1))) (n+1)
    prev ++ [(p-t%p)%p]

def w (p j : Nat) := central j * inv p (j*4^(j-1)%p) % p

def dual (p j : Nat) :=
  let k := p-j
  let num := choose p k * factor p k * central k
  num % (p*p) == 0 && num / (p*p) * j^3 * w p j % p == 8%p

def upperSum (p : Nat) := accum (fun j => weight p (p-j) / p) ((p-1)/2) % p

def eulerSum (p : Nat) :=
  8 * (if p%4 = 1 then 1 else p-1) * coeff (eulers p ((p-3)/2)) ((p-3)/2) % p

def harmonicSum (p s : Nat) :=
  accum (fun j => w p j * harmonic p (s*j)) ((p-1)/2) % p

theorem upper_duality :
    primes.all (fun p => (List.range ((p-1)/2)).all (fun i => dual p (i+1))) = true :=
  by decide +kernel

theorem euler_sum : primes.all (fun p => upperSum p == eulerSum p) = true :=
  by decide +kernel

theorem harmonic_genus_zero : primes.all (fun p =>
    harmonicSum p 1 == 0 && (harmonicSum p 2 + eulerSum p)%p == 0) = true :=
  by decide +kernel

-- At m = -1 only k = 0,1 survive when 2*s > p.
def negativeDelta (s p : Nat) :=
  let q := p^3
  let b := choose (p-1) s % q
  (q + 4 - 4^p%q + 2*p*4^(p-1)*(if s%2 = 0 then b else q-b))%q

def halfFormula (s p : Nat) :=
  let q := p^3
  let f := (4^(p-1)-1)/p
  (2*p + 2*p*p*f + q - (4*p*f + 2*p*p*harmonic p s)%q)%q

theorem half_range :
    (primes ++ [47,53]).all (fun p => (List.range ((p-1)/2)).all (fun i =>
      negativeDelta (p-1-i) p == halfFormula (p-1-i) p)) = true := by decide +kernel

theorem twins : negativeDelta 4 7 = 0 ∧ 2*harmonic 7 4 % 7 = 3 ∧
    negativeDelta 10 17 = 0 ∧ negativeDelta 9 17 ≠ 0 := by decide +kernel

theorem plus_bound (a b : Poly) {n : Nat} (ha : a.length ≤ n) (hb : b.length ≤ n) :
    (plus a b).length ≤ n := by
  induction a generalizing b n with
  | nil => exact hb
  | cons a as ih =>
    cases b with
    | nil => exact ha
    | cons b bs =>
      cases n with
      | zero => exact False.elim (Nat.not_succ_le_zero _ ha)
      | succ n => exact Nat.succ_le_succ (ih bs (Nat.le_of_succ_le_succ ha)
          (Nat.le_of_succ_le_succ hb))

theorem collect_bound (f : Nat → Poly) (n r : Nat)
    (h : ∀ i, 0 < i → (f i).length ≤ i+r) :
    (collect f n).length ≤ n+r := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [collect]
    exact plus_bound _ _ (Nat.le_trans ih (Nat.add_le_add_right (Nat.le_succ n) r))
      (h _ (Nat.succ_pos _))

theorem centered_length (p v : Nat) : (centered p v).length = v+1 := by
  have e : (binomial p v).length = v+1 := (scale_length _ _).trans (rising_degree v)
  unfold centered
  generalize binomial p v = l at *
  cases l with
  | nil => exact False.elim (Nat.noConfusion e)
  | cons a as => exact e

theorem shadow_degree (s p : Nat) (hs : 2 ≤ s) : (shadow s p).length ≤ s := by
  have h : (s-1)/2+2 ≤ s := by
    cases s with
    | zero => exact False.elim (Nat.not_succ_le_zero _ hs)
    | succ s =>
      cases s with
      | zero => exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ hs))
      | succ n =>
        apply Nat.succ_le_succ
        apply Nat.succ_le_succ
        apply Nat.le_of_lt_succ
        apply (floorLt (by decide : 0 < 2)).mpr
        change n+1 < (n+1)*2
        rw [Nat.mul_succ, Nat.mul_one]
        exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
  unfold shadow three liftSource harmonicSource upperSource
  apply plus_bound
  · apply plus_bound
    · apply Nat.le_trans (collect_bound _ _ 1 _)
      · exact Nat.le_trans (Nat.le_succ _) h
      · intro i _
        rw [scale_length, centered_length]
        exact Nat.le_refl _
    · apply Nat.le_trans (Nat.succ_le_succ (collect_bound _ _ 0 _)) h
      intro i hi
      unfold binomial
      rw [scale_length, scale_length, rising_degree, restore hi]
      exact Nat.le_refl _
  · apply Nat.le_trans (collect_bound _ _ 1 _)
    · exact Nat.le_of_eq (restore (Nat.le_trans (by decide : 1 ≤ 2) hs))
    · intro i _
      rw [scale_length, centered_length]
      exact Nat.le_refl _

theorem coeff_past (a : Poly) (n : Nat) (h : a.length ≤ n) : coeff a n = 0 := by
  induction a generalizing n with
  | nil => rfl
  | cons a as ih =>
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ n => exact ih n (Nat.le_of_succ_le_succ h)

theorem coeff_plus (a b : Poly) (n : Nat) :
    coeff (plus a b) n = coeff a n + coeff b n := by
  induction a generalizing b n with
  | nil => exact (Nat.zero_add _).symm
  | cons a as ih =>
    cases b with
    | nil => rfl
    | cons b bs =>
      cases n with
      | zero => rfl
      | succ n => exact ih bs n

theorem rising_monic (v : Nat) : coeff (rising v) v = 1 := by
  induction v with
  | zero => rfl
  | succ v ih =>
    rw [rising, coeff_plus, coeff_past _ _ (by rw [scale_length, rising_degree]; exact Nat.le_refl _),
      Nat.zero_add]
    exact ih

theorem shadow_linearity (s p x : Nat) :
    eval x (shadow s p) % p =
      (eval x (liftSource s p) + eval x (harmonicSource s p) + eval x (upperSource s p)) % p :=
  three_source_linearity _ _ _ _ _

theorem dual_denominators :
    (List.range 3).all (fun i =>
      let j := i+1
      times90 j * (j*j*central j) == 90*2*4^j) = true := by decide +kernel

end Morita
