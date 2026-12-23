/-
Binary polyhedral torsion: exact arithmetic core for S_4, 2T and 2O.

Lean 4 core only: no Mathlib, no `sorry`, no custom axioms, no `native_decide`.

What is proved here:
* the 48 doubled unit quaternions of the binary octahedral group 2O, with
  coordinates in Z[sqrt 2], are distinct and closed under the exact quaternion
  product; 2O has the order census 1,1,8,18,8,12 for orders 1,2,3,4,6,8; the 24
  Hurwitz units inside it (2T) are closed as well;
* lambda = -2 +- sqrt 2 are the roots of x^2 + 4x + 2 (the order-8 spinor
  Laplacian), their ratio is the unit 3 - 2 sqrt 2 = (1 + sqrt 2)^(-2);
* the Pell norm identity H_n^2 - 2 P_n^2 = (-1)^n for all n;
* for every prime p = 7 (mod 8) below 200 and every n, p does not divide
  A(n) (= P_n for odd n, H_n for even n); for every prime p = 3 (mod 4) with
  5 <= p < 200 and every n, p does not divide 3 H_(2n) - 1;
* 7 never divides 2^(2n+1) + 1 nor 4^(2n+1) - 2^(2n+1) + 1 (the 2T order-6
  families); every odd prime below 200 divides some 2^k - 1 (the S_4 family);
* the first ten values of A and B, which the Python verifier matches against
  the Smith normal forms.

The Smith normal forms themselves (24 x 24 integer matrices) are checked in
`verify_binary_polyhedral_torsion.py`, not here.
-/
namespace BinaryPolyhedralTorsion

/-! ## Z[sqrt 2] and doubled quaternions -/

structure R2 where
  a : Int
  b : Int
  deriving DecidableEq, Repr

instance : Add R2 := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Mul R2 := ⟨fun x y => ⟨x.a * y.a + 2 * x.b * y.b, x.a * y.b + x.b * y.a⟩⟩
instance : Neg R2 := ⟨fun x => ⟨-x.a, -x.b⟩⟩
instance : Sub R2 := ⟨fun x y => ⟨x.a - y.a, x.b - y.b⟩⟩
instance : OfNat R2 n := ⟨⟨n, 0⟩⟩

def sqrt2 : R2 := ⟨0, 1⟩
def lam1 : R2 := ⟨-2, 1⟩
def lam2 : R2 := ⟨-2, -1⟩

theorem lam1_root : lam1 * lam1 + 4 * lam1 + 2 = 0 := by decide
theorem lam2_root : lam2 * lam2 + 4 * lam2 + 2 = 0 := by decide
/-- sum and product of the roots: x^2 + 4x + 2 = (x - lam1)(x - lam2). -/
theorem lam_vieta : lam1 + lam2 = ⟨-4, 0⟩ ∧ lam1 * lam2 = 2 := by decide
/-- the eigenvalue ratio is the unit 3 - 2 sqrt 2, a non-torsion unit. -/
theorem lam_ratio : lam1 = lam2 * ⟨3, -2⟩ := by decide
theorem silver_unit : (⟨1, 1⟩ : R2) * ⟨-1, 1⟩ = 1 ∧ (⟨1, 1⟩ : R2) * ⟨1, 1⟩ = ⟨3, 2⟩
    ∧ (⟨3, 2⟩ : R2) * ⟨3, -2⟩ = 1 := by decide

structure Q where
  w : R2
  x : R2
  y : R2
  z : R2
  deriving DecidableEq, Repr

/-- raw product of doubled quaternions (2p)(2q) = 4pq. -/
def qmulRaw (p q : Q) : Q :=
  ⟨p.w * q.w - p.x * q.x - p.y * q.y - p.z * q.z,
   p.w * q.x + p.x * q.w + p.y * q.z - p.z * q.y,
   p.w * q.y - p.x * q.z + p.y * q.w + p.z * q.x,
   p.w * q.z + p.x * q.y - p.y * q.x + p.z * q.w⟩

def halfR (r : R2) : R2 := ⟨r.a / 2, r.b / 2⟩
def halfQ (q : Q) : Q := ⟨halfR q.w, halfR q.x, halfR q.y, halfR q.z⟩
def dblQ (q : Q) : Q := ⟨q.w + q.w, q.x + q.x, q.y + q.y, q.z + q.z⟩
/-- doubled product 2pq, defined when the raw product is even. -/
def qmul (p q : Q) : Q := halfQ (qmulRaw p q)

def one : Q := ⟨2, 0, 0, 0⟩

def twoO : List Q := [
  ⟨⟨-2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨-1, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩⟩,
  ⟨⟨-1, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩⟩,
  ⟨⟨-1, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩⟩,
  ⟨⟨-1, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩⟩,
  ⟨⟨-1, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩⟩,
  ⟨⟨-1, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩⟩,
  ⟨⟨-1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩⟩,
  ⟨⟨-1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩⟩,
  ⟨⟨0, -1⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨0, -1⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩⟩,
  ⟨⟨0, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩⟩,
  ⟨⟨0, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩,
  ⟨⟨0, -1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩,
  ⟨⟨0, -1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨-2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨0, -1⟩, ⟨0, -1⟩, ⟨0, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨0, -1⟩⟩,
  ⟨⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩,
  ⟨⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨-2, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, -1⟩⟩,
  ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 1⟩⟩,
  ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-2, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩⟩,
  ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩⟩,
  ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨0, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, -1⟩⟩,
  ⟨⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩,
  ⟨⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨0, 1⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨0, 1⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩⟩,
  ⟨⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩⟩,
  ⟨⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩⟩,
  ⟨⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩,
  ⟨⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨1, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩⟩,
  ⟨⟨1, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩⟩,
  ⟨⟨1, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩⟩,
  ⟨⟨1, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩⟩,
  ⟨⟨1, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩⟩,
  ⟨⟨1, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩⟩,
  ⟨⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩⟩,
  ⟨⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩⟩,
  ⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩]

def closedUnder (L : List Q) : Bool :=
  L.all fun g => L.all fun h =>
    let r := qmulRaw g h
    dblQ (halfQ r) == r && L.contains (halfQ r)

def distinct : List Q → Bool
  | [] => true
  | g :: t => !t.contains g && distinct t

def normSq (q : Q) : R2 := q.w * q.w + q.x * q.x + q.y * q.y + q.z * q.z

def orderOf (g : Q) : Nat :=
  let rec go (cur : Q) : Nat → Nat
    | 0 => 0
    | k + 1 => if cur == one then 9 - (k + 1) else go (qmul cur g) k
  go g 8

theorem twoO_card : twoO.length = 48 := by decide
theorem twoO_distinct : distinct twoO = true := by decide +kernel
theorem twoO_unit : twoO.all (fun q => normSq q == 4) = true := by decide +kernel
theorem twoO_closed : closedUnder twoO = true := by decide +kernel
theorem twoO_census :
    [1, 2, 3, 4, 6, 8].map (fun k => (twoO.filter (fun g => orderOf g == k)).length)
      = [1, 1, 8, 18, 8, 12] := by decide +kernel

def twoT : List Q := twoO.filter (fun q => q.w.b == 0 && q.x.b == 0 && q.y.b == 0 && q.z.b == 0)
theorem twoT_card : twoT.length = 24 := by decide +kernel
theorem twoT_closed : closedUnder twoT = true := by decide +kernel

/-! ## Iteration and full-period certificates -/

def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => iter f n (f x)

theorem iter_add {α : Type} (f : α → α) (m n : Nat) (x : α) :
    iter f (m + n) x = iter f n (iter f m x) := by
  induction m generalizing x with
  | zero => simp [iter]
  | succ m ih => rw [Nat.succ_add]; exact ih (f x)

theorem iter_succ' {α : Type} (f : α → α) (n : Nat) (x : α) :
    iter f (n + 1) x = f (iter f n x) := by
  rw [iter_add]; rfl

theorem iter_period {α : Type} (f : α → α) (T : Nat) (x : α) (h : iter f T x = x) :
    ∀ q, iter f (T * q) x = x := by
  intro q
  induction q with
  | zero => rfl
  | succ q ih => rw [Nat.mul_succ, iter_add, ih, h]

def allGood {α : Type} (f : α → α) (good : α → Bool) : Nat → α → Bool
  | 0, _ => true
  | n + 1, x => good x && allGood f good n (f x)

theorem allGood_spec {α : Type} (f : α → α) (good : α → Bool) :
    ∀ T x, allGood f good T x = true → ∀ k, k < T → good (iter f k x) = true := by
  intro T
  induction T with
  | zero => intro x _ k hk; exact absurd hk (Nat.not_lt_zero _)
  | succ T ih =>
    intro x h k hk
    simp only [allGood, Bool.and_eq_true] at h
    cases k with
    | zero => exact h.1
    | succ k => exact ih (f x) h.2 k (by omega)

/-- If the orbit returns after `T` steps and every state of one period is good,
then every state is good. -/
theorem periodic_good {α : Type} [DecidableEq α] (f : α → α) (good : α → Bool) (T : Nat) (x : α)
    (hT : 0 < T) (cert : (iter f T x == x && allGood f good T x) = true) :
    ∀ n, good (iter f n x) = true := by
  simp only [Bool.and_eq_true, beq_iff_eq] at cert
  intro n
  rw [← Nat.div_add_mod n T, iter_add, iter_period f T x cert.1]
  exact allGood_spec f good T x cert.2 _ (Nat.mod_lt _ hT)

theorem modlin (a b p : Nat) : (2 * (b % p) + a % p) % p = (2 * b + a) % p := by
  have hb := Nat.mod_add_div b p
  have ha := Nat.mod_add_div a p
  have e : 2 * b + a = (2 * (b % p) + a % p) + p * (2 * (b / p) + a / p) := by
    rw [Nat.mul_add, Nat.mul_left_comm]; omega
  rw [e, Nat.add_mul_mod_self_left]

/-! ## Pell numbers -/

/-- `pp n = (P_n, P_(n+1))`, Pell numbers 0, 1, 2, 5, 12, 29, ... -/
def pp : Nat → Nat × Nat
  | 0 => (0, 1)
  | n + 1 => ((pp n).2, 2 * (pp n).2 + (pp n).1)

/-- `hh n = (H_n, H_(n+1))`, half-companion Pell numbers 1, 1, 3, 7, 17, 41, ... -/
def hh : Nat → Nat × Nat
  | 0 => (1, 1)
  | n + 1 => ((hh n).2, 2 * (hh n).2 + (hh n).1)

def P (n : Nat) : Nat := (pp n).1
def H (n : Nat) : Nat := (hh n).1
/-- odd-half family of 2O at order 8 (pair 1). -/
def A (n : Nat) : Nat := if n % 2 = 1 then P n else H n
/-- odd-half family of 2O at order 8 (pair 2). -/
def B (n : Nat) : Nat := 3 * H (2 * n) - 1

theorem A_values : (List.range 10).map (fun i => A (i + 1)) = [1, 3, 5, 17, 29, 99, 169, 577, 985, 3363] := by decide
theorem B_values : (List.range 10).map (fun i => B (i + 1))
    = [8, 50, 296, 1730, 10088, 58802, 342728, 1997570, 11642696, 67858610] := by decide

/-- shifted-state relations: P_(n+1) = P_n + H_n and H_(n+1) = H_n + 2 P_n. -/
theorem pell_step (n : Nat) : (pp n).2 = (pp n).1 + (hh n).1 ∧ (hh n).2 = (hh n).1 + 2 * (pp n).1 := by
  induction n with
  | zero => decide
  | succ n ih => simp only [pp, hh]; omega

/-- Pell norm identity, all n. -/
theorem pell_norm (n : Nat) : ((H n : Int) * H n - 2 * (P n * P n)) = (-1) ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hs := pell_step n
    simp only [H, P, pp, hh] at *
    rw [hs.1, hs.2, Int.pow_succ]
    push_cast
    rw [← ih]
    grind

/-! ## Exclusion of p = 7 (mod 8) from A(n), all n -/

abbrev S5 := Nat × Nat × Nat × Nat × Nat

def stepA (p : Nat) (s : S5) : S5 :=
  (s.2.1, (2 * s.2.1 + s.1) % p, s.2.2.2.1, (2 * s.2.2.2.1 + s.2.2.1) % p, (s.2.2.2.2 + 1) % 2)

def startA (p : Nat) : S5 := (0 % p, 1 % p, 1 % p, 1 % p, 0)

theorem stateA (p n : Nat) :
    iter (stepA p) n (startA p) = ((pp n).1 % p, (pp n).2 % p, (hh n).1 % p, (hh n).2 % p, n % 2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iter_succ', ih]
    simp only [stepA, pp, hh, modlin, Prod.mk.injEq, true_and]
    omega

def goodA (s : S5) : Bool := if s.2.2.2.2 == 1 then s.1 != 0 else s.2.2.1 != 0

theorem A_mod_ne_zero (p T : Nat) (hT : 0 < T)
    (cert : (iter (stepA p) T (startA p) == startA p && allGood (stepA p) goodA T (startA p)) = true) :
    ∀ n, A n % p ≠ 0 := by
  intro n
  have h := periodic_good (stepA p) goodA T (startA p) hT cert n
  rw [stateA] at h
  unfold A P H
  unfold goodA at h
  by_cases hn : n % 2 = 1
  · simpa [hn] using h
  · have : n % 2 = 0 := by omega
    simpa [this] using h

/-! ## Exclusion of p = 3 (mod 4) from B(n) = 3 H_(2n) - 1, all n -/

def stepB (p : Nat) (s : Nat × Nat) : Nat × Nat :=
  ((2 * s.2 + s.1) % p, (2 * ((2 * s.2 + s.1) % p) + s.2) % p)

theorem stateB (p n : Nat) : iter (stepB p) n (1 % p, 1 % p) = ((hh (2 * n)).1 % p, (hh (2 * n)).2 % p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iter_succ', ih]
    have e : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
    rw [e]
    simp only [stepB, hh, modlin]

def goodB (p : Nat) (s : Nat × Nat) : Bool := (3 * s.1) % p != 1

/-- `p` does not divide `3 H_(2n) - 1`, stated as `3 H_(2n) ≢ 1 (mod p)`. -/
theorem B_mod_ne_one (p T : Nat) (hT : 0 < T)
    (cert : (iter (stepB p) T (1 % p, 1 % p) == (1 % p, 1 % p)
      && allGood (stepB p) (goodB p) T (1 % p, 1 % p)) = true) :
    ∀ n, (3 * H (2 * n)) % p ≠ 1 := by
  intro n
  have h := periodic_good (stepB p) (goodB p) T _ hT cert n
  rw [stateB] at h
  unfold goodB at h
  simp only [bne_iff_ne, ne_eq] at h
  unfold H
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod] at h
  exact h

theorem A_excludes_7 : ∀ n, A n % 7 ≠ 0 := A_mod_ne_zero 7 6 (by decide) (by decide +kernel)
theorem A_excludes_23 : ∀ n, A n % 23 ≠ 0 := A_mod_ne_zero 23 22 (by decide) (by decide +kernel)
theorem A_excludes_31 : ∀ n, A n % 31 ≠ 0 := A_mod_ne_zero 31 30 (by decide) (by decide +kernel)
theorem A_excludes_47 : ∀ n, A n % 47 ≠ 0 := A_mod_ne_zero 47 46 (by decide) (by decide +kernel)
theorem A_excludes_71 : ∀ n, A n % 71 ≠ 0 := A_mod_ne_zero 71 70 (by decide) (by decide +kernel)
theorem A_excludes_79 : ∀ n, A n % 79 ≠ 0 := A_mod_ne_zero 79 26 (by decide) (by decide +kernel)
theorem A_excludes_103 : ∀ n, A n % 103 ≠ 0 := A_mod_ne_zero 103 34 (by decide) (by decide +kernel)
theorem A_excludes_127 : ∀ n, A n % 127 ≠ 0 := A_mod_ne_zero 127 126 (by decide) (by decide +kernel)
theorem A_excludes_151 : ∀ n, A n % 151 ≠ 0 := A_mod_ne_zero 151 150 (by decide) (by decide +kernel)
theorem A_excludes_167 : ∀ n, A n % 167 ≠ 0 := A_mod_ne_zero 167 166 (by decide) (by decide +kernel)
theorem A_excludes_191 : ∀ n, A n % 191 ≠ 0 := A_mod_ne_zero 191 190 (by decide) (by decide +kernel)
theorem A_excludes_199 : ∀ n, A n % 199 ≠ 0 := A_mod_ne_zero 199 18 (by decide) (by decide +kernel)

theorem B_excludes_7 : ∀ n, (3 * H (2 * n)) % 7 ≠ 1 := B_mod_ne_one 7 3 (by decide) (by decide +kernel)
theorem B_excludes_11 : ∀ n, (3 * H (2 * n)) % 11 ≠ 1 := B_mod_ne_one 11 12 (by decide) (by decide +kernel)
theorem B_excludes_19 : ∀ n, (3 * H (2 * n)) % 19 ≠ 1 := B_mod_ne_one 19 20 (by decide) (by decide +kernel)
theorem B_excludes_23 : ∀ n, (3 * H (2 * n)) % 23 ≠ 1 := B_mod_ne_one 23 11 (by decide) (by decide +kernel)
theorem B_excludes_31 : ∀ n, (3 * H (2 * n)) % 31 ≠ 1 := B_mod_ne_one 31 15 (by decide) (by decide +kernel)
theorem B_excludes_43 : ∀ n, (3 * H (2 * n)) % 43 ≠ 1 := B_mod_ne_one 43 44 (by decide) (by decide +kernel)
theorem B_excludes_47 : ∀ n, (3 * H (2 * n)) % 47 ≠ 1 := B_mod_ne_one 47 23 (by decide) (by decide +kernel)
theorem B_excludes_59 : ∀ n, (3 * H (2 * n)) % 59 ≠ 1 := B_mod_ne_one 59 20 (by decide) (by decide +kernel)
theorem B_excludes_67 : ∀ n, (3 * H (2 * n)) % 67 ≠ 1 := B_mod_ne_one 67 68 (by decide) (by decide +kernel)
theorem B_excludes_71 : ∀ n, (3 * H (2 * n)) % 71 ≠ 1 := B_mod_ne_one 71 35 (by decide) (by decide +kernel)
theorem B_excludes_79 : ∀ n, (3 * H (2 * n)) % 79 ≠ 1 := B_mod_ne_one 79 13 (by decide) (by decide +kernel)
theorem B_excludes_83 : ∀ n, (3 * H (2 * n)) % 83 ≠ 1 := B_mod_ne_one 83 84 (by decide) (by decide +kernel)
theorem B_excludes_103 : ∀ n, (3 * H (2 * n)) % 103 ≠ 1 := B_mod_ne_one 103 17 (by decide) (by decide +kernel)
theorem B_excludes_107 : ∀ n, (3 * H (2 * n)) % 107 ≠ 1 := B_mod_ne_one 107 108 (by decide) (by decide +kernel)
theorem B_excludes_127 : ∀ n, (3 * H (2 * n)) % 127 ≠ 1 := B_mod_ne_one 127 63 (by decide) (by decide +kernel)
theorem B_excludes_131 : ∀ n, (3 * H (2 * n)) % 131 ≠ 1 := B_mod_ne_one 131 132 (by decide) (by decide +kernel)
theorem B_excludes_139 : ∀ n, (3 * H (2 * n)) % 139 ≠ 1 := B_mod_ne_one 139 140 (by decide) (by decide +kernel)
theorem B_excludes_151 : ∀ n, (3 * H (2 * n)) % 151 ≠ 1 := B_mod_ne_one 151 75 (by decide) (by decide +kernel)
theorem B_excludes_163 : ∀ n, (3 * H (2 * n)) % 163 ≠ 1 := B_mod_ne_one 163 164 (by decide) (by decide +kernel)
theorem B_excludes_167 : ∀ n, (3 * H (2 * n)) % 167 ≠ 1 := B_mod_ne_one 167 83 (by decide) (by decide +kernel)
theorem B_excludes_179 : ∀ n, (3 * H (2 * n)) % 179 ≠ 1 := B_mod_ne_one 179 36 (by decide) (by decide +kernel)
theorem B_excludes_191 : ∀ n, (3 * H (2 * n)) % 191 ≠ 1 := B_mod_ne_one 191 95 (by decide) (by decide +kernel)
theorem B_excludes_199 : ∀ n, (3 * H (2 * n)) % 199 ≠ 1 := B_mod_ne_one 199 9 (by decide) (by decide +kernel)

/-! ## 2T order 6 and S_4 families -/

def step4 (s : Nat) : Nat := 4 * s % 7

theorem state4 (n : Nat) : iter step4 n 2 = 2 ^ (2 * n + 1) % 7 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iter_succ', ih]
    have e : 2 ^ (2 * (n + 1) + 1) = 4 * 2 ^ (2 * n + 1) := by
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, Nat.pow_add]; omega
    rw [e, step4, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

/-- 7 never divides 2^(2n+1) + 1 (2T order 6, first family). -/
theorem twoT_fam1_excludes_7 (n : Nat) : (2 ^ (2 * n + 1) + 1) % 7 ≠ 0 := by
  have h := periodic_good step4 (fun s => (s + 1) % 7 != 0) 3 2 (by decide) (by decide) n
  rw [state4] at h
  simp only [bne_iff_ne, ne_eq] at h
  intro hc
  apply h
  rw [Nat.add_mod] at hc
  simpa using hc

theorem sq_mod (x : Nat) : (x * x + 1) % 7 = (x % 7 * (x % 7) + 1) % 7 := by
  rw [Nat.add_mod (x * x), Nat.mul_mod, Nat.add_mod (x % 7 * (x % 7))]

/-- 7 never divides x^2 - x + 1 for x = 2^(2n+1) (2T order 6, second family),
stated as x^2 + 1 ≢ x (mod 7). -/
theorem twoT_fam2_excludes_7 (n : Nat) :
    (2 ^ (2 * n + 1) * 2 ^ (2 * n + 1) + 1) % 7 ≠ 2 ^ (2 * n + 1) % 7 := by
  have h := periodic_good step4 (fun s => (s * s + 1) % 7 != s) 3 2 (by decide) (by decide) n
  rw [state4] at h
  simp only [bne_iff_ne, ne_eq] at h
  rw [sq_mod]
  exact h

def ord2 (p : Nat) : Nat :=
  let rec go (x : Nat) : Nat → Nat
    | 0 => 0
    | k + 1 => if x % p == 1 then p - k else go (2 * x % p) k
  go (2 % p) p

/-- every odd prime below 200 divides 2^k - 1 for k = ord_p(2) (the S_4 Mersenne family). -/
theorem mersenne_hits :
    ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101,
      103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199].all
      fun p => ord2 p != 0 && (2 ^ ord2 p - 1) % p == 0) = true := by decide +kernel

end BinaryPolyhedralTorsion

#print axioms BinaryPolyhedralTorsion.twoO_closed
#print axioms BinaryPolyhedralTorsion.twoO_census
#print axioms BinaryPolyhedralTorsion.pell_norm
#print axioms BinaryPolyhedralTorsion.A_excludes_7
#print axioms BinaryPolyhedralTorsion.A_excludes_199
#print axioms BinaryPolyhedralTorsion.B_excludes_199
#print axioms BinaryPolyhedralTorsion.twoT_fam1_excludes_7
#print axioms BinaryPolyhedralTorsion.twoT_fam2_excludes_7
#print axioms BinaryPolyhedralTorsion.mersenne_hits
#print axioms BinaryPolyhedralTorsion.twoT_closed
#print axioms BinaryPolyhedralTorsion.lam_ratio
#print axioms BinaryPolyhedralTorsion.B_excludes_7
