import Init

/-!
# The cyclotomic ring `ℤ[ω]`, `ω⁴ = -1`

Elements are exact integer coordinates on `1, ω, ω², ω³`.  `QOmega` holds the
same coordinates over `Rat`, and is where amplitudes live after division by a
power of `√2 = ω - ω³`.
-/

namespace CliffordT

/-- `a + b ω + c ω² + d ω³` with integer coordinates and `ω⁴ = -1`. -/
structure ZOmega where
  a : Int
  b : Int
  c : Int
  d : Int
deriving DecidableEq

namespace ZOmega

@[ext] theorem ext {x y : ZOmega} (h1 : x.a = y.a) (h2 : x.b = y.b)
    (h3 : x.c = y.c) (h4 : x.d = y.d) : x = y := by
  cases x; cases y; simp_all

def ofInt (n : Int) : ZOmega := ⟨n, 0, 0, 0⟩

instance : Zero ZOmega := ⟨⟨0, 0, 0, 0⟩⟩
instance : One ZOmega := ⟨⟨1, 0, 0, 0⟩⟩
instance : Add ZOmega := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩⟩
instance : Neg ZOmega := ⟨fun x => ⟨-x.a, -x.b, -x.c, -x.d⟩⟩
instance : Mul ZOmega := ⟨fun x y =>
  ⟨x.a * y.a - x.b * y.d - x.c * y.c - x.d * y.b,
   x.a * y.b + x.b * y.a - x.c * y.d - x.d * y.c,
   x.a * y.c + x.b * y.b + x.c * y.a - x.d * y.d,
   x.a * y.d + x.b * y.c + x.c * y.b + x.d * y.a⟩⟩

def pow (x : ZOmega) : Nat → ZOmega
  | 0 => 1
  | k + 1 => pow x k * x

instance : HPow ZOmega Nat ZOmega := ⟨pow⟩

@[simp] theorem zero_a : (0 : ZOmega).a = 0 := rfl
@[simp] theorem zero_b : (0 : ZOmega).b = 0 := rfl
@[simp] theorem zero_c : (0 : ZOmega).c = 0 := rfl
@[simp] theorem zero_d : (0 : ZOmega).d = 0 := rfl
@[simp] theorem one_a : (1 : ZOmega).a = 1 := rfl
@[simp] theorem one_b : (1 : ZOmega).b = 0 := rfl
@[simp] theorem one_c : (1 : ZOmega).c = 0 := rfl
@[simp] theorem one_d : (1 : ZOmega).d = 0 := rfl
@[simp] theorem add_a (x y : ZOmega) : (x + y).a = x.a + y.a := rfl
@[simp] theorem add_b (x y : ZOmega) : (x + y).b = x.b + y.b := rfl
@[simp] theorem add_c (x y : ZOmega) : (x + y).c = x.c + y.c := rfl
@[simp] theorem add_d (x y : ZOmega) : (x + y).d = x.d + y.d := rfl
@[simp] theorem neg_a (x : ZOmega) : (-x).a = -x.a := rfl
@[simp] theorem neg_b (x : ZOmega) : (-x).b = -x.b := rfl
@[simp] theorem neg_c (x : ZOmega) : (-x).c = -x.c := rfl
@[simp] theorem neg_d (x : ZOmega) : (-x).d = -x.d := rfl
@[simp] theorem mul_a (x y : ZOmega) :
    (x * y).a = x.a * y.a - x.b * y.d - x.c * y.c - x.d * y.b := rfl
@[simp] theorem mul_b (x y : ZOmega) :
    (x * y).b = x.a * y.b + x.b * y.a - x.c * y.d - x.d * y.c := rfl
@[simp] theorem mul_c (x y : ZOmega) :
    (x * y).c = x.a * y.c + x.b * y.b + x.c * y.a - x.d * y.d := rfl
@[simp] theorem mul_d (x y : ZOmega) :
    (x * y).d = x.a * y.d + x.b * y.c + x.c * y.b + x.d * y.a := rfl
@[simp] theorem ofInt_a (n : Int) : (ofInt n).a = n := rfl
@[simp] theorem ofInt_b (n : Int) : (ofInt n).b = 0 := rfl
@[simp] theorem ofInt_c (n : Int) : (ofInt n).c = 0 := rfl
@[simp] theorem ofInt_d (n : Int) : (ofInt n).d = 0 := rfl

/-! ## Commutative ring laws -/

theorem add_comm (x y : ZOmega) : x + y = y + x := by
  ext <;> simp <;> omega
theorem add_assoc (x y z : ZOmega) : x + y + z = x + (y + z) := by
  ext <;> simp <;> omega
theorem add_zero (x : ZOmega) : x + 0 = x := by ext <;> simp
theorem zero_add (x : ZOmega) : 0 + x = x := by ext <;> simp
theorem neg_add_cancel (x : ZOmega) : -x + x = 0 := by
  ext <;> simp <;> omega
theorem mul_comm (x y : ZOmega) : x * y = y * x := by
  ext <;> simp <;> grind
theorem mul_assoc (x y z : ZOmega) : x * y * z = x * (y * z) := by
  ext <;> simp <;> grind
theorem mul_add (x y z : ZOmega) : x * (y + z) = x * y + x * z := by
  ext <;> simp <;> grind
theorem add_mul (x y z : ZOmega) : (x + y) * z = x * z + y * z := by
  ext <;> simp <;> grind
theorem mul_one (x : ZOmega) : x * 1 = x := by ext <;> simp
theorem one_mul (x : ZOmega) : 1 * x = x := by ext <;> simp
theorem mul_zero (x : ZOmega) : x * 0 = 0 := by ext <;> simp
theorem zero_mul (x : ZOmega) : 0 * x = 0 := by ext <;> simp

instance : Std.Associative (α := ZOmega) (· * ·) := ⟨mul_assoc⟩
instance : Std.Commutative (α := ZOmega) (· * ·) := ⟨mul_comm⟩
instance : Std.Associative (α := ZOmega) (· + ·) := ⟨add_assoc⟩
instance : Std.Commutative (α := ZOmega) (· + ·) := ⟨add_comm⟩

theorem pow_zero (x : ZOmega) : x ^ 0 = 1 := rfl
theorem pow_succ (x : ZOmega) (k : Nat) : x ^ (k + 1) = x ^ k * x := rfl

/-- The primitive eighth root of unity. -/
def omega : ZOmega := ⟨0, 1, 0, 0⟩

/-- `√2 = ω - ω³`. -/
def sqrt2 : ZOmega := ⟨0, 1, 0, -1⟩

theorem omega_pow_four : omega ^ 4 = -1 := by decide
theorem sqrt2_eq : sqrt2 = omega + -(omega ^ 3) := by decide
theorem sqrt2_mul_self : sqrt2 * sqrt2 = ofInt 2 := by decide

theorem ofInt_mul (m n : Int) : ofInt (m * n) = ofInt m * ofInt n := by
  ext <;> simp

theorem ofInt_mul' (m : Int) (z : ZOmega) :
    ofInt m * z = ⟨m * z.a, m * z.b, m * z.c, m * z.d⟩ := by
  ext <;> simp

/-- `√2^(2p) = 2^p`. -/
theorem sqrt2_pow_even (p : Nat) : sqrt2 ^ (2 * p) = ofInt (2 ^ p) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [show 2 * (p + 1) = 2 * p + 1 + 1 by omega, pow_succ, pow_succ, ih, mul_assoc,
      sqrt2_mul_self, ← ofInt_mul, Int.pow_succ]

/-- `ω^k`, with the exponent read modulo eight. -/
def omegaPow (k : Nat) : ZOmega :=
  match k % 8 with
  | 0 => 1
  | 1 => ⟨0, 1, 0, 0⟩
  | 2 => ⟨0, 0, 1, 0⟩
  | 3 => ⟨0, 0, 0, 1⟩
  | 4 => ⟨-1, 0, 0, 0⟩
  | 5 => ⟨0, -1, 0, 0⟩
  | 6 => ⟨0, 0, -1, 0⟩
  | _ => ⟨0, 0, 0, -1⟩

theorem omegaPow_mod (k : Nat) : omegaPow (k % 8) = omegaPow k := by
  simp [omegaPow]

theorem omegaPow_add (j k : Nat) : omegaPow (j + k) = omegaPow j * omegaPow k := by
  have key : ∀ a, a < 8 → ∀ b, b < 8 → omegaPow ((a + b) % 8) = omegaPow a * omegaPow b := by
    decide
  have h := key (j % 8) (Nat.mod_lt _ (by decide)) (k % 8) (Nat.mod_lt _ (by decide))
  rw [← Nat.add_mod, omegaPow_mod (j + k), omegaPow_mod j, omegaPow_mod k] at h
  exact h

/-- The table `omegaPow` is the genuine power of `ω`. -/
theorem omegaPow_eq (k : Nat) : omegaPow k = omega ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [omegaPow_add, ih, pow_succ]; rfl

/-- `(-1)^b`. -/
def sgn (b : Bool) : ZOmega := if b then -1 else 1

theorem sgn_xor (a b : Bool) : sgn (a ^^ b) = sgn a * sgn b := by
  cases a <;> cases b <;> decide

end ZOmega

/-- `ℚ(ω)`: rational coordinates on `1, ω, ω², ω³`.  `Rat` values are canonical, so
equality of `QOmega` values is equality of complex numbers. -/
structure QOmega where
  a : Rat
  b : Rat
  c : Rat
  d : Rat
deriving DecidableEq

/-- `z / √2^k`, written with the denominator cleared: `z · √2^k / 2^k`. -/
def divSqrt2Pow (z : ZOmega) (k : Nat) : QOmega :=
  let w := z * ZOmega.sqrt2 ^ k
  ⟨mkRat w.a (2 ^ k), mkRat w.b (2 ^ k), mkRat w.c (2 ^ k), mkRat w.d (2 ^ k)⟩

/-- Cross-multiplication criterion for equality of scaled amplitudes. -/
theorem divSqrt2Pow_eq {z w : ZOmega} {j k : Nat}
    (h : ZOmega.ofInt (2 ^ k) * (z * ZOmega.sqrt2 ^ j)
       = ZOmega.ofInt (2 ^ j) * (w * ZOmega.sqrt2 ^ k)) :
    divSqrt2Pow z j = divSqrt2Pow w k := by
  have pj : (2 ^ j : Nat) ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos j)
  have pk : (2 ^ k : Nat) ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos k)
  rw [ZOmega.ofInt_mul', ZOmega.ofInt_mul'] at h
  simp only [ZOmega.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [divSqrt2Pow, QOmega.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [Rat.mkRat_eq_iff pj pk] <;> push_cast <;>
    simp only [Int.mul_comm _ ((2 : Int) ^ _)] <;> assumption

end CliffordT
