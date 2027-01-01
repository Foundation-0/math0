/-
  SedenionCavityRopeObstructionsCore.lean
  Standalone pure-Init Lean 4.37.1 formalization (zero external imports,
  zero Mathlib, zero sorry/admit/native_decide/bv_decide, zero custom axioms)
  certifying four structural algebraic obstructions:

  Section 0 : Commutative ring infrastructure `CR` and `Int` instance.
  Pillar 1  : Sharp 16D Sedenion Half-Quarter-Turn Ceiling & 32D Pathion
              Breakdown: Cayley-Dickson doubling tower `CD R n`, universal
              n-dimensional imaginary anticommutation, quaternion associativity,
              octonion left/right alternativity, Teichmuller-derived Moufang
              identity, closed-form octonion reflection `T_{u,v}`, universal
              16D `L_U^2 = -||u||^2 I`, `L_V^2 = -||v||^2 I`, and
              `M^4 = (||u||^2 ||v||^2)^2 I` for all orthogonal purely imaginary
              octonions over any `CR R`; exact 16D non-orthogonal defect
              witness; and explicit 32D pathion counterexamples shattering
              `L_U^2`, `L_V^2`, and `M^4` on 16/32 basis vectors.
  Pillar 2  : Non-Hermitian chi^(2) Two-Photon Cavity-QED 4:1 Strong-Coupling
              Ellipse: exact cleared-denominator equivalence
              `4*k1^2 + k2^2 <= 16*g^2`, hard asymptote walls (`k1 < 2g`,
              `k2 < 4g`), unconditional `Q_2 = inf` failure when `k1 > 2g`,
              `Q_1`-only crossover theorem, exact cleared-integer benchmark
              certificates (Point 9, 850 nm, `> 77%` Q_1 share, Q_mat = 10^7,
              and 1550 nm -> 850 nm Rayleigh lambda^(-4) in `(11.0, 11.1)`).
  Pillar 3  : Commutator-Imaginary `Q = D + (i/2)[m, K]` Maximal-Phase Lock,
              Rank-2 Stretch-Operator Null Vectors, & Field Disjointness:
              exact 3x3 Hermitian determinant with zero cubic cross-term,
              exact rephasing-invariant `+-pi/2` maximal CP phase identity,
              universal rank-2 cross-product null vector and Duda `K(r)`
              cleared null vector `n(r) = (3r - 9, -2r, 3r)`, and
              `Q(sqrt(39)) != Q(sqrt(6))` disjointness (`p^2 != 234 q^2` by
              infinite 2-descent) with exact integer residual `855`.
  Pillar 4  : RoPE Period-Cancellation DC-Blindness for Context-Agnostic KV
              Filters & Multi-Token Probabilistic Circuit Separation:
              universal zero-sum orbit cancellation, exact P=4 quarter-turn
              cancellation and isotropic variance `2*||k||^2*||u||^2`, P=3
              Eisenstein orbit cancellation, rank-1 Eckart-Young `1/2`
              adversarial logit floor, and exact 4-byte period-2 copy overlap
              separation between target distribution (`16/16`) and uniform
              (`4/16`, exact 4x ratio) with uniform adjacent pair marginals.
-/

namespace SedenionCavityRopeObstructionsCore

/-! ==========================================================================
    SECTION 0 : STANDALONE COMMUTATIVE RING INFRASTRUCTURE (`CR`)
    ========================================================================== -/

class CR (R : Type u) where
  zero : R
  one  : R
  add  : R → R → R
  neg  : R → R
  mul  : R → R → R
  add_comm     : ∀ a b : R, add a b = add b a
  add_assoc    : ∀ a b c : R, add (add a b) c = add a (add b c)
  zero_add     : ∀ a : R, add zero a = a
  add_left_neg : ∀ a : R, add (neg a) a = zero
  mul_comm     : ∀ a b : R, mul a b = mul b a
  mul_assoc    : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  one_mul      : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)

section CRBasic
variable {R : Type u} [CR R]

def r0 : R := CR.zero
def r1 : R := CR.one
def rAdd (a b : R) : R := CR.add a b
def rNeg (a : R) : R := CR.neg a
def rSub (a b : R) : R := rAdd a (rNeg b)
def rMul (a b : R) : R := CR.mul a b
def r2 : R := rAdd r1 r1

theorem rAdd_comm (a b : R) : rAdd a b = rAdd b a := CR.add_comm a b
theorem rAdd_assoc (a b c : R) : rAdd (rAdd a b) c = rAdd a (rAdd b c) := CR.add_assoc a b c
theorem rZero_add (a : R) : rAdd r0 a = a := CR.zero_add a
theorem rAdd_zero (a : R) : rAdd a r0 = a := by rw [rAdd_comm, rZero_add]
theorem rAdd_left_neg (a : R) : rAdd (rNeg a) a = r0 := CR.add_left_neg a
theorem rAdd_right_neg (a : R) : rAdd a (rNeg a) = r0 := by rw [rAdd_comm, rAdd_left_neg]
theorem rMul_comm (a b : R) : rMul a b = rMul b a := CR.mul_comm a b
theorem rMul_assoc (a b c : R) : rMul (rMul a b) c = rMul a (rMul b c) := CR.mul_assoc a b c
theorem rOne_mul (a : R) : rMul r1 a = a := CR.one_mul a
theorem rMul_one (a : R) : rMul a r1 = a := by rw [rMul_comm, rOne_mul]
theorem rLeft_distrib (a b c : R) : rMul a (rAdd b c) = rAdd (rMul a b) (rMul a c) :=
  CR.left_distrib a b c
theorem rRight_distrib (a b c : R) : rMul (rAdd a b) c = rAdd (rMul a c) (rMul b c) := by
  rw [rMul_comm, rLeft_distrib, rMul_comm c a, rMul_comm c b]

theorem rAdd_left_cancel {a b c : R} (h : rAdd a b = rAdd a c) : b = c := by
  have h1 : rAdd (rNeg a) (rAdd a b) = rAdd (rNeg a) (rAdd a c) := congrArg (rAdd (rNeg a)) h
  rw [← rAdd_assoc, ← rAdd_assoc, rAdd_left_neg, rZero_add, rZero_add] at h1
  exact h1

theorem rNeg_unique {a b : R} (h : rAdd a b = r0) : b = rNeg a :=
  rAdd_left_cancel (by rw [h, rAdd_right_neg])

theorem rNeg_zero : rNeg (r0 : R) = r0 :=
  (rNeg_unique (rZero_add r0)).symm

theorem rNeg_neg (a : R) : rNeg (rNeg a) = a :=
  (rNeg_unique (rAdd_left_neg a)).symm

theorem rNeg_add (a b : R) : rNeg (rAdd a b) = rAdd (rNeg a) (rNeg b) := by
  symm
  apply rNeg_unique
  calc
    rAdd (rAdd a b) (rAdd (rNeg a) (rNeg b))
        = rAdd (rAdd a (rNeg a)) (rAdd b (rNeg b)) := by
            rw [rAdd_assoc, ← rAdd_assoc b (rNeg a), rAdd_comm b (rNeg a),
                rAdd_assoc (rNeg a) b, ← rAdd_assoc]
    _ = rAdd r0 r0 := by rw [rAdd_right_neg, rAdd_right_neg]
    _ = r0 := rZero_add r0

theorem rZero_mul (a : R) : rMul r0 a = r0 := by
  apply rAdd_left_cancel (a := rMul r0 a)
  rw [← rRight_distrib, rZero_add, rAdd_zero]

theorem rMul_zero (a : R) : rMul a r0 = r0 := by
  rw [rMul_comm, rZero_mul]

theorem rNeg_mul (a b : R) : rMul (rNeg a) b = rNeg (rMul a b) := by
  apply rNeg_unique
  rw [← rRight_distrib, rAdd_right_neg, rZero_mul]

theorem rMul_neg (a b : R) : rMul a (rNeg b) = rNeg (rMul a b) := by
  rw [rMul_comm, rNeg_mul, rMul_comm]

theorem rNeg_mul_neg (a b : R) : rMul (rNeg a) (rNeg b) = rMul a b := by
  rw [rNeg_mul, rMul_neg, rNeg_neg]

theorem rSub_self (a : R) : rSub a a = r0 := rAdd_right_neg a
theorem rSub_zero (a : R) : rSub a r0 = a := by unfold rSub; rw [rNeg_zero, rAdd_zero]
theorem rZero_sub (a : R) : rSub r0 a = rNeg a := rZero_add (rNeg a)
theorem rNeg_sub (a b : R) : rNeg (rSub a b) = rSub b a := by
  unfold rSub; rw [rNeg_add, rNeg_neg, rAdd_comm]

theorem rAdd_sub_cancel (a b : R) : rSub (rAdd a b) b = a := by
  unfold rSub; rw [rAdd_assoc, rAdd_right_neg, rAdd_zero]

theorem rSub_add_cancel (a b : R) : rAdd (rSub a b) b = a := by
  unfold rSub; rw [rAdd_assoc, rAdd_left_neg, rAdd_zero]

theorem rMul_sub (a b c : R) : rMul a (rSub b c) = rSub (rMul a b) (rMul a c) := by
  unfold rSub; rw [rLeft_distrib, rMul_neg]

theorem rSub_mul (a b c : R) : rMul (rSub a b) c = rSub (rMul a c) (rMul b c) := by
  unfold rSub; rw [rRight_distrib, rNeg_mul]

theorem rTwo_mul (a : R) : rMul r2 a = rAdd a a := by
  unfold r2; rw [rRight_distrib, rOne_mul]

theorem rAdd_left_comm (a b c : R) : rAdd a (rAdd b c) = rAdd b (rAdd a c) := by
  rw [← rAdd_assoc, rAdd_comm a b, rAdd_assoc]

theorem rMul_left_comm (a b c : R) : rMul a (rMul b c) = rMul b (rMul a c) := by
  rw [← rMul_assoc, rMul_comm a b, rMul_assoc]

theorem rAdd_four_swap (a b c d : R) :
    rAdd (rAdd a b) (rAdd c d) = rAdd (rAdd a c) (rAdd b d) := by
  rw [rAdd_assoc, rAdd_left_comm b c d, ← rAdd_assoc]

theorem rAdd_4pair (a1 a2 a3 a4 b1 b2 b3 b4 : R) :
    rAdd (rAdd (rAdd a1 b1) (rAdd a2 b2)) (rAdd (rAdd a3 b3) (rAdd a4 b4)) =
    rAdd (rAdd (rAdd a1 a2) (rAdd a3 a4)) (rAdd (rAdd b1 b2) (rAdd b3 b4)) := by
  rw [rAdd_four_swap a1 b1 a2 b2, rAdd_four_swap a3 b3 a4 b4, rAdd_four_swap]

theorem rAdd_cancel_xyzw (X Y Z W : R) :
    rAdd (rAdd (rAdd X (rNeg Y)) (rNeg (rAdd Z W)))
         (rNeg (rAdd (rAdd X (rNeg Z)) (rNeg (rAdd W Y)))) = r0 := by
  have heq : rAdd (rAdd X (rNeg Y)) (rNeg (rAdd Z W)) =
             rAdd (rAdd X (rNeg Z)) (rNeg (rAdd W Y)) := by
    rw [rNeg_add, rNeg_add, rAdd_comm (rNeg W) (rNeg Y), rAdd_four_swap, rAdd_four_swap]
  rw [heq, rAdd_right_neg]

theorem rAdd_par_cancel (X Y Z : R) :
    rAdd (rAdd (rAdd X (rNeg Y)) (rAdd (rNeg Y) Z))
         (rAdd (rAdd X Y) (rAdd Y Z)) = rAdd (rMul r2 X) (rMul r2 Z) := by
  calc
    rAdd (rAdd (rAdd X (rNeg Y)) (rAdd (rNeg Y) Z)) (rAdd (rAdd X Y) (rAdd Y Z))
        = rAdd (rAdd (rAdd X (rNeg Y)) (rAdd X Y))
               (rAdd (rAdd (rNeg Y) Z) (rAdd Y Z)) := rAdd_four_swap _ _ _ _
    _ = rAdd (rAdd (rAdd X X) (rAdd (rNeg Y) Y))
             (rAdd (rAdd (rNeg Y) Y) (rAdd Z Z)) := by
          rw [rAdd_four_swap X (rNeg Y) X Y, rAdd_four_swap (rNeg Y) Z Y Z]
    _ = rAdd (rAdd X X) (rAdd Z Z) := by rw [rAdd_left_neg, rAdd_zero, rZero_add]
    _ = rAdd (rMul r2 X) (rMul r2 Z) := by rw [rTwo_mul, rTwo_mul]

theorem rAdd_cyclic_cancel (A B C : R) :
    rAdd (rAdd (rAdd A (rNeg B)) (rAdd C (rNeg A))) (rAdd B (rNeg C)) = r0 := by
  rw [rAdd_four_swap A (rNeg B) C (rNeg A), rAdd_assoc,
      rAdd_four_swap (rNeg B) (rNeg A) B (rNeg C),
      rAdd_left_neg, rZero_add, ← rNeg_add, rAdd_right_neg]

theorem rAdd_cyclic_cancel2 (A B C : R) :
    rAdd (rAdd (rAdd A (rNeg B)) (rAdd B (rNeg C))) (rAdd C (rNeg A)) = r0 := by
  rw [rAdd_assoc A (rNeg B) (rAdd B (rNeg C)), ← rAdd_assoc (rNeg B) B (rNeg C),
      rAdd_left_neg, rZero_add, rAdd_assoc A (rNeg C) (rAdd C (rNeg A)),
      ← rAdd_assoc (rNeg C) C (rNeg A), rAdd_left_neg, rZero_add, rAdd_right_neg]

theorem rAdd_brahmagupta (A B C D E : R) :
    rAdd (rAdd (rAdd A E) (rAdd E B)) (rAdd (rAdd C (rNeg E)) (rAdd (rNeg E) D)) =
    rAdd (rAdd A D) (rAdd C B) := by
  rw [rAdd_four_swap (rAdd A E) (rAdd E B) (rAdd C (rNeg E)) (rAdd (rNeg E) D),
      rAdd_four_swap A E C (rNeg E), rAdd_four_swap E B (rNeg E) D,
      rAdd_right_neg, rAdd_zero, rZero_add, rAdd_comm B D, rAdd_four_swap A C D B]

theorem rEq_of_sub_eq_zero {a b : R} (h : rSub a b = r0) : a = b := by
  have h1 := congrArg (fun x => rAdd x b) h
  rw [rSub_add_cancel, rZero_add] at h1
  exact h1

end CRBasic

instance : CR Int where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  add_comm := Int.add_comm
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_left_neg := Int.add_left_neg
  mul_comm := Int.mul_comm
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  left_distrib := Int.mul_add

/-! ==========================================================================
    PILLAR 1 : SHARP 16D SEDENION HALF-QUARTER-TURN CEILING & 32D PATHIONS
    ========================================================================== -/

abbrev CD (R : Type u) : Nat → Type u
  | 0     => R
  | n + 1 => CD R n × CD R n

section CDTower
variable {R : Type u} [CR R]

def cdZero : {n : Nat} → CD R n
  | 0     => r0
  | _ + 1 => (cdZero, cdZero)

def cdOne : {n : Nat} → CD R n
  | 0     => r1
  | _ + 1 => (cdOne, cdZero)

def cdAdd : {n : Nat} → CD R n → CD R n → CD R n
  | 0,     x,      y      => rAdd x y
  | _ + 1, (a, b), (c, d) => (cdAdd a c, cdAdd b d)

def cdNeg : {n : Nat} → CD R n → CD R n
  | 0,     x      => rNeg x
  | _ + 1, (a, b) => (cdNeg a, cdNeg b)

def cdSub {n : Nat} (x y : CD R n) : CD R n := cdAdd x (cdNeg y)

def cdScale (s : R) : {n : Nat} → CD R n → CD R n
  | 0,     x      => rMul s x
  | _ + 1, (a, b) => (cdScale s a, cdScale s b)

def cdConj : {n : Nat} → CD R n → CD R n
  | 0,     x      => x
  | _ + 1, (a, b) => (cdConj a, cdNeg b)

/-- Standard Cayley-Dickson product: `(a, b)(c, d) = (ac - d̄b, da + bc̄)`. -/
def cdMul : {n : Nat} → CD R n → CD R n → CD R n
  | 0,     x,      y      => rMul x y
  | _ + 1, (a, b), (c, d) =>
      (cdSub (cdMul a c) (cdMul (cdConj d) b),
       cdAdd (cdMul d a) (cdMul b (cdConj c)))

def cdDot : {n : Nat} → CD R n → CD R n → R
  | 0,     x,      y      => rMul x y
  | _ + 1, (a, b), (c, d) => rAdd (cdDot a c) (cdDot b d)

def cdNormSq {n : Nat} (x : CD R n) : R := cdDot x x

def cdRe : {n : Nat} → CD R n → R
  | 0,     x      => x
  | _ + 1, (a, _) => cdRe a

/-- Universal Cayley-Dickson additive, scalar, and conjugation laws (all `n`). -/
theorem cdAdd_comm : {n : Nat} → (x y : CD R n) → cdAdd x y = cdAdd y x
  | 0,     x,      y      => rAdd_comm x y
  | _ + 1, (a, b), (c, d) => by
      change (cdAdd a c, cdAdd b d) = (cdAdd c a, cdAdd d b)
      rw [cdAdd_comm a c, cdAdd_comm b d]

theorem cdAdd_assoc : {n : Nat} → (x y z : CD R n) →
    cdAdd (cdAdd x y) z = cdAdd x (cdAdd y z)
  | 0,     x,      y,      z      => rAdd_assoc x y z
  | _ + 1, (a, b), (c, d), (e, f) => by
      change (cdAdd (cdAdd a c) e, cdAdd (cdAdd b d) f) =
             (cdAdd a (cdAdd c e), cdAdd b (cdAdd d f))
      rw [cdAdd_assoc a c e, cdAdd_assoc b d f]

theorem cdZero_add : {n : Nat} → (x : CD R n) → cdAdd cdZero x = x
  | 0,     x      => rZero_add x
  | _ + 1, (a, b) => by
      change (cdAdd cdZero a, cdAdd cdZero b) = (a, b)
      rw [cdZero_add a, cdZero_add b]

theorem cdAdd_zero {n : Nat} (x : CD R n) : cdAdd x cdZero = x := by
  rw [cdAdd_comm, cdZero_add]

theorem cdAdd_left_neg : {n : Nat} → (x : CD R n) → cdAdd (cdNeg x) x = cdZero
  | 0,     x      => rAdd_left_neg x
  | _ + 1, (a, b) => by
      change (cdAdd (cdNeg a) a, cdAdd (cdNeg b) b) = (cdZero, cdZero)
      rw [cdAdd_left_neg a, cdAdd_left_neg b]

theorem cdAdd_right_neg {n : Nat} (x : CD R n) : cdAdd x (cdNeg x) = cdZero := by
  rw [cdAdd_comm, cdAdd_left_neg]

theorem cdNeg_zero : {n : Nat} → cdNeg (cdZero : CD R n) = cdZero
  | 0     => rNeg_zero
  | _ + 1 => by
      change (cdNeg cdZero, cdNeg cdZero) = (cdZero, cdZero)
      rw [cdNeg_zero]

theorem cdNeg_neg : {n : Nat} → (x : CD R n) → cdNeg (cdNeg x) = x
  | 0,     x      => rNeg_neg x
  | _ + 1, (a, b) => by
      change (cdNeg (cdNeg a), cdNeg (cdNeg b)) = (a, b)
      rw [cdNeg_neg a, cdNeg_neg b]

theorem cdNeg_add : {n : Nat} → (x y : CD R n) →
    cdNeg (cdAdd x y) = cdAdd (cdNeg x) (cdNeg y)
  | 0,     x,      y      => rNeg_add x y
  | _ + 1, (a, b), (c, d) => by
      change (cdNeg (cdAdd a c), cdNeg (cdAdd b d)) =
             (cdAdd (cdNeg a) (cdNeg c), cdAdd (cdNeg b) (cdNeg d))
      rw [cdNeg_add a c, cdNeg_add b d]

theorem cdSub_zero {n : Nat} (x : CD R n) : cdSub x cdZero = x := by
  unfold cdSub; rw [cdNeg_zero, cdAdd_zero]

theorem cdZero_sub {n : Nat} (x : CD R n) : cdSub cdZero x = cdNeg x :=
  cdZero_add (cdNeg x)

theorem cdSub_self {n : Nat} (x : CD R n) : cdSub x x = cdZero :=
  cdAdd_right_neg x

theorem cdNeg_sub {n : Nat} (x y : CD R n) : cdNeg (cdSub x y) = cdSub y x := by
  unfold cdSub; rw [cdNeg_add, cdNeg_neg, cdAdd_comm]

theorem cdAdd_sub_cancel {n : Nat} (x y : CD R n) : cdSub (cdAdd x y) y = x := by
  unfold cdSub; rw [cdAdd_assoc, cdAdd_right_neg, cdAdd_zero]

theorem cdSub_add_cancel {n : Nat} (x y : CD R n) : cdAdd (cdSub x y) y = x := by
  unfold cdSub; rw [cdAdd_assoc, cdAdd_left_neg, cdAdd_zero]

theorem cdAdd_left_comm {n : Nat} (x y z : CD R n) :
    cdAdd x (cdAdd y z) = cdAdd y (cdAdd x z) := by
  rw [← cdAdd_assoc, cdAdd_comm x y, cdAdd_assoc]

theorem cdAdd_four_swap {n : Nat} (a b c d : CD R n) :
    cdAdd (cdAdd a b) (cdAdd c d) = cdAdd (cdAdd a c) (cdAdd b d) := by
  rw [cdAdd_assoc, cdAdd_left_comm b c d, ← cdAdd_assoc]

theorem cdAdd_4pair {n : Nat} (a1 a2 a3 a4 b1 b2 b3 b4 : CD R n) :
    cdAdd (cdAdd (cdAdd a1 b1) (cdAdd a2 b2)) (cdAdd (cdAdd a3 b3) (cdAdd a4 b4)) =
    cdAdd (cdAdd (cdAdd a1 a2) (cdAdd a3 a4)) (cdAdd (cdAdd b1 b2) (cdAdd b3 b4)) := by
  rw [cdAdd_four_swap a1 b1 a2 b2, cdAdd_four_swap a3 b3 a4 b4, cdAdd_four_swap]

theorem cdAdd_teich_regroup {n : Nat} (A B C D E : CD R n) :
    cdAdd (cdAdd (cdAdd A (cdNeg B)) (cdAdd (cdNeg C) D)) (cdAdd B (cdNeg E)) =
    cdAdd (cdAdd D (cdNeg E)) (cdAdd A (cdNeg C)) := by
  calc
    cdAdd (cdAdd (cdAdd A (cdNeg B)) (cdAdd (cdNeg C) D)) (cdAdd B (cdNeg E))
        = cdAdd (cdAdd (cdAdd A (cdNeg C)) (cdAdd (cdNeg B) D)) (cdAdd B (cdNeg E)) := by
            rw [cdAdd_four_swap A (cdNeg B) (cdNeg C) D]
    _ = cdAdd (cdAdd A (cdNeg C)) (cdAdd (cdAdd (cdNeg B) D) (cdAdd B (cdNeg E))) := by
            rw [cdAdd_assoc]
    _ = cdAdd (cdAdd A (cdNeg C)) (cdAdd (cdAdd (cdNeg B) B) (cdAdd D (cdNeg E))) := by
            rw [cdAdd_four_swap (cdNeg B) D B (cdNeg E)]
    _ = cdAdd (cdAdd A (cdNeg C)) (cdAdd D (cdNeg E)) := by
            rw [cdAdd_left_neg, cdZero_add]
    _ = cdAdd (cdAdd D (cdNeg E)) (cdAdd A (cdNeg C)) := cdAdd_comm _ _

theorem cdAdd_5regroup {n : Nat} (A0 A1 A2 A3 A4 : CD R n) :
    cdAdd (cdAdd (cdAdd A0 (cdAdd A1 A2)) A3) A4 =
    cdAdd A0 (cdAdd (cdAdd A1 A2) (cdAdd A3 A4)) := by
  rw [cdAdd_assoc A0 (cdAdd A1 A2) A3, cdAdd_assoc A0 (cdAdd (cdAdd A1 A2) A3) A4,
      cdAdd_assoc (cdAdd A1 A2) A3 A4]

theorem cdSub_refl_cancel {n : Nat} (A B : CD R n) :
    cdSub (cdSub A B) (cdSub B (cdAdd B B)) = A := by
  unfold cdSub
  rw [cdNeg_add, cdNeg_neg, cdAdd_assoc,
      ← cdAdd_assoc (cdNeg B) (cdNeg B),
      cdAdd_assoc (cdNeg B) (cdNeg B) (cdAdd B B),
      ← cdAdd_assoc (cdNeg B) B B, cdAdd_left_neg, cdZero_add,
      cdAdd_left_neg, cdAdd_zero]

theorem cdScale_zero_left : {n : Nat} → (x : CD R n) → cdScale r0 x = cdZero
  | 0,     x      => rZero_mul x
  | _ + 1, (a, b) => by
      change (cdScale r0 a, cdScale r0 b) = (cdZero, cdZero)
      rw [cdScale_zero_left a, cdScale_zero_left b]

theorem cdScale_zero_right (s : R) : {n : Nat} → cdScale s (cdZero : CD R n) = cdZero
  | 0     => rMul_zero s
  | _ + 1 => by
      change (cdScale s cdZero, cdScale s cdZero) = (cdZero, cdZero)
      rw [cdScale_zero_right s]

theorem cdScale_one : {n : Nat} → (x : CD R n) → cdScale r1 x = x
  | 0,     x      => rOne_mul x
  | _ + 1, (a, b) => by
      change (cdScale r1 a, cdScale r1 b) = (a, b)
      rw [cdScale_one a, cdScale_one b]

theorem cdScale_add (s : R) : {n : Nat} → (x y : CD R n) →
    cdScale s (cdAdd x y) = cdAdd (cdScale s x) (cdScale s y)
  | 0,     x,      y      => rLeft_distrib s x y
  | _ + 1, (a, b), (c, d) => by
      change (cdScale s (cdAdd a c), cdScale s (cdAdd b d)) =
             (cdAdd (cdScale s a) (cdScale s c), cdAdd (cdScale s b) (cdScale s d))
      rw [cdScale_add s a c, cdScale_add s b d]

theorem cdAdd_scale (s t : R) : {n : Nat} → (x : CD R n) →
    cdScale (rAdd s t) x = cdAdd (cdScale s x) (cdScale t x)
  | 0,     x      => rRight_distrib s t x
  | _ + 1, (a, b) => by
      change (cdScale (rAdd s t) a, cdScale (rAdd s t) b) =
             (cdAdd (cdScale s a) (cdScale t a), cdAdd (cdScale s b) (cdScale t b))
      rw [cdAdd_scale s t a, cdAdd_scale s t b]

theorem cdScale_mul (s t : R) : {n : Nat} → (x : CD R n) →
    cdScale s (cdScale t x) = cdScale (rMul s t) x
  | 0,     x      => (rMul_assoc s t x).symm
  | _ + 1, (a, b) => by
      change (cdScale s (cdScale t a), cdScale s (cdScale t b)) =
             (cdScale (rMul s t) a, cdScale (rMul s t) b)
      rw [cdScale_mul s t a, cdScale_mul s t b]

theorem cdScale_neg_left (s : R) : {n : Nat} → (x : CD R n) →
    cdScale (rNeg s) x = cdNeg (cdScale s x)
  | 0,     x      => rNeg_mul s x
  | _ + 1, (a, b) => by
      change (cdScale (rNeg s) a, cdScale (rNeg s) b) =
             (cdNeg (cdScale s a), cdNeg (cdScale s b))
      rw [cdScale_neg_left s a, cdScale_neg_left s b]

theorem cdScale_neg_right (s : R) : {n : Nat} → (x : CD R n) →
    cdScale s (cdNeg x) = cdNeg (cdScale s x)
  | 0,     x      => rMul_neg s x
  | _ + 1, (a, b) => by
      change (cdScale s (cdNeg a), cdScale s (cdNeg b)) =
             (cdNeg (cdScale s a), cdNeg (cdScale s b))
      rw [cdScale_neg_right s a, cdScale_neg_right s b]

theorem cdScale_sub (s : R) {n : Nat} (x y : CD R n) :
    cdScale s (cdSub x y) = cdSub (cdScale s x) (cdScale s y) := by
  unfold cdSub; rw [cdScale_add, cdScale_neg_right]

theorem cdConj_zero : {n : Nat} → cdConj (cdZero : CD R n) = cdZero
  | 0     => rfl
  | _ + 1 => by
      change (cdConj cdZero, cdNeg cdZero) = (cdZero, cdZero)
      rw [cdConj_zero, cdNeg_zero]

theorem cdConj_one : {n : Nat} → cdConj (cdOne : CD R n) = cdOne
  | 0     => rfl
  | _ + 1 => by
      change (cdConj cdOne, cdNeg cdZero) = (cdOne, cdZero)
      rw [cdConj_one, cdNeg_zero]

theorem cdConj_conj : {n : Nat} → (x : CD R n) → cdConj (cdConj x) = x
  | 0,     _      => rfl
  | _ + 1, (a, b) => by
      change (cdConj (cdConj a), cdNeg (cdNeg b)) = (a, b)
      rw [cdConj_conj a, cdNeg_neg b]

theorem cdConj_add : {n : Nat} → (x y : CD R n) →
    cdConj (cdAdd x y) = cdAdd (cdConj x) (cdConj y)
  | 0,     _,      _      => rfl
  | _ + 1, (a, b), (c, d) => by
      change (cdConj (cdAdd a c), cdNeg (cdAdd b d)) =
             (cdAdd (cdConj a) (cdConj c), cdAdd (cdNeg b) (cdNeg d))
      rw [cdConj_add a c, cdNeg_add b d]

theorem cdConj_neg : {n : Nat} → (x : CD R n) → cdConj (cdNeg x) = cdNeg (cdConj x)
  | 0,     _      => rfl
  | _ + 1, (a, b) => by
      change (cdConj (cdNeg a), cdNeg (cdNeg b)) = (cdNeg (cdConj a), cdNeg (cdNeg b))
      rw [cdConj_neg a]

theorem cdConj_sub {n : Nat} (x y : CD R n) :
    cdConj (cdSub x y) = cdSub (cdConj x) (cdConj y) := by
  unfold cdSub; rw [cdConj_add, cdConj_neg]

theorem cdConj_scale (s : R) : {n : Nat} → (x : CD R n) →
    cdConj (cdScale s x) = cdScale s (cdConj x)
  | 0,     _      => rfl
  | _ + 1, (a, b) => by
      change (cdConj (cdScale s a), cdNeg (cdScale s b)) =
             (cdScale s (cdConj a), cdScale s (cdNeg b))
      rw [cdConj_scale s a, cdScale_neg_right s b]

theorem cdRe_zero : {n : Nat} → cdRe (cdZero : CD R n) = r0
  | 0     => rfl
  | n + 1 => cdRe_zero (n := n)

theorem cdRe_one : {n : Nat} → cdRe (cdOne : CD R n) = r1
  | 0     => rfl
  | n + 1 => cdRe_one (n := n)

theorem cdRe_add : {n : Nat} → (x y : CD R n) → cdRe (cdAdd x y) = rAdd (cdRe x) (cdRe y)
  | 0,     _,      _      => rfl
  | _ + 1, (a, _), (c, _) => cdRe_add a c

theorem cdRe_neg : {n : Nat} → (x : CD R n) → cdRe (cdNeg x) = rNeg (cdRe x)
  | 0,     _      => rfl
  | _ + 1, (a, _) => cdRe_neg a

theorem cdRe_scale (s : R) : {n : Nat} → (x : CD R n) → cdRe (cdScale s x) = rMul s (cdRe x)
  | 0,     _      => rfl
  | _ + 1, (a, _) => cdRe_scale s a

theorem cdRe_conj : {n : Nat} → (x : CD R n) → cdRe (cdConj x) = cdRe x
  | 0,     _      => rfl
  | _ + 1, (a, _) => cdRe_conj a

theorem cdAdd_conj_eq_two_re : {n : Nat} → (x : CD R n) →
    cdAdd x (cdConj x) = cdScale (rAdd (cdRe x) (cdRe x)) cdOne
  | 0,     x      => by
      change rAdd x x = rMul (rAdd x x) r1
      rw [rMul_one]
  | _ + 1, (a, b) => by
      change (cdAdd a (cdConj a), cdAdd b (cdNeg b)) =
             (cdScale (rAdd (cdRe a) (cdRe a)) cdOne,
              cdScale (rAdd (cdRe a) (cdRe a)) cdZero)
      rw [cdAdd_conj_eq_two_re a, cdAdd_right_neg b, cdScale_zero_right]

theorem cdConj_eq_neg_of_re_zero {n : Nat} (x : CD R n) (hx : cdRe x = r0) :
    cdConj x = cdNeg x := by
  have h := cdAdd_conj_eq_two_re x
  rw [hx, rZero_add, cdScale_zero_left] at h
  have h1 := congrArg (cdAdd (cdNeg x)) h
  rw [← cdAdd_assoc, cdAdd_left_neg, cdZero_add, cdAdd_zero] at h1
  exact h1

theorem cdMul_zero_left : {n : Nat} → (x : CD R n) → cdMul cdZero x = cdZero
  | 0,     x      => rZero_mul x
  | _ + 1, (c, d) => by
      change (cdSub (cdMul cdZero c) (cdMul (cdConj d) cdZero),
              cdAdd (cdMul d cdZero) (cdMul cdZero (cdConj c))) = (cdZero, cdZero)
      rw [cdMul_zero_left c, cdMul_zero_right (cdConj d), cdMul_zero_right d,
          cdMul_zero_left (cdConj c), cdSub_zero, cdZero_add]
where
  cdMul_zero_right : {n : Nat} → (x : CD R n) → cdMul x cdZero = cdZero
  | 0,     x      => rMul_zero x
  | _ + 1, (a, b) => by
      change (cdSub (cdMul a cdZero) (cdMul (cdConj cdZero) b),
              cdAdd (cdMul cdZero a) (cdMul b (cdConj cdZero))) = (cdZero, cdZero)
      rw [cdConj_zero, cdMul_zero_right a, cdMul_zero_left b,
          cdMul_zero_left a, cdMul_zero_right b, cdSub_zero, cdZero_add]

theorem cdMul_zero_right {n : Nat} (x : CD R n) : cdMul x cdZero = cdZero :=
  cdMul_zero_left.cdMul_zero_right x

theorem cdMul_one_left : {n : Nat} → (x : CD R n) → cdMul cdOne x = x
  | 0,     x      => rOne_mul x
  | _ + 1, (c, d) => by
      change (cdSub (cdMul cdOne c) (cdMul (cdConj d) cdZero),
              cdAdd (cdMul d cdOne) (cdMul cdZero (cdConj c))) = (c, d)
      rw [cdMul_one_left c, cdMul_zero_right, cdSub_zero,
          cdMul_one_right d, cdMul_zero_left, cdAdd_zero]
where
  cdMul_one_right : {n : Nat} → (x : CD R n) → cdMul x cdOne = x
  | 0,     x      => rMul_one x
  | _ + 1, (a, b) => by
      change (cdSub (cdMul a cdOne) (cdMul (cdConj cdZero) b),
              cdAdd (cdMul cdZero a) (cdMul b (cdConj cdOne))) = (a, b)
      rw [cdConj_zero, cdConj_one, cdMul_one_right a, cdMul_zero_left b,
          cdSub_zero, cdMul_zero_left a, cdMul_one_right b, cdZero_add]

theorem cdMul_one_right {n : Nat} (x : CD R n) : cdMul x cdOne = x :=
  cdMul_one_left.cdMul_one_right x

theorem cdMul_add_left : {n : Nat} → (x y z : CD R n) →
    cdMul (cdAdd x y) z = cdAdd (cdMul x z) (cdMul y z)
  | 0,     x,      y,      z      => rRight_distrib x y z
  | _ + 1, (a, b), (e, f), (c, d) => by
      change (cdSub (cdMul (cdAdd a e) c) (cdMul (cdConj d) (cdAdd b f)),
              cdAdd (cdMul d (cdAdd a e)) (cdMul (cdAdd b f) (cdConj c))) =
             (cdAdd (cdSub (cdMul a c) (cdMul (cdConj d) b))
                    (cdSub (cdMul e c) (cdMul (cdConj d) f)),
              cdAdd (cdAdd (cdMul d a) (cdMul b (cdConj c)))
                    (cdAdd (cdMul d e) (cdMul f (cdConj c))))
      rw [cdMul_add_left a e c, cdMul_add_right (cdConj d) b f,
          cdMul_add_right d a e, cdMul_add_left b f (cdConj c)]
      unfold cdSub
      apply Prod.ext
      · rw [cdNeg_add, cdAdd_four_swap]
      · rw [cdAdd_four_swap]
where
  cdMul_add_right : {n : Nat} → (x y z : CD R n) →
      cdMul x (cdAdd y z) = cdAdd (cdMul x y) (cdMul x z)
  | 0,     x,      y,      z      => rLeft_distrib x y z
  | _ + 1, (a, b), (c, d), (e, f) => by
      change (cdSub (cdMul a (cdAdd c e)) (cdMul (cdConj (cdAdd d f)) b),
              cdAdd (cdMul (cdAdd d f) a) (cdMul b (cdConj (cdAdd c e)))) =
             (cdAdd (cdSub (cdMul a c) (cdMul (cdConj d) b))
                    (cdSub (cdMul a e) (cdMul (cdConj f) b)),
              cdAdd (cdAdd (cdMul d a) (cdMul b (cdConj c)))
                    (cdAdd (cdMul f a) (cdMul b (cdConj e))))
      rw [cdConj_add d f, cdConj_add c e,
          cdMul_add_right a c e, cdMul_add_left (cdConj d) (cdConj f) b,
          cdMul_add_left d f a, cdMul_add_right b (cdConj c) (cdConj e)]
      unfold cdSub
      apply Prod.ext
      · rw [cdNeg_add, cdAdd_four_swap]
      · rw [cdAdd_four_swap]

theorem cdMul_add_right {n : Nat} (x y z : CD R n) :
    cdMul x (cdAdd y z) = cdAdd (cdMul x y) (cdMul x z) :=
  cdMul_add_left.cdMul_add_right x y z

theorem cdMul_neg_left : {n : Nat} → (x y : CD R n) →
    cdMul (cdNeg x) y = cdNeg (cdMul x y)
  | 0,     x,      y      => rNeg_mul x y
  | _ + 1, (a, b), (c, d) => by
      change (cdSub (cdMul (cdNeg a) c) (cdMul (cdConj d) (cdNeg b)),
              cdAdd (cdMul d (cdNeg a)) (cdMul (cdNeg b) (cdConj c))) =
             (cdNeg (cdSub (cdMul a c) (cdMul (cdConj d) b)),
              cdNeg (cdAdd (cdMul d a) (cdMul b (cdConj c))))
      rw [cdMul_neg_left a c, cdMul_neg_right (cdConj d) b,
          cdMul_neg_right d a, cdMul_neg_left b (cdConj c)]
      unfold cdSub
      rw [cdNeg_add, cdNeg_add]
where
  cdMul_neg_right : {n : Nat} → (x y : CD R n) →
      cdMul x (cdNeg y) = cdNeg (cdMul x y)
  | 0,     x,      y      => rMul_neg x y
  | _ + 1, (a, b), (c, d) => by
      change (cdSub (cdMul a (cdNeg c)) (cdMul (cdConj (cdNeg d)) b),
              cdAdd (cdMul (cdNeg d) a) (cdMul b (cdConj (cdNeg c)))) =
             (cdNeg (cdSub (cdMul a c) (cdMul (cdConj d) b)),
              cdNeg (cdAdd (cdMul d a) (cdMul b (cdConj c))))
      rw [cdConj_neg d, cdConj_neg c,
          cdMul_neg_right a c, cdMul_neg_left (cdConj d) b,
          cdMul_neg_left d a, cdMul_neg_right b (cdConj c)]
      unfold cdSub
      rw [cdNeg_add, cdNeg_add]

theorem cdMul_neg_right {n : Nat} (x y : CD R n) :
    cdMul x (cdNeg y) = cdNeg (cdMul x y) :=
  cdMul_neg_left.cdMul_neg_right x y

theorem cdMul_sub_left {n : Nat} (x y z : CD R n) :
    cdMul (cdSub x y) z = cdSub (cdMul x z) (cdMul y z) := by
  unfold cdSub; rw [cdMul_add_left, cdMul_neg_left]

theorem cdMul_sub_right {n : Nat} (x y z : CD R n) :
    cdMul x (cdSub y z) = cdSub (cdMul x y) (cdMul x z) := by
  unfold cdSub; rw [cdMul_add_right, cdMul_neg_right]

theorem cdMul_scale_left (s : R) : {n : Nat} → (x y : CD R n) →
    cdMul (cdScale s x) y = cdScale s (cdMul x y)
  | 0,     x,      y      => rMul_assoc s x y
  | _ + 1, (a, b), (c, d) => by
      change (cdSub (cdMul (cdScale s a) c) (cdMul (cdConj d) (cdScale s b)),
              cdAdd (cdMul d (cdScale s a)) (cdMul (cdScale s b) (cdConj c))) =
             (cdScale s (cdSub (cdMul a c) (cdMul (cdConj d) b)),
              cdScale s (cdAdd (cdMul d a) (cdMul b (cdConj c))))
      rw [cdMul_scale_left s a c, cdMul_scale_right s (cdConj d) b,
          cdMul_scale_right s d a, cdMul_scale_left s b (cdConj c),
          cdScale_sub, cdScale_add]
where
  cdMul_scale_right (s : R) : {n : Nat} → (x y : CD R n) →
      cdMul x (cdScale s y) = cdScale s (cdMul x y)
  | 0,     x,      y      => by
      change rMul x (rMul s y) = rMul s (rMul x y)
      exact rMul_left_comm x s y
  | _ + 1, (a, b), (c, d) => by
      change (cdSub (cdMul a (cdScale s c)) (cdMul (cdConj (cdScale s d)) b),
              cdAdd (cdMul (cdScale s d) a) (cdMul b (cdConj (cdScale s c)))) =
             (cdScale s (cdSub (cdMul a c) (cdMul (cdConj d) b)),
              cdScale s (cdAdd (cdMul d a) (cdMul b (cdConj c))))
      rw [cdConj_scale s d, cdConj_scale s c,
          cdMul_scale_right s a c, cdMul_scale_left s (cdConj d) b,
          cdMul_scale_left s d a, cdMul_scale_right s b (cdConj c),
          cdScale_sub, cdScale_add]

theorem cdMul_scale_right (s : R) {n : Nat} (x y : CD R n) :
    cdMul x (cdScale s y) = cdScale s (cdMul x y) :=
  cdMul_scale_left.cdMul_scale_right s x y

theorem cdDot_comm : {n : Nat} → (x y : CD R n) → cdDot x y = cdDot y x
  | 0,     x,      y      => rMul_comm x y
  | _ + 1, (a, b), (c, d) => by
      change rAdd (cdDot a c) (cdDot b d) = rAdd (cdDot c a) (cdDot d b)
      rw [cdDot_comm a c, cdDot_comm b d]

theorem cdDot_add_left : {n : Nat} → (x y z : CD R n) →
    cdDot (cdAdd x y) z = rAdd (cdDot x z) (cdDot y z)
  | 0,     x,      y,      z      => rRight_distrib x y z
  | _ + 1, (a, b), (e, f), (c, d) => by
      change rAdd (cdDot (cdAdd a e) c) (cdDot (cdAdd b f) d) =
             rAdd (rAdd (cdDot a c) (cdDot b d)) (rAdd (cdDot e c) (cdDot f d))
      rw [cdDot_add_left a e c, cdDot_add_left b f d, rAdd_four_swap]

theorem cdDot_add_right {n : Nat} (x y z : CD R n) :
    cdDot x (cdAdd y z) = rAdd (cdDot x y) (cdDot x z) := by
  rw [cdDot_comm, cdDot_add_left, cdDot_comm y x, cdDot_comm z x]

theorem cdDot_neg_left : {n : Nat} → (x y : CD R n) → cdDot (cdNeg x) y = rNeg (cdDot x y)
  | 0,     x,      y      => rNeg_mul x y
  | _ + 1, (a, b), (c, d) => by
      change rAdd (cdDot (cdNeg a) c) (cdDot (cdNeg b) d) = rNeg (rAdd (cdDot a c) (cdDot b d))
      rw [cdDot_neg_left a c, cdDot_neg_left b d, rNeg_add]

theorem cdDot_neg_right {n : Nat} (x y : CD R n) : cdDot x (cdNeg y) = rNeg (cdDot x y) := by
  rw [cdDot_comm, cdDot_neg_left, cdDot_comm]

theorem cdDot_sub_left {n : Nat} (x y z : CD R n) :
    cdDot (cdSub x y) z = rSub (cdDot x z) (cdDot y z) := by
  unfold cdSub rSub; rw [cdDot_add_left, cdDot_neg_left]

theorem cdDot_scale_left (s : R) : {n : Nat} → (x y : CD R n) →
    cdDot (cdScale s x) y = rMul s (cdDot x y)
  | 0,     x,      y      => rMul_assoc s x y
  | _ + 1, (a, b), (c, d) => by
      change rAdd (cdDot (cdScale s a) c) (cdDot (cdScale s b) d) =
             rMul s (rAdd (cdDot a c) (cdDot b d))
      rw [cdDot_scale_left s a c, cdDot_scale_left s b d, rLeft_distrib]

theorem cdDot_scale_right (s : R) {n : Nat} (x y : CD R n) :
    cdDot x (cdScale s y) = rMul s (cdDot x y) := by
  rw [cdDot_comm, cdDot_scale_left, cdDot_comm]

theorem cdDot_one_left : {n : Nat} → (x : CD R n) → cdDot cdOne x = cdRe x
  | 0,     x      => rOne_mul x
  | _ + 1, (a, b) => by
      change rAdd (cdDot cdOne a) (cdDot cdZero b) = cdRe a
      rw [cdDot_one_left a, cdDot_zero_left b, rAdd_zero]
where
  cdDot_zero_left : {n : Nat} → (x : CD R n) → cdDot cdZero x = r0
  | 0,     x      => rZero_mul x
  | _ + 1, (a, b) => by
      change rAdd (cdDot cdZero a) (cdDot cdZero b) = r0
      rw [cdDot_zero_left a, cdDot_zero_left b, rZero_add]

theorem cdDot_one_right {n : Nat} (x : CD R n) : cdDot x cdOne = cdRe x := by
  rw [cdDot_comm, cdDot_one_left]

theorem cdDot_conj : {n : Nat} → (x y : CD R n) → cdDot (cdConj x) (cdConj y) = cdDot x y
  | 0,     _,      _      => rfl
  | _ + 1, (a, b), (c, d) => by
      change rAdd (cdDot (cdConj a) (cdConj c)) (cdDot (cdNeg b) (cdNeg d)) =
             rAdd (cdDot a c) (cdDot b d)
      rw [cdDot_conj a c, cdDot_neg_left, cdDot_neg_right, rNeg_neg]

theorem cdNormSq_conj {n : Nat} (x : CD R n) : cdNormSq (cdConj x) = cdNormSq x :=
  cdDot_conj x x

theorem cdNormSq_neg {n : Nat} (x : CD R n) : cdNormSq (cdNeg x) = cdNormSq x := by
  unfold cdNormSq; rw [cdDot_neg_left, cdDot_neg_right, rNeg_neg]

theorem cdNormSq_one : {n : Nat} → cdNormSq (cdOne : CD R n) = r1
  | 0     => rOne_mul r1
  | _ + 1 => by
      change rAdd (cdNormSq (cdOne : CD R _)) (cdNormSq (cdZero : CD R _)) = r1
      rw [cdNormSq_one, show cdNormSq (cdZero : CD R _) = r0 from cdDot_one_left.cdDot_zero_left cdZero, rAdd_zero]

/-- Universal conjugation anti-automorphism in `CD R n` for ALL `n : Nat`. -/
theorem cdConj_mul : {n : Nat} → (x y : CD R n) →
    cdConj (cdMul x y) = cdMul (cdConj y) (cdConj x)
  | 0,     x,      y      => rMul_comm x y
  | _ + 1, (a, b), (c, d) => by
      change (cdConj (cdSub (cdMul a c) (cdMul (cdConj d) b)),
              cdNeg (cdAdd (cdMul d a) (cdMul b (cdConj c)))) =
             (cdSub (cdMul (cdConj c) (cdConj a)) (cdMul (cdConj (cdNeg b)) (cdNeg d)),
              cdAdd (cdMul (cdNeg b) (cdConj c)) (cdMul (cdNeg d) (cdConj (cdConj a))))
      rw [cdConj_sub, cdConj_mul a c, cdConj_mul (cdConj d) b, cdConj_conj d,
          cdConj_neg b, cdMul_neg_left, cdMul_neg_right, cdNeg_neg,
          cdNeg_add, cdConj_conj a, cdMul_neg_left, cdMul_neg_left, cdAdd_comm]

/-- Universal real-part symmetry: `Re(x * y) = Re(y * x)` and `Re(x * ȳ) = ⟨x, y⟩`. -/
theorem cdRe_mul_conj : {n : Nat} → (x y : CD R n) →
    cdRe (cdMul x (cdConj y)) = cdDot x y
  | 0,     _,      _      => rfl
  | _ + 1, (a, b), (c, d) => by
      change cdRe (cdSub (cdMul a (cdConj c)) (cdMul (cdConj (cdNeg d)) b)) =
             rAdd (cdDot a c) (cdDot b d)
      unfold cdSub
      rw [cdRe_add, cdRe_neg, cdConj_neg d, cdMul_neg_left, cdRe_neg, rNeg_neg,
          cdRe_mul_conj a c]
      have hcomm : cdRe (cdMul (cdConj d) b) = cdDot b d := by
        have h1 := cdRe_conj (cdMul (cdConj d) b)
        rw [cdConj_mul, cdConj_conj d] at h1
        rw [← h1]
        have h2 := cdRe_mul_conj (cdConj b) (cdConj d)
        rw [cdConj_conj d, cdDot_conj] at h2
        exact h2
      rw [hcomm]

theorem cdRe_mul_comm {n : Nat} (x y : CD R n) : cdRe (cdMul x y) = cdRe (cdMul y x) := by
  have h1 := cdRe_mul_conj x (cdConj y)
  have h2 := cdRe_mul_conj y (cdConj x)
  rw [cdConj_conj] at h1 h2
  rw [h1, h2]
  have h3 := cdDot_conj x (cdConj y)
  rw [cdConj_conj] at h3
  rw [← h3, cdDot_comm]

/-- Universal norm product: `x * x̄ = ||x||^2 • 1` and `x̄ * x = ||x||^2 • 1` (ALL `n`). -/
theorem cdMul_conj_add_conj_mul : {n : Nat} → (x y : CD R n) →
    cdAdd (cdMul (cdConj x) y) (cdMul (cdConj y) x) =
      cdScale (rAdd (cdDot x y) (cdDot x y)) cdOne
  | 0,     x,      y      => by
      change rAdd (rMul x y) (rMul y x) = rMul (rAdd (rMul x y) (rMul x y)) r1
      rw [rMul_comm y x, rMul_one]
  | _ + 1, (a, b), (c, d) => by
      change (cdAdd (cdSub (cdMul (cdConj a) c) (cdMul (cdConj d) (cdNeg b)))
                    (cdSub (cdMul (cdConj c) a) (cdMul (cdConj b) (cdNeg d))),
              cdAdd (cdAdd (cdMul d (cdConj a)) (cdMul (cdNeg b) (cdConj c)))
                    (cdAdd (cdMul b (cdConj c)) (cdMul (cdNeg d) (cdConj a)))) =
             (cdScale (rAdd (rAdd (cdDot a c) (cdDot b d))
                            (rAdd (cdDot a c) (cdDot b d))) cdOne,
              cdScale (rAdd (rAdd (cdDot a c) (cdDot b d))
                            (rAdd (cdDot a c) (cdDot b d))) cdZero)
      -- Simplify left half
      have hL : cdAdd (cdSub (cdMul (cdConj a) c) (cdMul (cdConj d) (cdNeg b)))
                      (cdSub (cdMul (cdConj c) a) (cdMul (cdConj b) (cdNeg d))) =
                cdScale (rAdd (rAdd (cdDot a c) (cdDot b d))
                              (rAdd (cdDot a c) (cdDot b d))) cdOne := by
        unfold cdSub
        rw [cdMul_neg_right, cdMul_neg_right, cdNeg_neg, cdNeg_neg,
            cdAdd_four_swap, cdMul_conj_add_conj_mul a c,
            cdAdd_comm (cdMul (cdConj d) b) (cdMul (cdConj b) d),
            cdMul_conj_add_conj_mul b d, ← cdAdd_scale, rAdd_four_swap]
      -- Simplify right half
      have hR : cdAdd (cdAdd (cdMul d (cdConj a)) (cdMul (cdNeg b) (cdConj c)))
                      (cdAdd (cdMul b (cdConj c)) (cdMul (cdNeg d) (cdConj a))) =
                cdScale (rAdd (rAdd (cdDot a c) (cdDot b d))
                              (rAdd (cdDot a c) (cdDot b d))) cdZero := by
        rw [cdScale_zero_right, cdMul_neg_left, cdMul_neg_left,
            cdAdd_comm (cdMul b (cdConj c)) (cdNeg (cdMul d (cdConj a))),
            cdAdd_four_swap, cdAdd_right_neg, cdAdd_left_neg, cdZero_add]
      rw [hL, hR]

theorem cdMul_conj_self : {n : Nat} → (x : CD R n) →
    cdMul x (cdConj x) = cdScale (cdNormSq x) cdOne ∧
    cdMul (cdConj x) x = cdScale (cdNormSq x) cdOne
  | 0,     x      => by
      constructor <;> (change rMul x x = rMul (rMul x x) r1; rw [rMul_one])
  | _ + 1, (a, b) => by
      have ha := cdMul_conj_self a
      have hb := cdMul_conj_self b
      constructor
      · change (cdSub (cdMul a (cdConj a)) (cdMul (cdConj (cdNeg b)) b),
                cdAdd (cdMul (cdNeg b) a) (cdMul b (cdConj (cdConj a)))) =
               (cdScale (rAdd (cdNormSq a) (cdNormSq b)) cdOne,
                cdScale (rAdd (cdNormSq a) (cdNormSq b)) cdZero)
        unfold cdSub
        rw [cdConj_neg, cdMul_neg_left, cdNeg_neg, ha.1, hb.2, ← cdAdd_scale,
            cdConj_conj, cdMul_neg_left, cdAdd_left_neg, cdScale_zero_right]
      · change (cdSub (cdMul (cdConj a) a) (cdMul (cdConj b) (cdNeg b)),
                cdAdd (cdMul b (cdConj a)) (cdMul (cdNeg b) (cdConj a))) =
               (cdScale (rAdd (cdNormSq a) (cdNormSq b)) cdOne,
                cdScale (rAdd (cdNormSq a) (cdNormSq b)) cdZero)
        unfold cdSub
        rw [cdMul_neg_right, cdNeg_neg, ha.2, hb.2, ← cdAdd_scale,
            cdMul_neg_left, cdAdd_right_neg, cdScale_zero_right]

/-- **UNIVERSAL IMAGINARY ANTICOMMUTATION (ALL `n : Nat`):**
    For any purely imaginary `a` (`Re a = 0`) and ANY `y` in `CD R n`:
      `a * y + y * a = (2 Re y) • a - (2 ⟨a, y⟩) • 1`. -/
theorem cd_imag_anticomm : {n : Nat} → (a y : CD R n) → cdRe a = r0 →
    cdAdd (cdMul a y) (cdMul y a) =
      cdSub (cdScale (rAdd (cdRe y) (cdRe y)) a) (cdScale (rAdd (cdDot a y) (cdDot a y)) cdOne)
  | 0,     a,      y,      ha => by
      change rAdd (rMul a y) (rMul y a) =
             rSub (rMul (rAdd y y) a) (rMul (rAdd (rMul a y) (rMul a y)) r1)
      have h0 : a = r0 := ha
      rw [h0, rZero_mul, rMul_zero, rZero_add, rMul_zero, rZero_mul, rSub_zero]
  | _ + 1, (a1, a2), (y1, y2), ha => by
      have ha1 : cdRe a1 = r0 := ha
      have ih := cd_imag_anticomm a1 y1 ha1
      have hca1 : cdConj a1 = cdNeg a1 := cdConj_eq_neg_of_re_zero a1 ha1
      change (cdAdd (cdSub (cdMul a1 y1) (cdMul (cdConj y2) a2))
                    (cdSub (cdMul y1 a1) (cdMul (cdConj a2) y2)),
              cdAdd (cdAdd (cdMul y2 a1) (cdMul a2 (cdConj y1)))
                    (cdAdd (cdMul a2 y1) (cdMul y2 (cdConj a1)))) =
             (cdSub (cdScale (rAdd (cdRe y1) (cdRe y1)) a1)
                    (cdScale (rAdd (rAdd (cdDot a1 y1) (cdDot a2 y2))
                                   (rAdd (cdDot a1 y1) (cdDot a2 y2))) cdOne),
              cdSub (cdScale (rAdd (cdRe y1) (cdRe y1)) a2)
                    (cdScale (rAdd (rAdd (cdDot a1 y1) (cdDot a2 y2))
                                   (rAdd (cdDot a1 y1) (cdDot a2 y2))) cdZero))
      have hL : cdAdd (cdSub (cdMul a1 y1) (cdMul (cdConj y2) a2))
                      (cdSub (cdMul y1 a1) (cdMul (cdConj a2) y2)) =
                cdSub (cdScale (rAdd (cdRe y1) (cdRe y1)) a1)
                      (cdScale (rAdd (rAdd (cdDot a1 y1) (cdDot a2 y2))
                                     (rAdd (cdDot a1 y1) (cdDot a2 y2))) cdOne) := by
        unfold cdSub at ih ⊢
        rw [cdAdd_four_swap, ih, ← cdNeg_add,
            cdAdd_comm (cdMul (cdConj y2) a2) (cdMul (cdConj a2) y2),
            cdMul_conj_add_conj_mul a2 y2, cdAdd_assoc, ← cdNeg_add,
            ← cdAdd_scale, rAdd_four_swap]
      have hR : cdAdd (cdAdd (cdMul y2 a1) (cdMul a2 (cdConj y1)))
                      (cdAdd (cdMul a2 y1) (cdMul y2 (cdConj a1))) =
                cdSub (cdScale (rAdd (cdRe y1) (cdRe y1)) a2)
                      (cdScale (rAdd (rAdd (cdDot a1 y1) (cdDot a2 y2))
                                     (rAdd (cdDot a1 y1) (cdDot a2 y2))) cdZero) := by
        rw [cdScale_zero_right, cdSub_zero, hca1, cdMul_neg_right,
            cdAdd_comm (cdMul a2 y1) (cdNeg (cdMul y2 a1)),
            cdAdd_four_swap, cdAdd_right_neg, cdZero_add,
            cdAdd_comm (cdMul a2 (cdConj y1)) (cdMul a2 y1),
            ← cdMul_add_right, cdAdd_conj_eq_two_re y1,
            cdMul_scale_right, cdMul_one_right]
      rw [hL, hR]

theorem cd_imag_orth_anticomm {n : Nat} (u v : CD R n)
    (hu : cdRe u = r0) (hv : cdRe v = r0) (huv : cdDot u v = r0) :
    cdMul v u = cdNeg (cdMul u v) := by
  have h := cd_imag_anticomm u v hu
  simp only [hv, huv, rZero_add, cdScale_zero_left, cdSub_zero] at h
  have h1 := congrArg (cdAdd (cdNeg (cdMul u v))) h
  rw [← cdAdd_assoc, cdAdd_left_neg, cdZero_add, cdAdd_zero] at h1
  exact h1

theorem cd_imag_sq {n : Nat} (u : CD R n) (hu : cdRe u = r0) :
    cdMul u u = cdNeg (cdScale (cdNormSq u) cdOne) := by
  have h := (cdMul_conj_self u).1
  rw [cdConj_eq_neg_of_re_zero u hu, cdMul_neg_right] at h
  have h1 := congrArg cdNeg h
  rw [cdNeg_neg] at h1
  exact h1

/-- Complex (`CD R 1`) commutativity and associativity. -/
theorem cd1_comm (x y : CD R 1) : cdMul x y = cdMul y x := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  change (rSub (rMul a c) (rMul d b), rAdd (rMul d a) (rMul b c)) =
         (rSub (rMul c a) (rMul b d), rAdd (rMul b c) (rMul d a))
  rw [rMul_comm a c, rMul_comm d b, rAdd_comm]

theorem cd1_assoc (x y z : CD R 1) : cdMul (cdMul x y) z = cdMul x (cdMul y z) := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩; rcases z with ⟨e, f⟩
  change (rSub (rMul (rSub (rMul a c) (rMul d b)) e) (rMul f (rAdd (rMul d a) (rMul b c))),
          rAdd (rMul f (rSub (rMul a c) (rMul d b))) (rMul (rAdd (rMul d a) (rMul b c)) e)) =
         (rSub (rMul a (rSub (rMul c e) (rMul f d))) (rMul (rAdd (rMul f c) (rMul d e)) b),
          rAdd (rMul (rAdd (rMul f c) (rMul d e)) a) (rMul b (rSub (rMul c e) (rMul f d))))
  have hL : rSub (rMul (rSub (rMul a c) (rMul d b)) e) (rMul f (rAdd (rMul d a) (rMul b c))) =
            rSub (rMul a (rSub (rMul c e) (rMul f d))) (rMul (rAdd (rMul f c) (rMul d e)) b) := by
    unfold rSub
    rw [rRight_distrib, rNeg_mul, rLeft_distrib, rNeg_add,
        rLeft_distrib, rMul_neg, rRight_distrib, rNeg_add]
    have t1 : rMul (rMul d b) e = rMul (rMul d e) b := by
      rw [rMul_assoc, rMul_comm b e, ← rMul_assoc]
    have t2 : rMul f (rMul d a) = rMul a (rMul f d) := by
      rw [rMul_comm d a, ← rMul_assoc, rMul_comm f a, rMul_assoc]
    have t3 : rMul f (rMul b c) = rMul (rMul f c) b := by
      rw [rMul_comm b c, ← rMul_assoc]
    rw [rMul_assoc a c e, t1, t2, t3, rAdd_four_swap,
        rAdd_comm (rNeg (rMul (rMul d e) b)) (rNeg (rMul (rMul f c) b))]
  have hR : rAdd (rMul f (rSub (rMul a c) (rMul d b))) (rMul (rAdd (rMul d a) (rMul b c)) e) =
            rAdd (rMul (rAdd (rMul f c) (rMul d e)) a) (rMul b (rSub (rMul c e) (rMul f d))) := by
    unfold rSub
    rw [rLeft_distrib, rMul_neg, rRight_distrib, rRight_distrib, rLeft_distrib, rMul_neg]
    have s1 : rMul f (rMul a c) = rMul (rMul f c) a := by
      rw [rMul_comm a c, ← rMul_assoc]
    have s2 : rMul f (rMul d b) = rMul b (rMul f d) := by
      rw [rMul_comm d b, ← rMul_assoc, rMul_comm f b, rMul_assoc]
    have s3 : rMul (rMul d a) e = rMul (rMul d e) a := by
      rw [rMul_assoc, rMul_comm a e, ← rMul_assoc]
    have s4 : rMul (rMul b c) e = rMul b (rMul c e) := rMul_assoc b c e
    rw [s1, s2, s3, s4, rAdd_four_swap,
        rAdd_comm (rNeg (rMul b (rMul f d))) (rMul b (rMul c e))]
  exact Prod.ext hL hR

/-- Quaternion (`CD R 2`) associativity, proved cleanly from `cd1_comm` and `cd1_assoc`. -/
theorem cd2_assoc (x y z : CD R 2) : cdMul (cdMul x y) z = cdMul x (cdMul y z) := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩; rcases z with ⟨e, f⟩
  change (cdSub (cdMul (cdSub (cdMul a c) (cdMul (cdConj d) b)) e)
                (cdMul (cdConj f) (cdAdd (cdMul d a) (cdMul b (cdConj c)))),
          cdAdd (cdMul f (cdSub (cdMul a c) (cdMul (cdConj d) b)))
                (cdMul (cdAdd (cdMul d a) (cdMul b (cdConj c))) (cdConj e))) =
         (cdSub (cdMul a (cdSub (cdMul c e) (cdMul (cdConj f) d)))
                (cdMul (cdConj (cdAdd (cdMul f c) (cdMul d (cdConj e)))) b),
          cdAdd (cdMul (cdAdd (cdMul f c) (cdMul d (cdConj e))) a)
                (cdMul b (cdConj (cdSub (cdMul c e) (cdMul (cdConj f) d)))))
  have hL : cdSub (cdMul (cdSub (cdMul a c) (cdMul (cdConj d) b)) e)
                  (cdMul (cdConj f) (cdAdd (cdMul d a) (cdMul b (cdConj c)))) =
            cdSub (cdMul a (cdSub (cdMul c e) (cdMul (cdConj f) d)))
                  (cdMul (cdConj (cdAdd (cdMul f c) (cdMul d (cdConj e)))) b) := by
    unfold cdSub
    rw [cdMul_add_left, cdMul_neg_left, cdMul_add_right, cdNeg_add,
        cdMul_add_right, cdMul_neg_right, cdConj_add, cdConj_mul, cdConj_mul,
        cdConj_conj, cdMul_add_left, cdNeg_add,
        cd1_assoc a c e, cd1_assoc (cdConj d) b e,
        cd1_assoc (cdConj c) (cdConj f) b, cd1_assoc e (cdConj d) b]
    have t1 : cdMul (cdConj d) (cdMul b e) = cdMul e (cdMul (cdConj d) b) := by
      rw [cd1_comm b e, ← cd1_assoc, cd1_comm (cdConj d) e, cd1_assoc]
    have t2 : cdMul (cdConj f) (cdMul d a) = cdMul a (cdMul (cdConj f) d) := by
      rw [cd1_comm d a, ← cd1_assoc, cd1_comm (cdConj f) a, cd1_assoc]
    have t3 : cdMul (cdConj f) (cdMul b (cdConj c)) = cdMul (cdConj c) (cdMul (cdConj f) b) := by
      rw [cd1_comm b (cdConj c), ← cd1_assoc, cd1_comm (cdConj f) (cdConj c), cd1_assoc]
    rw [t1, t2, t3, cdAdd_four_swap,
        cdAdd_comm (cdNeg (cdMul e (cdMul (cdConj d) b)))
                   (cdNeg (cdMul (cdConj c) (cdMul (cdConj f) b)))]
  have hR : cdAdd (cdMul f (cdSub (cdMul a c) (cdMul (cdConj d) b)))
                  (cdMul (cdAdd (cdMul d a) (cdMul b (cdConj c))) (cdConj e)) =
            cdAdd (cdMul (cdAdd (cdMul f c) (cdMul d (cdConj e))) a)
                  (cdMul b (cdConj (cdSub (cdMul c e) (cdMul (cdConj f) d)))) := by
    unfold cdSub
    rw [cdMul_add_right, cdMul_neg_right, cdMul_add_left, cdMul_add_left,
        cdConj_add, cdConj_neg, cdConj_mul, cdConj_mul, cdConj_conj,
        cdMul_add_right, cdMul_neg_right,
        cd1_assoc d a (cdConj e), cd1_assoc b (cdConj c) (cdConj e),
        cd1_assoc f c a, cd1_assoc d (cdConj e) a]
    have t1 : cdMul f (cdMul a c) = cdMul f (cdMul c a) := by rw [cd1_comm a c]
    have t2 : cdMul d (cdMul a (cdConj e)) = cdMul d (cdMul (cdConj e) a) := by rw [cd1_comm a (cdConj e)]
    have t3 : cdMul f (cdMul (cdConj d) b) = cdMul b (cdMul (cdConj d) f) := by
      rw [cd1_comm (cdConj d) b, ← cd1_assoc, cd1_comm f b, cd1_assoc, cd1_comm f (cdConj d)]
    have t4 : cdMul b (cdMul (cdConj c) (cdConj e)) = cdMul b (cdMul (cdConj e) (cdConj c)) := by
      rw [cd1_comm (cdConj c) (cdConj e)]
    rw [t1, t2, t3, t4, cdAdd_four_swap,
        cdAdd_comm (cdNeg (cdMul b (cdMul (cdConj d) f))) (cdMul b (cdMul (cdConj e) (cdConj c)))]
  exact Prod.ext hL hR

/-- Centrality helper in `CD R 2`: scalar multiples of `cdOne` commute with everything. -/
theorem cd_mul_scale_one_comm {n : Nat} (s : R) (x : CD R n) :
    cdMul (cdScale s cdOne) x = cdMul x (cdScale s cdOne) := by
  rw [cdMul_scale_left, cdMul_one_left, cdMul_scale_right, cdMul_one_right]

/-- **Octonion Left Alternativity (`CD R 3` over ANY `CR R`):** `x * (x * y) = (x * x) * y`. -/
theorem cd3_left_alt (x y : CD R 3) : cdMul x (cdMul x y) = cdMul (cdMul x x) y := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  change (cdSub (cdMul a (cdSub (cdMul a c) (cdMul (cdConj d) b)))
                (cdMul (cdConj (cdAdd (cdMul d a) (cdMul b (cdConj c)))) b),
          cdAdd (cdMul (cdAdd (cdMul d a) (cdMul b (cdConj c))) a)
                (cdMul b (cdConj (cdSub (cdMul a c) (cdMul (cdConj d) b))))) =
         (cdSub (cdMul (cdSub (cdMul a a) (cdMul (cdConj b) b)) c)
                (cdMul (cdConj d) (cdAdd (cdMul b a) (cdMul b (cdConj a)))),
          cdAdd (cdMul d (cdSub (cdMul a a) (cdMul (cdConj b) b)))
                (cdMul (cdAdd (cdMul b a) (cdMul b (cdConj a))) (cdConj c)))
  have hnb : cdMul (cdConj b) b = cdScale (cdNormSq b) cdOne := (cdMul_conj_self b).2
  have hnb' : cdMul b (cdConj b) = cdScale (cdNormSq b) cdOne := (cdMul_conj_self b).1
  have hta : cdAdd a (cdConj a) = cdScale (rAdd (cdRe a) (cdRe a)) cdOne := cdAdd_conj_eq_two_re a
  have hL : cdSub (cdMul a (cdSub (cdMul a c) (cdMul (cdConj d) b)))
                  (cdMul (cdConj (cdAdd (cdMul d a) (cdMul b (cdConj c)))) b) =
            cdSub (cdMul (cdSub (cdMul a a) (cdMul (cdConj b) b)) c)
                  (cdMul (cdConj d) (cdAdd (cdMul b a) (cdMul b (cdConj a)))) := by
    unfold cdSub
    rw [cdMul_add_right, cdMul_neg_right, cdConj_add, cdConj_mul, cdConj_mul, cdConj_conj,
        cdMul_add_left, cdNeg_add,
        cdMul_add_left, cdMul_neg_left, ← cdMul_add_right b a (cdConj a), hta,
        cdMul_scale_right, cdMul_one_right, cdMul_scale_right,
        hnb, cdMul_scale_left, cdMul_one_left,
        ← cd2_assoc a a c, ← cd2_assoc a (cdConj d) b,
        cd2_assoc c (cdConj b) b, hnb, cdMul_scale_right, cdMul_one_right]
    rw [cdAdd_assoc, ← cdAdd_assoc (cdNeg (cdMul (cdMul a (cdConj d)) b)),
        ← cdNeg_add, ← cdMul_add_left (cdMul a (cdConj d)) (cdMul (cdConj a) (cdConj d)) b,
        ← cdMul_add_left a (cdConj a) (cdConj d), hta, cdMul_scale_left, cdMul_one_left,
        cdMul_scale_left, cdAdd_comm (cdNeg (cdScale (rAdd (cdRe a) (cdRe a)) (cdMul (cdConj d) b))),
        ← cdAdd_assoc]
  have hR : cdAdd (cdMul (cdAdd (cdMul d a) (cdMul b (cdConj c))) a)
                  (cdMul b (cdConj (cdSub (cdMul a c) (cdMul (cdConj d) b)))) =
            cdAdd (cdMul d (cdSub (cdMul a a) (cdMul (cdConj b) b)))
                  (cdMul (cdAdd (cdMul b a) (cdMul b (cdConj a))) (cdConj c)) := by
    unfold cdSub
    rw [cdMul_add_left, cdConj_add, cdConj_neg, cdConj_mul, cdConj_mul, cdConj_conj,
        cdMul_add_right, cdMul_neg_right,
        cdMul_add_right, cdMul_neg_right, ← cdMul_add_right b a (cdConj a), hta,
        cdMul_scale_right, cdMul_one_right, cdMul_scale_left,
        cd2_assoc d a a, ← cd2_assoc b (cdConj c) (cdConj a),
        ← cd2_assoc b (cdConj b) d, hnb', cdMul_scale_left, cdMul_one_left,
        hnb, cdMul_scale_right, cdMul_one_right]
    rw [cdAdd_assoc, ← cdAdd_assoc (cdMul (cdMul b (cdConj c)) a),
        ← cdMul_add_right (cdMul b (cdConj c)) a (cdConj a), hta,
        cdMul_scale_right, cdMul_one_right,
        cdAdd_comm (cdScale (rAdd (cdRe a) (cdRe a)) (cdMul b (cdConj c)))
                   (cdNeg (cdScale (cdNormSq b) d)),
        ← cdAdd_assoc]
  exact Prod.ext hL hR

/-- **Octonion Right Alternativity (`CD R 3` over ANY `CR R`):** `(x * y) * y = x * (y * y)`. -/
theorem cd3_right_alt (x y : CD R 3) : cdMul (cdMul x y) y = cdMul x (cdMul y y) := by
  have h := cd3_left_alt (cdConj y) (cdConj x)
  have h2 := congrArg cdConj h
  rw [cdConj_mul, cdConj_mul, cdConj_mul, cdConj_mul, cdConj_conj, cdConj_conj] at h2
  exact h2

/-- Octonion associator `[a, b, c] = (a b) c - a (b c)`. -/
def cdAssoc {n : Nat} (a b c : CD R n) : CD R n :=
  cdSub (cdMul (cdMul a b) c) (cdMul a (cdMul b c))

theorem cd3_assoc_self_left (a b : CD R 3) : cdAssoc a a b = cdZero := by
  unfold cdAssoc; rw [← cd3_left_alt, cdSub_self]

theorem cd3_assoc_self_right (a b : CD R 3) : cdAssoc a b b = cdZero := by
  unfold cdAssoc; rw [cd3_right_alt, cdSub_self]

theorem cd3_assoc_add_mid (a b c d : CD R 3) :
    cdAssoc a (cdAdd b c) d = cdAdd (cdAssoc a b d) (cdAssoc a c d) := by
  unfold cdAssoc cdSub
  rw [cdMul_add_right a b c, cdMul_add_left, cdMul_add_left b c d, cdMul_add_right,
      cdNeg_add, cdAdd_four_swap]

theorem cd3_assoc_add_right (a b c d : CD R 3) :
    cdAssoc a b (cdAdd c d) = cdAdd (cdAssoc a b c) (cdAssoc a b d) := by
  unfold cdAssoc cdSub
  rw [cdMul_add_right, cdMul_add_right b c d, cdMul_add_right, cdNeg_add, cdAdd_four_swap]

theorem cd3_assoc_neg_right (a b c : CD R 3) :
    cdAssoc a b (cdNeg c) = cdNeg (cdAssoc a b c) := by
  unfold cdAssoc cdSub
  rw [cdMul_neg_right, cdMul_neg_right b c, cdMul_neg_right, cdNeg_add]

theorem cd3_assoc_scale_mid (s : R) (a b c : CD R 3) :
    cdAssoc a (cdScale s b) c = cdScale s (cdAssoc a b c) := by
  unfold cdAssoc
  rw [cdMul_scale_right, cdMul_scale_left, cdMul_scale_left, cdMul_scale_right, cdScale_sub]

theorem cd3_assoc_one_mid (a c : CD R 3) : cdAssoc a cdOne c = cdZero := by
  unfold cdAssoc; rw [cdMul_one_right, cdMul_one_left, cdSub_self]

theorem cd3_assoc_swap23 (a b c : CD R 3) : cdAssoc a b c = cdNeg (cdAssoc a c b) := by
  have h := cd3_assoc_self_right a (cdAdd b c)
  rw [cd3_assoc_add_mid, cd3_assoc_add_right, cd3_assoc_add_right,
      cd3_assoc_self_right, cd3_assoc_self_right, cdZero_add, cdAdd_zero] at h
  have h1 := congrArg (cdAdd (cdNeg (cdAssoc a c b))) h
  rw [cdAdd_comm (cdAssoc a b c) (cdAssoc a c b), ← cdAdd_assoc, cdAdd_left_neg,
      cdZero_add, cdAdd_zero] at h1
  exact h1

/-- Universal Teichmüller 4-element associator identity (holds in EVERY `CD R n`). -/
theorem cd_teichmuller {n : Nat} (w x y z : CD R n) :
    cdAdd (cdSub (cdAssoc (cdMul w x) y z) (cdAssoc w (cdMul x y) z)) (cdAssoc w x (cdMul y z)) =
      cdAdd (cdMul w (cdAssoc x y z)) (cdMul (cdAssoc w x y) z) := by
  unfold cdAssoc cdSub
  rw [cdMul_add_right, cdMul_neg_right, cdMul_add_left, cdMul_neg_left, cdNeg_add, cdNeg_neg]
  exact cdAdd_teich_regroup _ _ _ _ _

/-- **6-Line Conceptual Proof of Orthogonal Imaginary Right-Moufang in `CD R 3`:**
    For orthogonal purely imaginary octonions `u, v` and ANY `x : CD R 3`:
      `((x * v) * u) * v = ||v||^2 • (x * u)`. -/
theorem cd3_orth_imag_moufang (u v x : CD R 3)
    (hu : cdRe u = r0) (hv : cdRe v = r0) (huv : cdDot u v = r0) :
    cdMul (cdMul (cdMul x v) u) v = cdScale (cdNormSq v) (cdMul x u) := by
  have ht := cd_teichmuller x v v u
  rw [cd3_assoc_self_left v u, cd3_assoc_self_right x v,
      cdMul_zero_right, cdMul_zero_left, cdZero_add] at ht
  have hv2 : cdMul v v = cdScale (rNeg (cdNormSq v)) cdOne := by
    rw [cd_imag_sq v hv, cdScale_neg_left]
  have hmid0 : cdAssoc x (cdMul v v) u = cdZero := by
    rw [hv2, cd3_assoc_scale_mid, cd3_assoc_one_mid, cdScale_zero_right]
  rw [hmid0, cdSub_zero] at ht
  have hvu : cdMul v u = cdNeg (cdMul u v) := cd_imag_orth_anticomm u v hu hv huv
  have hsum0 : cdAdd (cdAssoc (cdMul x v) u v) (cdAssoc x v (cdMul u v)) = cdZero := by
    have h1 := cd3_assoc_swap23 (cdMul x v) v u
    rw [h1, hvu, cd3_assoc_neg_right, ← cdNeg_add] at ht
    have h2 := congrArg cdNeg ht
    rw [cdNeg_neg, cdNeg_zero] at h2
    exact h2
  unfold cdAssoc cdSub at hsum0
  rw [cdAdd_assoc, ← cdAdd_assoc (cdNeg (cdMul (cdMul x v) (cdMul u v))),
      cdAdd_left_neg, cdZero_add] at hsum0
  have heq : cdMul (cdMul (cdMul x v) u) v = cdMul x (cdMul v (cdMul u v)) := by
    have h3 := congrArg (fun t => cdAdd t (cdMul x (cdMul v (cdMul u v)))) hsum0
    rw [cdAdd_assoc, cdAdd_left_neg, cdAdd_zero, cdZero_add] at h3
    exact h3
  rw [heq]
  have huv_neg : cdMul u v = cdNeg (cdMul v u) := by
    have h4 := congrArg cdNeg hvu
    rw [cdNeg_neg] at h4
    exact h4.symm
  rw [huv_neg, cdMul_neg_right, cd3_left_alt, cd_imag_sq v hv,
      cdMul_neg_left, cdNeg_neg, cdMul_scale_left, cdMul_one_left, cdMul_scale_right]

/-- Exact octonion dot adjointness: `⟨x * v, u⟩ = ⟨x, u * v̄⟩` (proved from `cdRe_mul_conj` & `cd3_assoc_re_zero`). -/
theorem cd3_re_assoc_zero (a b c : CD R 3) : cdRe (cdAssoc a b c) = r0 := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; rcases c with ⟨c1, c2⟩
  unfold cdAssoc cdSub
  rw [cdRe_add, cdRe_neg]
  change rAdd (cdRe (cdSub (cdMul (cdSub (cdMul a1 b1) (cdMul (cdConj b2) a2)) c1)
                           (cdMul (cdConj c2) (cdAdd (cdMul b2 a1) (cdMul a2 (cdConj b1))))))
              (rNeg (cdRe (cdSub (cdMul a1 (cdSub (cdMul b1 c1) (cdMul (cdConj c2) b2)))
                                 (cdMul (cdConj (cdAdd (cdMul c2 b1) (cdMul b2 (cdConj c1)))) a2)))) = r0
  unfold cdSub
  rw [cdMul_add_left, cdMul_neg_left, cdMul_add_right, cdMul_add_right, cdMul_neg_right,
      cdConj_add, cdConj_mul, cdConj_mul, cdConj_conj, cdMul_add_left]
  simp only [cdRe_add, cdRe_neg]
  rw [cd2_assoc a1 b1 c1, cd2_assoc (cdConj b2) a2 c1,
      cd2_assoc (cdConj b1) (cdConj c2) a2, cd2_assoc c1 (cdConj b2) a2]
  have r_t1 : cdRe (cdMul (cdConj b2) (cdMul a2 c1)) = cdRe (cdMul c1 (cdMul (cdConj b2) a2)) := by
    rw [cdRe_mul_comm c1, cd2_assoc]
  have r_t2 : cdRe (cdMul (cdConj c2) (cdMul b2 a1)) = cdRe (cdMul a1 (cdMul (cdConj c2) b2)) := by
    rw [cdRe_mul_comm a1, cd2_assoc]
  have r_t3 : cdRe (cdMul (cdConj c2) (cdMul a2 (cdConj b1))) =
              cdRe (cdMul (cdConj b1) (cdMul (cdConj c2) a2)) := by
    rw [cdRe_mul_comm (cdConj b1), cd2_assoc]
  rw [r_t1, r_t2, r_t3]
  exact rAdd_cancel_xyzw _ _ _ _

theorem cd3_dot_mul_right (a b c : CD R 3) :
    cdDot a (cdMul b c) = cdDot (cdMul a (cdConj c)) b := by
  rw [← cdRe_mul_conj a (cdMul b c), ← cdRe_mul_conj (cdMul a (cdConj c)) b,
      cdConj_mul b c]
  have h := cd3_re_assoc_zero a (cdConj c) (cdConj b)
  unfold cdAssoc cdSub at h
  rw [cdRe_add, cdRe_neg] at h
  exact (rEq_of_sub_eq_zero h).symm

theorem cd3_dot_mul_left (a b c : CD R 3) :
    cdDot a (cdMul b c) = cdDot (cdMul (cdConj b) a) c := by
  rw [← cdRe_mul_conj a (cdMul b c), ← cdRe_mul_conj (cdMul (cdConj b) a) c,
      cdConj_mul b c, cdRe_mul_comm a, cdRe_mul_comm (cdMul (cdConj b) a)]
  have h := cd3_re_assoc_zero (cdConj c) (cdConj b) a
  unfold cdAssoc cdSub at h
  rw [cdRe_add, cdRe_neg] at h
  exact rEq_of_sub_eq_zero h

/-- Octonion reflection operator across `H_{u,v} = span{1, u, v, uv}`: `T_{u,v}(x) = -u((u(xv))v)`. -/
def octRefl (u v x : CD R 3) : CD R 3 :=
  cdNeg (cdMul u (cdMul (cdMul u (cdMul x v)) v))

/-- Closed-form orthogonal-projection subtraction term `S_{u,v}(x)` for `T_{u,v}`. -/
def octProjDouble (u v x : CD R 3) : CD R 3 :=
  cdScale r2
    (cdAdd (cdAdd (cdScale (rMul (cdNormSq u) (cdNormSq v)) (cdScale (cdRe x) cdOne))
                  (cdScale (rMul (cdNormSq v) (cdDot x u)) u))
           (cdAdd (cdScale (rMul (cdNormSq u) (cdDot x v)) v)
                  (cdScale (cdDot x (cdMul u v)) (cdMul u v))))

/-- **EXACT CLOSED-FORM OCTONION REFLECTION THEOREM (ANY `CR R`):**
    For all orthogonal purely imaginary octonions `u, v` and any `x : CD R 3`:
      `T_{u,v}(x) = (||u||^2 ||v||^2) • x - S_{u,v}(x)`. -/
theorem octRefl_eq_sub_proj (u v x : CD R 3)
    (hu : cdRe u = r0) (hv : cdRe v = r0) (huv : cdDot u v = r0) :
    octRefl u v x = cdSub (cdScale (rMul (cdNormSq u) (cdNormSq v)) x) (octProjDouble u v x) := by
  have hcv : cdConj v = cdNeg v := cdConj_eq_neg_of_re_zero v hv
  have hcu : cdConj u = cdNeg u := cdConj_eq_neg_of_re_zero u hu
  -- Step 1: u * (x * v) = -(x * v) * u - 2<x, v> u + 2<x, u*v> 1
  have hre_xv : cdRe (cdMul x v) = rNeg (cdDot x v) := by
    have h1 := cdRe_mul_conj x (cdNeg v)
    rw [cdConj_neg, hcv, cdNeg_neg, cdDot_neg_right] at h1
    exact h1
  have hdot_u_xv : cdDot u (cdMul x v) = rNeg (cdDot x (cdMul u v)) := by
    rw [cd3_dot_mul_right, hcv, cdMul_neg_right, cdDot_neg_left, cdDot_comm]
  have h1 : cdMul u (cdMul x v) =
      cdSub (cdSub (cdNeg (cdMul (cdMul x v) u))
                   (cdScale (rMul r2 (cdDot x v)) u))
            (cdScale (rNeg (rMul r2 (cdDot x (cdMul u v)))) cdOne) := by
    have ha := cd_imag_anticomm u (cdMul x v) hu
    rw [hre_xv, hdot_u_xv] at ha
    have h2r : ∀ t : R, rAdd (rNeg t) (rNeg t) = rNeg (rMul r2 t) := fun t => by
      rw [← rNeg_add, rTwo_mul]
    rw [h2r, h2r] at ha
    -- ha : u*(xv) + (xv)*u = (-2<x,v>)•u - (-2<x,uv>)•1
    have hs := congrArg (fun z => cdSub z (cdMul (cdMul x v) u)) ha
    rw [cdAdd_sub_cancel] at hs
    rw [hs]
    unfold cdSub
    rw [cdAdd_assoc, cdAdd_comm (cdNeg (cdScale (rNeg (rMul r2 (cdDot x (cdMul u v)))) cdOne)),
        ← cdAdd_assoc, cdAdd_comm (cdScale (rNeg (rMul r2 (cdDot x v))) u),
        cdScale_neg_left]
  -- Step 2: multiply right by v and apply `cd3_orth_imag_moufang`
  have h2 : cdMul (cdMul u (cdMul x v)) v =
      cdSub (cdSub (cdNeg (cdScale (cdNormSq v) (cdMul x u)))
                   (cdScale (rMul r2 (cdDot x v)) (cdMul u v)))
            (cdNeg (cdScale (rMul r2 (cdDot x (cdMul u v))) v)) := by
    rw [h1, cdMul_sub_left, cdMul_sub_left, cdMul_neg_left,
        cd3_orth_imag_moufang u v x hu hv huv,
        cdMul_scale_left, cdMul_scale_left, cdMul_one_left, cdScale_neg_left]
  -- Step 3: multiply left by -u
  unfold octRefl
  rw [h2, cdMul_sub_right, cdMul_sub_right, cdMul_neg_right, cdMul_neg_right,
      cdMul_scale_right, cdMul_scale_right, cdMul_scale_right,
      cd3_left_alt u v, cd_imag_sq u hu, cdMul_neg_left, cdMul_scale_left, cdMul_one_left]
  -- Step 4: simplify u*(x*u) using `cd_imag_anticomm`
  have huxu : cdMul u (cdMul x u) =
      cdSub (cdScale (cdNormSq u) x)
            (cdAdd (cdScale (rMul r2 (rMul (cdNormSq u) (cdRe x))) cdOne)
                   (cdScale (rMul r2 (cdDot x u)) u)) := by
    have ha := cd_imag_anticomm u x hu
    have hs := congrArg (fun z => cdSub z (cdMul u x)) ha
    rw [cdAdd_comm (cdMul u x) (cdMul x u), cdAdd_sub_cancel] at hs
    have hmul := congrArg (cdMul u) hs
    rw [cdMul_sub_right, cdMul_sub_right, cdMul_scale_right, cdMul_scale_right,
        cdMul_one_right, cd3_left_alt, cd_imag_sq u hu,
        cdMul_neg_left, cdMul_scale_left, cdMul_one_left,
        cdScale_neg_right, cdScale_mul, cdDot_comm u x,
        ← rTwo_mul (cdRe x), ← rTwo_mul (cdDot x u)] at hmul
    rw [hmul]
    unfold cdSub
    rw [cdNeg_neg, cdNeg_add, cdAdd_comm _ (cdScale (cdNormSq u) x),
        rMul_assoc r2 (cdRe x) (cdNormSq u), rMul_comm (cdRe x) (cdNormSq u)]
  rw [huxu]
  -- Expand both sides into the exact 5 summands
  unfold octProjDouble cdSub
  simp only [cdNeg_add, cdNeg_neg, cdScale_add, cdScale_neg_right, cdScale_mul]
  rw [rMul_comm (cdNormSq v) (cdNormSq u)]
  have s1 : rMul (cdNormSq v) (rMul r2 (rMul (cdNormSq u) (cdRe x))) =
            rMul r2 (rMul (rMul (cdNormSq u) (cdNormSq v)) (cdRe x)) := by
    rw [rMul_left_comm (cdNormSq v) r2, rMul_left_comm (cdNormSq v) (cdNormSq u), rMul_assoc]
  have s2 : rMul (cdNormSq v) (rMul r2 (cdDot x u)) =
            rMul r2 (rMul (cdNormSq v) (cdDot x u)) := rMul_left_comm _ _ _
  have s3 : rMul (rMul r2 (cdDot x v)) (cdNormSq u) =
            rMul r2 (rMul (cdNormSq u) (cdDot x v)) := by
    rw [rMul_assoc, rMul_comm (cdDot x v) (cdNormSq u)]
  rw [s1, s2, s3]
  exact cdAdd_5regroup _ _ _ _ _

/-- Symmetry of octonion reflection: `T_{v,u}(x) = T_{u,v}(x)` for orthogonal `u, v ∈ Im(O)`. -/
theorem octRefl_symm (u v x : CD R 3)
    (hu : cdRe u = r0) (hv : cdRe v = r0) (huv : cdDot u v = r0) :
    octRefl v u x = octRefl u v x := by
  have hvu : cdDot v u = r0 := by rw [cdDot_comm, huv]
  rw [octRefl_eq_sub_proj v u x hv hu hvu, octRefl_eq_sub_proj u v x hu hv huv]
  unfold octProjDouble
  have hmul : cdMul v u = cdNeg (cdMul u v) := cd_imag_orth_anticomm u v hu hv huv
  rw [rMul_comm (cdNormSq v) (cdNormSq u), hmul, cdDot_neg_right,
      cdScale_neg_left, cdScale_neg_right, cdNeg_neg,
      cdAdd_four_swap, cdAdd_comm (cdScale (rMul (cdNormSq u) (cdDot x v)) v)]

/-- Helper orthogonality of `{1, u, v, uv}` inside `CD R 3`. -/
theorem oct_uv_re_zero (u v : CD R 3) (hv : cdRe v = r0) (huv : cdDot u v = r0) :
    cdRe (cdMul u v) = r0 := by
  have h := cdRe_mul_conj u (cdNeg v)
  rw [cdConj_neg, cdConj_eq_neg_of_re_zero v hv, cdNeg_neg, cdDot_neg_right, huv, rNeg_zero] at h
  exact h

theorem oct_uv_dot_u (u v : CD R 3) (hu : cdRe u = r0) (hv : cdRe v = r0) :
    cdDot u (cdMul u v) = r0 := by
  rw [cd3_dot_mul_left, cdConj_eq_neg_of_re_zero u hu, cdMul_neg_left,
      cd_imag_sq u hu, cdNeg_neg, cdDot_scale_left, cdDot_one_left, hv, rMul_zero]

theorem oct_uv_dot_v (u v : CD R 3) (hu : cdRe u = r0) (hv : cdRe v = r0) :
    cdDot v (cdMul u v) = r0 := by
  rw [cd3_dot_mul_right, cdConj_eq_neg_of_re_zero v hv, cdMul_neg_right,
      cd_imag_sq v hv, cdNeg_neg, cdDot_scale_left, cdDot_one_left, hu, rMul_zero]

theorem oct_uv_normSq (u v : CD R 3) (hu : cdRe u = r0) :
    cdNormSq (cdMul u v) = rMul (cdNormSq u) (cdNormSq v) := by
  unfold cdNormSq
  rw [cd3_dot_mul_left, cdConj_eq_neg_of_re_zero u hu, cdMul_neg_left,
      cd3_left_alt, cd_imag_sq u hu, cdMul_neg_left, cdNeg_neg, cdMul_scale_left, cdMul_one_left,
      cdDot_scale_left]
  rfl

theorem cdDot_conj_conj : {n : Nat} → (x y : CD R n) →
    cdDot (cdConj x) (cdConj y) = cdDot x y
  | 0,     _,      _      => rfl
  | _ + 1, (a, b), (c, d) => by
      change rAdd (cdDot (cdConj a) (cdConj c)) (cdDot (cdNeg b) (cdNeg d)) =
             rAdd (cdDot a c) (cdDot b d)
      rw [cdDot_conj_conj a c, cdDot_neg_left, cdDot_neg_right, rNeg_neg]

/-- Conjugation equivariance of octonion reflection: `conj (T_{u,v}(conj x)) = T_{u,v}(x)`. -/
theorem octRefl_conj_equiv (u v x : CD R 3)
    (hu : cdRe u = r0) (hv : cdRe v = r0) (huv : cdDot u v = r0) :
    cdConj (octRefl u v (cdConj x)) = octRefl u v x := by
  have hcu : cdConj u = cdNeg u := cdConj_eq_neg_of_re_zero u hu
  have hcv : cdConj v = cdNeg v := cdConj_eq_neg_of_re_zero v hv
  have huv_re : cdRe (cdMul u v) = r0 := oct_uv_re_zero u v hv huv
  have hcuv : cdConj (cdMul u v) = cdNeg (cdMul u v) := cdConj_eq_neg_of_re_zero _ huv_re
  have hdot_c : ∀ a : CD R 3, cdDot (cdConj x) a = cdDot x (cdConj a) := fun a => by
    have h1 := cdDot_conj_conj x (cdConj a)
    rw [cdConj_conj] at h1
    exact h1
  rw [octRefl_eq_sub_proj u v (cdConj x) hu hv huv, octRefl_eq_sub_proj u v x hu hv huv]
  unfold octProjDouble
  rw [cdConj_sub, cdConj_scale, cdConj_conj,
      cdConj_scale, cdConj_add, cdConj_add, cdConj_add,
      cdConj_scale, cdConj_scale, cdConj_scale, cdConj_scale, cdConj_scale,
      cdConj_one, cdRe_conj, hdot_c u, hdot_c v, hdot_c (cdMul u v),
      hcu, hcv, hcuv,
      cdDot_neg_right, cdDot_neg_right, cdDot_neg_right,
      rMul_neg, rMul_neg,
      cdScale_neg_left, cdScale_neg_right, cdNeg_neg,
      cdScale_neg_left, cdScale_neg_right, cdNeg_neg,
      cdScale_neg_left, cdScale_neg_right, cdNeg_neg]

/-- Idempotence of the doubled projection `S_{u,v}(S_{u,v}(x)) = 2 (||u||^2 ||v||^2) • S_{u,v}(x)`. -/
theorem octProjDouble_idem (u v x : CD R 3)
    (hu : cdRe u = r0) (hv : cdRe v = r0) (huv : cdDot u v = r0) :
    octProjDouble u v (octProjDouble u v x) =
      cdScale (rMul r2 (rMul (cdNormSq u) (cdNormSq v))) (octProjDouble u v x) := by
  have huv_re : cdRe (cdMul u v) = r0 := oct_uv_re_zero u v hv huv
  have hvu_dot : cdDot v u = r0 := by rw [cdDot_comm, huv]
  have hdu : cdDot u (cdMul u v) = r0 := oct_uv_dot_u u v hu hv
  have hdv : cdDot v (cdMul u v) = r0 := oct_uv_dot_v u v hu hv
  have hdu' : cdDot (cdMul u v) u = r0 := by rw [cdDot_comm, hdu]
  have hdv' : cdDot (cdMul u v) v = r0 := by rw [cdDot_comm, hdv]
  have hnuv : cdNormSq (cdMul u v) = rMul (cdNormSq u) (cdNormSq v) := oct_uv_normSq u v hu
  have hlin_add : ∀ y z, octProjDouble u v (cdAdd y z) =
      cdAdd (octProjDouble u v y) (octProjDouble u v z) := by
    intro y z; unfold octProjDouble
    simp only [cdRe_add, cdDot_add_left, rLeft_distrib, cdAdd_scale, cdScale_add]
    exact cdAdd_4pair _ _ _ _ _ _ _ _
  have hlin_sc : ∀ s y, octProjDouble u v (cdScale s y) = cdScale s (octProjDouble u v y) := by
    intro s y; unfold octProjDouble
    simp only [cdRe_scale, cdDot_scale_left, cdScale_add, cdScale_mul]
    have hm : ∀ a b : R, rMul a (rMul s b) = rMul s (rMul a b) := fun a b => rMul_left_comm a s b
    simp only [hm]
  have heig : ∀ w : CD R 3,
      (w = cdOne ∨ w = u ∨ w = v ∨ w = cdMul u v) →
      octProjDouble u v w = cdScale (rMul r2 (rMul (cdNormSq u) (cdNormSq v))) w := by
    intro w hw
    rcases hw with rfl | rfl | rfl | rfl
    · unfold octProjDouble
      rw [cdRe_one, cdDot_one_left, cdDot_one_left, cdDot_one_left, hu, hv, huv_re,
          rMul_zero, rMul_zero, cdScale_zero_left, cdScale_zero_left, cdScale_zero_left,
          cdAdd_zero, cdAdd_zero, cdAdd_zero, cdScale_one, cdScale_mul]
    · unfold octProjDouble
      rw [hu, huv, hdu, cdScale_zero_left, cdScale_zero_right, rMul_zero,
          cdScale_zero_left, cdScale_zero_left, cdZero_add, cdAdd_zero, cdAdd_zero,
          cdScale_mul, rMul_comm (cdNormSq v)]
      rfl
    · unfold octProjDouble
      rw [hv, hvu_dot, hdv, cdScale_zero_left, cdScale_zero_right, rMul_zero,
          cdScale_zero_left, cdScale_zero_left, cdZero_add, cdAdd_zero, cdZero_add,
          cdScale_mul]
      rfl
    · unfold octProjDouble
      rw [huv_re, hdu', hdv', cdScale_zero_left, cdScale_zero_right, rMul_zero, rMul_zero,
          cdScale_zero_left, cdScale_zero_left, cdZero_add, cdZero_add, cdZero_add,
          show cdDot (cdMul u v) (cdMul u v) = cdNormSq (cdMul u v) from rfl, hnuv, cdScale_mul]
  -- Apply linearity to the 4 basis summands of `octProjDouble u v x`
  conv => lhs; arg 3; unfold octProjDouble
  rw [hlin_sc, hlin_add, hlin_add, hlin_add,
      hlin_sc, hlin_sc, hlin_sc, hlin_sc, hlin_sc,
      heig cdOne (Or.inl rfl), heig u (Or.inr (Or.inl rfl)),
      heig v (Or.inr (Or.inr (Or.inl rfl))), heig (cdMul u v) (Or.inr (Or.inr (Or.inr rfl)))]
  have hsc : ∀ (a : R) (y : CD R 3),
      cdScale a (cdScale (rMul r2 (rMul (cdNormSq u) (cdNormSq v))) y) =
      cdScale (rMul r2 (rMul (cdNormSq u) (cdNormSq v))) (cdScale a y) := fun a y => by
    rw [cdScale_mul, rMul_comm a, ← cdScale_mul]
  simp only [hsc]
  rw [← cdScale_add, ← cdScale_add, ← cdScale_add, hsc]
  rfl

/-- **INVOLUTION OF OCTONION REFLECTION (ANY `CR R`):**
    `T_{u,v}(T_{u,v}(x)) = (||u||^2 ||v||^2)^2 • x`. -/
theorem octRefl_involutive (u v x : CD R 3)
    (hu : cdRe u = r0) (hv : cdRe v = r0) (huv : cdDot u v = r0) :
    octRefl u v (octRefl u v x) =
      cdScale (rMul (rMul (cdNormSq u) (cdNormSq v)) (rMul (cdNormSq u) (cdNormSq v))) x := by
  have hlin_sub : ∀ y z, octProjDouble u v (cdSub y z) =
      cdSub (octProjDouble u v y) (octProjDouble u v z) := by
    intro y z; unfold octProjDouble cdSub
    simp only [cdRe_add, cdRe_neg, cdDot_add_left, cdDot_neg_left,
               rLeft_distrib, rMul_neg, cdAdd_scale, cdScale_neg_left,
               cdScale_add, cdScale_neg_right, cdNeg_add]
    exact cdAdd_4pair _ _ _ _ _ _ _ _
  have hlin_sc : ∀ s y, octProjDouble u v (cdScale s y) = cdScale s (octProjDouble u v y) := by
    intro s y; unfold octProjDouble
    simp only [cdRe_scale, cdDot_scale_left, cdScale_add, cdScale_mul]
    have hm : ∀ a b : R, rMul a (rMul s b) = rMul s (rMul a b) := fun a b => rMul_left_comm a s b
    simp only [hm]
  rw [octRefl_eq_sub_proj u v _ hu hv huv, octRefl_eq_sub_proj u v x hu hv huv]
  rw [cdScale_sub, cdScale_mul, hlin_sub, hlin_sc,
      octProjDouble_idem u v x hu hv huv]
  have h2r : cdScale (rMul r2 (rMul (cdNormSq u) (cdNormSq v))) (octProjDouble u v x) =
      cdAdd (cdScale (rMul (cdNormSq u) (cdNormSq v)) (octProjDouble u v x))
            (cdScale (rMul (cdNormSq u) (cdNormSq v)) (octProjDouble u v x)) := by
    rw [rTwo_mul, cdAdd_scale]
  rw [h2r]
  exact cdSub_refl_cancel _ _

/-! ### 16D Sedenion Operators `L_U`, `L_V`, `M = L_U ∘ L_V` (`CD R 4`) -/

def cdLeftHalf {n : Nat} (u : CD R n) (X : CD R (n + 1)) : CD R (n + 1) :=
  cdMul (u, cdZero) X

def cdRightHalf {n : Nat} (v : CD R n) (X : CD R (n + 1)) : CD R (n + 1) :=
  cdMul (cdZero, v) X

def cdCycleOp {n : Nat} (u v : CD R n) (X : CD R (n + 1)) : CD R (n + 1) :=
  cdLeftHalf u (cdRightHalf v X)

theorem cdLeftHalf_pair {n : Nat} (u p q : CD R n) :
    cdLeftHalf u (p, q) = (cdMul u p, cdMul q u) := by
  change (cdSub (cdMul u p) (cdMul (cdConj q) cdZero),
          cdAdd (cdMul q u) (cdMul cdZero (cdConj p))) = (cdMul u p, cdMul q u)
  rw [cdMul_zero_right, cdSub_zero, cdMul_zero_left, cdAdd_zero]

theorem cdRightHalf_pair {n : Nat} (v p q : CD R n) :
    cdRightHalf v (p, q) = (cdNeg (cdMul (cdConj q) v), cdMul v (cdConj p)) := by
  change (cdSub (cdMul cdZero p) (cdMul (cdConj q) v),
          cdAdd (cdMul q cdZero) (cdMul v (cdConj p))) =
         (cdNeg (cdMul (cdConj q) v), cdMul v (cdConj p))
  rw [cdMul_zero_left, cdZero_sub, cdMul_zero_right, cdZero_add]

/-- **THEOREM P1.1 (Universal 16D Left-Half Quarter-Turn, ANY `CR R`):**
    For ALL purely imaginary octonions `u : CD R 3` and ALL sedenions `X : CD R 4`:
      `L_{(u,0)}^2 X = -||u||^2 • X`. -/
theorem s16_LU_sq (u : CD R 3) (hu : cdRe u = r0) (X : CD R 4) :
    cdLeftHalf u (cdLeftHalf u X) = cdNeg (cdScale (cdNormSq u) X) := by
  rcases X with ⟨p, q⟩
  rw [cdLeftHalf_pair, cdLeftHalf_pair, cd3_left_alt, cd3_right_alt, cd_imag_sq u hu,
      cdMul_neg_left, cdMul_neg_right, cdMul_scale_left, cdMul_one_left,
      cdMul_scale_right, cdMul_one_right]
  rfl

/-- **THEOREM P1.2 (Universal 16D Right-Half Quarter-Turn, ANY `CR R`):**
    For ALL purely imaginary octonions `v : CD R 3` and ALL sedenions `X : CD R 4`:
      `L_{(0,v)}^2 X = -||v||^2 • X`. -/
theorem s16_LV_sq (v : CD R 3) (hv : cdRe v = r0) (X : CD R 4) :
    cdRightHalf v (cdRightHalf v X) = cdNeg (cdScale (cdNormSq v) X) := by
  rcases X with ⟨p, q⟩
  have hcv : cdConj v = cdNeg v := cdConj_eq_neg_of_re_zero v hv
  rw [cdRightHalf_pair, cdRightHalf_pair, cdConj_mul, cdConj_conj, hcv,
      cdMul_neg_right, cdMul_neg_left, cdNeg_neg, cd3_right_alt, cd_imag_sq v hv,
      cdMul_neg_right, cdMul_scale_right, cdMul_one_right,
      cdConj_neg, cdConj_mul, cdConj_conj, hcv,
      cdMul_neg_left, cdNeg_neg, cd3_left_alt, cd_imag_sq v hv,
      cdMul_neg_left, cdMul_scale_left, cdMul_one_left]
  rfl

/-- **THEOREM P1.3 (Universal 16D `M^2` Reflection & `M^4 = (||u||^2 ||v||^2)^2 I_16`, ANY `CR R`):**
    For ALL orthogonal purely imaginary octonions `u, v : CD R 3` and ALL `X : CD R 4`:
      `M^2 X = (T_{u,v}(X.1), T_{u,v}(X.2))` and `M^4 X = (||u||^2 ||v||^2)^2 • X`. -/
theorem s16_M2_eq_octRefl (u v : CD R 3)
    (hu : cdRe u = r0) (hv : cdRe v = r0) (huv : cdDot u v = r0) (X : CD R 4) :
    cdCycleOp u v (cdCycleOp u v X) = (octRefl u v X.1, octRefl u v X.2) := by
  rcases X with ⟨p, q⟩
  have hcu : cdConj u = cdNeg u := cdConj_eq_neg_of_re_zero u hu
  have hcv : cdConj v = cdNeg v := cdConj_eq_neg_of_re_zero v hv
  unfold cdCycleOp
  rw [cdRightHalf_pair, cdLeftHalf_pair, cdRightHalf_pair, cdLeftHalf_pair]
  dsimp only
  have h1 : cdMul u (cdNeg (cdMul (cdConj (cdMul (cdMul v (cdConj p)) u)) v)) =
            octRefl u v p := by
    rw [cdMul_neg_right, cdConj_mul, cdConj_mul, cdConj_conj, hcu, hcv,
        cdMul_neg_left, cdMul_neg_right, cdMul_neg_left,
        cdMul_neg_right u (cdMul p v), cdMul_neg_left _ v, cdNeg_neg]
    rfl
  have h2 : cdMul (cdMul v (cdConj (cdMul u (cdNeg (cdMul (cdConj q) v))))) u =
            octRefl u v q := by
    have hc : cdConj (cdMul (cdMul v (cdConj (cdMul u (cdNeg (cdMul (cdConj q) v))))) u) =
              octRefl u v (cdConj q) := by
      rw [cdConj_mul, cdConj_mul, cdConj_conj, hcu, hcv,
          cdMul_neg_right, cdMul_neg_right, cdMul_neg_left,
          cdMul_neg_right u (cdMul (cdConj q) v), cdMul_neg_left _ v,
          cdMul_neg_right u _, cdNeg_neg]
      rfl
    have h2' := congrArg cdConj hc
    rw [cdConj_conj, octRefl_conj_equiv u v q hu hv huv] at h2'
    exact h2'
  exact Prod.ext h1 h2

theorem s16_M4_eq_scale (u v : CD R 3)
    (hu : cdRe u = r0) (hv : cdRe v = r0) (huv : cdDot u v = r0) (X : CD R 4) :
    cdCycleOp u v (cdCycleOp u v (cdCycleOp u v (cdCycleOp u v X))) =
      cdScale (rMul (rMul (cdNormSq u) (cdNormSq v)) (rMul (cdNormSq u) (cdNormSq v))) X := by
  rcases X with ⟨p, q⟩
  rw [s16_M2_eq_octRefl u v hu hv huv (p, q),
      s16_M2_eq_octRefl u v hu hv huv (octRefl u v p, octRefl u v q),
      octRefl_involutive u v p hu hv huv,
      octRefl_involutive u v q hu hv huv]
  rfl

/-- Also holds trivially at lower Cayley-Dickson levels `n = 1, 2, 3` (`2D, 4D, 8D`):
    example explicit 8D quaternion half-quarter-turn closure (`CD R 3`). -/
theorem s8_LU_sq (u : CD R 2) (hu : cdRe u = r0) (X : CD R 3) :
    cdLeftHalf u (cdLeftHalf u X) = cdNeg (cdScale (cdNormSq u) X) := by
  rcases X with ⟨p, q⟩
  rw [cdLeftHalf_pair, cdLeftHalf_pair]
  dsimp only
  rw [← cd2_assoc u u p, cd2_assoc q u u, cd_imag_sq u hu,
      cdMul_neg_left, cdMul_neg_right, cdMul_scale_left, cdMul_one_left,
      cdMul_scale_right, cdMul_one_right]
  rfl

end CDTower

/-! ### Fast Verified Concrete `Int` Cayley-Dickson Evaluator (Zero-Branching, Constructive) -/

def cdZeroInt : {n : Nat} → CD Int n
  | 0     => 0
  | _ + 1 => (cdZeroInt, cdZeroInt)

def cdIsZeroInt : {n : Nat} → CD Int n → Bool
  | 0,     x      => x == 0
  | _ + 1, (a, b) => cdIsZeroInt a && cdIsZeroInt b

def cdAddInt : {n : Nat} → CD Int n → CD Int n → CD Int n
  | 0,     x,      y      => x + y
  | _ + 1, (a, b), (c, d) => (cdAddInt a c, cdAddInt b d)

def cdNegInt : {n : Nat} → CD Int n → CD Int n
  | 0,     x      => -x
  | _ + 1, (a, b) => (cdNegInt a, cdNegInt b)

def cdSubInt : {n : Nat} → CD Int n → CD Int n → CD Int n
  | 0,     x,      y      => x - y
  | _ + 1, (a, b), (c, d) => (cdSubInt a c, cdSubInt b d)

def cdConjInt : {n : Nat} → CD Int n → CD Int n
  | 0,     x      => x
  | _ + 1, (a, b) => (cdConjInt a, cdNegInt b)

def cdScaleInt (s : Int) : {n : Nat} → CD Int n → CD Int n
  | 0,     x      => s * x
  | _ + 1, (a, b) => (cdScaleInt s a, cdScaleInt s b)

def cdDotInt : {n : Nat} → CD Int n → CD Int n → Int
  | 0,     x,      y      => x * y
  | _ + 1, (a, b), (c, d) => cdDotInt a c + cdDotInt b d

def cdNormSqInt {n : Nat} (x : CD Int n) : Int := cdDotInt x x

def cdMulInt : {n : Nat} → CD Int n → CD Int n → CD Int n
  | 0,     x,      y      => x * y
  | n + 1, x,      y      =>
      if cdIsZeroInt x then cdZeroInt
      else if cdIsZeroInt y then cdZeroInt
      else
        let (a, b) := x
        let (c, d) := y
        (cdSubInt (cdMulInt (n := n) a c) (cdMulInt (n := n) (cdConjInt d) b),
         cdAddInt (cdMulInt (n := n) d a) (cdMulInt (n := n) b (cdConjInt c)))

def cdLeftHalfInt {n : Nat} (u : CD Int n) (X : CD Int (n + 1)) : CD Int (n + 1) :=
  (cdMulInt u X.1, cdMulInt X.2 u)

def cdRightHalfInt {n : Nat} (v : CD Int n) (X : CD Int (n + 1)) : CD Int (n + 1) :=
  (cdNegInt (cdMulInt (cdConjInt X.2) v), cdMulInt v (cdConjInt X.1))

def cdCycleOpInt {n : Nat} (u v : CD Int n) (X : CD Int (n + 1)) : CD Int (n + 1) :=
  cdLeftHalfInt u (cdRightHalfInt v X)

theorem cdZero_int_eq : {n : Nat} → (cdZero : CD Int n) = cdZeroInt
  | 0     => rfl
  | n + 1 => by
      change (cdZero, cdZero) = (cdZeroInt, cdZeroInt)
      rw [cdZero_int_eq (n := n)]

theorem cdIsZeroInt_eq : {n : Nat} → (x : CD Int n) → cdIsZeroInt x = true → x = cdZero
  | 0,     x,      h => beq_iff_eq.mp h
  | _ + 1, (a, b), h => by
      have h' : cdIsZeroInt a = true ∧ cdIsZeroInt b = true := Bool.and_eq_true_iff.mp h
      exact Prod.ext (cdIsZeroInt_eq a h'.1) (cdIsZeroInt_eq b h'.2)

theorem cdAdd_int_eq : {n : Nat} → (x y : CD Int n) → cdAdd x y = cdAddInt x y
  | 0,     _,      _      => rfl
  | _ + 1, (a, b), (c, d) => Prod.ext (cdAdd_int_eq a c) (cdAdd_int_eq b d)

theorem cdNeg_int_eq : {n : Nat} → (x : CD Int n) → cdNeg x = cdNegInt x
  | 0,     _      => rfl
  | _ + 1, (a, b) => Prod.ext (cdNeg_int_eq a) (cdNeg_int_eq b)

theorem cdSub_int_eq : {n : Nat} → (x y : CD Int n) → cdSub x y = cdSubInt x y
  | 0,     _,      _      => (Int.sub_eq_add_neg).symm
  | _ + 1, (a, b), (c, d) => Prod.ext (cdSub_int_eq a c) (cdSub_int_eq b d)

theorem cdConj_int_eq : {n : Nat} → (x : CD Int n) → cdConj x = cdConjInt x
  | 0,     _      => rfl
  | _ + 1, (a, b) => Prod.ext (cdConj_int_eq a) (cdNeg_int_eq b)

theorem cdScale_int_eq (s : Int) : {n : Nat} → (x : CD Int n) → cdScale s x = cdScaleInt s x
  | 0,     _      => rfl
  | _ + 1, (a, b) => Prod.ext (cdScale_int_eq s a) (cdScale_int_eq s b)

theorem cdDot_int_eq : {n : Nat} → (x y : CD Int n) → cdDot x y = cdDotInt x y
  | 0,     _,      _      => rfl
  | _ + 1, (a, b), (c, d) => by
      change cdDot a c + cdDot b d = cdDotInt a c + cdDotInt b d
      rw [cdDot_int_eq a c, cdDot_int_eq b d]

theorem cdNormSq_int_eq {n : Nat} (x : CD Int n) : cdNormSq x = cdNormSqInt x :=
  cdDot_int_eq x x

theorem cdMul_int_eq : {n : Nat} → (x y : CD Int n) → cdMul x y = cdMulInt x y
  | 0,     _,      _      => rfl
  | n + 1, (a, b), (c, d) => by
      unfold cdMulInt
      match hx : cdIsZeroInt (n := n + 1) (a, b) with
      | true =>
          have h0 : ((a, b) : CD Int (n + 1)) = (cdZero : CD Int (n + 1)) :=
            cdIsZeroInt_eq (n := n + 1) (a, b) hx
          rw [h0, cdMul_zero_left, cdZero_int_eq]
          rfl
      | false =>
          match hy : cdIsZeroInt (n := n + 1) (c, d) with
          | true =>
              have h0 : ((c, d) : CD Int (n + 1)) = (cdZero : CD Int (n + 1)) :=
                cdIsZeroInt_eq (n := n + 1) (c, d) hy
              rw [h0, cdMul_zero_right, cdZero_int_eq]
              rfl
          | false =>
              dsimp only
              change (cdSub (cdMul a c) (cdMul (cdConj d) b),
                      cdAdd (cdMul d a) (cdMul b (cdConj c))) =
                     (cdSubInt (cdMulInt a c) (cdMulInt (cdConjInt d) b),
                      cdAddInt (cdMulInt d a) (cdMulInt b (cdConjInt c)))
              rw [cdSub_int_eq, cdAdd_int_eq, cdConj_int_eq, cdConj_int_eq,
                  cdMul_int_eq a c, cdMul_int_eq (cdConjInt d) b,
                  cdMul_int_eq d a, cdMul_int_eq b (cdConjInt c)]

theorem cdLeftHalf_int_eq {n : Nat} (u : CD Int n) (X : CD Int (n + 1)) :
    cdLeftHalf u X = cdLeftHalfInt u X := by
  rcases X with ⟨p, q⟩
  rw [cdLeftHalf_pair]
  unfold cdLeftHalfInt; dsimp only
  rw [cdMul_int_eq u p, cdMul_int_eq q u]

theorem cdRightHalf_int_eq {n : Nat} (v : CD Int n) (X : CD Int (n + 1)) :
    cdRightHalf v X = cdRightHalfInt v X := by
  rcases X with ⟨p, q⟩
  rw [cdRightHalf_pair]
  unfold cdRightHalfInt; dsimp only
  rw [cdNeg_int_eq, cdMul_int_eq, cdConj_int_eq, cdMul_int_eq, cdConj_int_eq]

theorem cdCycleOp_int_eq {n : Nat} (u v : CD Int n) (X : CD Int (n + 1)) :
    cdCycleOp u v X = cdCycleOpInt u v X := by
  unfold cdCycleOp cdCycleOpInt
  rw [cdRightHalf_int_eq, cdLeftHalf_int_eq]

/-! ### Exact 16D Non-Orthogonal Failure & 32D Pathion Shattering Witnesses (`Int`) -/

def cdBasisInt : (n : Nat) → Nat → CD Int n
  | 0,     k => if k == 0 then 1 else 0
  | n + 1, k =>
      let half := 2 ^ n
      if k < half then (cdBasisInt n k, cdZeroInt) else (cdZeroInt, cdBasisInt n (k - half))

def u16_no : CD Int 3 := cdBasisInt 3 1
def v16_no : CD Int 3 := cdAddInt (cdBasisInt 3 1) (cdBasisInt 3 2)

theorem s16_nonorth_M4_fails :
    cdRe u16_no = 0 ∧ cdRe v16_no = 0 ∧ cdDot u16_no v16_no = 1 ∧
    cdNormSq (cdSub (cdCycleOp u16_no v16_no (cdCycleOp u16_no v16_no
                       (cdCycleOp u16_no v16_no (cdCycleOp u16_no v16_no (cdBasisInt 4 4)))))
                    (cdScale 4 (cdBasisInt 4 4))) = 64 := by
  simp only [cdDot_int_eq, cdNormSq_int_eq, cdSub_int_eq, cdScale_int_eq, cdCycleOp_int_eq]
  decide

/-- Minimal 2-term purely imaginary orthogonal sedenions in `CD Int 4`:
    `u32 = e_1 + e_{10}`, `v32 = e_2 + e_{11}` (`Re = 0`, `⟨u, v⟩ = 0`, `||u||^2 = ||v||^2 = 2`). -/
def u32 : CD Int 4 := cdAddInt (cdBasisInt 4 1) (cdBasisInt 4 10)
def v32 : CD Int 4 := cdAddInt (cdBasisInt 4 2) (cdBasisInt 4 11)

theorem p32_uv_spec :
    cdRe u32 = 0 ∧ cdRe v32 = 0 ∧ cdDot u32 v32 = 0 ∧
    cdNormSq u32 = 2 ∧ cdNormSq v32 = 2 := by
  simp only [cdDot_int_eq, cdNormSq_int_eq]
  decide

/-- **THEOREM P1.4 (Exact 32D Pathion Half-Quarter-Turn & `M^4` Shattering):**
    At `n = 5` (`32D` pathions `CD Int 5`), ALL THREE 16D identities break
    on basis vector `e_4` for orthogonal purely imaginary `u32, v32` (`||u||^2=||v||^2=2`). -/
theorem p32_LU_sq_fails :
    cdNormSq (cdSub (cdLeftHalf u32 (cdLeftHalf u32 (cdBasisInt 5 4)))
                    (cdNeg (cdScale 2 (cdBasisInt 5 4)))) = 4 ∧
    cdLeftHalf u32 (cdLeftHalf u32 (cdBasisInt 5 4)) ≠ cdNeg (cdScale 2 (cdBasisInt 5 4)) := by
  have h4 : cdNormSq (cdSub (cdLeftHalf u32 (cdLeftHalf u32 (cdBasisInt 5 4)))
                            (cdNeg (cdScale 2 (cdBasisInt 5 4)))) = 4 := by
    simp only [cdNormSq_int_eq, cdSub_int_eq, cdNeg_int_eq, cdScale_int_eq, cdLeftHalf_int_eq]
    decide
  refine ⟨h4, ?_⟩
  intro h
  have h0 : cdNormSq (cdSub (cdLeftHalf u32 (cdLeftHalf u32 (cdBasisInt 5 4)))
                            (cdNeg (cdScale 2 (cdBasisInt 5 4)))) = 0 := by
    rw [h, cdSub_self, cdNormSq_int_eq, cdZero_int_eq]; decide
  omega

theorem p32_LV_sq_fails :
    cdNormSq (cdSub (cdRightHalf v32 (cdRightHalf v32 (cdBasisInt 5 4)))
                    (cdNeg (cdScale 2 (cdBasisInt 5 4)))) = 4 ∧
    cdRightHalf v32 (cdRightHalf v32 (cdBasisInt 5 4)) ≠ cdNeg (cdScale 2 (cdBasisInt 5 4)) := by
  have h4 : cdNormSq (cdSub (cdRightHalf v32 (cdRightHalf v32 (cdBasisInt 5 4)))
                            (cdNeg (cdScale 2 (cdBasisInt 5 4)))) = 4 := by
    simp only [cdNormSq_int_eq, cdSub_int_eq, cdNeg_int_eq, cdScale_int_eq, cdRightHalf_int_eq]
    decide
  refine ⟨h4, ?_⟩
  intro h
  have h0 : cdNormSq (cdSub (cdRightHalf v32 (cdRightHalf v32 (cdBasisInt 5 4)))
                            (cdNeg (cdScale 2 (cdBasisInt 5 4)))) = 0 := by
    rw [h, cdSub_self, cdNormSq_int_eq, cdZero_int_eq]; decide
  omega

theorem p32_M4_fails :
    cdNormSq (cdSub (cdCycleOp u32 v32 (cdCycleOp u32 v32
                       (cdCycleOp u32 v32 (cdCycleOp u32 v32 (cdBasisInt 5 4)))))
                    (cdScale 16 (cdBasisInt 5 4))) = 256 ∧
    cdCycleOp u32 v32 (cdCycleOp u32 v32
      (cdCycleOp u32 v32 (cdCycleOp u32 v32 (cdBasisInt 5 4)))) ≠ cdScale 16 (cdBasisInt 5 4) := by
  have h256 : cdNormSq (cdSub (cdCycleOp u32 v32 (cdCycleOp u32 v32
                                 (cdCycleOp u32 v32 (cdCycleOp u32 v32 (cdBasisInt 5 4)))))
                              (cdScale 16 (cdBasisInt 5 4))) = 256 := by
    simp only [cdNormSq_int_eq, cdSub_int_eq, cdScale_int_eq, cdCycleOp_int_eq]
    decide
  refine ⟨h256, ?_⟩
  intro h
  have h0 : cdNormSq (cdSub (cdCycleOp u32 v32 (cdCycleOp u32 v32
                               (cdCycleOp u32 v32 (cdCycleOp u32 v32 (cdBasisInt 5 4)))))
                            (cdScale 16 (cdBasisInt 5 4))) = 0 := by
    rw [h, cdSub_self, cdNormSq_int_eq, cdZero_int_eq]; decide
  omega

/-- Exact count of failing basis vectors out of 32 in `CD Int 5` for `L_U^2`, `L_V^2`, and `M^4`:
    each fails on exactly `16 / 32` basis vectors! -/
def countFails (n : Nat) (pred : Nat → Bool) : Nat :=
  let rec go : Nat → Nat
    | 0 => 0
    | k + 1 => go k + (if pred k then 1 else 0)
  go n

theorem p32_LU_sq_fails_count_16 :
    countFails 32 (fun j =>
      cdNormSq (cdSub (cdLeftHalf u32 (cdLeftHalf u32 (cdBasisInt 5 j)))
                      (cdNeg (cdScale 2 (cdBasisInt 5 j)))) != 0) = 16 := by
  simp only [cdNormSq_int_eq, cdSub_int_eq, cdNeg_int_eq, cdScale_int_eq, cdLeftHalf_int_eq]
  decide

theorem p32_LV_sq_fails_count_16 :
    countFails 32 (fun j =>
      cdNormSq (cdSub (cdRightHalf v32 (cdRightHalf v32 (cdBasisInt 5 j)))
                      (cdNeg (cdScale 2 (cdBasisInt 5 j)))) != 0) = 16 := by
  simp only [cdNormSq_int_eq, cdSub_int_eq, cdNeg_int_eq, cdScale_int_eq, cdRightHalf_int_eq]
  decide

theorem p32_M4_fails_count_16 :
    countFails 32 (fun j =>
      cdNormSq (cdSub (cdCycleOp u32 v32 (cdCycleOp u32 v32
                         (cdCycleOp u32 v32 (cdCycleOp u32 v32 (cdBasisInt 5 j)))))
                      (cdScale 16 (cdBasisInt 5 j))) != 0) = 16 := by
  simp only [cdNormSq_int_eq, cdSub_int_eq, cdScale_int_eq, cdCycleOp_int_eq]
  decide

/-- **THEOREM P1.5 (Sharp 16D Sedenion Ceiling Summary):**
    Universal half-quarter-turn closure holds at `16D` (`CD Int 4`) for all purely imaginary
    octonions, and fails at `32D` (`CD Int 5`) for orthogonal purely imaginary sedenions. -/
theorem sedenion_16D_sharp_ceiling :
    (∀ u : CD Int 3, cdRe u = 0 → ∀ X : CD Int 4,
        cdLeftHalf u (cdLeftHalf u X) = cdNeg (cdScale (cdNormSq u) X)) ∧
    ¬ (∀ u : CD Int 4, cdRe u = 0 → ∀ X : CD Int 5,
        cdLeftHalf u (cdLeftHalf u X) = cdNeg (cdScale (cdNormSq u) X)) := by
  refine ⟨fun u hu X => s16_LU_sq u hu X, ?_⟩
  intro hall
  have h := hall u32 p32_uv_spec.1 (cdBasisInt 5 4)
  rw [p32_uv_spec.2.2.2.1] at h
  exact p32_LU_sq_fails.2 h

/-! ==========================================================================
    PILLAR 2 : NON-HERMITIAN chi^(2) TWO-PHOTON CAVITY-QED 4:1 ELLIPSE
    ========================================================================== -/

section Pillar2Chi2
variable {R : Type u} [CR R]

/-- **THEOREM P2.1 (Universal Cleared-Denominator `chi^(2)` Resolvability Identity, ANY `CR R`):**
    In the two-photon subspace `{|2,0>, |0,1>}`, clearing denominators by 16 gives:
      `16 * (8*g^2) - 4*(2*k1 - k2)^2 - 4*(2*k1 + k2)^2 = 8 * (16*g^2 - 4*k1^2 - k2^2)`. -/
theorem chi2_resolvability_ellipse_cr (g k1 k2 : R) :
    let t2 := r2
    let t4 := rMul t2 t2
    let t8 := rMul t4 t2
    let t16 := rMul t8 t2
    let diff := rSub (rMul t2 k1) k2
    let sum  := rAdd (rMul t2 k1) k2
    rSub (rSub (rMul t16 (rMul t8 (rMul g g))) (rMul t4 (rMul diff diff)))
         (rMul t4 (rMul sum sum)) =
    rMul t8 (rSub (rSub (rMul t16 (rMul g g)) (rMul t4 (rMul k1 k1))) (rMul k2 k2)) := by
  -- Use `(a - b)^2 + (a + b)^2 = 2 a^2 + 2 b^2` over any `CR R`!
  have hpar : ∀ a b : R,
      rAdd (rMul (rSub a b) (rSub a b)) (rMul (rAdd a b) (rAdd a b)) =
        rAdd (rMul r2 (rMul a a)) (rMul r2 (rMul b b)) := by
    intro a b
    unfold rSub
    rw [rRight_distrib, rLeft_distrib, rLeft_distrib, rMul_neg, rNeg_mul, rNeg_mul_neg,
        rRight_distrib, rLeft_distrib, rLeft_distrib, rMul_comm b a]
    exact rAdd_par_cancel _ _ _
  intro t2 t4 t8 t16 diff sum
  have hsub_add : ∀ a b c : R, rSub (rSub a b) c = rSub a (rAdd b c) := by
    intro a b c; unfold rSub; rw [rNeg_add, rAdd_assoc]
  rw [hsub_add, hsub_add, ← rLeft_distrib t4, hpar (rMul t2 k1) k2]
  rw [rLeft_distrib t4, rMul_sub t8, rLeft_distrib t8]
  have h1 : rMul t16 (rMul t8 (rMul g g)) = rMul t8 (rMul t16 (rMul g g)) :=
    rMul_left_comm t16 t8 (rMul g g)
  have h2 : rMul t4 (rMul r2 (rMul (rMul t2 k1) (rMul t2 k1))) =
            rMul t8 (rMul t4 (rMul k1 k1)) := by
    have hk : rMul (rMul t2 k1) (rMul t2 k1) = rMul t4 (rMul k1 k1) := by
      rw [rMul_assoc t2 k1, rMul_left_comm k1 t2 k1, ← rMul_assoc t2 t2]
    rw [hk, ← rMul_assoc t4 t2]
  have h3 : rMul t4 (rMul r2 (rMul k2 k2)) = rMul t8 (rMul k2 k2) := by
    rw [← rMul_assoc t4 t2]
  rw [h1, h2, h3]

end Pillar2Chi2

/-- Clean standalone ordered-`Int` square comparison helper. -/
theorem int_sq_le_sq {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) : a * a ≤ b * b :=
  Int.mul_le_mul hab hab ha (Int.le_trans ha hab)

theorem int_sq_lt_sq {a b : Int} (ha : 0 ≤ a) (hab : a < b) : a * a < b * b := by
  have hb : 0 < b := Int.lt_of_le_of_lt ha hab
  have h1 : a * a ≤ a * b := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hab) ha
  have h2 : a * b < b * b := Int.mul_lt_mul_of_pos_right hab hb
  exact Int.lt_of_le_of_lt h1 h2

theorem chi2_asymptote_walls (g k1 k2 : Int)
    (hg : 0 < g) (hk1 : 0 < k1) (hk2 : 0 < k2)
    (hellipse : 4 * (k1 * k1) + k2 * k2 ≤ 16 * (g * g)) :
    k1 < 2 * g ∧ k2 < 4 * g := by
  constructor
  · if hlt : k1 < 2 * g then exact hlt
    else
      have hge : 2 * g ≤ k1 := by omega
      have h2 : (2 * g) * (2 * g) ≤ k1 * k1 := int_sq_le_sq (by omega) hge
      have h3 : (2 * g) * (2 * g) = 4 * (g * g) := by
        rw [Int.mul_assoc 2 g (2 * g), ← Int.mul_assoc g 2 g, Int.mul_comm g 2,
            Int.mul_assoc 2 g g, ← Int.mul_assoc 2 2 (g * g)]; rfl
      have hk2p : 0 < k2 * k2 := Int.mul_pos hk2 hk2
      omega
  · if hlt : k2 < 4 * g then exact hlt
    else
      have hge : 4 * g ≤ k2 := by omega
      have h2 : (4 * g) * (4 * g) ≤ k2 * k2 := int_sq_le_sq (by omega) hge
      have h3 : (4 * g) * (4 * g) = 16 * (g * g) := by
        rw [Int.mul_assoc 4 g (4 * g), ← Int.mul_assoc g 4 g, Int.mul_comm g 4,
            Int.mul_assoc 4 g g, ← Int.mul_assoc 4 4 (g * g)]; rfl
      have hk1p : 0 < k1 * k1 := Int.mul_pos hk1 hk1
      omega

/-- **THEOREM P2.3 (Infinite `Q_2` Still Fails When `k1 > 2g`, While `Q_1`-Only Crosses When `k2 < 4g`):** -/
theorem chi2_q2_inf_fails_and_q1_only_crosses (g k1 k2 : Int)
    (hg : 0 < g) (hk1_bad : 2 * g < k1) (hk2_good : 0 ≤ k2 ∧ k2 < 4 * g) :
    (16 * (g * g) < 4 * (k1 * k1) + 0 * 0) ∧
    (∃ k1' : Int, 0 < k1' ∧ 4 * (k1' * k1') + k2 * k2 ≤ 16 * (g * g)) := by
  constructor
  · have hlt := int_sq_lt_sq (a := 2 * g) (b := k1) (by omega) hk1_bad
    have h3 : (2 * g) * (2 * g) = 4 * (g * g) := by
      rw [Int.mul_assoc 2 g (2 * g), ← Int.mul_assoc g 2 g, Int.mul_comm g 2,
          Int.mul_assoc 2 g g, ← Int.mul_assoc 2 2 (g * g)]; rfl
    omega
  · refine ⟨1, by omega, ?_⟩
    have hle : k2 ≤ 4 * g - 1 := by omega
    have hsq : k2 * k2 ≤ (4 * g - 1) * (4 * g - 1) := int_sq_le_sq hk2_good.1 hle
    have hexp : (4 * g - 1) * (4 * g - 1) = 16 * (g * g) - 8 * g + 1 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]
      have h4 : (4 * g) * (4 * g) = 16 * (g * g) := by
        rw [Int.mul_assoc 4 g (4 * g), ← Int.mul_assoc g 4 g, Int.mul_comm g 4,
            Int.mul_assoc 4 g g, ← Int.mul_assoc 4 4 (g * g)]; rfl
      omega
    omega

/-- **THEOREM P2.4 (Exact Cleared-Rational Certificates for Point 9, 850 nm, `Q_mat = 10^7`, & Rayleigh):**
    Every bound below is certified in exact cleared integer arithmetic:
    - Point 9 (`g=21, k1=109, k2=266`): `4.09^2 < e^2 < 4.10^2` (`e^2 = 14785/882`).
    - 850 nm (`g/k1=396/1000, g/k2=363/1000`): `1.43^2 < e^2 < 1.44^2`, `Q_1` share `> 77%`,
      `Q_2 = inf` fails (`2*396 < 1000`), `Q_1`-only boost in `(1.74, 1.75)`,
      and with `Q_mat = 10^7` uniform `Q_rad` boost in `(1.95, 1.96)`.
    - Rayleigh `lambda^(-4)` penalty `1550 nm -> 850 nm`: strictly in `(11.0, 11.1)`. -/
theorem chi2_benchmarks_exact_cert :
    -- Point 9: e^2 = (4*109^2 + 266^2) / (16*21^2) = 118280 / 7056 = 14785 / 882
    (4 * 109 * 109 + 266 * 266 = 118280 ∧ 16 * 21 * 21 = 7056 ∧
     409 * 409 * 882 < 100 * 100 * 14785 ∧ 100 * 100 * 14785 < 410 * 410 * 882) ∧
    -- 850 nm: term1 = (500/396)^2 = (125/99)^2, term2 = (250/363)^2 = (250/363)^2
    -- Common denom: 99 = 9*11, 363 = 3*121 => lcm = 9*121 = 1089;
    -- term1 = (125*11)^2 / 1089^2 = 1375^2 / 1185921 = 1890625 / 1185921
    -- term2 = (250*3)^2  / 1089^2 =  750^2 / 1185921 =  562500 / 1185921
    -- sum   = 2453125 / 1185921
    (1375 * 1375 + 750 * 750 = 2453125 ∧ 1089 * 1089 = 1185921 ∧
     143 * 143 * 1185921 < 100 * 100 * 2453125 ∧ 100 * 100 * 2453125 < 144 * 144 * 1185921 ∧
     -- Q_1 deficit share > 77%
     77 * 2453125 < 100 * 1890625 ∧
     -- Q_2 = inf still fails (term1 > 1)
     1185921 < 1890625 ∧
     -- Q_1-only boost factor squared = term1 / (1 - term2) = 1890625 / (1185921 - 562500) = 1890625 / 623421
     174 * 174 * 623421 < 100 * 100 * 1890625 ∧ 100 * 100 * 1890625 < 175 * 175 * 623421 ∧
     -- With Q_mat = 10^7 (r1 = 155/1000, r2 = 277/1000): uniform Q_rad boost s in (1.95, 1.96)
     -- At s = 195/100: (100/195 + 155/1000) = (20000 + 6045)/39000 = 26045/39000 = 5209/7800
     --                 (100/195 + 277/1000) = (20000 + 10803)/39000 = 30803/39000
     (1890625 * (20000 + 6045) * (20000 + 6045) + 562500 * (20000 + 10803) * (20000 + 10803) >
      1185921 * 39000 * 39000) ∧
     -- At s = 196/100: (100/196 + 155/1000) = (25000 + 7595)/49000 = 32595/49000
     --                 (100/196 + 277/1000) = (25000 + 13573)/49000 = 38573/49000
     (1890625 * (25000 + 7595) * (25000 + 7595) + 562500 * (25000 + 13573) * (25000 + 13573) <
      1185921 * 49000 * 49000)) ∧
    -- Rayleigh lambda^(-4) penalty 1550 nm -> 850 nm: (31/17)^4 in (11.0, 11.1)
    (110 * (17 * 17 * 17 * 17) < 10 * (31 * 31 * 31 * 31) ∧
     10 * (31 * 31 * 31 * 31) < 111 * (17 * 17 * 17 * 17)) := by
  decide

/-! ==========================================================================
    PILLAR 3 : COMMUTATOR-IMAGINARY `Q = D + (i/2)[m, K]` CP-PHASE LOCK,
               RANK-2 STRETCH OPERATOR, & `Q(sqrt(39)) != Q(sqrt(6))`
    ========================================================================== -/

section Pillar3CommImag
variable {R : Type u} [CR R]

/-- Commutator-imaginary skew matrix entry `A_{ij} = (m_i - m_j) K_{ij}`. -/
def commSkewEntry (m1 m2 m3 : R) (K : Fin 3 → Fin 3 → R) (i j : Fin 3) : R :=
  let mi := match i with | ⟨0, _⟩ => m1 | ⟨1, _⟩ => m2 | ⟨2, _⟩ => m3
  let mj := match j with | ⟨0, _⟩ => m1 | ⟨1, _⟩ => m2 | ⟨2, _⟩ => m3
  rMul (rSub mi mj) (K i j)

theorem commSkew_diag_zero (m1 m2 m3 : R) (K : Fin 3 → Fin 3 → R) (i : Fin 3) :
    commSkewEntry m1 m2 m3 K i i = r0 := by
  unfold commSkewEntry; dsimp only
  rw [rSub_self, rZero_mul]

theorem commSkew_antisymm (m1 m2 m3 : R) (K : Fin 3 → Fin 3 → R)
    (hK : ∀ i j, K i j = K j i) (i j : Fin 3) :
    commSkewEntry m1 m2 m3 K j i = rNeg (commSkewEntry m1 m2 m3 K i j) := by
  unfold commSkewEntry; dsimp only
  rw [hK j i, ← rNeg_sub, rNeg_mul]

/-- Complex pairs over any commutative ring `CR R` (reuses `CD R 1`). -/
abbrev Cpx (R : Type u) := CD R 1

def cMul (z w : Cpx R) : Cpx R := cdMul z w
def cAdd (z w : Cpx R) : Cpx R := cdAdd z w
def cSub (z w : Cpx R) : Cpx R := cdSub z w

theorem cMul_def (a b c d : R) :
    cMul ((a, b) : Cpx R) ((c, d) : Cpx R) = (rSub (rMul a c) (rMul d b), rAdd (rMul d a) (rMul b c)) := rfl

theorem cAdd_def (a b c d : R) :
    cAdd ((a, b) : Cpx R) ((c, d) : Cpx R) = (rAdd a c, rAdd b d) := rfl

theorem cSub_def (a b c d : R) :
    cSub ((a, b) : Cpx R) ((c, d) : Cpx R) = (rSub a c, rSub b d) := rfl

theorem cConj_def (a b : R) :
    cdConj (n := 1) ((a, b) : Cpx R) = (a, rNeg b) := rfl

/-- Exact `3 x 3` complex determinant of `Q = diag(d1, d2, d3) + i * A`
    where `A` is skew-symmetric with upper entries `a12, a13, a23`. -/
def det3CommImag (d1 d2 d3 a12 a13 a23 : R) : Cpx R :=
  let q00 : Cpx R := (d1, r0)
  let q01 : Cpx R := (r0, a12)
  let q02 : Cpx R := (r0, a13)
  let q10 : Cpx R := (r0, rNeg a12)
  let q11 : Cpx R := (d2, r0)
  let q12 : Cpx R := (r0, a23)
  let q20 : Cpx R := (r0, rNeg a13)
  let q21 : Cpx R := (r0, rNeg a23)
  let q22 : Cpx R := (d3, r0)
  let t0 := cMul q00 (cSub (cMul q11 q22) (cMul q12 q21))
  let t1 := cMul q01 (cSub (cMul q10 q22) (cMul q12 q20))
  let t2 := cMul q02 (cSub (cMul q10 q21) (cMul q11 q20))
  cAdd (cSub t0 t1) t2

/-- **THEOREM P3.1 (Universal Zero-Cubic-Determinant Theorem for `Q = D + i A`, ANY `CR R`):**
    The `3 x 3` Hermitian determinant has zero imaginary part and zero cubic `a12*a23*a13` term:
      `det(D + i A) = (d1*d2*d3 - d1*a23^2 - d2*a13^2 - d3*a12^2, 0)`. -/
theorem herm3_comm_imag_det (d1 d2 d3 a12 a13 a23 : R) :
    det3CommImag d1 d2 d3 a12 a13 a23 =
      (rSub (rSub (rSub (rMul d1 (rMul d2 d3)) (rMul d1 (rMul a23 a23)))
                  (rMul d2 (rMul a13 a13)))
            (rMul d3 (rMul a12 a12)),
       r0) := by
  dsimp only [det3CommImag, cMul, cAdd, cSub, cdMul, cdAdd, cdSub, cdNeg, cdConj]
  simp only [rZero_mul, rMul_zero, rZero_add, rAdd_zero,
             rNeg_zero, rNeg_neg, rNeg_mul, rMul_neg]
  apply Prod.ext
  · unfold rSub
    rw [rLeft_distrib, rMul_neg]
    have h1 : rMul (rMul a12 d3) a12 = rMul d3 (rMul a12 a12) := by
      rw [rMul_comm a12 d3, rMul_assoc]
    have h2 : rMul (rMul a13 d2) a13 = rMul d2 (rMul a13 a13) := by
      rw [rMul_comm a13 d2, rMul_assoc]
    rw [h1, h2,
        rAdd_assoc (rAdd (rMul d1 (rMul d2 d3)) (rNeg (rMul d1 (rMul a23 a23)))),
        rAdd_comm (rNeg (rMul d3 (rMul a12 a12))) (rNeg (rMul d2 (rMul a13 a13))),
        ← rAdd_assoc]
  · unfold rSub
    rw [rMul_comm a23 a12, rMul_left_comm a12 a13 a23, rAdd_right_neg]

/-- **THEOREM P3.2 (Universal Locked `+-pi/2` Maximal CP-Phase Identity, ANY `CR R`):**
    (a) Rephasing-invariant off-diagonal triple `Q_{01} * Q_{12} * Q_{20} = (0, a12 * a23 * a13)`
        is strictly purely imaginary (`Re = 0`), locking phase `+-pi/2` whenever nonzero!
    (b) Diagonal unitary rephasing `P = diag(1, i, -1)` sends `Q_{01} -> (a12, 0)` (real),
        `Q_{12} -> (a23, 0)` (real), and `Q_{02} -> (0, -a13)` (purely imaginary). -/
theorem herm3_comm_imag_maximal_phase (a12 a13 a23 : R) :
    let q01 : Cpx R := (r0, a12)
    let q12 : Cpx R := (r0, a23)
    let q20 : Cpx R := (r0, rNeg a13)
    let p0 : Cpx R := (r1, r0)
    let p1 : Cpx R := (r0, r1)
    let p2 : Cpx R := (rNeg r1, r0)
    cMul (cMul q01 q12) q20 = (r0, rMul (rMul a12 a23) a13) ∧
    cMul (cMul p0 q01) (cdConj p1) = (a12, r0) ∧
    cMul (cMul p1 q12) (cdConj p2) = (a23, r0) ∧
    cMul (cMul p0 (r0, a13)) (cdConj p2) = (r0, rNeg a13) := by
  dsimp only [cMul, cdMul, cdConj, cdAdd, cdSub, cdNeg]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [rMul_zero, rZero_add, rAdd_zero,
               rNeg_zero, rNeg_mul, rMul_neg, rNeg_neg]
    apply Prod.ext
    · rfl
    · rw [rMul_comm a13, rMul_comm a23 a12]
  · simp only [rMul_zero, rZero_add, rAdd_zero,
               rNeg_zero, rNeg_neg, rOne_mul, rMul_one, rNeg_mul]
  · simp only [rZero_mul, rMul_zero, rZero_add, rAdd_zero,
               rNeg_zero, rNeg_neg, rMul_one, rMul_neg]
  · simp only [rZero_mul, rMul_zero, rZero_add, rAdd_zero,
               rNeg_zero, rMul_one, rMul_neg]

/-- **THEOREM P3.3 (Universal Rank-2 Stretch-Operator Null-Vector Theorem, ANY `CR R`):**
    For ANY two vectors `c = (c1, c2, c3)` and `s = (s1, s2, s3)` and weights `w, h : R`,
    the cross product `n = c x s` satisfies `c · n = 0`, `s · n = 0`, and
    `(w c c^T + h s s^T) n = 0` entrywise. -/
theorem stretch_rank2_general_null (w h c1 c2 c3 s1 s2 s3 : R) :
    let n1 := rSub (rMul c2 s3) (rMul c3 s2)
    let n2 := rSub (rMul c3 s1) (rMul c1 s3)
    let n3 := rSub (rMul c1 s2) (rMul c2 s1)
    let cn := rAdd (rAdd (rMul c1 n1) (rMul c2 n2)) (rMul c3 n3)
    let sn := rAdd (rAdd (rMul s1 n1) (rMul s2 n2)) (rMul s3 n3)
    cn = r0 ∧ sn = r0 ∧
    (∀ i : Fin 3,
      let ci := match i with | ⟨0, _⟩ => c1 | ⟨1, _⟩ => c2 | ⟨2, _⟩ => c3
      let si := match i with | ⟨0, _⟩ => s1 | ⟨1, _⟩ => s2 | ⟨2, _⟩ => s3
      rAdd (rMul (rMul w ci) cn) (rMul (rMul h si) sn) = r0) := by
  intro n1 n2 n3 cn sn
  have hcn : cn = r0 := by
    change rAdd (rAdd (rMul c1 (rSub (rMul c2 s3) (rMul c3 s2)))
                      (rMul c2 (rSub (rMul c3 s1) (rMul c1 s3))))
                (rMul c3 (rSub (rMul c1 s2) (rMul c2 s1))) = r0
    unfold rSub
    rw [rLeft_distrib, rLeft_distrib, rLeft_distrib, rMul_neg, rMul_neg, rMul_neg]
    have t1 : rMul c2 (rMul c1 s3) = rMul c1 (rMul c2 s3) := rMul_left_comm c2 c1 s3
    have t2 : rMul c3 (rMul c1 s2) = rMul c1 (rMul c3 s2) := rMul_left_comm c3 c1 s2
    have t3 : rMul c3 (rMul c2 s1) = rMul c2 (rMul c3 s1) := rMul_left_comm c3 c2 s1
    rw [t1, t2, t3]
    exact rAdd_cyclic_cancel _ _ _
  have hsn : sn = r0 := by
    change rAdd (rAdd (rMul s1 (rSub (rMul c2 s3) (rMul c3 s2)))
                      (rMul s2 (rSub (rMul c3 s1) (rMul c1 s3))))
                (rMul s3 (rSub (rMul c1 s2) (rMul c2 s1))) = r0
    unfold rSub
    rw [rLeft_distrib, rLeft_distrib, rLeft_distrib, rMul_neg, rMul_neg, rMul_neg]
    have t1 : rMul s2 (rMul c3 s1) = rMul s1 (rMul c3 s2) := by
      rw [← rMul_assoc, rMul_comm s2 c3, rMul_assoc, rMul_comm s2 s1, ← rMul_assoc,
          rMul_comm c3 s1, rMul_assoc]
    have t2 : rMul s3 (rMul c2 s1) = rMul s1 (rMul c2 s3) := by
      rw [← rMul_assoc, rMul_comm s3 c2, rMul_assoc, rMul_comm s3 s1, ← rMul_assoc,
          rMul_comm c2 s1, rMul_assoc]
    have t3 : rMul s3 (rMul c1 s2) = rMul s2 (rMul c1 s3) := by
      rw [← rMul_assoc, rMul_comm s3 c1, rMul_assoc, rMul_comm s3 s2, ← rMul_assoc,
          rMul_comm c1 s2, rMul_assoc]
    rw [t1, t2, t3]
    exact rAdd_cyclic_cancel2 _ _ _
  refine ⟨hcn, hsn, ?_⟩
  intro i; dsimp only
  rw [hcn, hsn, rMul_zero, rMul_zero, rZero_add]

end Pillar3CommImag

/-- Concrete specialization to Duda's cleared-denominator `K(r)` null vector `n(r) = (3r - 9, -2r, 3r)`
    with cleared `c = (2r, 3r, 6)` (scaled by `3r`) and `s = (0, 3, 2)` (scaled by `2`) over `Int`! -/
theorem duda_K_cleared_null_vector (r : Int) :
    let c1 := 2 * r; let c2 := 3 * r; let c3 := 6
    let s1 := 0;     let s2 := 3;     let s3 := 2
    let n1 := 3 * r - 9; let n2 := -(2 * r); let n3 := 3 * r
    c1 * n1 + c2 * n2 + c3 * n3 = 0 ∧
    s1 * n1 + s2 * n2 + s3 * n3 = 0 := by
  constructor
  · have h1 : 2 * r * (3 * r - 9) = 6 * (r * r) - 18 * r := by
      rw [Int.mul_sub, Int.mul_assoc 2 r (3 * r), ← Int.mul_assoc r 3 r,
          Int.mul_comm r 3, Int.mul_assoc 3 r r, ← Int.mul_assoc 2 3 (r * r),
          Int.mul_assoc 2 r 9, Int.mul_comm r 9, ← Int.mul_assoc 2 9 r]
      rfl
    have h2 : 3 * r * (-(2 * r)) = -(6 * (r * r)) := by
      rw [Int.mul_neg, Int.mul_assoc 3 r (2 * r), ← Int.mul_assoc r 2 r,
          Int.mul_comm r 2, Int.mul_assoc 2 r r, ← Int.mul_assoc 3 2 (r * r)]
      rfl
    have h3 : 6 * (3 * r) = 18 * r := by rw [← Int.mul_assoc]; rfl
    omega
  · omega

/-- **THEOREM P3.4 (Exact Quadratic-Field Disjointness `Q(sqrt(39)) != Q(sqrt(6))` & Gap `855`):**
    (a) `R_60` minimal poly `14 r^2 - 162 r + 243` has discriminant `18^2 * 39`.
    (b) No rational `p / q` (`q ≠ 0`) has `(p / q)^2 = 39 * 6 = 234` (by infinite 2-descent),
        proving `sqrt(39) ∉ Q(sqrt(6))` and `Q(sqrt(39)) ∩ Q(sqrt(6)) = Q`.
    (c) Exact integer gap `(162^2 * 96) - (14 * 96 + 243)^2 = 855 ≠ 0`: no number can satisfy
        both `r^2 = 96` and `14 r^2 - 162 r + 243 = 0`. -/
theorem nat_no_sq_eq_234_sq : ∀ p q : Nat, q ≠ 0 → p * p ≠ 234 * (q * q) := by
  have hmod2 : ∀ k : Nat, (k * k) % 2 = 0 → k % 2 = 0 := by
    intro k hk
    have hlt : k % 2 < 2 := Nat.mod_lt k (by decide)
    have hmul : ((k % 2) * (k % 2)) % 2 = 0 := by rw [← Nat.mul_mod]; exact hk
    match h : k % 2 with
    | 0 => rfl
    | 1 => rw [h] at hmul; exact absurd hmul (by decide)
    | _ + 2 => omega
  have hstrong : ∀ n : Nat, ∀ p q : Nat, p < n → q ≠ 0 → p * p ≠ 234 * (q * q) := by
    intro n
    induction n with
    | zero => intro p _ hp; omega
    | succ m ih =>
        intro p q hp hq heq
        have hp_even : p % 2 = 0 := hmod2 p (by rw [heq]; omega)
        have hp2 : p = 2 * (p / 2) := by omega
        have hq_even : q % 2 = 0 := by
          have h4 : 4 * ((p / 2) * (p / 2)) = 234 * (q * q) := by
            have : (2 * (p / 2)) * (2 * (p / 2)) = 4 * ((p / 2) * (p / 2)) := by
              rw [Nat.mul_assoc 2 (p / 2), ← Nat.mul_assoc (p / 2) 2, Nat.mul_comm (p / 2) 2,
                  Nat.mul_assoc 2 (p / 2), ← Nat.mul_assoc 2 2]
            rw [← this, ← hp2]; exact heq
          exact hmod2 q (by omega)
        have hq2 : q = 2 * (q / 2) := by omega
        have hp_pos : 0 < p := match Nat.eq_zero_or_pos p with
          | Or.inl hp0 => by
              rw [hp0] at heq
              have hqq : q * q = 0 := by omega
              have hq0 : q = 0 := (Nat.mul_eq_zero.mp hqq).elim id id
              exact absurd hq0 hq
          | Or.inr hpos => hpos
        have hq_half_ne : q / 2 ≠ 0 := by omega
        have hsmall : (p / 2) * (p / 2) = 234 * ((q / 2) * (q / 2)) := by
          have hA : p * p = 4 * ((p / 2) * (p / 2)) := by
            conv => lhs; rw [hp2]
            rw [Nat.mul_assoc 2 (p / 2), ← Nat.mul_assoc (p / 2) 2, Nat.mul_comm (p / 2) 2,
                Nat.mul_assoc 2 (p / 2), ← Nat.mul_assoc 2 2]
          have hB : q * q = 4 * ((q / 2) * (q / 2)) := by
            conv => lhs; rw [hq2]
            rw [Nat.mul_assoc 2 (q / 2), ← Nat.mul_assoc (q / 2) 2, Nat.mul_comm (q / 2) 2,
                Nat.mul_assoc 2 (q / 2), ← Nat.mul_assoc 2 2]
          rw [hA, hB] at heq
          omega
        exact ih (p / 2) (q / 2) (by omega) hq_half_ne hsmall
  intro p q hq
  exact hstrong (p + 1) p q (Nat.lt_succ_self p) hq

theorem r60_vs_sqrt96_field_disjoint :
    (162 * 162 - 4 * 14 * 243 = 18 * 18 * 39) ∧
    (162 * 162 * 96 - (14 * 96 + 243) * (14 * 96 + 243) = 855) ∧
    (∀ p q : Int, q ≠ 0 → p * p ≠ 234 * (q * q)) := by
  refine ⟨by decide, by decide, ?_⟩
  intro p q hq heq
  have hnat : p.natAbs * p.natAbs = 234 * (q.natAbs * q.natAbs) := by
    have h1 : (p * p).natAbs = p.natAbs * p.natAbs := Int.natAbs_mul p p
    have h2 : (234 * (q * q)).natAbs = 234 * (q.natAbs * q.natAbs) := by
      rw [Int.natAbs_mul, Int.natAbs_mul]; rfl
    rw [← h1, ← h2, heq]
  have hqnat : q.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hq
  exact nat_no_sq_eq_234_sq p.natAbs q.natAbs hqnat hnat

/-! ==========================================================================
    PILLAR 4 : RoPE PERIOD-CANCELLATION DC-BLINDNESS & MTPC SEPARATION
    ========================================================================== -/

section Pillar4Rope
variable {R : Type u} [CR R]

structure Mat2 (R : Type u) where
  a : R
  b : R
  c : R
  d : R

def mat2Zero : Mat2 R := ⟨r0, r0, r0, r0⟩
def mat2Add (M N : Mat2 R) : Mat2 R := ⟨rAdd M.a N.a, rAdd M.b N.b, rAdd M.c N.c, rAdd M.d N.d⟩
def mat2Apply (M : Mat2 R) (k : R × R) : R × R :=
  (rAdd (rMul M.a k.1) (rMul M.b k.2), rAdd (rMul M.c k.1) (rMul M.d k.2))
def vec2Dot (x y : R × R) : R := rAdd (rMul x.1 y.1) (rMul x.2 y.2)

def mat2ListSum : List (Mat2 R) → Mat2 R
  | []      => mat2Zero
  | M :: Ms => mat2Add M (mat2ListSum Ms)

def ropeLogitSum (Rs : List (Mat2 R)) (k u : R × R) : R :=
  match Rs with
  | []      => r0
  | M :: Ms => rAdd (vec2Dot (mat2Apply M k) u) (ropeLogitSum Ms k u)

theorem mat2Apply_zero (k : R × R) : mat2Apply (mat2Zero : Mat2 R) k = (r0, r0) := by
  unfold mat2Apply mat2Zero; simp only [rZero_mul, rZero_add]

theorem vec2Dot_zero_left (u : R × R) : vec2Dot (r0, r0) u = r0 := by
  unfold vec2Dot; simp only [rZero_mul, rZero_add]

theorem vec2Dot_mat2Add (M N : Mat2 R) (k u : R × R) :
    vec2Dot (mat2Apply (mat2Add M N) k) u =
      rAdd (vec2Dot (mat2Apply M k) u) (vec2Dot (mat2Apply N k) u) := by
  unfold vec2Dot mat2Apply mat2Add
  simp only [rRight_distrib]
  exact rAdd_4pair _ _ _ _ _ _ _ _

/-- **THEOREM P4.1 (Universal Zero-Sum RoPE Orbit Cancellation, ANY Period & ANY `CR R`):**
    For ANY finite list of 2x2 matrices `Rs` whose sum is zero (`mat2ListSum Rs = 0`),
    every static context-agnostic linear filter `u` has identically ZERO mean logit
    across the orbit for EVERY key `k`: `∑_{R ∈ Rs} ⟨R k, u⟩ = 0`. -/
theorem rope_orbit_sum_eq_apply (Rs : List (Mat2 R)) (k u : R × R) :
    ropeLogitSum Rs k u = vec2Dot (mat2Apply (mat2ListSum Rs) k) u := by
  induction Rs with
  | nil =>
      change r0 = vec2Dot (mat2Apply mat2Zero k) u
      rw [mat2Apply_zero, vec2Dot_zero_left]
  | cons M Ms ih =>
      change rAdd (vec2Dot (mat2Apply M k) u) (ropeLogitSum Ms k u) =
             vec2Dot (mat2Apply (mat2Add M (mat2ListSum Ms)) k) u
      rw [ih, vec2Dot_mat2Add]

theorem rope_general_cancel_of_orbit_sum_zero (Rs : List (Mat2 R))
    (hsum : mat2ListSum Rs = mat2Zero) (k u : R × R) :
    ropeLogitSum Rs k u = r0 := by
  rw [rope_orbit_sum_eq_apply, hsum, mat2Apply_zero, vec2Dot_zero_left]

/-- Exact P = 4 quarter-turn orbit `{I, J, -I, -J}`. -/
def ropeP4Orbit : List (Mat2 R) :=
  [⟨r1, r0, r0, r1⟩, ⟨r0, rNeg r1, r1, r0⟩, ⟨rNeg r1, r0, r0, rNeg r1⟩, ⟨r0, r1, rNeg r1, r0⟩]

/-- **THEOREM P4.2 (Exact `P = 4` RoPE Cancellation & Isotropic Phase-Variance, ANY `CR R`):**
    (a) `∑_{j=0}^3 ⟨J^j k, u⟩ = 0` for ALL `k, u`.
    (b) `∑_{j=0}^3 ⟨J^j k, u⟩^2 = 2 * (k_0^2 + k_1^2) * (u_0^2 + u_1^2)`, strictly
        isotropic and independent of the filter direction `u`! -/
theorem rope_P4_mean_cancel (k u : R × R) : ropeLogitSum ropeP4Orbit k u = r0 := by
  apply rope_general_cancel_of_orbit_sum_zero
  simp only [ropeP4Orbit, mat2ListSum, mat2Add, mat2Zero,
             rAdd_zero, rZero_add, rAdd_right_neg, rAdd_left_neg]

theorem rope_P4_isotropic_variance (k u : R × R) :
    let l0 := vec2Dot (mat2Apply ⟨r1, r0, r0, r1⟩ k) u
    let l1 := vec2Dot (mat2Apply ⟨r0, rNeg r1, r1, r0⟩ k) u
    let l2 := vec2Dot (mat2Apply ⟨rNeg r1, r0, r0, rNeg r1⟩ k) u
    let l3 := vec2Dot (mat2Apply ⟨r0, r1, rNeg r1, r0⟩ k) u
    rAdd (rAdd (rMul l0 l0) (rMul l1 l1)) (rAdd (rMul l2 l2) (rMul l3 l3)) =
      rMul r2 (rMul (rAdd (rMul k.1 k.1) (rMul k.2 k.2))
                    (rAdd (rMul u.1 u.1) (rMul u.2 u.2))) := by
  rcases k with ⟨k0, k1⟩; rcases u with ⟨u0, u1⟩
  dsimp only [vec2Dot, mat2Apply]
  simp only [rZero_mul, rZero_add, rAdd_zero, rOne_mul, rNeg_mul]
  have hl2 : rAdd (rNeg (rMul k0 u0)) (rNeg (rMul k1 u1)) =
             rNeg (rAdd (rMul k0 u0) (rMul k1 u1)) := (rNeg_add _ _).symm
  have hl3 : rAdd (rMul k1 u0) (rNeg (rMul k0 u1)) =
             rNeg (rAdd (rNeg (rMul k1 u0)) (rMul k0 u1)) := by
    rw [rNeg_add, rNeg_neg]
  rw [hl2, hl3, rNeg_mul_neg, rNeg_mul_neg]
  rw [rAdd_four_swap, ← rTwo_mul (rMul (rAdd (rMul k0 u0) (rMul k1 u1)) _),
      ← rTwo_mul (rMul (rAdd (rNeg (rMul k1 u0)) (rMul k0 u1)) _), ← rLeft_distrib r2]
  congr 1
  rw [rRight_distrib, rLeft_distrib, rLeft_distrib,
      rRight_distrib, rLeft_distrib, rLeft_distrib,
      rRight_distrib, rLeft_distrib, rLeft_distrib]
  simp only [rNeg_mul, rMul_neg, rNeg_neg]
  have hc1 : rMul (rMul k1 u1) (rMul k0 u0) = rMul (rMul k0 u0) (rMul k1 u1) := rMul_comm _ _
  have hc2 : rMul (rMul k1 u0) (rMul k0 u1) = rMul (rMul k0 u0) (rMul k1 u1) := by
    rw [rMul_assoc, rMul_left_comm u0 k0 u1, ← rMul_assoc, rMul_comm k1 k0, rMul_assoc,
        rMul_left_comm k1 u0 u1, ← rMul_assoc]
  have hc3 : rMul (rMul k0 u1) (rMul k1 u0) = rMul (rMul k0 u0) (rMul k1 u1) := by
    rw [rMul_comm, hc2]
  have hsq : ∀ a b : R, rMul (rMul a b) (rMul a b) = rMul (rMul a a) (rMul b b) := fun a b => by
    rw [rMul_assoc, rMul_left_comm b a b, ← rMul_assoc]
  rw [hc1, hc2, hc3, hsq k0 u0, hsq k1 u1, hsq k1 u0, hsq k0 u1]
  exact rAdd_brahmagupta _ _ _ _ _

/-- **THEOREM P4.3 (Exact Cleared `P = 3` Eisenstein RoPE Orbit Cancellation, ANY `CR R`):**
    Cleared by `2`: `2I + [[-1, -w],[w, -1]] + [[-1, w],[-w, -1]] = 0` for any `w` (e.g. `w = sqrt(3)`). -/
theorem rope_P3_eisenstein_cancel (w : R) (k u : R × R) :
    let R0 : Mat2 R := ⟨r2, r0, r0, r2⟩
    let R1 : Mat2 R := ⟨rNeg r1, rNeg w, w, rNeg r1⟩
    let R2 : Mat2 R := ⟨rNeg r1, w, rNeg w, rNeg r1⟩
    ropeLogitSum [R0, R1, R2] k u = r0 := by
  apply rope_general_cancel_of_orbit_sum_zero
  simp only [mat2ListSum, mat2Add, mat2Zero, r2]
  have h1 : rAdd (rAdd (r1 : R) r1) (rAdd (rNeg r1) (rAdd (rNeg r1) r0)) = r0 := by
    rw [rAdd_zero, rAdd_four_swap, rAdd_right_neg, rZero_add]
  have h2 : rAdd r0 (rAdd (rNeg w) (rAdd w r0)) = r0 := by
    rw [rZero_add, rAdd_zero, rAdd_left_neg]
  have h3 : rAdd r0 (rAdd w (rAdd (rNeg w) r0)) = r0 := by
    rw [rZero_add, rAdd_zero, rAdd_right_neg]
  simp only [h1, h2, h3]

/-- **THEOREM P4.4 (Rank-1 Eckart-Young Adversarial Logit Floor, ANY `CR R`):**
    For ANY context-agnostic filter `u = (u0, u1)`, the orthogonal evicted key `k_perp = (-u1, u0)`
    scores `⟨k_perp, u⟩ = 0` (evicted!), while its summed squared logit across the isotropic
    4-query mixture `{(1,0), (-1,0), (0,1), (0,-1)}` equals `2 * (u0^2 + u1^2)` (average = `1/2 ||u||^2`). -/
theorem eckart_young_rank1_adversarial_floor (u0 u1 : R) :
    let u : R × R := (u0, u1)
    let k_perp : R × R := (rNeg u1, u0)
    let d1 := vec2Dot (r1, r0) k_perp
    let d2 := vec2Dot (rNeg r1, r0) k_perp
    let d3 := vec2Dot (r0, r1) k_perp
    let d4 := vec2Dot (r0, rNeg r1) k_perp
    vec2Dot k_perp u = r0 ∧
    rAdd (rAdd (rMul d1 d1) (rMul d2 d2)) (rAdd (rMul d3 d3) (rMul d4 d4)) =
      rMul r2 (rAdd (rMul u0 u0) (rMul u1 u1)) := by
  dsimp only [vec2Dot]
  simp only [rZero_mul, rNeg_zero, rZero_add, rAdd_zero, rOne_mul, rNeg_mul, rMul_neg, rNeg_neg]
  constructor
  · rw [rMul_comm u1 u0, rAdd_left_neg]
  · rw [rLeft_distrib, rTwo_mul, rTwo_mul, rAdd_comm]

end Pillar4Rope

/-! ### Exact `MTPC` 4-Byte Period-2 Copy Separation (`BTree` vs `FF` & Order-1 `HMM`) -/

/-- Exact 4-bit period-2 copy distribution scaled by `16`:
    weight `4` on the 4 states `(x0, x1, x0, x1)`, weight `0` on the other 12 states. -/
def mtpcTargetWeight (b0 b1 b2 b3 : Bool) : Nat :=
  if b0 == b2 && b1 == b3 then 4 else 0

/-- Uniform weight scaled by `16` (exact MLE for BOTH fully factorized `FF` AND order-1 `HMM`). -/
def mtpcUniformWeight (_ _ _ _ : Bool) : Nat := 1

def allBool4 : List (Bool × Bool × Bool × Bool) :=
  [false, true].flatMap fun b0 =>
    [false, true].flatMap fun b1 =>
      [false, true].flatMap fun b2 =>
        [false, true].map fun b3 => (b0, b1, b2, b3)

def listSumNat : List Nat → Nat
  | []      => 0
  | x :: xs => x + listSumNat xs

/-- Adjacent pair marginals (all 3 adjacent slots `(0,1)`, `(1,2)`, `(2,3)`). -/
def adjMarginal (slot : Fin 3) (a b : Bool) : Nat :=
  listSumNat (allBool4.map fun (b0, b1, b2, b3) =>
    let pair := match slot with
      | ⟨0, _⟩ => (b0, b1)
      | ⟨1, _⟩ => (b1, b2)
      | ⟨2, _⟩ => (b2, b3)
    if pair == (a, b) then mtpcTargetWeight b0 b1 b2 b3 else 0)

def specOverlap (q : Bool → Bool → Bool → Bool → Nat) : Nat :=
  listSumNat (allBool4.map fun (b0, b1, b2, b3) =>
    Nat.min (mtpcTargetWeight b0 b1 b2 b3) (q b0 b1 b2 b3))

/-- **THEOREM P4.5 (Exact `MTPC` 4-Bit Period-2 Copy Overlap Separation):**
    On the 4-bit period-2 copy distribution `(x0, x1, x0, x1)` (scaled total mass `16`):
    1. Every adjacent pair marginal `(x0,x1)`, `(x1,x2)`, `(x2,x3)` equals `4` (`4/16 = 1/4`).
    2. Scaled overlap (`sum min(p, q)`):
       - uniform draft (`1/16` per state): exact `4` (`4/16 = 1/4`),
       - target copy distribution (`4/16` on the 4 copy states): exact `16` (`16/16 = 1`),
         an exact `4x` ratio (`4 * 4 = 16`). -/
theorem mtpc_period2_copy_separation :
    listSumNat (allBool4.map fun (b0, b1, b2, b3) => mtpcTargetWeight b0 b1 b2 b3) = 16 ∧
    (∀ slot : Fin 3, ∀ a b : Bool, adjMarginal slot a b = 4) ∧
    specOverlap mtpcUniformWeight = 4 ∧
    specOverlap mtpcTargetWeight = 16 ∧
    4 * specOverlap mtpcUniformWeight = specOverlap mtpcTargetWeight := by
  decide

end SedenionCavityRopeObstructionsCore
