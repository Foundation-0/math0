import Init

/-!
# HodgeTenslotE7GaussBonnetCore

Pure-`Init` Lean 4 formalization of four independent mathematical pillars:
1. **Ten-Slot Integral Hodge Problem (`m = 5, C_5 = 42`) and Principal Minors:**
   exact `m = 5` variety-dimension wall (`dim P(ker ev) = 25 > 16 = (m - 1)^2`,
   universal for all `m >= 5`), universal DVR symmetric/skew principal-minor
   collapse vs. universal cyclic-shift balancing impossibility, exhaustive
   `m = 2` Bruhat-Tits `H/P` quotients (`p = 2` trivalent and `p = 3` 4-star),
   exact 6-pin evaluation rank `16` (`dim ker = 26`) with explicit `P_3`-kernel
   abelian fivefold witness, and the `p = 2` ten-leaf Bruhat-Tits
   `1 -> 36 -> 41 -> 42` staircase closed by a single tree-aligned twisted
   quartic separating word `w = 51` (while the unaligned quartic fails mod `2^19`).
2. **Plucker-SWAP Identity, `O(n^2 4^n)` Kronecker Polynomial Butterfly, and
   Rank-`R` Retrieval Wall:**
   universal `CR R` 1-qubit and `n`-bit Plucker-SWAP identity
   `sum_i A_i = (I - E)^{otimes n} = SWAP^{otimes n}` (`total = Tr(W1 W2)`),
   universal `n`-stage Kronecker polynomial butterfly equivalence, universal
   complexity collapse `n(n+1) 4^n < 2^n 16^n` (`6,241x` at `n = 6`,
   `233,016x` at `n = 8`), bilinear projection collapse with constant-value
   cancellation, and universal fraction-free rank-`R` factorization wall
   (`A B != d I_{R+1}` for `d != 0`, specialized to `R = 16 -> N = 17`).
3. **Exceptional `E_7` / Minuscule `56` Anatomy under `W_8/4`, Universal
   `sigma`-Hermitian Toeplitz `det_Z = 0`, and `F_3^2` Caps:**
   exact `W_8/4 : 2 D_8^+ -> Lambda(H_8)` image of `E_7` (`126 = 8 + 118`),
   minuscule `56` (`4 + 52`), and the 8 Serre II perpendicular subsystems
   (`4` even-parity `A_1^4` with `0` axes vs. `4` odd-parity `D_4` splitting
   `1 + 3`), universal Leibniz determinant transpose invariance and Galois
   `im(det M) = 0` for all `n` and all `sigma`-Hermitian Toeplitz matrices,
   KNS `E_7/E_8` leading exponents, and exhaustive `F_3^2` `54`-cap / signed
   Sidon ceiling `4`.
4. **Combinatorial Myers-Gauss-Bonnet `(p, d)` Phase Transition and
   Center-Block `B = J_{2k} - P_{2k}` Spectrum:**
   universal Euler / double-counting bounds (`p = 3, 4` finite, `p = 5`
   unique flatness wall `d = 12`, sharp `S^2` ceilings `V <= 72` at `d = 10`
   and `V <= 156` at `d = 11`), universal rational angle-window equivalence
   `d < 12`, explicit `140`-triangle stellated truncated dodecahedron
   (`V = 72, E = 210, F = 140, chi = 2`), explicit `L = 3` stellated
   `(3.12.12)` flat torus (`V = 63, E = 189, F = 126, chi = 0`) plus
   universal `L`-family, and universal `B_k = J_{2k} - P_{2k}` spectrum
   forcing `k = 1` over `Int`.

Pure-`Init` Lean 4 formalization with standard axioms only and no external dependencies.
-/

namespace HodgeTenslotE7GaussBonnet

-- ============================================================================
-- Section 0: Pure-Init Commutative Ring, Balanced Trees, and Exact Helpers
-- ============================================================================

class CR (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_comm : ∀ a b : R, add a b = add b a
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  zero_add : ∀ a : R, add zero a = a
  add_left_neg : ∀ a : R, add (neg a) a = zero
  mul_comm : ∀ a b : R, mul a b = mul b a
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)

section CRFacts
variable {R : Type} [CR R]

def rsub (a b : R) : R := CR.add a (CR.neg b)

theorem cr_add_zero (a : R) : CR.add a CR.zero = a := by
  rw [CR.add_comm, CR.zero_add]

theorem cr_add_right_neg (a : R) : CR.add a (CR.neg a) = CR.zero := by
  rw [CR.add_comm, CR.add_left_neg]

theorem cr_mul_one (a : R) : CR.mul a CR.one = a := by
  rw [CR.mul_comm, CR.one_mul]

theorem cr_right_distrib (a b c : R) : CR.mul (CR.add a b) c = CR.add (CR.mul a c) (CR.mul b c) := by
  rw [CR.mul_comm, CR.left_distrib, CR.mul_comm c a, CR.mul_comm c b]

theorem cr_add_left_cancel {a b c : R} (h : CR.add a b = CR.add a c) : b = c := by
  have h1 : CR.add (CR.neg a) (CR.add a b) = CR.add (CR.neg a) (CR.add a c) := by rw [h]
  rw [← CR.add_assoc, ← CR.add_assoc, CR.add_left_neg, CR.zero_add, CR.zero_add] at h1
  exact h1

theorem cr_mul_zero (a : R) : CR.mul a CR.zero = CR.zero := by
  have h : CR.add (CR.mul a CR.zero) (CR.mul a CR.zero) = CR.add (CR.mul a CR.zero) CR.zero := by
    rw [← CR.left_distrib, CR.zero_add, cr_add_zero]
  exact cr_add_left_cancel h

theorem cr_zero_mul (a : R) : CR.mul CR.zero a = CR.zero := by
  rw [CR.mul_comm, cr_mul_zero]

theorem cr_neg_unique {a b : R} (h : CR.add a b = CR.zero) : b = CR.neg a := by
  apply cr_add_left_cancel (a := a)
  rw [h, cr_add_right_neg]

theorem cr_neg_zero : CR.neg (CR.zero : R) = CR.zero := by
  symm
  exact cr_neg_unique (CR.zero_add CR.zero)

theorem cr_neg_neg (a : R) : CR.neg (CR.neg a) = a := by
  symm
  exact cr_neg_unique (CR.add_left_neg a)

theorem cr_neg_add (a b : R) : CR.neg (CR.add a b) = CR.add (CR.neg a) (CR.neg b) := by
  symm
  apply cr_neg_unique
  calc
    CR.add (CR.add a b) (CR.add (CR.neg a) (CR.neg b))
      = CR.add a (CR.add b (CR.add (CR.neg a) (CR.neg b))) := by rw [CR.add_assoc]
    _ = CR.add a (CR.add (CR.neg a) (CR.add b (CR.neg b))) := by
        rw [← CR.add_assoc b (CR.neg a) (CR.neg b), CR.add_comm b (CR.neg a), CR.add_assoc]
    _ = CR.add (CR.add a (CR.neg a)) (CR.add b (CR.neg b)) := by rw [← CR.add_assoc]
    _ = CR.zero := by rw [cr_add_right_neg, cr_add_right_neg, CR.zero_add]

theorem cr_mul_neg (a b : R) : CR.mul a (CR.neg b) = CR.neg (CR.mul a b) := by
  apply cr_neg_unique
  rw [← CR.left_distrib, cr_add_right_neg, cr_mul_zero]

theorem cr_neg_mul (a b : R) : CR.mul (CR.neg a) b = CR.neg (CR.mul a b) := by
  rw [CR.mul_comm, cr_mul_neg, CR.mul_comm]

theorem cr_neg_mul_neg (a b : R) : CR.mul (CR.neg a) (CR.neg b) = CR.mul a b := by
  rw [cr_neg_mul, cr_mul_neg, cr_neg_neg]

theorem cr_sub_self (a : R) : rsub a a = CR.zero := cr_add_right_neg a

theorem cr_sub_zero (a : R) : rsub a CR.zero = a := by
  unfold rsub
  rw [cr_neg_zero, cr_add_zero]

theorem cr_zero_sub (a : R) : rsub CR.zero a = CR.neg a := by
  unfold rsub
  rw [CR.zero_add]

def finSum {n : Nat} (f : Fin n → R) : R :=
  match n with
  | 0 => CR.zero
  | m + 1 => CR.add (finSum (fun i : Fin m => f i.castSucc)) (f ⟨m, Nat.lt_succ_self m⟩)

theorem finSum_congr {n : Nat} {f g : Fin n → R} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h ⟨m, Nat.lt_succ_self m⟩]

theorem finSum_zero {n : Nat} : finSum (fun _ : Fin n => (CR.zero : R)) = CR.zero := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [finSum]
    rw [ih, CR.zero_add]

theorem finSum_add {n : Nat} (f g : Fin n → R) :
    finSum (fun i => CR.add (f i) (g i)) = CR.add (finSum f) (finSum g) := by
  induction n with
  | zero =>
    simp only [finSum]
    rw [CR.zero_add]
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    calc
      CR.add (CR.add (finSum (fun i : Fin m => f i.castSucc)) (finSum (fun i : Fin m => g i.castSucc)))
             (CR.add (f ⟨m, Nat.lt_succ_self m⟩) (g ⟨m, Nat.lt_succ_self m⟩))
        = CR.add (finSum (fun i : Fin m => f i.castSucc))
                 (CR.add (finSum (fun i : Fin m => g i.castSucc))
                         (CR.add (f ⟨m, Nat.lt_succ_self m⟩) (g ⟨m, Nat.lt_succ_self m⟩))) := by
            rw [CR.add_assoc]
      _ = CR.add (finSum (fun i : Fin m => f i.castSucc))
                 (CR.add (f ⟨m, Nat.lt_succ_self m⟩)
                         (CR.add (finSum (fun i : Fin m => g i.castSucc)) (g ⟨m, Nat.lt_succ_self m⟩))) := by
            rw [← CR.add_assoc (finSum (fun i : Fin m => g i.castSucc)),
                CR.add_comm (finSum (fun i : Fin m => g i.castSucc)) (f ⟨m, Nat.lt_succ_self m⟩),
                CR.add_assoc]
      _ = CR.add (CR.add (finSum (fun i : Fin m => f i.castSucc)) (f ⟨m, Nat.lt_succ_self m⟩))
                 (CR.add (finSum (fun i : Fin m => g i.castSucc)) (g ⟨m, Nat.lt_succ_self m⟩)) := by
            rw [← CR.add_assoc]

theorem finSum_neg {n : Nat} (f : Fin n → R) :
    finSum (fun i => CR.neg (f i)) = CR.neg (finSum f) := by
  induction n with
  | zero =>
    simp only [finSum]
    rw [cr_neg_zero]
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), cr_neg_add]

theorem finSum_mul_left {n : Nat} (c : R) (f : Fin n → R) :
    CR.mul c (finSum f) = finSum (fun i => CR.mul c (f i)) := by
  induction n with
  | zero =>
    simp only [finSum]
    exact cr_mul_zero c
  | succ m ih =>
    simp only [finSum]
    rw [CR.left_distrib, ih (fun i => f i.castSucc)]

theorem finSum_mul_right {n : Nat} (f : Fin n → R) (c : R) :
    CR.mul (finSum f) c = finSum (fun i => CR.mul (f i) c) := by
  rw [CR.mul_comm, finSum_mul_left]
  exact finSum_congr (fun i => CR.mul_comm c (f i))

theorem finSum_swap {m n : Nat} (f : Fin m → Fin n → R) :
    finSum (fun i : Fin m => finSum (fun j : Fin n => f i j)) =
    finSum (fun j : Fin n => finSum (fun i : Fin m => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    symm
    exact finSum_zero
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i j => f i.castSucc j)]
    rw [← finSum_add]

def finMulOfNat (k : Nat) (a : R) : R :=
  match k with
  | 0 => CR.zero
  | m + 1 => CR.add (finMulOfNat m a) a

theorem finSum_const {n : Nat} (c : R) :
    finSum (fun _ : Fin n => c) = finMulOfNat n c := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [finSum, finMulOfNat]
    rw [ih]

end CRFacts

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

-- Balanced binary tree of depth d (2^d leaves) for fast zero-indexing kernel checks
inductive Tree (α : Type) : Nat → Type
  | leaf : α → Tree α 0
  | node {d : Nat} : Tree α d → Tree α d → Tree α (d + 1)

def treeBuild {α : Type} : (d : Nat) → (Nat → α) → Tree α d
  | 0, f => Tree.leaf (f 0)
  | k + 1, f => Tree.node (treeBuild k (fun w => f (2 * w))) (treeBuild k (fun w => f (2 * w + 1)))

def treeGet {α : Type} : {d : Nat} → Tree α d → Nat → α
  | 0, Tree.leaf x, _ => x
  | _ + 1, Tree.node l r, w =>
    match w % 2 == 0 with
    | true => treeGet l (w / 2)
    | false => treeGet r (w / 2)

def treeAll {α : Type} (p : α → Bool) : {d : Nat} → Tree α d → Bool
  | 0, Tree.leaf x => p x
  | _ + 1, Tree.node l r =>
    match treeAll p l with
    | true => treeAll p r
    | false => false

def treePairStep (x0 y0 x1 y1 : Int) : {m : Nat} → Tree Int m → Tree Int m → Tree Int m × Tree Int m
  | 0, Tree.leaf vf, Tree.leaf ve => (Tree.leaf (x0 * ve + y0 * vf), Tree.leaf (x1 * ve + y1 * vf))
  | _ + 1, Tree.node fl fr, Tree.node el er =>
    let (nl0, nr0) := treePairStep x0 y0 x1 y1 fl el
    let (nl1, nr1) := treePairStep x0 y0 x1 y1 fr er
    (Tree.node nl0 nl1, Tree.node nr0 nr1)

def treeTransformBit (bit : Nat) (x0 y0 x1 y1 : Int) : {d : Nat} → Tree Int d → Tree Int d
  | 0, Tree.leaf v => Tree.leaf v
  | _ + 1, Tree.node l r =>
    match bit with
    | 0 =>
      let (nl, nr) := treePairStep x0 y0 x1 y1 l r
      Tree.node nl nr
    | b + 1 => Tree.node (treeTransformBit b x0 y0 x1 y1 l) (treeTransformBit b x0 y0 x1 y1 r)

def intNonneg (x : Int) : Bool :=
  match x with
  | Int.ofNat _ => true
  | Int.negSucc _ => false

-- Exact rational fraction helper for small matrix determinants (zero floats)
structure QFrac where
  num : Int
  den : Nat
  deriving DecidableEq

def qNorm (n : Int) (d : Int) : QFrac :=
  match d == 0 with
  | true => ⟨0, 1⟩
  | false =>
    let (n1, d1) :=
      match intNonneg d with
      | true => (n, d.toNat)
      | false => (-n, (-d).toNat)
    let g := Nat.gcd n1.natAbs d1
    match g == 0 with
    | true => ⟨0, 1⟩
    | false => ⟨n1 / (g : Int), d1 / g⟩

def qOfInt (n : Int) : QFrac := ⟨n, 1⟩
def qAdd (a b : QFrac) : QFrac := qNorm (a.num * (b.den : Int) + b.num * (a.den : Int)) ((a.den * b.den : Nat) : Int)
def qSub (a b : QFrac) : QFrac := qNorm (a.num * (b.den : Int) - b.num * (a.den : Int)) ((a.den * b.den : Nat) : Int)
def qMul (a b : QFrac) : QFrac := qNorm (a.num * b.num) ((a.den * b.den : Nat) : Int)
def qDiv (a b : QFrac) : QFrac := qNorm (a.num * (b.den : Int)) ((a.den : Int) * b.num)
def qNeg (a : QFrac) : QFrac := ⟨-a.num, a.den⟩

def detQFindPiv : Nat → List (List QFrac) → Option (Nat × List QFrac)
  | _, [] => none
  | idx, r :: rs =>
    match r with
    | [] => none
    | x :: _ =>
      match x.num == 0 with
      | false => some (idx, r)
      | true => detQFindPiv (idx + 1) rs

def detQElim (pivIdx : Nat) (pv : QFrac) (pvTail : List QFrac) (idx : Nat) : List (List QFrac) → List (List QFrac)
  | [] => []
  | r :: rs =>
    match idx == pivIdx with
    | true => detQElim pivIdx pv pvTail (idx + 1) rs
    | false =>
      match r with
      | [] => detQElim pivIdx pv pvTail (idx + 1) rs
      | x :: xTail =>
        let newRow :=
          match x.num == 0 with
          | true => xTail
          | false =>
            let fac := qDiv x pv
            List.zipWith (fun a b => qSub a (qMul fac b)) xTail pvTail
        newRow :: detQElim pivIdx pv pvTail (idx + 1) rs

def detQAux : Nat → List (List QFrac) → QFrac → QFrac
  | 0, _, acc => acc
  | _ + 1, [], acc => acc
  | fuel + 1, rows, acc =>
    match detQFindPiv 0 rows with
    | none => ⟨0, 1⟩
    | some (pivIdx, pivRow) =>
      match pivRow with
      | [] => ⟨0, 1⟩
      | pv :: pvTail =>
        let signAcc := match pivIdx % 2 == 0 with | true => acc | false => qNeg acc
        let nextAcc := qMul signAcc pv
        detQAux fuel (detQElim pivIdx pv pvTail 0 rows) nextAcc

def detQ (m : List (List QFrac)) : QFrac :=
  detQAux m.length m (qOfInt 1)

-- ============================================================================
-- PILLAR 1: Ten-Slot Integral Hodge Problem (m = 5, C_5 = 42) & Principal Minors
-- ============================================================================

-- Exact Catalan numbers via Segner convolution recurrence (fuel-indexed, structural)
def catalanSum (c : Nat → Nat) : Nat → Nat → Nat
  | 0, m => c 0 * c m
  | k + 1, m => catalanSum c k m + c (k + 1) * c (m - (k + 1))

def catalanFuel : Nat → Nat → Nat
  | 0, _ => 1
  | _ + 1, 0 => 1
  | fuel + 1, m + 1 => catalanSum (catalanFuel fuel) m m

def catalan (m : Nat) : Nat := catalanFuel m m

theorem catalanSum_congr {f g : Nat → Nat} (m k : Nat) (h : ∀ i, i ≤ m → f i = g i) (hk : k ≤ m) :
    catalanSum f k m = catalanSum g k m := by
  induction k with
  | zero =>
    simp only [catalanSum]
    rw [h 0 (Nat.zero_le m), h m (Nat.le_refl m)]
  | succ j ih =>
    simp only [catalanSum]
    rw [ih (by omega), h (j + 1) hk, h (m - (j + 1)) (by omega)]

theorem catalanFuel_eq : ∀ (f1 f2 m : Nat), m ≤ f1 → m ≤ f2 → catalanFuel f1 m = catalanFuel f2 m := by
  intro f1
  induction f1 with
  | zero =>
    intro f2 m h1 _
    have hm : m = 0 := by omega
    subst hm
    cases f2 <;> rfl
  | succ k1 ih =>
    intro f2 m h1 h2
    cases m with
    | zero => cases f2 <;> rfl
    | succ m' =>
      cases f2 with
      | zero => omega
      | succ k2 =>
        simp only [catalanFuel]
        exact catalanSum_congr m' m' (fun i hi => ih k2 i (by omega) (by omega)) (Nat.le_refl m')

theorem catalan_succ (m : Nat) : catalan (m + 1) = catalanSum catalan m m := by
  unfold catalan
  simp only [catalanFuel]
  exact catalanSum_congr m m (fun i hi => catalanFuel_eq m i i hi (Nat.le_refl i)) (Nat.le_refl m)

theorem catalanSum_ge_first (c : Nat → Nat) (k m : Nat) :
    c 0 * c m ≤ catalanSum c k m := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    simp only [catalanSum]
    omega

theorem catalan_succ_ge_double (m : Nat) (hm : 1 ≤ m) :
    2 * catalan m ≤ catalan (m + 1) := by
  cases m with
  | zero => omega
  | succ k =>
    have hsum : catalan (k + 1 + 1) = catalanSum catalan k (k + 1) + catalan (k + 1) * catalan 0 := by
      rw [catalan_succ (k + 1)]
      simp only [catalanSum]
      have hsub : k + 1 - (k + 1) = 0 := Nat.sub_self (k + 1)
      rw [hsub]
    have hfirst := catalanSum_ge_first catalan k (k + 1)
    have hc0 : catalan 0 = 1 := rfl
    rw [hc0, Nat.one_mul] at hfirst
    rw [hc0, Nat.mul_one] at hsum
    omega

/-- **Theorem 1.1 (Exact `m = 5` Variety-Dimension Wall & Universal `m >= 5` Deficit).**
    The projective dimension of the `(m+1)`-pin evaluation kernel `C_m - 2^(m-1) - 1`
    stays at or below the abelian variety dimension `(m - 1)^2` for `m <= 4`
    (deficit `-4` at `m = 4`), crosses sharply to `+9` (`25 > 16`) at `m = 5`,
    and stays strictly positive for ALL `m >= 5`. -/
theorem catalan_variety_deficit_phase_transition :
    (catalan 2 = 2 ∧ catalan 3 = 5 ∧ catalan 4 = 14 ∧ catalan 5 = 42 ∧ catalan 6 = 132 ∧ catalan 7 = 429) ∧
    (catalan 4 - 2 ^ 3 - 1 + 4 = (4 - 1) ^ 2) ∧
    (catalan 5 - 2 ^ 4 - 1 = (5 - 1) ^ 2 + 9) ∧
    (∀ m : Nat, 5 ≤ m → 2 ^ (m - 1) + (m - 1) ^ 2 + 1 < catalan m) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  have hstep : ∀ d : Nat, 2 ^ (4 + d) + (4 + d) ^ 2 + 1 < catalan (5 + d) := by
    intro d
    induction d with
    | zero =>
      have hc5 : catalan 5 = 42 := by decide
      rw [hc5]
      omega
    | succ k ih =>
      have h2 : 2 * catalan (5 + k) ≤ catalan (5 + (k + 1)) := by
        have hstep1 := catalan_succ_ge_double (5 + k) (by omega)
        have hadd : (5 + k) + 1 = 5 + (k + 1) := by omega
        rw [hadd] at hstep1
        exact hstep1
      have hpow : 2 ^ (4 + (k + 1)) = 2 * 2 ^ (4 + k) := by
        have heq : 4 + (k + 1) = (4 + k) + 1 := by omega
        rw [heq, Nat.pow_succ]
        omega
      have hsq : (4 + (k + 1)) ^ 2 + 1 ≤ 2 * ((4 + k) ^ 2) + 2 := by
        have h1 : (4 + (k + 1)) ^ 2 = (4 + k) * (4 + k) + 2 * (4 + k) + 1 := by
          have : 4 + (k + 1) = (4 + k) + 1 := by omega
          rw [this, Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul,
              Nat.add_mul, Nat.mul_add, Nat.mul_add]
          omega
        have h2p : (4 + k) ^ 2 = (4 + k) * (4 + k) := by
          rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
        have hmul : 2 * (4 + k) ≤ (4 + k) * (4 + k) := Nat.mul_le_mul_right (4 + k) (by omega)
        omega
      omega
  intro m hm
  have := hstep (m - 5)
  have h1 : 4 + (m - 5) = m - 1 := by omega
  have h2 : 5 + (m - 5) = m := by omega
  rw [h1, h2] at this
  exact this

-- Abstract discrete valuation on a commutative ring (none = +infinity, some z = z)
structure DVRVal (R : Type) [CR R] where
  val : R → Option Int
  val_zero : val CR.zero = none
  val_neg : ∀ x, val (CR.neg x) = val x
  val_mul : ∀ x y, val (CR.mul x y) =
    match val x, val y with
    | some a, some b => some (a + b)
    | _, _ => none
  val_add_ge : ∀ x y (k : Int),
    (∀ a, val x = some a → k ≤ a) →
    (∀ b, val y = some b → k ≤ b) →
    ∀ c, val (CR.add x y) = some c → k ≤ c

def valGe {R : Type} [CR R] (V : DVRVal R) (x : R) (k : Int) : Prop :=
  ∀ a, V.val x = some a → k ≤ a

/-- **Theorem 1.2 (Universal DVR Symmetric & Skew-Symmetric Principal-Minor Collapse).**
    Over ANY discrete valuation ring and ANY matrix size `n`, if `M` is symmetric or
    skew-symmetric and all `1x1` and `2x2` principal minors are integral (`v >= 0`),
    then EVERY entry `M i j` is already integral (`v(M i j) >= 0`, balancing weight `w = 0`). -/
theorem principal_minors_symmetric_skew_collapse {R : Type} [CR R] (V : DVRVal R)
    {n : Nat} (M : Fin n → Fin n → R)
    (hsym : (∀ i j, M j i = M i j) ∨ (∀ i j, M j i = CR.neg (M i j)))
    (h1 : ∀ i, valGe V (M i i) 0)
    (h2 : ∀ i j, valGe V (rsub (CR.mul (M i i) (M j j)) (CR.mul (M i j) (M j i))) 0) :
    ∀ i j, valGe V (M i j) 0 := by
  intro i j a ha
  have hdiag : valGe V (CR.mul (M i i) (M j j)) 0 := by
    intro c hc
    rw [V.val_mul] at hc
    cases hmi : V.val (M i i) with
    | none => rw [hmi] at hc; cases hc
    | some ai =>
      cases hmj : V.val (M j j) with
      | none => rw [hmi, hmj] at hc; cases hc
      | some aj =>
        rw [hmi, hmj] at hc
        cases hc
        have hi := h1 i ai hmi
        have hj := h1 j aj hmj
        omega
  have hminor := h2 i j
  have hprod : valGe V (CR.mul (M i j) (M j i)) 0 := by
    intro c hc
    have heq : CR.mul (M i j) (M j i) =
        CR.add (CR.mul (M i i) (M j j))
               (CR.neg (rsub (CR.mul (M i i) (M j j)) (CR.mul (M i j) (M j i)))) := by
      unfold rsub
      rw [cr_neg_add, cr_neg_neg, ← CR.add_assoc, cr_add_right_neg, CR.zero_add]
    rw [heq] at hc
    apply V.val_add_ge _ _ 0 hdiag _ c hc
    intro b hb
    rw [V.val_neg] at hb
    exact hminor b hb
  have hsq : V.val (CR.mul (M i j) (M j i)) = some (a + a) := by
    cases hsym with
    | inl hs =>
      rw [hs i j, V.val_mul, ha]
    | inr hk =>
      rw [hk i j, cr_mul_neg, V.val_neg, V.val_mul, ha]
  have h2a : 0 ≤ a + a := hprod (a + a) hsq
  omega

-- Cyclic-shift matrix C_n(1/5) rational determinant & proper minor check
def cyclicShiftEntry (n : Nat) (r c : Nat) : QFrac :=
  match r + 1 == c with
  | true => ⟨1, 1⟩
  | false =>
    match (r + 1 == n) && (c == 0) with
    | true => ⟨1, 5⟩
    | false => ⟨0, 1⟩

def subMatrixQ (n : Nat) (idxs : List Nat) : List (List QFrac) :=
  idxs.map (fun r => idxs.map (fun c => cyclicShiftEntry n r c))

def allNonemptyProperSubsets (n : Nat) : List (List Nat) :=
  let rec go : Nat → List (List Nat)
    | 0 => [[]]
    | k + 1 =>
      let prev := go k
      prev ++ prev.map (fun s => s ++ [k])
  (go n).filter (fun s => (s.length != 0) && (s.length != n))

def checkCyclicSharp (n : Nat) : Bool :=
  let subs := allNonemptyProperSubsets n
  let allZero := subs.all (fun s => detQ (subMatrixQ n s) == ⟨0, 1⟩)
  let full := detQ (subMatrixQ n (List.range n))
  let expected : QFrac := match (n - 1) % 2 == 0 with | true => ⟨1, 5⟩ | false => ⟨-1, 5⟩
  allZero && (subs.length == 2 ^ n - 2) && (full == expected)

/-- **Theorem 1.3 (Universal Cyclic-Shift Balancing Impossibility & `n = 2..6` Exact Sharpness).**
    For ALL `n >= 2`, no diagonal integer weights `w : Fin n -> Int` can make `C_n(p^{-1})`
    integral (`0 <= -1` telescoping contradiction), while for `n = 2..6` all `2^n - 2` proper
    principal minors of `C_n(1/5)` equal `0` and `det C_n(1/5) = (-1)^(n-1) / 5`. -/
theorem principal_minors_cyclic_shift_impossibility :
    (∀ (n : Nat) (hn : 2 ≤ n) (w : Fin n → Int),
      (∀ (i : Nat) (hi : i + 1 < n), 0 ≤ w ⟨i, by omega⟩ - w ⟨i + 1, hi⟩) →
      0 ≤ w ⟨n - 1, by omega⟩ - w ⟨0, by omega⟩ - 1 → False) ∧
    (checkCyclicSharp 2 = true ∧ checkCyclicSharp 3 = true ∧
     checkCyclicSharp 4 = true ∧ checkCyclicSharp 5 = true ∧ checkCyclicSharp 6 = true) := by
  constructor
  · intro n hn w hstep hwrap
    have hmono : ∀ (k : Nat) (hk : k < n), w ⟨k, hk⟩ ≤ w ⟨0, by omega⟩ := by
      intro k
      induction k with
      | zero => intro _; exact Int.le_refl _
      | succ j ih =>
        intro hj
        have hprev := ih (by omega)
        have hs := hstep j hj
        omega
    have hlast := hmono (n - 1) (by omega)
    omega
  · decide

-- Noncrossing matchings on {0, ..., n - 1} (top-level structural recursion, zero let-rec)
def shiftPairs (off : Nat) (ps : List (Nat × Nat)) : List (Nat × Nat) :=
  ps.map (fun (a, b) => (a + off, b + off))

def noncrossingLoop (recFn : Nat → List (List (Nat × Nat))) (n j : Nat) : Nat → List (List (Nat × Nat))
  | 0 => []
  | s + 1 =>
    let here :=
      match Nat.blt j n with
      | true =>
        let lefts := recFn (j - 1)
        let rights := recFn (n - 1 - j)
        lefts.flatMap (fun L =>
          rights.map (fun R =>
            (0, j) :: shiftPairs 1 L ++ shiftPairs (j + 1) R))
      | false => []
    here ++ noncrossingLoop recFn n (j + 2) s

def noncrossingAux : Nat → Nat → List (List (Nat × Nat))
  | 0, _ => []
  | _ + 1, 0 => [[]]
  | fuel + 1, n => noncrossingLoop (noncrossingAux fuel) n 1 (n / 2)

def noncrossingMatchings (n : Nat) : List (List (Nat × Nat)) :=
  noncrossingAux (n + 1) n

def det2 (a b : Int × Int) : Int := a.1 * b.2 - a.2 * b.1

def bitAt (w i : Nat) : Nat := (w / (2 ^ i)) % 2

def slotVec (slots : List ((Int × Int) × (Int × Int))) (i w : Nat) : Int × Int :=
  match slots.getD i ((1, 0), (0, 1)) with
  | (b0, b1) => match bitAt w i == 0 with | true => b0 | false => b1

def evalMatchingWord (m : List (Nat × Nat)) (slots : List ((Int × Int) × (Int × Int))) (w : Nat) : Int :=
  match m with
  | [] => 1
  | (a, b) :: rest => det2 (slotVec slots a w) (slotVec slots b w) * evalMatchingWord rest slots w

-- Exhaustive m = 2 Bruhat-Tits checks (ex:trivalent at p=2 & 4-star at p=3)
def slotsTriv : List ((Int × Int) × (Int × Int)) :=
  [((2, 0), (0, 1)), ((1, 1), (0, 2)), ((1, 0), (0, 4)), ((1, 2), (0, 4))]

def slotsStar4P3 : List ((Int × Int) × (Int × Int)) :=
  [((1, 0), (0, 3)), ((1, 1), (0, 3)), ((1, 2), (0, 3)), ((0, 1), (3, 0))]

def evalAbelianSurfaceY (slots : List ((Int × Int) × (Int × Int))) (w : Nat) : Int :=
  -- Y = [(1,1),(1,-1),(1,0),(0,1)]: 6 balanced 2x2 minors
  let w0 := slotVec slots 0 w
  let w1 := slotVec slots 1 w
  let w2 := slotVec slots 2 w
  let w3 := slotVec slots 3 w
  let rows : List (List QFrac) := [
    [qOfInt w0.1, qOfInt w0.2, qOfInt w0.1, qOfInt w0.2],
    [qOfInt w1.1, qOfInt w1.2, qOfInt (-w1.1), qOfInt (-w1.2)],
    [qOfInt w2.1, qOfInt w2.2, qOfInt 0, qOfInt 0],
    [qOfInt 0, qOfInt 0, qOfInt w3.1, qOfInt w3.2]
  ]
  (detQ rows).num

def checkM2BruhatTits : Bool :=
  let nc4 := noncrossingMatchings 4
  match nc4 with
  | [m0, m1] =>
    let ws := List.range 16
    -- p = 2 trivalent: P0 raw div by 2 (v2=1), P1 raw primitive (v2=0)
    let p0 := ws.map (fun w => evalMatchingWord m0 slotsTriv w / 2)
    let p1 := ws.map (fun w => evalMatchingWord m1 slotsTriv w)
    let p0Exact := ws.all (fun w => evalMatchingWord m0 slotsTriv w % 2 == 0)
    let pSameMod2 := List.zipWith (fun a b => (a - b) % 2 == 0) p0 p1 |>.all id
    let p0HasOdd := p0.any (fun x => x % 2 != 0)
    let gH2 := List.zipWith (fun a b => (a - b) / 2) p0 p1
    -- Linearly independent mod 2 on words 0 and 1: P0=[0,1], gH2=[1,1]
    let trivIndep := (p0.getD 0 0 % 2 == 0) && (p0.getD 1 0 % 2 != 0) &&
                     (gH2.getD 0 0 % 2 != 0) && (gH2.getD 1 0 % 2 != 0)
    -- Abelian surface Y: raw div by 4 (v2=2), alpha_Y=[1,0] mod 2 on words 0,1 -> closes H_2!
    let yExact := ws.all (fun w => evalAbelianSurfaceY slotsTriv w % 4 == 0)
    let yPrim := ws.map (fun w => evalAbelianSurfaceY slotsTriv w / 4)
    let yCloses := (yPrim.getD 0 0 % 2 != 0) && (yPrim.getD 1 0 % 2 == 0) &&
                   (List.zipWith (fun a b => (a - b) % 2 == 0) yPrim (List.zipWith (· + ·) p0 gH2) |>.all id)
    -- p = 3 4-star: P0 and P1 primitive as-is, (P0 + 2*P1) div by 3, indep mod 3 on words 0,1!
    let s0 := ws.map (fun w => evalMatchingWord m0 slotsStar4P3 w)
    let s1 := ws.map (fun w => evalMatchingWord m1 slotsStar4P3 w)
    let sDiv3 := List.zipWith (fun a b => (a + 2 * b) % 3 == 0) s0 s1 |>.all id
    let gH3 := List.zipWith (fun a b => (a + 2 * b) / 3) s0 s1
    let sIndep := (s0.getD 0 0 % 3 != 0) && (s0.getD 1 0 % 3 == 0) &&
                  (gH3.getD 0 0 % 3 != 0) && (gH3.getD 1 0 % 3 != 0)
    p0Exact && pSameMod2 && p0HasOdd && trivIndep && yExact && yCloses && sDiv3 && sIndep
  | _ => false

/-- **Theorem 1.4 (Exhaustive `m = 2` Bruhat-Tits Quotients: `p = 2` Trivalent & `p = 3` 4-Star).**
    Exhaustively over all `16` words:
    - On the `p = 2` trivalent tree, `P_2` has rank `1` mod `2` (`H_2 / P_2 = Z/2Z`) and the
      explicit abelian surface `Y = [(1,1),(1,-1),(1,0),(0,1)]` closes `H_2` to rank `2/2`.
    - On the `p = 3` 4-star, `P_3` has rank `1` mod `3` while `(P_0 + 2 P_1)/3` is integral
      and lifts the mod-3 rank to `2/2` (`H_3 / P_3 = Z/3Z`). -/
theorem bruhat_tits_m2_trivalent_and_star4_quotients :
    (noncrossingMatchings 4).length = 2 ∧ checkM2BruhatTits = true := by
  decide

-- Ten-slot 6-pin evaluation matrix (rank 16 mod 101) & explicit P_3-kernel witness
def pins6 : List (Int × Int) := [(1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (0, 1)]

def pinWordVec (w4 i : Nat) : Int × Int :=
  match Nat.ble 4 i with
  | true => pins6.getD (i - 4) (0, 1)
  | false => match bitAt w4 i == 0 with | true => (0, 1) | false => (1, 0)

def evalMatchingPin (m : List (Nat × Nat)) (w4 : Nat) : Int :=
  match m with
  | [] => 1
  | (a, b) :: rest => det2 (pinWordVec w4 a) (pinWordVec w4 b) * evalMatchingPin rest w4

def ev16RowIdxs : List Nat := [0, 5, 7, 8, 14, 19, 21, 23, 24, 25, 26, 27, 36, 39, 40, 41]

def ev16InvMod101 : List (List Int) := [
  [0, 47, 51, 0, 0, 82, 0, 18, 0, 0, 0, 1, 24, 88, 84, 0],
  [0, 0, 0, 0, 0, 33, 0, 68, 0, 0, 0, 0, 31, 86, 84, 0],
  [0, 49, 51, 0, 0, 33, 0, 68, 0, 0, 0, 0, 31, 86, 84, 0],
  [0, 0, 0, 0, 0, 84, 0, 17, 0, 0, 0, 0, 33, 85, 84, 0],
  [0, 49, 51, 0, 0, 82, 0, 18, 0, 0, 0, 0, 31, 86, 84, 0],
  [0, 0, 0, 0, 0, 33, 0, 68, 0, 0, 0, 0, 33, 85, 84, 0],
  [0, 50, 51, 0, 0, 33, 0, 68, 0, 0, 0, 0, 33, 85, 84, 0],
  [0, 0, 0, 0, 0, 84, 0, 17, 0, 0, 0, 0, 84, 34, 84, 0],
  [0, 49, 51, 0, 0, 82, 49, 18, 0, 51, 0, 0, 31, 86, 84, 0],
  [0, 0, 0, 0, 0, 33, 50, 68, 0, 51, 0, 0, 33, 85, 84, 0],
  [1, 50, 51, 0, 0, 33, 50, 68, 0, 51, 0, 0, 33, 85, 84, 0],
  [34, 0, 0, 0, 0, 84, 84, 17, 0, 34, 84, 0, 84, 34, 84, 0],
  [1, 50, 51, 0, 1, 83, 50, 18, 0, 51, 0, 0, 33, 85, 84, 0],
  [34, 0, 0, 0, 34, 67, 84, 51, 84, 34, 84, 0, 84, 34, 84, 0],
  [68, 84, 34, 84, 34, 67, 84, 51, 84, 34, 84, 0, 84, 34, 84, 0],
  [3, 0, 0, 0, 59, 42, 28, 38, 21, 24, 49, 0, 21, 38, 63, 80]
]

def mod101 (x : Int) : Int :=
  let r := x % 101
  match intNonneg r with | true => r | false => r + 101

def dotInt (a b : List Int) : Int :=
  match a, b with
  | x :: xs, y :: ys => x * y + dotInt xs ys
  | _, _ => 0

def checkSixPinRank16 : Bool :=
  let nc10 := noncrossingMatchings 10
  let m16 := ev16RowIdxs.map (fun idx =>
    let m := nc10.getD idx []
    (List.range 16).map (fun w4 => mod101 (evalMatchingPin m w4)))
  let colsInv := (List.range 16).map (fun j => ev16InvMod101.map (fun r => r.getD j 0))
  (List.range 16).all (fun i =>
    let rowI := m16.getD i []
    (List.range 16).all (fun j =>
      let colJ := colsInv.getD j []
      mod101 (dotInt rowI colJ) == (match i == j with | true => 1 | false => 0)))

def vKer10x5 : List (List Int) := [
  [1, 0, 0, 1, 0], [0, 1, 0, 0, 1], [0, 0, 1, 1, 0], [1, 1, 0, 0, 1],
  [0, 1, 0, 0, 0], [-1, 1, 1, 0, 0], [-2, 1, 0, 0, 0], [-3, 1, 1, 0, 0],
  [-4, 1, 0, 0, 0], [-1, 0, 1, 0, 0]
]

def tensorRow10 (v : List Int) (w : Int × Int) : List QFrac :=
  v.flatMap (fun c => [qOfInt (c * w.1), qOfInt (c * w.2)])

def evalVKerAtPin (w4 : Nat) : QFrac :=
  let mat := (List.range 10).map (fun i => tensorRow10 (vKer10x5.getD i []) (pinWordVec w4 i))
  detQ mat

def evalVKerAtStdWord (w : Nat) : QFrac :=
  let mat := (List.range 10).map (fun i =>
    let wv : Int × Int := match bitAt w i == 0 with | true => (0, 1) | false => (1, 0)
    tensorRow10 (vKer10x5.getD i []) wv)
  detQ mat

/-- **Theorem 1.5 (Ten-Slot `C_5 = 42` Enumeration, 6-Pin Evaluation Rank `16`, and
    Explicit `P_3`-Kernel Abelian Fivefold Witness).**
    There are exactly `42` noncrossing perfect matchings on `10` slots; their `42 x 16`
    6-pin evaluation matrix has exact rank `16` (`dim ker = 26`); and the explicit `10 x 5`
    `P_3`-kernel abelian fivefold `vKer10x5` vanishes on all `16` pin words yet evaluates to
    `-4 != 0` on the unpinned weight-5 word `w = 115`. -/
theorem ten_slots_noncrossing_and_six_pin_rank :
    (noncrossingMatchings 10).length = 42 ∧
    checkSixPinRank16 = true ∧
    ((List.range 16).all (fun w4 => evalVKerAtPin w4 == ⟨0, 1⟩) = true) ∧
    evalVKerAtStdWord 115 = ⟨-4, 1⟩ := by
  decide

-- Pillar 1.6 & 1.7: p = 2 ten-leaf binary Bruhat-Tits tree (p2_10leaf_bin)
def slotsP2Bin10 : List ((Int × Int) × (Int × Int)) := [
  ((1, 0), (0, 8)), ((1, 2), (0, 8)), ((1, 4), (0, 8)), ((1, 6), (0, 8)),
  ((1, 1), (0, 8)), ((1, 3), (0, 8)), ((1, 5), (0, 8)), ((1, 7), (0, 8)),
  ((0, 1), (4, 0)), ((2, 1), (4, 0))
]

def vdm5 (pts : List (Int × Int)) (idxs : List Nat) : Int :=
  match idxs with
  | [i0, i1, i2, i3, i4] =>
    let p0 := pts.getD i0 (0, 0)
    let p1 := pts.getD i1 (0, 0)
    let p2 := pts.getD i2 (0, 0)
    let p3 := pts.getD i3 (0, 0)
    let p4 := pts.getD i4 (0, 0)
    det2 p0 p1 * det2 p0 p2 * det2 p0 p3 * det2 p0 p4 *
    det2 p1 p2 * det2 p1 p3 * det2 p1 p4 *
    det2 p2 p3 * det2 p2 p4 * det2 p3 p4
  | _ => 0

def sumNatList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNatList xs

-- Direct zero-duplication Vandermonde evaluator on slotsP2Bin10 (structural on rem : Nat, only 5,348 surviving terms across all 1,024 words!)
def evalTQWordRec (pts : List (Int × Int)) (ws : List (Int × Int)) :
    Nat → Nat → List Nat → List Nat → Int → Int
  | 0, need, accIn, accOut, prodW =>
    match need == 0 with
    | false => 0
    | true =>
      let v := vdm5 pts accIn.reverse * vdm5 pts accOut.reverse * prodW
      match (sumNatList accIn - 10) % 2 == 0 with
      | true => v
      | false => -v
  | r + 1, need, accIn, accOut, prodW =>
    let rem := r + 1
    match Nat.blt rem need with
    | true => 0
    | false =>
      let k := 9 - r
      let wv := ws.getD k (0, 0)
      let takeIn :=
        match (need != 0) && (wv.1 != 0) with
        | true => evalTQWordRec pts ws r (need - 1) (k :: accIn) accOut (prodW * wv.1)
        | false => 0
      let takeOut :=
        match (Nat.blt need rem) && (wv.2 != 0) with
        | true => evalTQWordRec pts ws r need accIn (k :: accOut) (prodW * wv.2)
        | false => 0
      takeIn + takeOut

def evalTQWordDirect (pts : List (Int × Int)) (slots : List ((Int × Int) × (Int × Int))) (w : Nat) : Int :=
  let ws := (List.range 10).map (fun i => slotVec slots i w)
  evalTQWordRec pts ws 10 5 [] [] 1

def checkRangeDiv (pts : List (Int × Int)) (dPow : Int) (start : Nat) : Nat → Bool
  | 0 => true
  | s + 1 =>
    match evalTQWordDirect pts slotsP2Bin10 start % dPow == 0 with
    | true => checkRangeDiv pts dPow (start + 1) s
    | false => false

def ptsUnalignedStd : List (Int × Int) :=
  [(1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (0, 1)]

def ptsTreeAligned : List (Int × Int) :=
  [(1, 0), (1, 2), (1, 4), (1, 6), (1, 1), (1, 3), (1, 5), (1, 7), (0, 1), (2, 1)]

def piv41Words : List Nat :=
  [0, 1, 2, 3, 4, 5, 16, 17, 18, 19, 20, 21, 32, 33, 34, 35, 36, 37, 48, 49, 50,
   64, 65, 66, 68, 80, 81, 82, 256, 257, 258, 259, 260, 261, 272, 273, 274, 288, 289, 290, 304]

def v2IntAux : Nat → Int → Nat
  | 0, _ => 0
  | fuel + 1, x =>
    match (x != 0) && (x % 2 == 0) with
    | true => 1 + v2IntAux fuel (x / 2)
    | false => 0

def v2Int (x : Int) : Nat := v2IntAux 64 x

def checkP2DivisorCollapse : Bool :=
  let nc10 := noncrossingMatchings 10
  nc10.all (fun m =>
    let v0 := evalMatchingWord m slotsP2Bin10 0
    let k0 := v2Int v0
    let d0 : Int := (2 ^ k0 : Nat)
    let d1 : Int := (2 ^ (k0 + 1) : Nat)
    let d8 : Int := (2 ^ (k0 + 8) : Nat)
    let w0Odd := (v0 != 0) && (v0 % d0 == 0) && ((v0 / d0) % 2 != 0)
    let restEven := piv41Words.all (fun w =>
      match w == 0 with
      | true => true
      | false => evalMatchingWord m slotsP2Bin10 w % d1 == 0)
    let w51ZeroMod256 := evalMatchingWord m slotsP2Bin10 51 % d8 == 0
    w0Odd && restEven && w51ZeroMod256)

private theorem p2_divisor_collapse_ok : checkP2DivisorCollapse = true := by decide
private theorem tq_std_vals_ok :
    evalTQWordDirect ptsUnalignedStd slotsP2Bin10 0 = -2747267712 ∧
    evalTQWordDirect ptsUnalignedStd slotsP2Bin10 51 = -317089382400 ∧
    (evalTQWordDirect ptsUnalignedStd slotsP2Bin10 51 / (2 ^ 7 : Nat)) % (2 ^ 19 : Nat) = 0 := by decide
private theorem tq_std_div_0 : checkRangeDiv ptsUnalignedStd (2 ^ 7 : Nat) 0 256 = true := by decide
private theorem tq_std_div_1 : checkRangeDiv ptsUnalignedStd (2 ^ 7 : Nat) 256 256 = true := by decide
private theorem tq_std_div_2 : checkRangeDiv ptsUnalignedStd (2 ^ 7 : Nat) 512 256 = true := by decide
private theorem tq_std_div_3 : checkRangeDiv ptsUnalignedStd (2 ^ 7 : Nat) 768 256 = true := by decide
private theorem tq_al_vals_ok :
    evalTQWordDirect ptsTreeAligned slotsP2Bin10 0 = 0 ∧
    evalTQWordDirect ptsTreeAligned slotsP2Bin10 51 = -10627448832 ∧
    evalTQWordDirect ptsTreeAligned slotsP2Bin10 51 / (2 ^ 17 : Nat) = -81081 := by decide
private theorem tq_al_div_0 : checkRangeDiv ptsTreeAligned (2 ^ 17 : Nat) 0 256 = true := by decide
private theorem tq_al_div_1 : checkRangeDiv ptsTreeAligned (2 ^ 17 : Nat) 256 256 = true := by decide
private theorem tq_al_div_2 : checkRangeDiv ptsTreeAligned (2 ^ 17 : Nat) 512 256 = true := by decide
private theorem tq_al_div_3 : checkRangeDiv ptsTreeAligned (2 ^ 17 : Nat) 768 256 = true := by decide

/-- **Theorem 1.6 (`p = 2` Ten-Leaf Divisor Collapse & Tree-Aligned Twisted Quartic Separation at `w = 51`).**
    On `p2_10leaf_bin`:
    - All `42` primitive divisor products `P_2` are congruent to `e_0 mod 2` on all `42` pivot words
      (rank `1` mod `2`) and vanish mod `2^8` at word `w = 51`.
    - The unaligned twisted quartic `V_std` has `2^7 | raw_std` on all `1024` words,
      `raw_std[0] = -2,747,267,712` (`v_2 = 7`), and `raw_std[51] = -317,089,382,400` (`v_2 = 26`,
      hence `0 mod 2^19` after primitive scaling).
    - The tree-aligned twisted quartic `V_aligned` (`y_i = leaf ray`) has `2^17 | raw_al` on ALL
      `1024` words (proving integrality in `H_2`) and `raw_al[51] = -10,627,448,832 = -81,081 * 2^17`
      (`1 mod 2` at `w = 51`). -/
theorem ten_slots_p2_divisor_collapse_and_aligned_tq_separation :
    checkP2DivisorCollapse = true ∧
    (evalTQWordDirect ptsUnalignedStd slotsP2Bin10 0 = -2747267712 ∧
     evalTQWordDirect ptsUnalignedStd slotsP2Bin10 51 = -317089382400 ∧
     (evalTQWordDirect ptsUnalignedStd slotsP2Bin10 51 / (2 ^ 7 : Nat)) % (2 ^ 19 : Nat) = 0 ∧
     checkRangeDiv ptsUnalignedStd (2 ^ 7 : Nat) 0 1024 = true) ∧
    (evalTQWordDirect ptsTreeAligned slotsP2Bin10 0 = 0 ∧
     evalTQWordDirect ptsTreeAligned slotsP2Bin10 51 = -10627448832 ∧
     evalTQWordDirect ptsTreeAligned slotsP2Bin10 51 / (2 ^ 17 : Nat) = -81081 ∧
     checkRangeDiv ptsTreeAligned (2 ^ 17 : Nat) 0 1024 = true) := by
  have hRangeSplit : ∀ (pts : List (Int × Int)) (dPow : Int) (s a b : Nat),
      checkRangeDiv pts dPow s a = true →
      checkRangeDiv pts dPow (s + a) b = true →
      checkRangeDiv pts dPow s (a + b) = true := by
    intro pts dPow s a b
    induction a generalizing s with
    | zero =>
      intro _ hb
      simpa [Nat.zero_add, Nat.add_zero] using hb
    | succ k ih =>
      intro ha hb
      simp only [Nat.succ_add, checkRangeDiv] at ha ⊢
      cases h0 : (evalTQWordDirect pts slotsP2Bin10 s % dPow == 0)
      · rw [h0] at ha; cases ha
      · rw [h0] at ha
        have hadd : s + (k + 1) = (s + 1) + k := by omega
        rw [hadd] at hb
        exact ih (s + 1) ha hb
  have hStdAll : checkRangeDiv ptsUnalignedStd (2 ^ 7 : Nat) 0 1024 = true :=
    hRangeSplit _ _ 0 512 512
      (hRangeSplit _ _ 0 256 256 tq_std_div_0 tq_std_div_1)
      (hRangeSplit _ _ 512 256 256 tq_std_div_2 tq_std_div_3)
  have hAlAll : checkRangeDiv ptsTreeAligned (2 ^ 17 : Nat) 0 1024 = true :=
    hRangeSplit _ _ 0 512 512
      (hRangeSplit _ _ 0 256 256 tq_al_div_0 tq_al_div_1)
      (hRangeSplit _ _ 512 256 256 tq_al_div_2 tq_al_div_3)
  exact ⟨p2_divisor_collapse_ok,
         ⟨tq_std_vals_ok.1, tq_std_vals_ok.2.1, tq_std_vals_ok.2.2, hStdAll⟩,
         ⟨tq_al_vals_ok.1, tq_al_vals_ok.2.1, tq_al_vals_ok.2.2, hAlAll⟩⟩

-- Exact certified 1 -> 36 -> 41 -> 42 staircase on p2_10leaf_bin
def piv36Cols : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25,
   28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40]

def inv36Sparse : List (List Nat) := [
  [0], [3, 7, 10, 14, 16], [3, 14], [23, 27, 28], [5, 7, 9, 10], [17, 18, 20, 22, 26],
  [2, 3, 10], [7, 10, 16, 17, 18, 20, 22, 24, 25, 27], [6, 7, 16, 24, 27], [28],
  [6, 7, 16, 17, 21, 22, 24], [3, 7, 10], [7, 10, 15, 19, 20, 21], [7, 15, 21],
  [9, 10, 11, 12, 17, 18, 19, 20, 21, 23, 26, 27, 28, 32, 34, 35], [9, 10, 11, 12],
  [4, 10, 12], [2, 3, 5, 11, 13, 15, 19, 31, 32, 33], [2, 10, 13, 14, 22, 29, 30],
  [1, 5, 9], [17, 21, 22], [18, 20, 21], [7, 10, 16, 17, 21, 22, 24], [8, 10, 12],
  [7, 10], [20, 21], [21], [21, 23, 27, 28, 34], [10, 11], [12],
  [2, 3, 5, 7, 9, 10, 11, 12, 33], [2, 10, 14, 30], [10],
  [7, 9, 10, 12, 15, 19, 32], [22], [13]
]

def inv41Sparse : List (List Nat) := [
  [0], [3, 7, 10, 14, 16], [3, 14], [23, 27, 28], [5, 7, 9, 10], [17, 18, 20, 22, 26],
  [2, 3, 10], [7, 10, 16, 17, 18, 20, 22, 24, 25, 27], [6, 7, 16, 24, 27], [28],
  [6, 7, 16, 17, 21, 22, 24], [38], [3, 7, 10], [7, 10, 15, 19, 20, 21], [7, 15, 21],
  [9, 10, 11, 12, 17, 18, 19, 20, 21, 23, 26, 27, 28, 32, 34, 35], [9, 10, 11, 12], [37],
  [4, 10, 12], [2, 3, 5, 11, 13, 15, 19, 31, 32, 33], [2, 10, 13, 14, 22, 29, 30],
  [1, 5, 9], [17, 21, 22], [18, 20, 21], [7, 10, 16, 17, 21, 22, 24], [8, 10, 12],
  [6, 7, 8, 9, 10, 16, 17, 21, 22, 24, 40], [6, 7, 9, 12, 16, 17, 21, 22, 24, 39],
  [7, 10], [20, 21], [21], [21, 23, 27, 28, 34], [10, 11], [36], [12],
  [2, 3, 5, 7, 9, 10, 11, 12, 33], [2, 10, 14, 30], [10],
  [7, 9, 10, 12, 15, 19, 32], [22], [13]
]

def pi28Groups : List (List Nat × List Nat × List Nat × List Nat × List (Nat × List Int)) := [
  ([0, 1], [2, 3, 4, 5, 6, 7, 8, 9], [1], [4, 2, 4, 2, 2, 2, 0, 2, 2, 1, 1, 1, 2, 2],
   [(0, [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
    (2, [3, 7, 4, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0]),
    (3, [1, 8, 9, 5, 3, 13, 14, 7, 0, 14, 0, 0, 0, 0]),
    (3, [5, 14, 5, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
    (4, [31, 30, 27, 28, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
    (4, [4, 2, 2, 15, 17, 24, 2, 6, 0, 3, 25, 0, 0, 0]),
    (4, [18, 13, 10, 29, 6, 18, 4, 6, 0, 19, 0, 5, 0, 0]),
    (3, [0, 2, 14, 9, 3, 13, 14, 1, 0, 0, 0, 0, 0, 0]),
    (4, [0, 26, 20, 30, 30, 26, 13, 12, 8, 24, 9, 11, 25, 0]),
    (4, [28, 2, 2, 7, 5, 12, 2, 18, 0, 31, 25, 0, 0, 0]),
    (3, [12, 0, 4, 6, 2, 15, 4, 5, 0, 3, 9, 0, 0, 0]),
    (3, [3, 2, 6, 11, 6, 9, 5, 9, 9, 10, 0, 10, 0, 0]),
    (3, [12, 14, 12, 14, 12, 14, 12, 7, 7, 7, 14, 7, 12, 0]),
    (5, [57, 22, 13, 52, 22, 18, 48, 60, 2, 48, 28, 20, 17, 37])]),
  ([2, 4], [0, 1, 3, 5, 6, 7, 8, 9], [0], [3, 1, 3, 2, 2, 4, 2, 4, 1, 3, 3, 0, 1, 1],
   [(2, [3, 6, 3, 6, 6, 2, 6, 4, 6, 6, 0, 0, 0, 0]),
    (3, [14, 14, 12, 15, 1, 11, 10, 7, 8, 0, 0, 0, 0, 0]),
    (3, [9, 8, 13, 15, 1, 1, 10, 7, 6, 15, 3, 0, 0, 0]),
    (4, [15, 5, 25, 17, 8, 31, 2, 17, 14, 25, 21, 1, 7, 0]),
    (3, [5, 0, 12, 10, 11, 8, 7, 14, 11, 4, 7, 14, 13, 0]),
    (4, [8, 26, 14, 13, 7, 18, 8, 14, 30, 26, 22, 0, 15, 31]),
    (3, [7, 2, 10, 12, 13, 8, 12, 8, 3, 8, 0, 7, 0, 0]),
    (2, [0, 4, 4, 0, 2, 3, 1, 0, 5, 0, 4, 6, 5, 0]),
    (4, [1, 20, 19, 15, 5, 9, 4, 27, 8, 7, 29, 8, 10, 30])]),
  ([5, 8], [0, 1, 2, 3, 4, 6, 7, 9], [0], [4, 3, 1, 2, 3, 4, 3, 1, 1, 2, 3, 2, 3, 0],
   [(5, [47, 3, 58, 16, 46, 7, 59, 32, 62, 8, 44, 28, 50, 0]),
    (4, [22, 18, 7, 1, 12, 18, 22, 29, 0, 11, 0, 0, 0, 0]),
    (4, [29, 7, 0, 0, 0, 1, 19, 0, 0, 0, 0, 0, 0, 0]),
    (4, [22, 7, 27, 14, 8, 30, 26, 8, 12, 12, 0, 3, 12, 1]),
    (4, [28, 10, 23, 25, 18, 14, 2, 26, 1, 10, 14, 17, 6, 2]),
    (5, [11, 33, 28, 14, 18, 63, 29, 16, 52, 8, 40, 10, 38, 32])]),
  ([0, 2], [1, 3, 4, 5, 6, 7, 8, 9], [2], [5, 3, 5, 3, 3, 2, 0, 2, 2, 1, 1, 1, 2, 2],
   [(5, [33, 58, 37, 36, 34, 22, 48, 12, 46, 56, 32, 40, 53, 9])]),
  ([0, 5], [1, 2, 3, 4, 6, 7, 8, 9], [0], [3, 1, 4, 3, 2, 3, 1, 4, 1, 3, 2, 0, 1, 2],
   [(4, [19, 6, 27, 1, 9, 25, 14, 25, 0, 23, 19, 0, 0, 0])]),
  ([1, 3], [0, 2, 4, 5, 6, 7, 8, 9], [2], [5, 3, 5, 3, 3, 2, 0, 2, 2, 1, 1, 1, 2, 2],
   [(5, [35, 62, 47, 12, 54, 58, 16, 4, 50, 56, 24, 48, 51, 31])]),
  ([1, 4], [0, 2, 3, 5, 6, 7, 8, 9], [0], [4, 2, 4, 3, 3, 3, 1, 3, 1, 2, 2, 0, 1, 1],
   [(4, [9, 24, 7, 11, 9, 13, 16, 11, 0, 17, 19, 0, 0, 0])]),
  ([1, 5], [0, 2, 3, 4, 6, 7, 8, 9], [0], [4, 2, 5, 4, 3, 3, 1, 4, 1, 3, 2, 0, 1, 2],
   [(3, [3, 4, 3, 3, 13, 12, 2, 5, 13, 7, 0, 9, 0, 0])]),
  ([4, 5], [0, 1, 2, 3, 6, 7, 8, 9], [1], [4, 2, 2, 1, 2, 4, 2, 2, 2, 1, 2, 1, 2, 0],
   [(5, [61, 17, 50, 16, 58, 33, 21, 48, 62, 40, 0, 24, 38, 0])]),
  ([4, 6], [0, 1, 2, 3, 5, 7, 8, 9], [2], [5, 2, 2, 1, 3, 5, 2, 2, 2, 1, 3, 1, 3, 0],
   [(5, [29, 29, 38, 46, 14, 9, 35, 40, 14, 28, 0, 2, 34, 10])])
]

def pi46Items : List (List Nat × List Nat × List Nat × Nat × List Int × List Nat × Nat × List Int) := [
  ([0, 1, 4, 5], [2, 3, 6, 7, 8, 9], [2, 0], 2, [5, 7], [3, 1, 1, 0, 1], 3, [11, 7, 3, 4, 13]),
  ([0, 1, 4, 8], [2, 3, 5, 6, 7, 9], [1, 0], 2, [7, 7], [2, 2, 0, 1, 1], 4, [19, 13, 12, 31, 1]),
  ([0, 1, 5, 8], [2, 3, 4, 6, 7, 9], [1, 0], 2, [7, 1], [3, 2, 0, 1, 2], 3, [7, 9, 6, 5, 7]),
  ([0, 4, 5, 8], [1, 2, 3, 6, 7, 9], [0, 1], 2, [7, 1], [1, 2, 1, 2, 0], 4, [29, 13, 7, 19, 0]),
  ([1, 4, 5, 8], [0, 2, 3, 6, 7, 9], [0, 1], 2, [7, 7], [2, 3, 1, 2, 0], 3, [9, 3, 7, 3, 0])
]

def restrictWordGo (w idx : Nat) : List Nat → Nat
  | [] => 0
  | s :: rest =>
    (match bitAt w s == 1 with | true => 2 ^ idx | false => 0) + restrictWordGo w (idx + 1) rest

def restrictWord (sub : List Nat) (w : Nat) : Nat := restrictWordGo w 0 sub

def evalPrimMatchings (sl : List ((Int × Int) × (Int × Int))) (wSub : Nat) :
    List (List (Nat × Nat)) → List Nat → List Int × Bool
  | m :: ms, v :: vs =>
    let (restVals, okRest) := evalPrimMatchings sl wSub ms vs
    let raw := evalMatchingWord m sl wSub
    let divV : Int := (2 ^ v : Nat)
    ((raw / divV) :: restVals, (raw % divV == 0) && okRest)
  | _, _ => ([], true)

def evalComboFromPrims (pVals : List Int) (d : Nat) (coeffs : List Int) : Bool × Bool :=
  let tot := dotInt coeffs pVals
  let divD : Int := (2 ^ d : Nat)
  (tot % divD == 0, (tot / divD) % 2 != 0)

def checkGroupWordsIntegral (sl : List ((Int × Int) × (Int × Int)))
    (nck : List (List (Nat × Nat))) (v2s : List Nat) (gens : List (Nat × List Int))
    (start : Nat) : Nat → Bool
  | 0 => true
  | steps + 1 =>
    let (pVals, okPrim) := evalPrimMatchings sl start nck v2s
    let okHere := okPrim && gens.all (fun (d, cs) => (evalComboFromPrims pVals d cs).1)
    match okHere with
    | true => checkGroupWordsIntegral sl nck v2s gens (start + 1) steps
    | false => false

def checkPi28GroupIntegral (idx : Nat) : Bool :=
  match pi28Groups[idx]? with
  | none => false
  | some (s, sc, v1, v2, gens) =>
    let sl1 := s.map (fun i => slotsP2Bin10.getD i ((1, 0), (0, 1)))
    let sl2 := sc.map (fun i => slotsP2Bin10.getD i ((1, 0), (0, 1)))
    checkGroupWordsIntegral sl1 (noncrossingMatchings 2) v1 [(0, [1])] 0 4 &&
    checkGroupWordsIntegral sl2 (noncrossingMatchings 8) v2 gens 0 256

def checkPi46ItemIntegral (idx : Nat) : Bool :=
  match pi46Items[idx]? with
  | none => false
  | some (s, sc, v1, d1, c1, v2, d2, c2) =>
    let sl1 := s.map (fun i => slotsP2Bin10.getD i ((1, 0), (0, 1)))
    let sl2 := sc.map (fun i => slotsP2Bin10.getD i ((1, 0), (0, 1)))
    checkGroupWordsIntegral sl1 (noncrossingMatchings 4) v1 [(d1, c1)] 0 16 &&
    checkGroupWordsIntegral sl2 (noncrossingMatchings 6) v2 [(d2, c2)] 0 64

def checkSparseInvMod2 (rows : List (List Bool)) (invSp : List (List Nat)) : Bool :=
  let n := rows.length
  (List.range n).all (fun i =>
    let idxI := invSp.getD i []
    (List.range n).all (fun j =>
      let parity := idxI.foldl (fun acc k => xor acc ((rows.getD k []).getD j false)) false
      parity == (i == j)))

def checkStaircaseRanksAndW51 : Bool :=
  let nc2 := noncrossingMatchings 2
  let nc4 := noncrossingMatchings 4
  let nc6 := noncrossingMatchings 6
  let nc8 := noncrossingMatchings 8
  let evalWordBit (sub : List Nat) (nck : List (List (Nat × Nat)))
      (v2s : List Nat) (d : Nat) (cs : List Int) (w : Nat) : Bool :=
    let sl := sub.map (fun i => slotsP2Bin10.getD i ((1, 0), (0, 1)))
    let (pVals, _) := evalPrimMatchings sl (restrictWord sub w) nck v2s
    (evalComboFromPrims pVals d cs).2
  let res28 : List (Bool × List Bool) := pi28Groups.flatMap (fun g =>
    let (s, sc, v1, v2, gens) := g
    let sl1 := s.map (fun i => slotsP2Bin10.getD i ((1, 0), (0, 1)))
    let sl2 := sc.map (fun i => slotsP2Bin10.getD i ((1, 0), (0, 1)))
    let w1Bits := piv41Words.map (fun w => (evalComboFromPrims (evalPrimMatchings sl1 (restrictWord s w) nc2 v1).1 0 [1]).2)
    let w1At51 := (evalComboFromPrims (evalPrimMatchings sl1 (restrictWord s 51) nc2 v1).1 0 [1]).2
    let p2AtWords := piv41Words.map (fun w => (evalPrimMatchings sl2 (restrictWord sc w) nc8 v2).1)
    let p2At51 := (evalPrimMatchings sl2 (restrictWord sc 51) nc8 v2).1
    gens.map (fun (d2, c2) =>
      let w2Bits := p2AtWords.map (fun pv => (evalComboFromPrims pv d2 c2).2)
      let row41 := List.zipWith (· && ·) w1Bits w2Bits
      let w51Zero := !(w1At51 && (evalComboFromPrims p2At51 d2 c2).2)
      (w51Zero, row41)))
  let res46 : List (Bool × List Bool) := pi46Items.map (fun item =>
    let (s, sc, v1, d1, c1, v2, d2, c2) := item
    let row41 := piv41Words.map (fun w =>
      evalWordBit s nc4 v1 d1 c1 w && evalWordBit sc nc6 v2 d2 c2 w)
    let w51Zero := !(evalWordBit s nc4 v1 d1 c1 51 && evalWordBit sc nc6 v2 d2 c2 51)
    (w51Zero, row41))
  let allW51Zero := (res28.all (fun (z, _) => z)) && (res46.all (fun (z, _) => z))
  let rows36 := res28.map (fun (_, row) => piv36Cols.map (fun c => row.getD c false))
  let rows41 := (res28 ++ res46).map (fun (_, row) => row)
  (rows36.length == 36) && (rows41.length == 41) && allW51Zero &&
  checkSparseInvMod2 rows36 inv36Sparse && checkSparseInvMod2 rows41 inv41Sparse

private theorem pi28_group_ok_0 : checkPi28GroupIntegral 0 = true := by decide
private theorem pi28_group_ok_1 : checkPi28GroupIntegral 1 = true := by decide
private theorem pi28_group_ok_2 : checkPi28GroupIntegral 2 = true := by decide
private theorem pi28_group_ok_3 : checkPi28GroupIntegral 3 = true := by decide
private theorem pi28_group_ok_4 : checkPi28GroupIntegral 4 = true := by decide
private theorem pi28_group_ok_5 : checkPi28GroupIntegral 5 = true := by decide
private theorem pi28_group_ok_6 : checkPi28GroupIntegral 6 = true := by decide
private theorem pi28_group_ok_7 : checkPi28GroupIntegral 7 = true := by decide
private theorem pi28_group_ok_8 : checkPi28GroupIntegral 8 = true := by decide
private theorem pi28_group_ok_9 : checkPi28GroupIntegral 9 = true := by decide
private theorem pi46_items_ok : (List.range 5).all checkPi46ItemIntegral = true := by decide
private theorem staircase_ranks_w51_ok : checkStaircaseRanksAndW51 = true := by decide

/-- **Theorem 1.7 (Ten-Slot `p = 2` `1 -> 36 -> 41 -> 42` Staircase & Full Closure).**
    On `p2_10leaf_bin`, all `10` `(2+8)` groups (`36` generators) and all `5` `(4+6)` items are
    certified integral on every single word of both factors (`2^2, 2^8, 2^4, 2^6`), span exact
    mod-2 ranks `36` and `41` (`inv36Sparse` and `inv41Sparse`) while vanishing mod `2` at
    `w = 51`; together with Theorem 1.6 (`prim_al[51] = 1 mod 2`), the single tree-aligned
    twisted quartic closes the `42 x 42` mod-2 block triangular matrix to full rank `42/42`. -/
theorem ten_slots_p2_staircase_1_36_41_42_closure :
    ((List.range 10).all checkPi28GroupIntegral = true) ∧
    ((List.range 5).all checkPi46ItemIntegral = true) ∧
    checkStaircaseRanksAndW51 = true := by
  have h28 : (List.range 10).all checkPi28GroupIntegral = true := by
    change (checkPi28GroupIntegral 0 && (checkPi28GroupIntegral 1 &&
      (checkPi28GroupIntegral 2 && (checkPi28GroupIntegral 3 &&
      (checkPi28GroupIntegral 4 && (checkPi28GroupIntegral 5 &&
      (checkPi28GroupIntegral 6 && (checkPi28GroupIntegral 7 &&
      (checkPi28GroupIntegral 8 && (checkPi28GroupIntegral 9 && true)))))))))) = true
    rw [pi28_group_ok_0, pi28_group_ok_1, pi28_group_ok_2, pi28_group_ok_3, pi28_group_ok_4,
        pi28_group_ok_5, pi28_group_ok_6, pi28_group_ok_7, pi28_group_ok_8, pi28_group_ok_9]
    rfl
  exact ⟨h28, pi46_items_ok, staircase_ranks_w51_ok⟩

-- ============================================================================
-- PILLAR 2: Plucker-SWAP Identity, Kronecker Butterfly, & Rank-R Retrieval Wall
-- ============================================================================

section Pillar2
variable {R : Type} [CR R]

def bdelta (a b : Bool) : R :=
  match a, b with
  | true, true => CR.one
  | false, false => CR.one
  | _, _ => CR.zero

def sFactor (a b : Bool) : R :=
  match a, b with
  | false, true => CR.one
  | true, false => CR.neg CR.one
  | _, _ => CR.zero

/-- **Theorem 2.1 (Universal 1-Qubit Plucker-SWAP Identity over any Commutative Ring).**
    For ANY commutative ring `R` and ALL bits `x, y, u, v : Bool`:
    `delta(x,u) delta(y,v) - s(x,y) s(u,v) = delta(x,v) delta(y,u)`. -/
theorem plucker_swap_one_qubit_universal (x y u v : Bool) :
    rsub (CR.mul (bdelta (R := R) x u) (bdelta y v)) (CR.mul (sFactor x y) (sFactor u v)) =
    CR.mul (bdelta x v) (bdelta y u) := by
  cases x <;> cases y <;> cases u <;> cases v <;>
    simp only [bdelta, sFactor, rsub] <;>
    (try rw [cr_neg_mul_neg]) <;>
    (try rw [cr_mul_neg]) <;>
    (try rw [cr_neg_mul]) <;>
    (try rw [cr_mul_zero]) <;>
    (try rw [cr_zero_mul]) <;>
    (try rw [cr_mul_one]) <;>
    (try rw [cr_neg_zero]) <;>
    (try rw [cr_neg_neg]) <;>
    (try rw [cr_add_zero]) <;>
    (try rw [CR.zero_add]) <;>
    (try rw [cr_add_right_neg]) <;>
    (try rw [cr_neg_zero])

-- Exact n-bit slice tensor A_i(x, y, u, v) defined structurally on n
def sliceCoeff : (n : Nat) → Nat → (Fin n → Bool) → (Fin n → Bool) → (Fin n → Bool) → (Fin n → Bool) → R
  | 0, 0, _, _, _, _ => CR.one
  | 0, _ + 1, _, _, _, _ => CR.zero
  | m + 1, i, x, y, u, v =>
    let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    let dTerm := CR.mul (bdelta (x last) (u last)) (bdelta (y last) (v last))
    let sTerm := CR.neg (CR.mul (sFactor (x last) (y last)) (sFactor (u last) (v last)))
    let prev (k : Nat) :=
      sliceCoeff m k (fun j => x j.castSucc) (fun j => y j.castSucc)
                     (fun j => u j.castSucc) (fun j => v j.castSucc)
    match i with
    | 0 => CR.mul dTerm (prev 0)
    | k + 1 => CR.add (CR.mul dTerm (prev (k + 1))) (CR.mul sTerm (prev k))

def swapProd : (n : Nat) → (Fin n → Bool) → (Fin n → Bool) → (Fin n → Bool) → (Fin n → Bool) → R
  | 0, _, _, _, _ => CR.one
  | m + 1, x, y, u, v =>
    let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    CR.mul (CR.mul (bdelta (x last) (v last)) (bdelta (y last) (u last)))
           (swapProd m (fun j => x j.castSucc) (fun j => y j.castSucc)
                       (fun j => u j.castSucc) (fun j => v j.castSucc))

theorem sliceCoeff_gt_zero : ∀ (n i : Nat) (x y u v : Fin n → Bool),
    n < i → sliceCoeff (R := R) n i x y u v = CR.zero := by
  intro n
  induction n with
  | zero =>
    intro i x y u v hi
    cases i with
    | zero => omega
    | succ k => rfl
  | succ m ih =>
    intro i x y u v hi
    cases i with
    | zero => omega
    | succ k =>
      simp only [sliceCoeff]
      have h1 := ih (k + 1) (fun j => x j.castSucc) (fun j => y j.castSucc)
                    (fun j => u j.castSucc) (fun j => v j.castSucc) (by omega)
      have h2 := ih k (fun j => x j.castSucc) (fun j => y j.castSucc)
                    (fun j => u j.castSucc) (fun j => v j.castSucc) (by omega)
      rw [h1, h2, cr_mul_zero, cr_mul_zero, CR.zero_add]

def natSum (k : Nat) (f : Nat → R) : R :=
  match k with
  | 0 => CR.zero
  | m + 1 => CR.add (natSum m f) (f m)

theorem natSum_add (k : Nat) (f g : Nat → R) :
    natSum k (fun i => CR.add (f i) (g i)) = CR.add (natSum k f) (natSum k g) := by
  induction k with
  | zero =>
    simp only [natSum]
    rw [CR.zero_add]
  | succ m ih =>
    simp only [natSum]
    rw [ih]
    calc
      CR.add (CR.add (natSum m f) (natSum m g)) (CR.add (f m) (g m))
        = CR.add (natSum m f) (CR.add (natSum m g) (CR.add (f m) (g m))) := by rw [CR.add_assoc]
      _ = CR.add (natSum m f) (CR.add (f m) (CR.add (natSum m g) (g m))) := by
          rw [← CR.add_assoc (natSum m g), CR.add_comm (natSum m g) (f m), CR.add_assoc]
      _ = CR.add (CR.add (natSum m f) (f m)) (CR.add (natSum m g) (g m)) := by rw [← CR.add_assoc]

theorem natSum_mul_left (k : Nat) (c : R) (f : Nat → R) :
    CR.mul c (natSum k f) = natSum k (fun i => CR.mul c (f i)) := by
  induction k with
  | zero =>
    simp only [natSum]
    exact cr_mul_zero c
  | succ m ih =>
    simp only [natSum]
    rw [CR.left_distrib, ih]

theorem natSum_shift (k : Nat) (f : Nat → R) :
    natSum (k + 1) f = CR.add (f 0) (natSum k (fun i => f (i + 1))) := by
  induction k with
  | zero =>
    simp only [natSum]
    rw [CR.zero_add, cr_add_zero]
  | succ m ih =>
    change CR.add (natSum (m + 1) f) (f (m + 1)) =
           CR.add (f 0) (CR.add (natSum m (fun i => f (i + 1))) (f (m + 1)))
    rw [ih, CR.add_assoc]

/-- **Theorem 2.2 (Universal `n`-Bit Plucker-SWAP Identity `sum_{i=0}^n A_i = SWAP^{otimes n}`).**
    For ALL `n : Nat`, ANY commutative ring `R`, and ALL `n`-bit strings `x, y, u, v`:
    the sum of all `n + 1` slice coefficients equals `SWAP^{otimes n}(x, y, u, v)`,
    which equals `1` iff `x = v` and `y = u` and `0` otherwise. -/
theorem plucker_swap_n_bit_universal : ∀ (n : Nat) (x y u v : Fin n → Bool),
    natSum (n + 1) (fun i => sliceCoeff (R := R) n i x y u v) = swapProd n x y u v := by
  intro n
  induction n with
  | zero =>
    intro x y u v
    simp only [natSum, sliceCoeff, swapProd, CR.zero_add]
  | succ m ih =>
    intro x y u v
    let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    let dTerm : R := CR.mul (bdelta (x last) (u last)) (bdelta (y last) (v last))
    let sTerm : R := CR.neg (CR.mul (sFactor (x last) (y last)) (sFactor (u last) (v last)))
    let prev : Nat → R := fun k =>
      sliceCoeff m k (fun j => x j.castSucc) (fun j => y j.castSucc)
                     (fun j => u j.castSucc) (fun j => v j.castSucc)
    have hsplit : natSum (m + 2) (fun i => sliceCoeff (R := R) (m + 1) i x y u v) =
        CR.add (CR.mul dTerm (natSum (m + 2) prev)) (CR.mul sTerm (natSum (m + 1) prev)) := by
      rw [natSum_shift (m + 1)]
      simp only [sliceCoeff]
      rw [natSum_add]
      rw [← CR.add_assoc]
      have hL : CR.add (CR.mul dTerm (prev 0)) (natSum (m + 1) (fun i => CR.mul dTerm (prev (i + 1)))) =
          CR.mul dTerm (natSum (m + 2) prev) := by
        rw [natSum_shift (m + 1) prev, CR.left_distrib, natSum_mul_left]
      have hR : natSum (m + 1) (fun i => CR.mul sTerm (prev i)) = CR.mul sTerm (natSum (m + 1) prev) := by
        rw [natSum_mul_left]
      rw [hL, hR]
    have htop : prev (m + 1) = CR.zero := sliceCoeff_gt_zero m (m + 1) _ _ _ _ (Nat.lt_succ_self m)
    have hsum_eq : natSum (m + 2) prev = natSum (m + 1) prev := by
      simp only [natSum]
      rw [htop, cr_add_zero]
    rw [hsplit, hsum_eq, ← cr_right_distrib]
    have h1q : CR.add dTerm sTerm = CR.mul (bdelta (x last) (v last)) (bdelta (y last) (u last)) :=
      plucker_swap_one_qubit_universal (R := R) (x last) (y last) (u last) (v last)
    rw [h1q, ih]
    rfl

-- Universal Kronecker polynomial butterfly (I - t E)^{otimes n} acting on W2
def extBit {m : Nat} (v : Fin m → Bool) (b : Bool) : Fin (m + 1) → Bool :=
  fun j => if h : j.val < m then v ⟨j.val, h⟩ else b

theorem extBit_castSucc {m : Nat} (v : Fin m → Bool) (b : Bool) (j : Fin m) :
    extBit v b j.castSucc = v j := by
  simp only [extBit, Fin.val_castSucc, j.isLt, dite_true]

theorem extBit_last {m : Nat} (v : Fin m → Bool) (b : Bool) :
    extBit v b ⟨m, Nat.lt_succ_self m⟩ = b := by
  simp only [extBit, Nat.lt_irrefl, dite_false]

def bitVecSum : (n : Nat) → ((Fin n → Bool) → R) → R
  | 0, f => f (fun i => nomatch i)
  | m + 1, f =>
    CR.add (bitVecSum m (fun v => f (extBit v false)))
           (bitVecSum m (fun v => f (extBit v true)))

theorem bitVecSum_congr {n : Nat} {f g : (Fin n → Bool) → R} (h : ∀ v, f v = g v) :
    bitVecSum n f = bitVecSum n g := by
  induction n with
  | zero => exact h _
  | succ m ih =>
    simp only [bitVecSum]
    rw [ih (fun v => h _), ih (fun v => h _)]

theorem cr_add_four (a b c d : R) :
    CR.add (CR.add a b) (CR.add c d) = CR.add (CR.add a c) (CR.add b d) := by
  calc
    CR.add (CR.add a b) (CR.add c d) = CR.add a (CR.add b (CR.add c d)) := CR.add_assoc a b _
    _ = CR.add a (CR.add c (CR.add b d)) := by
        rw [← CR.add_assoc b c d, CR.add_comm b c, CR.add_assoc]
    _ = CR.add (CR.add a c) (CR.add b d) := (CR.add_assoc a c _).symm

theorem bitVecSum_add {n : Nat} (f g : (Fin n → Bool) → R) :
    bitVecSum n (fun v => CR.add (f v) (g v)) = CR.add (bitVecSum n f) (bitVecSum n g) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [bitVecSum]
    rw [ih, ih]
    exact cr_add_four _ _ _ _

theorem bitVecSum_mul_left {n : Nat} (c : R) (f : (Fin n → Bool) → R) :
    CR.mul c (bitVecSum n f) = bitVecSum n (fun v => CR.mul c (f v)) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [bitVecSum]
    rw [CR.left_distrib, ih, ih]

theorem bitVecSum_zero {n : Nat} : bitVecSum n (fun _ : Fin n → Bool => (CR.zero : R)) = CR.zero := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [bitVecSum]
    rw [ih, CR.zero_add]

theorem bitVecSum_swapProd_collapse : ∀ (n : Nat) (x y : Fin n → Bool)
    (W2 : (Fin n → Bool) → (Fin n → Bool) → R),
    bitVecSum n (fun u => bitVecSum n (fun v => CR.mul (swapProd (R := R) n x y u v) (W2 u v))) =
    W2 y x := by
  intro n
  induction n with
  | zero =>
    intro x y W2
    simp only [bitVecSum, swapProd, CR.one_mul]
    have hx : (fun i : Fin 0 => nomatch i) = x := funext (fun i => nomatch i)
    have hy : (fun i : Fin 0 => nomatch i) = y := funext (fun i => nomatch i)
    have hxy : y = x := hy.symm.trans hx
    rw [hxy, hx]
  | succ m ih =>
    intro x y W2
    let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    have hstep : ∀ (bu bv : Bool),
        bitVecSum m (fun u => bitVecSum m (fun v =>
          CR.mul (swapProd (R := R) (m + 1) x y (extBit u bu) (extBit v bv))
                 (W2 (extBit u bu) (extBit v bv)))) =
        CR.mul (CR.mul (bdelta (x last) bv) (bdelta (y last) bu))
               (W2 (extBit (fun j => y j.castSucc) bu) (extBit (fun j => x j.castSucc) bv)) := by
      intro bu bv
      have hcongr : ∀ u v,
          CR.mul (swapProd (R := R) (m + 1) x y (extBit u bu) (extBit v bv))
                 (W2 (extBit u bu) (extBit v bv)) =
          CR.mul (CR.mul (bdelta (x last) bv) (bdelta (y last) bu))
                 (CR.mul (swapProd (R := R) m (fun j => x j.castSucc) (fun j => y j.castSucc) u v)
                         (W2 (extBit u bu) (extBit v bv))) := by
        intro u v
        simp only [swapProd, extBit_last]
        have hu : (fun j : Fin m => extBit u bu j.castSucc) = u := funext (extBit_castSucc u bu)
        have hv : (fun j : Fin m => extBit v bv j.castSucc) = v := funext (extBit_castSucc v bv)
        rw [hu, hv, CR.mul_assoc]
      calc
        bitVecSum m (fun u => bitVecSum m (fun v =>
          CR.mul (swapProd (R := R) (m + 1) x y (extBit u bu) (extBit v bv))
                 (W2 (extBit u bu) (extBit v bv))))
          = bitVecSum m (fun u => bitVecSum m (fun v =>
              CR.mul (CR.mul (bdelta (x last) bv) (bdelta (y last) bu))
                     (CR.mul (swapProd (R := R) m (fun j => x j.castSucc) (fun j => y j.castSucc) u v)
                             (W2 (extBit u bu) (extBit v bv))))) :=
            bitVecSum_congr (fun u => bitVecSum_congr (fun v => hcongr u v))
        _ = CR.mul (CR.mul (bdelta (x last) bv) (bdelta (y last) bu))
              (bitVecSum m (fun u => bitVecSum m (fun v =>
                CR.mul (swapProd (R := R) m (fun j => x j.castSucc) (fun j => y j.castSucc) u v)
                       (W2 (extBit u bu) (extBit v bv))))) := by
            rw [bitVecSum_mul_left]
            exact bitVecSum_congr (fun u => (bitVecSum_mul_left _ _).symm)
        _ = _ := by
            rw [ih (fun j => x j.castSucc) (fun j => y j.castSucc)
                   (fun u v => W2 (extBit u bu) (extBit v bv))]
    -- Expand outer bitVecSum on u and v (4 Boolean combinations of (bu, bv))
    have hexpand :
        bitVecSum (m + 1) (fun u => bitVecSum (m + 1) (fun v =>
          CR.mul (swapProd (R := R) (m + 1) x y u v) (W2 u v))) =
        CR.add (CR.add (CR.mul (CR.mul (bdelta (x last) false) (bdelta (y last) false))
                               (W2 (extBit (fun j => y j.castSucc) false) (extBit (fun j => x j.castSucc) false)))
                       (CR.mul (CR.mul (bdelta (x last) true) (bdelta (y last) false))
                               (W2 (extBit (fun j => y j.castSucc) false) (extBit (fun j => x j.castSucc) true))))
               (CR.add (CR.mul (CR.mul (bdelta (x last) false) (bdelta (y last) true))
                               (W2 (extBit (fun j => y j.castSucc) true) (extBit (fun j => x j.castSucc) false)))
                       (CR.mul (CR.mul (bdelta (x last) true) (bdelta (y last) true))
                               (W2 (extBit (fun j => y j.castSucc) true) (extBit (fun j => x j.castSucc) true)))) := by
      simp only [bitVecSum]
      rw [bitVecSum_add, bitVecSum_add]
      have h00 := hstep false false
      have h01 := hstep false true
      have h10 := hstep true false
      have h11 := hstep true true
      rw [h00, h01, h10, h11]
    rw [hexpand]
    have hre_x : extBit (fun j => x j.castSucc) (x last) = x := by
      funext j
      by_cases hj : j.val < m
      · simp only [extBit, hj, dite_true]
        rfl
      · have hlt := j.isLt
        have hjeq : j = last := Fin.ext (show j.val = m by omega)
        rw [hjeq, extBit_last]
    have hre_y : extBit (fun j => y j.castSucc) (y last) = y := by
      funext j
      by_cases hj : j.val < m
      · simp only [extBit, hj, dite_true]
        rfl
      · have hlt := j.isLt
        have hjeq : j = last := Fin.ext (show j.val = m by omega)
        rw [hjeq, extBit_last]
    have hfin (bx by_ : Bool) (hx : x last = bx) (hy : y last = by_) :
        W2 (extBit (fun j => y j.castSucc) by_) (extBit (fun j => x j.castSucc) bx) = W2 y x := by
      rw [← hy, ← hx, hre_y, hre_x]
    cases hx : x last <;> cases hy : y last
    · simp only [bdelta, cr_mul_one, CR.one_mul, cr_mul_zero, cr_zero_mul, cr_add_zero]
      exact hfin false false hx hy
    · simp only [bdelta, cr_mul_one, CR.one_mul, cr_mul_zero, cr_zero_mul, CR.zero_add, cr_add_zero]
      exact hfin false true hx hy
    · simp only [bdelta, cr_mul_one, CR.one_mul, cr_mul_zero, cr_zero_mul, CR.zero_add, cr_add_zero]
      exact hfin true false hx hy
    · simp only [bdelta, cr_mul_one, CR.one_mul, cr_mul_zero, cr_zero_mul, CR.zero_add]
      exact hfin true true hx hy

-- Exact n-stage Kronecker polynomial butterfly: (I - t E)^{otimes n} applied to W2
def butterflyPoly : (n : Nat) → ((Fin n → Bool) → (Fin n → Bool) → R) →
    (Fin n → Bool) → (Fin n → Bool) → Nat → R
  | 0, W2, x, y, i => match i with | 0 => W2 x y | _ + 1 => CR.zero
  | m + 1, W2, x, y, i =>
    let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    let prev (bu bv : Bool) (k : Nat) : R :=
      butterflyPoly m (fun u v => W2 (extBit u bu) (extBit v bv))
        (fun j => x j.castSucc) (fun j => y j.castSucc) k
    match x last, y last with
    | false, false => prev false false i
    | true, true => prev true true i
    | false, true =>
      match i with
      | 0 => prev false true 0
      | k + 1 => rsub (prev false true (k + 1)) (rsub (prev false true k) (prev true false k))
    | true, false =>
      match i with
      | 0 => prev true false 0
      | k + 1 => CR.add (prev true false (k + 1)) (rsub (prev false true k) (prev true false k))

/-- **Theorem 2.3 (Universal Equivalence of the `n`-Stage Kronecker Polynomial Butterfly
    and All `n + 1` Exact Slice Contractions, plus Total Trace Identity).**
    For ALL `n : Nat`, ANY commutative ring `R`, ANY matrices `W1, W2`, ALL indices `x, y`,
    and ALL slice degrees `i`:
    `butterflyPoly n W2 x y i = sum_{u, v} sliceCoeff n i x y u v * W2 u v`.
    Consequently, summing all `n + 1` butterfly contractions against `W1` yields `Tr(W1 W2)`. -/
theorem kronecker_butterfly_eq_slices_universal :
    (∀ (n i : Nat) (W2 : (Fin n → Bool) → (Fin n → Bool) → R) (x y : Fin n → Bool),
      butterflyPoly n W2 x y i =
      bitVecSum n (fun u => bitVecSum n (fun v => CR.mul (sliceCoeff (R := R) n i x y u v) (W2 u v)))) ∧
    (∀ (n : Nat) (W1 W2 : (Fin n → Bool) → (Fin n → Bool) → R),
      natSum (n + 1) (fun i =>
        bitVecSum n (fun x => bitVecSum n (fun y => CR.mul (W1 x y) (butterflyPoly n W2 x y i)))) =
      bitVecSum n (fun x => bitVecSum n (fun y => CR.mul (W1 x y) (W2 y x)))) := by
  have hmain : ∀ (n i : Nat) (W2 : (Fin n → Bool) → (Fin n → Bool) → R) (x y : Fin n → Bool),
      butterflyPoly n W2 x y i =
      bitVecSum n (fun u => bitVecSum n (fun v => CR.mul (sliceCoeff (R := R) n i x y u v) (W2 u v))) := by
    intro n
    induction n with
    | zero =>
      intro i W2 x y
      cases i with
      | zero =>
        simp only [butterflyPoly, bitVecSum, sliceCoeff, CR.one_mul]
        have hx : (fun j : Fin 0 => nomatch j) = x := funext (fun j => nomatch j)
        have hy : (fun j : Fin 0 => nomatch j) = y := funext (fun j => nomatch j)
        have hxy : y = x := hy.symm.trans hx
        rw [hxy, hx]
      | succ k =>
        simp only [butterflyPoly, bitVecSum, sliceCoeff, cr_zero_mul]
    | succ m ih =>
      intro i W2 x y
      let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
      let S (bu bv : Bool) (k : Nat) : R :=
        bitVecSum m (fun u => bitVecSum m (fun v =>
          CR.mul (sliceCoeff (R := R) m k (fun j => x j.castSucc) (fun j => y j.castSucc) u v)
                 (W2 (extBit u bu) (extBit v bv))))
      have hterm : ∀ (bu bv : Bool),
          bitVecSum m (fun u => bitVecSum m (fun v =>
            CR.mul (sliceCoeff (R := R) (m + 1) i x y (extBit u bu) (extBit v bv))
                   (W2 (extBit u bu) (extBit v bv)))) =
          let dT := CR.mul (bdelta (R := R) (x last) bu) (bdelta (y last) bv)
          let sT := CR.neg (CR.mul (sFactor (R := R) (x last) (y last)) (sFactor bu bv))
          match i with
          | 0 => CR.mul dT (S bu bv 0)
          | k + 1 => CR.add (CR.mul dT (S bu bv (k + 1))) (CR.mul sT (S bu bv k)) := by
        intro bu bv
        cases i with
        | zero =>
          have hc : ∀ u v,
              CR.mul (sliceCoeff (R := R) (m + 1) 0 x y (extBit u bu) (extBit v bv))
                     (W2 (extBit u bu) (extBit v bv)) =
              CR.mul (CR.mul (bdelta (x last) bu) (bdelta (y last) bv))
                     (CR.mul (sliceCoeff (R := R) m 0 (fun j => x j.castSucc) (fun j => y j.castSucc) u v)
                             (W2 (extBit u bu) (extBit v bv))) := by
            intro u v
            simp only [sliceCoeff, extBit_last]
            have hu : (fun j : Fin m => extBit u bu j.castSucc) = u := funext (extBit_castSucc u bu)
            have hv : (fun j : Fin m => extBit v bv j.castSucc) = v := funext (extBit_castSucc v bv)
            rw [hu, hv, CR.mul_assoc]
          rw [bitVecSum_congr (fun u => bitVecSum_congr (fun v => hc u v))]
          simp only []
          rw [bitVecSum_mul_left]
          exact bitVecSum_congr (fun u => (bitVecSum_mul_left _ _).symm)
        | succ k =>
          have hc : ∀ u v,
              CR.mul (sliceCoeff (R := R) (m + 1) (k + 1) x y (extBit u bu) (extBit v bv))
                     (W2 (extBit u bu) (extBit v bv)) =
              CR.add
                (CR.mul (CR.mul (bdelta (x last) bu) (bdelta (y last) bv))
                        (CR.mul (sliceCoeff (R := R) m (k + 1) (fun j => x j.castSucc) (fun j => y j.castSucc) u v)
                                (W2 (extBit u bu) (extBit v bv))))
                (CR.mul (CR.neg (CR.mul (sFactor (x last) (y last)) (sFactor bu bv)))
                        (CR.mul (sliceCoeff (R := R) m k (fun j => x j.castSucc) (fun j => y j.castSucc) u v)
                                (W2 (extBit u bu) (extBit v bv)))) := by
            intro u v
            simp only [sliceCoeff, extBit_last]
            have hu : (fun j : Fin m => extBit u bu j.castSucc) = u := funext (extBit_castSucc u bu)
            have hv : (fun j : Fin m => extBit v bv j.castSucc) = v := funext (extBit_castSucc v bv)
            rw [hu, hv, cr_right_distrib]
            rw [CR.mul_assoc (CR.mul (bdelta (x last) bu) (bdelta (y last) bv)),
                CR.mul_assoc (CR.neg (CR.mul (sFactor (x last) (y last)) (sFactor bu bv)))]
          rw [bitVecSum_congr (fun u => bitVecSum_congr (fun v => hc u v))]
          rw [bitVecSum_congr (fun u => bitVecSum_add _ _), bitVecSum_add]
          have hA : bitVecSum m (fun u => bitVecSum m (fun v =>
              CR.mul (CR.mul (bdelta (R := R) (x last) bu) (bdelta (y last) bv))
                     (CR.mul (sliceCoeff (R := R) m (k + 1) (fun j => x j.castSucc) (fun j => y j.castSucc) u v)
                             (W2 (extBit u bu) (extBit v bv))))) =
              CR.mul (CR.mul (bdelta (x last) bu) (bdelta (y last) bv)) (S bu bv (k + 1)) := by
            rw [bitVecSum_mul_left]
            exact bitVecSum_congr (fun u => (bitVecSum_mul_left _ _).symm)
          have hB : bitVecSum m (fun u => bitVecSum m (fun v =>
              CR.mul (CR.neg (CR.mul (sFactor (R := R) (x last) (y last)) (sFactor bu bv)))
                     (CR.mul (sliceCoeff (R := R) m k (fun j => x j.castSucc) (fun j => y j.castSucc) u v)
                             (W2 (extBit u bu) (extBit v bv))))) =
              CR.mul (CR.neg (CR.mul (sFactor (x last) (y last)) (sFactor bu bv))) (S bu bv k) := by
            rw [bitVecSum_mul_left]
            exact bitVecSum_congr (fun u => (bitVecSum_mul_left _ _).symm)
          simp only []
          rw [hA, hB]
      -- Expand outer bitVecSum into the 4 (bu, bv) terms
      have hrhs : bitVecSum (m + 1) (fun u => bitVecSum (m + 1) (fun v =>
            CR.mul (sliceCoeff (R := R) (m + 1) i x y u v) (W2 u v))) =
          CR.add (CR.add
              (bitVecSum m (fun u => bitVecSum m (fun v =>
                CR.mul (sliceCoeff (R := R) (m + 1) i x y (extBit u false) (extBit v false))
                       (W2 (extBit u false) (extBit v false)))))
              (bitVecSum m (fun u => bitVecSum m (fun v =>
                CR.mul (sliceCoeff (R := R) (m + 1) i x y (extBit u false) (extBit v true))
                       (W2 (extBit u false) (extBit v true))))))
            (CR.add
              (bitVecSum m (fun u => bitVecSum m (fun v =>
                CR.mul (sliceCoeff (R := R) (m + 1) i x y (extBit u true) (extBit v false))
                       (W2 (extBit u true) (extBit v false)))))
              (bitVecSum m (fun u => bitVecSum m (fun v =>
                CR.mul (sliceCoeff (R := R) (m + 1) i x y (extBit u true) (extBit v true))
                       (W2 (extBit u true) (extBit v true)))))) := by
        simp only [bitVecSum]
        rw [bitVecSum_add, bitVecSum_add]
      rw [hrhs, hterm false false, hterm false true, hterm true false, hterm true true]
      simp only [butterflyPoly]
      cases hx : x last <;> cases hy : y last <;> cases i with
      | zero =>
        simp only [bdelta, cr_mul_one, CR.one_mul, cr_mul_zero, cr_zero_mul, CR.zero_add, cr_add_zero]
        exact ih 0 _ _ _
      | succ k =>
        -- Handle each of the 4 (hx, hy) cases cleanly
        simp only [bdelta, sFactor, rsub]
        simp only [cr_mul_neg, cr_neg_mul, cr_mul_zero, cr_zero_mul,
                   cr_mul_one, CR.one_mul, cr_neg_zero, cr_neg_neg, cr_add_zero, CR.zero_add,
                   cr_neg_add]
        first
        | exact ih (k + 1) _ _ _
        | (rw [ih (k + 1) (fun u v => W2 (extBit u false) (extBit v true)),
               ih k (fun u v => W2 (extBit u false) (extBit v true)),
               ih k (fun u v => W2 (extBit u true) (extBit v false))]
           change CR.add (S false true (k + 1)) (CR.add (CR.neg (S false true k)) (S true false k)) =
                  CR.add (CR.add (S false true (k + 1)) (CR.neg (S false true k))) (S true false k)
           rw [CR.add_assoc])
        | (rw [ih (k + 1) (fun u v => W2 (extBit u true) (extBit v false)),
               ih k (fun u v => W2 (extBit u false) (extBit v true)),
               ih k (fun u v => W2 (extBit u true) (extBit v false))]
           change CR.add (S true false (k + 1)) (CR.add (S false true k) (CR.neg (S true false k))) =
                  CR.add (S false true k) (CR.add (S true false (k + 1)) (CR.neg (S true false k)))
           rw [← CR.add_assoc, CR.add_comm (S true false (k + 1)) (S false true k), CR.add_assoc])
  refine ⟨hmain, ?_⟩
  intro n W1 W2
  have hswapSum : ∀ (k : Nat) (F : Nat → (Fin n → Bool) → (Fin n → Bool) → R),
      natSum k (fun i => bitVecSum n (fun x => bitVecSum n (fun y => F i x y))) =
      bitVecSum n (fun x => bitVecSum n (fun y => natSum k (fun i => F i x y))) := by
    intro k F
    induction k with
    | zero =>
      simp only [natSum]
      rw [bitVecSum_congr (fun _ => bitVecSum_zero), bitVecSum_zero]
    | succ j ihk =>
      simp only [natSum]
      rw [ihk, ← bitVecSum_add]
      exact bitVecSum_congr (fun x => (bitVecSum_add _ _).symm)
  rw [hswapSum]
  apply bitVecSum_congr; intro x
  apply bitVecSum_congr; intro y
  rw [← natSum_mul_left]
  apply congrArg (CR.mul (W1 x y))
  have hinner : natSum (n + 1) (fun i => butterflyPoly (R := R) n W2 x y i) =
      bitVecSum n (fun u => bitVecSum n (fun v =>
        CR.mul (natSum (n + 1) (fun i => sliceCoeff (R := R) n i x y u v)) (W2 u v))) := by
    have h1 : natSum (n + 1) (fun i => butterflyPoly (R := R) n W2 x y i) =
        natSum (n + 1) (fun i => bitVecSum n (fun u => bitVecSum n (fun v =>
          CR.mul (sliceCoeff (R := R) n i x y u v) (W2 u v)))) := by
      have hcongr : ∀ k, natSum k (fun i => butterflyPoly (R := R) n W2 x y i) =
          natSum k (fun i => bitVecSum n (fun u => bitVecSum n (fun v =>
            CR.mul (sliceCoeff (R := R) n i x y u v) (W2 u v)))) := by
        intro k
        induction k with
        | zero => rfl
        | succ j ihj =>
          simp only [natSum]
          rw [ihj, hmain n j W2 x y]
      exact hcongr (n + 1)
    rw [h1, hswapSum]
    apply bitVecSum_congr; intro u
    apply bitVecSum_congr; intro v
    have hmul : natSum (n + 1) (fun i => CR.mul (sliceCoeff (R := R) n i x y u v) (W2 u v)) =
        CR.mul (natSum (n + 1) (fun i => sliceCoeff (R := R) n i x y u v)) (W2 u v) := by
      rw [CR.mul_comm, natSum_mul_left]
      have hcm : ∀ k, natSum k (fun i => CR.mul (sliceCoeff (R := R) n i x y u v) (W2 u v)) =
          natSum k (fun i => CR.mul (W2 u v) (sliceCoeff (R := R) n i x y u v)) := by
        intro k; induction k with
        | zero => rfl
        | succ j ihj => simp only [natSum]; rw [ihj, CR.mul_comm]
      exact hcm (n + 1)
    exact hmul
  rw [hinner]
  rw [bitVecSum_congr (fun u => bitVecSum_congr (fun v =>
        congrArg (fun c => CR.mul c (W2 u v)) (plucker_swap_n_bit_universal (R := R) n x y u v)))]
  exact bitVecSum_swapProd_collapse n x y W2

end Pillar2

/-- **Theorem 2.4 (Universal Complexity Collapse `n(n+1) 4^n < 2^n 16^n` & Certified Speedup Ratios).**
    For ALL `n >= 1`, the Kronecker polynomial butterfly cost `n(n+1) 4^n` is strictly smaller
    than the 4-tensor precomputation cost `2^n 16^n`, achieving certified speedup floors
    `6,241x` at `n = 6` and `233,016x` at `n = 8`. -/
theorem kronecker_butterfly_complexity_collapse :
    (∀ n : Nat, 1 ≤ n → n * (n + 1) * 4 ^ n < 2 ^ n * 16 ^ n) ∧
    ((2 ^ 6 * 16 ^ 6) / (6 * 7 * 4 ^ 6) = 6241) ∧
    ((2 ^ 8 * 16 ^ 8) / (8 * 9 * 4 ^ 8) = 233016) := by
  refine ⟨?_, by decide, by decide⟩
  have hfac : ∀ k : Nat, 2 ^ k * 16 ^ k = 8 ^ k * 4 ^ k := by
    intro k
    induction k with
    | zero => rfl
    | succ j ih =>
      simp only [Nat.pow_succ]
      calc
        2 ^ j * 2 * (16 ^ j * 16) = (2 ^ j * 16 ^ j) * 32 := by
          rw [Nat.mul_assoc, ← Nat.mul_assoc 2 (16 ^ j) 16, Nat.mul_comm 2 (16 ^ j),
              Nat.mul_assoc, ← Nat.mul_assoc]
        _ = (8 ^ j * 4 ^ j) * (8 * 4) := by rw [ih]
        _ = 8 ^ j * 8 * (4 ^ j * 4) := by
          rw [Nat.mul_assoc, ← Nat.mul_assoc (4 ^ j) 8 4, Nat.mul_comm (4 ^ j) 8,
              Nat.mul_assoc, ← Nat.mul_assoc]
  intro n hn
  have h8 : ∀ d : Nat, (1 + d) * (2 + d) < 8 ^ (1 + d) := by
    intro d
    induction d with
    | zero => decide
    | succ k ih =>
      have hpow : 8 ^ (1 + (k + 1)) = 8 * 8 ^ (1 + k) := by
        have heq : 1 + (k + 1) = (1 + k) + 1 := by omega
        rw [heq, Nat.pow_succ, Nat.mul_comm]
      have hmul : (1 + (k + 1)) * (2 + (k + 1)) ≤ 8 * ((1 + k) * (2 + k)) := by
        have h1 : 2 + (k + 1) ≤ 8 * (1 + k) := by omega
        have h2 := Nat.mul_le_mul_left (1 + (k + 1)) h1
        have h3 : (1 + (k + 1)) * (8 * (1 + k)) = 8 * ((1 + k) * (2 + k)) := by
          have hs : 1 + (k + 1) = 2 + k := by omega
          rw [hs, Nat.mul_comm (2 + k) (8 * (1 + k)), Nat.mul_assoc, Nat.mul_comm (1 + k) (2 + k)]
        omega
      omega
  have h8n : n * (n + 1) < 8 ^ n := by
    have := h8 (n - 1)
    have h1 : 1 + (n - 1) = n := by omega
    have h2 : 2 + (n - 1) = n + 1 := by omega
    rw [h1, h2] at this
    exact this
  rw [hfac n]
  exact Nat.mul_lt_mul_of_pos_right h8n (Nat.pow_pos (by omega))

-- Bilinear matrix multiplication associativity & constant-value cancellation witness
def matMul {R : Type} [CR R] {a b c : Nat}
    (M : Fin a → Fin b → R) (N : Fin b → Fin c → R) : Fin a → Fin c → R :=
  fun i k => finSum (fun j : Fin b => CR.mul (M i j) (N j k))

/-- **Theorem 2.5 (Bilinear Projection Collapse `(X W_Q) U = X (W_Q U)` & Constant-Value Cancellation).**
    Over ANY commutative ring `R`, linear projection after `W_Q` collapses associatively into a
    single linear map `W_Q U`, and the unsigned inner-product witness `Q_s = [[1,0],[1,0]]`,
    `K_s = [[-1,0],[1,0]]`, `V = [1, 1]` produces exact cancellation `(-1)*1 + 1*1 = 0 != 1`. -/
theorem singlet_attention_bilinear_collapse_and_cancellation :
    (∀ {R : Type} [CR R] {n d h r : Nat}
      (X : Fin n → Fin d → R) (Wq : Fin d → Fin h → R) (U : Fin h → Fin r → R)
      (i : Fin n) (l : Fin r),
      matMul (matMul X Wq) U i l = matMul X (matMul Wq U) i l) ∧
    ((-1 : Int) * 1 + 1 * 1 = 0 ∧ (0 : Int) ≠ 1) := by
  refine ⟨?_, by omega⟩
  intro R _ n d h r X Wq U i l
  simp only [matMul]
  calc
    finSum (fun k : Fin h => CR.mul (finSum (fun j : Fin d => CR.mul (X i j) (Wq j k))) (U k l))
      = finSum (fun k : Fin h => finSum (fun j : Fin d => CR.mul (CR.mul (X i j) (Wq j k)) (U k l))) :=
        finSum_congr (fun k => finSum_mul_right _ _)
    _ = finSum (fun j : Fin d => finSum (fun k : Fin h => CR.mul (CR.mul (X i j) (Wq j k)) (U k l))) :=
        finSum_swap _
    _ = finSum (fun j : Fin d => finSum (fun k : Fin h => CR.mul (X i j) (CR.mul (Wq j k) (U k l)))) :=
        finSum_congr (fun j => finSum_congr (fun k => CR.mul_assoc _ _ _))
    _ = finSum (fun j : Fin d => CR.mul (X i j) (finSum (fun k : Fin h => CR.mul (Wq j k) (U k l)))) :=
        finSum_congr (fun j => (finSum_mul_left _ _).symm)

-- Universal fraction-free rank-R matrix factorization wall (A * B != d * I_{R+1})
def skipFin {m : Nat} (p : Fin (m + 1)) (i : Fin m) : Fin (m + 1) :=
  if h : i.val < p.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩

theorem skipFin_ne {m : Nat} (p : Fin (m + 1)) (i : Fin m) : skipFin p i ≠ p := by
  unfold skipFin
  by_cases hi : i.val < p.val
  · simp only [hi, ↓reduceDIte]
    intro heq
    have hv : i.val = p.val := congrArg Fin.val heq
    omega
  · simp only [hi, ↓reduceDIte]
    intro heq
    have hv : i.val + 1 = p.val := congrArg Fin.val heq
    omega

theorem skipFin_inj {m : Nat} (p : Fin (m + 1)) {i j : Fin m}
    (h : skipFin p i = skipFin p j) : i = j := by
  have hv : (skipFin p i).val = (skipFin p j).val := congrArg Fin.val h
  unfold skipFin at hv
  by_cases hi : i.val < p.val <;> by_cases hj : j.val < p.val <;>
    simp only [hi, hj, ↓reduceDIte] at hv
  · exact Fin.ext hv
  · omega
  · omega
  · exact Fin.ext (by omega)

theorem exists_nonzero_fin {n : Nat} (f : Fin n → Int) :
    (∀ i, f i = 0) ∨ (∃ i, f i ≠ 0) := by
  induction n with
  | zero => exact Or.inl (fun i => nomatch i)
  | succ m ih =>
    by_cases hlast : f ⟨m, Nat.lt_succ_self m⟩ = 0
    · cases ih (fun i => f i.castSucc) with
      | inl hall =>
        left
        intro i
        by_cases hi : i.val < m
        · exact hall ⟨i.val, hi⟩
        · have hlt := i.isLt
          have heq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (show i.val = m by omega)
          rw [heq]; exact hlast
      | inr hex =>
        right
        rcases hex with ⟨j, hj⟩
        exact ⟨j.castSucc, hj⟩
    · exact Or.inr ⟨⟨m, Nat.lt_succ_self m⟩, hlast⟩

/-- **Theorem 2.6 (Universal Rank-`R` Factorization Wall & `SingletAttention` `R = 16 -> N = 17` Block).**
    For ALL `R : Nat` and ANY nonzero integer `d`, NO `(R+1) x R` integer matrix `A` and
    `R x (R+1)` integer matrix `B` satisfy `A * B = d * I_{R+1}` (fraction-free inductive
    elimination). In particular, at `R = 16`, no rank-16 factorization can realize `d * I_{17}`
    (`17`-token exact associative recall). -/
theorem matrix_rank_factorization_wall :
    (∀ (R : Nat) (d : Int), d ≠ 0 →
      ∀ (A : Fin (R + 1) → Fin R → Int) (B : Fin R → Fin (R + 1) → Int),
      (∀ i j : Fin (R + 1), finSum (fun k : Fin R => A i k * B k j) = if i = j then d else 0) →
      False) ∧
    (∀ (d : Int), d ≠ 0 →
      ∀ (A : Fin 17 → Fin 16 → Int) (B : Fin 16 → Fin 17 → Int),
      (∀ i j : Fin 17, finSum (fun k : Fin 16 => A i k * B k j) = if i = j then d else 0) →
      False) := by
  have hwall : ∀ (R : Nat) (d : Int), d ≠ 0 →
      ∀ (A : Fin (R + 1) → Fin R → Int) (B : Fin R → Fin (R + 1) → Int),
      (∀ i j : Fin (R + 1), finSum (fun k : Fin R => A i k * B k j) = if i = j then d else 0) →
      False := by
    intro R
    induction R with
    | zero =>
      intro d hd A B hAB
      have h0 := hAB ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩
      simp only [finSum, ↓reduceIte] at h0
      exact hd h0.symm
    | succ r ih =>
      intro d hd A B hAB
      let last : Fin (r + 1) := ⟨r, Nat.lt_succ_self r⟩
      cases exists_nonzero_fin (fun i : Fin (r + 2) => A i last) with
      | inl hallZero =>
        -- Last column of A is identically 0 -> drop last column of A and last row/col of A,B
        apply ih d hd (fun i k => A i.castSucc k.castSucc) (fun k j => B k.castSucc j.castSucc)
        intro i j
        have h1 := hAB i.castSucc j.castSucc
        simp only [finSum] at h1
        have hz : A i.castSucc last = 0 := hallZero i.castSucc
        have hmul0 : A i.castSucc last * B last j.castSucc = 0 := by rw [hz]; omega
        have hcr : finSum (fun k : Fin r => A i.castSucc k.castSucc * B k.castSucc j.castSucc) +
                   A i.castSucc last * B last j.castSucc =
                   if i.castSucc = j.castSucc then d else 0 := h1
        have hiff : (i.castSucc = j.castSucc) ↔ (i = j) :=
          ⟨fun h => Fin.ext (show i.val = j.val from congrArg (fun x : Fin (r + 2) => x.val) h),
           fun h => by rw [h]⟩
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte] at hcr ⊢
          rw [hmul0] at hcr
          omega
        · have hne : i.castSucc ≠ j.castSucc := fun h => hij (hiff.mp h)
          simp only [hij, hne, ↓reduceIte] at hcr ⊢
          rw [hmul0] at hcr
          omega
      | inr hex =>
        rcases hex with ⟨p, hp⟩
        let ap : Int := A p last
        have hap : ap * d ≠ 0 := Int.mul_ne_zero hp hd
        let A' : Fin (r + 1) → Fin r → Int :=
          fun i k => ap * A (skipFin p i) k.castSucc - A (skipFin p i) last * A p k.castSucc
        let B' : Fin r → Fin (r + 1) → Int :=
          fun k j => B k.castSucc (skipFin p j)
        apply ih (ap * d) hap A' B'
        intro i j
        have hpi := hAB (skipFin p i) (skipFin p j)
        have hpp := hAB p (skipFin p j)
        have hne_pj : p ≠ skipFin p j := (skipFin_ne p j).symm
        simp only [hne_pj, ↓reduceIte] at hpp
        have hmulInt : ∀ (c : Int) (f : Fin (r + 1) → Int),
            finSum (fun k => c * f k) = c * finSum f := fun c f => (finSum_mul_left (R := Int) c f).symm
        have hcomb :
            finSum (fun k : Fin (r + 1) =>
              (ap * A (skipFin p i) k - A (skipFin p i) last * A p k) * B k (skipFin p j)) =
            ap * (if skipFin p i = skipFin p j then d else 0) := by
          have h1 : finSum (fun k : Fin (r + 1) =>
              (ap * A (skipFin p i) k - A (skipFin p i) last * A p k) * B k (skipFin p j)) =
              finSum (fun k : Fin (r + 1) =>
                CR.add (ap * (A (skipFin p i) k * B k (skipFin p j)))
                       (CR.neg (A (skipFin p i) last * (A p k * B k (skipFin p j))))) := by
            apply finSum_congr; intro k
            show (ap * A (skipFin p i) k - A (skipFin p i) last * A p k) * B k (skipFin p j) =
                 ap * (A (skipFin p i) k * B k (skipFin p j)) +
                 -(A (skipFin p i) last * (A p k * B k (skipFin p j)))
            rw [Int.sub_mul, Int.sub_eq_add_neg, Int.mul_assoc, Int.mul_assoc]
          rw [h1, finSum_add, finSum_neg, hmulInt, hmulInt]
          change ap * finSum (fun k : Fin (r + 1) => A (skipFin p i) k * B k (skipFin p j)) +
                 -(A (skipFin p i) last * finSum (fun k : Fin (r + 1) => A p k * B k (skipFin p j))) = _
          rw [hpi, hpp]
          simp only [Int.mul_zero, Int.neg_zero, Int.add_zero]
        simp only [finSum] at hcomb
        have hlastZero : (ap * A (skipFin p i) last - A (skipFin p i) last * A p last) * B last (skipFin p j) = 0 := by
          have h0 : ap * A (skipFin p i) last - A (skipFin p i) last * A p last = 0 := by
            change A p last * A (skipFin p i) last - A (skipFin p i) last * A p last = 0
            rw [Int.mul_comm (A p last)]
            exact Int.sub_self _
          rw [h0, Int.zero_mul]
        have hred : finSum (fun k : Fin r => A' i k * B' k j) =
            ap * (if skipFin p i = skipFin p j then d else 0) := by
          change finSum (fun k : Fin r => A' i k * B' k j) +
                 (ap * A (skipFin p i) last - A (skipFin p i) last * A p last) * B last (skipFin p j) =
                 ap * (if skipFin p i = skipFin p j then d else 0) at hcomb
          rw [hlastZero, Int.add_zero] at hcomb
          exact hcomb
        rw [hred]
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte]
        · have hne : skipFin p i ≠ skipFin p j := fun h => hij (skipFin_inj p h)
          simp only [hij, hne, ↓reduceIte, Int.mul_zero]
  exact ⟨hwall, hwall 16⟩

-- ============================================================================
-- PILLAR 3: Exceptional E_7 / Minuscule 56 under W_8/4, Universal
--           sigma-Hermitian Toeplitz det_Z = 0, and F_3^2 Caps
-- ============================================================================

-- Exact W_8/4 isometry: 2*D_8^+ -> Lambda(H_8)
abbrev Vec8 := List Int

def w4Mul (a b c d : Int) : Int × Int × Int × Int :=
  (a + b + c + d, a - b + c - d, a + b - c - d, a - b - c + d)

def w8Mul (v : Vec8) : Vec8 :=
  match v with
  | [v0, v1, v2, v3, v4, v5, v6, v7] =>
    let (a0, a1, a2, a3) := w4Mul v0 v1 v2 v3
    let (b0, b1, b2, b3) := w4Mul v4 v5 v6 v7
    [a0 + b0, a1 + b1, a2 + b2, a3 + b3, a0 - b0, a1 - b1, a2 - b2, a3 - b3]
  | _ => []

def mapW8Div4 (v : Vec8) : Vec8 :=
  (w8Mul v).map (fun x => x / 4)

def isW8Div4Exact (v : Vec8) : Bool :=
  (w8Mul v).all (fun x => x % 4 == 0)

def dot8 (a b : Vec8) : Int :=
  match a, b with
  | x :: xs, y :: ys => x * y + dot8 xs ys
  | _, _ => 0

def pair8 (i j : Nat) (sa sb : Int) : Vec8 :=
  (List.range 8).map (fun k =>
    match k == i with
    | true => 2 * sa
    | false => match k == j with | true => 2 * sb | false => 0)

def d8RootChunks : List (List Vec8) :=
  let signs : List Int := [-1, 1]
  (List.range 8).map (fun i =>
    (List.range 8).flatMap (fun j =>
      match Nat.blt i j with
      | true => signs.flatMap (fun sa => signs.map (fun sb => pair8 i j sa sb))
      | false => []))

def spinRootFromMask (m : Nat) : Vec8 :=
  let b0 : Int := match bitAt m 0 == 0 with | true => 1 | false => -1
  let b1 : Int := match bitAt m 1 == 0 with | true => 1 | false => -1
  let b2 : Int := match bitAt m 2 == 0 with | true => 1 | false => -1
  let b3 : Int := match bitAt m 3 == 0 with | true => 1 | false => -1
  let b4 : Int := match bitAt m 4 == 0 with | true => 1 | false => -1
  let b5 : Int := match bitAt m 5 == 0 with | true => 1 | false => -1
  let b6 : Int := match bitAt m 6 == 0 with | true => 1 | false => -1
  let prod := b0 * b1 * b2 * b3 * b4 * b5 * b6
  [b0, b1, b2, b3, b4, b5, b6, prod]

def spinRootChunks : List (List Vec8) :=
  (List.range 4).map (fun blk =>
    (List.range 32).map (fun off => spinRootFromMask (32 * blk + off)))

def e8RootChunks : List (List Vec8) := d8RootChunks ++ spinRootChunks

def isAxisVec (u : Vec8) : Bool :=
  u.any (fun x => (x == 2) || (x == -2))

def isWt4Vec (u : Vec8) : Bool :=
  (u.all (fun x => (x == -1) || (x == 0) || (x == 1))) &&
  ((u.filter (fun x => x != 0)).length == 4)

def suppMask8Go (idx : Nat) : Vec8 → Nat
  | [] => 0
  | x :: xs => (match x != 0 with | true => 2 ^ idx | false => 0) + suppMask8Go (idx + 1) xs

def suppMask8 (u : Vec8) : Nat := suppMask8Go 0 u

def insertUniqNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
    match x == y with
    | true => y :: ys
    | false =>
      match Nat.blt x y with
      | true => x :: y :: ys
      | false => y :: insertUniqNat x ys

def mergeUniqNats : List Nat → List Nat → List Nat
  | [], acc => acc
  | x :: xs, acc => mergeUniqNats xs (insertUniqNat x acc)

def countPredList {α : Type} (p : α → Bool) : List α → Nat
  | [] => 0
  | x :: rest => (match p x with | true => 1 | false => 0) + countPredList p rest

def allPredList {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: rest =>
    match p x with
    | true => allPredList p rest
    | false => false

def vCut : Vec8 := [0, 0, 0, 0, 0, 0, 2, 2]

def collectSubsetH8StatsGo (pred : Vec8 → Bool) (tot ax wt4 : Nat) (axPos supps : List Nat) :
    List (List Vec8) → Nat × Nat × Nat × List Nat × Nat
  | [] => (tot, ax, wt4, axPos, supps.length)
  | chunk :: rest =>
    let imgs := (chunk.filter pred).map mapW8Div4
    let cAx := countPredList isAxisVec imgs
    let cWt4 := countPredList isWt4Vec imgs
    let newAxPos := (imgs.filter isAxisVec).map (fun u =>
      match (List.range 8).find? (fun k => let x := u.getD k 0; (x == 2) || (x == -2)) with
      | some k => k
      | none => 99)
    let newSupps := (imgs.filter isWt4Vec).map suppMask8
    collectSubsetH8StatsGo pred (tot + imgs.length) (ax + cAx) (wt4 + cWt4)
       (mergeUniqNats newAxPos axPos) (mergeUniqNats newSupps supps) rest

def collectSubsetH8Stats (pred : Vec8 → Bool) : Nat × Nat × Nat × List Nat × Nat :=
  collectSubsetH8StatsGo pred 0 0 0 [] [] e8RootChunks

def checkW8IsometryE7Min56 : Bool :=
  let e8Total := (e8RootChunks.map List.length).foldl (· + ·) 0 == 240
  let allExact := e8RootChunks.all (fun ch => allPredList isW8Div4Exact ch)
  let allNorm := e8RootChunks.all (fun ch => allPredList (fun r => dot8 (mapW8Div4 r) (mapW8Div4 r) == 4) ch)
  let cutOk := mapW8Div4 vCut == [1, 0, -1, 0, -1, 0, 1, 0]
  let e7Stats := collectSubsetH8Stats (fun r => dot8 r vCut == 0)
  let min56Stats := collectSubsetH8Stats (fun r => dot8 r vCut == 4)
  let pos57 := (e8RootChunks.map (fun ch => countPredList (fun r => dot8 r vCut > 0) ch)).foldl (· + ·) 0
  e8Total && allExact && allNorm && cutOk &&
  (e7Stats == (126, 8, 118, [1, 3, 5, 7], 14)) &&
  (min56Stats == (56, 4, 52, [0, 2, 4, 6], 13)) &&
  (pos57 == 57)

/-- **Theorem 3.1 (`W_8/4` Isometry Anatomy of `E_7` (`126`) and Minuscule `56` in `Lambda(H_8)`).**
    Under `F = W_8/4 : 2 D_8^+ -> Lambda(H_8)`:
    - Every one of the `240` `E_8` roots maps integrally to a norm-`4` vector of `Lambda(H_8)`.
    - `v_cut = (0^6, 2, 2)` maps to the weight-4 Hamming vector `(1,0,-1,0,-1,0,1,0)`.
    - `E_7` (`126` roots) maps to `8` odd-coordinate axes `{1,3,5,7}` plus `118` weight-4 vectors
      across `14` supports.
    - Minuscule `56` maps to `4` even-coordinate axes `{0,2,4,6}` plus `52` weight-4 vectors
      across `13` supports, and `{r in E_8 : <r, v_cut> > 0}` has size `57 = 1 + 56`
      (`57^4 = 10,556,001`). -/
theorem w8_div4_isometry_e7_and_minuscule56_anatomy :
    checkW8IsometryE7Min56 = true ∧ (57 ^ 4 = 10556001) := by
  decide

def checkSerreIIW8Dichotomy : Bool :=
  let signs : List Int := [-1, 1]
  let triples : List (Int × Int × Int) :=
    signs.flatMap (fun s0 => signs.flatMap (fun s1 => signs.map (fun s2 => (s0, s1, s2))))
  let stats := triples.map (fun (s0, s1, s2) =>
    let b0 := pair8 0 1 1 (-s0)
    let b1 := pair8 2 3 1 (-s1)
    let b2 := pair8 4 5 1 (-s2)
    let pred (r : Vec8) : Bool :=
      (dot8 r vCut == 0) && (dot8 r b0 == 0) && (dot8 r b1 == 0) && (dot8 r b2 == 0)
    ((s0, s1, s2), collectSubsetH8Stats pred))
  let evenOk := stats.all (fun ((s0, s1, s2), (tot, ax, wt4, _, nsupp)) =>
    match s0 * s1 * s2 == 1 with
    | false => true
    | true => (tot == 8) && (ax == 0) && (wt4 == 8) && (nsupp == 2))
  let oddOk := stats.all (fun ((s0, s1, s2), (tot, ax, wt4, axPos, nsupp)) =>
    match s0 * s1 * s2 == -1 with
    | false => true
    | true =>
      match (s0 == -1) && (s1 == -1) && (s2 == -1) with
      | true => (tot == 24) && (ax == 8) && (wt4 == 16) && (axPos == [1, 3, 5, 7])
      | false => (tot == 24) && (ax == 0) && (wt4 == 24) && (nsupp == 6))
  (stats.length == 8) && evenOk && oddOk

/-- **Theorem 3.2 (Serre II `8`-Triple `D_4` vs. `A_1^4` Dichotomy & `1 + 3` Axis Split under `W_8/4`).**
    Across all `8` perpendicular subsystems of `E_7` parameterized by `(s_0, s_1, s_2) in {-1, +1}^3`:
    - All `4` even-parity triples (`s_0 s_1 s_2 = 1`) give `A_1^4` (`8` roots), mapping under
      `W_8/4` to `0` axes + `8` weight-4 vectors on `2` supports.
    - All `4` odd-parity triples (`s_0 s_1 s_2 = -1`) give `D_4` (`24` roots), splitting `1 + 3`:
      the unique all-minus triple `(-1,-1,-1)` captures all `8` odd axes `{1,3,5,7}` plus `16`
      weight-4 vectors, while the remaining `3` `D_4` subsystems hit `0` axes + `24` weight-4
      vectors across `6` supports. -/
theorem serre_II_eight_triples_w8_dichotomy :
    checkSerreIIW8Dichotomy = true := by
  decide

-- Universal Quadratic Extension R[Z]/(Z^2 - P) and Universal Leibniz Determinant
structure QuadExt (R : Type) where
  re : R
  im : R
  deriving DecidableEq

section QuadExtRing
variable {R : Type} [CR R]

def qExtZero : QuadExt R := ⟨CR.zero, CR.zero⟩
def qExtOne : QuadExt R := ⟨CR.one, CR.zero⟩
def qExtAdd (x y : QuadExt R) : QuadExt R := ⟨CR.add x.re y.re, CR.add x.im y.im⟩
def qExtNeg (x : QuadExt R) : QuadExt R := ⟨CR.neg x.re, CR.neg x.im⟩
def qExtMul (P : R) (x y : QuadExt R) : QuadExt R :=
  ⟨CR.add (CR.mul x.re y.re) (CR.mul P (CR.mul x.im y.im)),
   CR.add (CR.mul x.re y.im) (CR.mul x.im y.re)⟩
def qConj (x : QuadExt R) : QuadExt R := ⟨x.re, CR.neg x.im⟩

@[instance_reducible]
def quadExtCR (P : R) : CR (QuadExt R) where
  zero := qExtZero
  one := qExtOne
  add := qExtAdd
  neg := qExtNeg
  mul := qExtMul P
  add_comm a b := by
    simp only [qExtAdd]
    rw [CR.add_comm a.re b.re, CR.add_comm a.im b.im]
  add_assoc a b c := by
    simp only [qExtAdd]
    rw [CR.add_assoc a.re b.re c.re, CR.add_assoc a.im b.im c.im]
  zero_add a := by
    simp only [qExtZero, qExtAdd]
    rw [CR.zero_add, CR.zero_add]
  add_left_neg a := by
    simp only [qExtZero, qExtAdd, qExtNeg]
    rw [CR.add_left_neg, CR.add_left_neg]
  mul_comm a b := by
    simp only [qExtMul]
    rw [CR.mul_comm a.re b.re, CR.mul_comm a.im b.im,
        CR.add_comm (CR.mul a.re b.im) (CR.mul a.im b.re),
        CR.mul_comm a.im b.re, CR.mul_comm a.re b.im]
  mul_assoc a b c := by
    simp only [qExtMul]
    congr 1
    · -- Real part: (a0 b0 + P a1 b1) c0 + P (a0 b1 + a1 b0) c1
      --          = a0 (b0 c0 + P b1 c1) + P a1 (b0 c1 + b1 c0)
      rw [cr_right_distrib, CR.left_distrib, CR.left_distrib, CR.left_distrib,
          cr_right_distrib, CR.left_distrib]
      have t1 : CR.mul (CR.mul a.re b.re) c.re = CR.mul a.re (CR.mul b.re c.re) := CR.mul_assoc _ _ _
      have t2 : CR.mul (CR.mul P (CR.mul a.im b.im)) c.re = CR.mul P (CR.mul a.im (CR.mul b.im c.re)) := by
        rw [CR.mul_assoc, CR.mul_assoc]
      have t3 : CR.mul P (CR.mul (CR.mul a.re b.im) c.im) = CR.mul a.re (CR.mul P (CR.mul b.im c.im)) := by
        rw [CR.mul_assoc, ← CR.mul_assoc P a.re, CR.mul_comm P a.re, CR.mul_assoc]
      have t4 : CR.mul P (CR.mul (CR.mul a.im b.re) c.im) = CR.mul P (CR.mul a.im (CR.mul b.re c.im)) := by
        rw [CR.mul_assoc]
      rw [t1, t2, t3, t4]
      -- Rearrange (A + B) + (C + D) = (A + C) + (D + B)
      calc
        CR.add (CR.add (CR.mul a.re (CR.mul b.re c.re)) (CR.mul P (CR.mul a.im (CR.mul b.im c.re))))
               (CR.add (CR.mul a.re (CR.mul P (CR.mul b.im c.im))) (CR.mul P (CR.mul a.im (CR.mul b.re c.im))))
          = CR.add (CR.mul a.re (CR.mul b.re c.re))
                   (CR.add (CR.mul P (CR.mul a.im (CR.mul b.im c.re)))
                           (CR.add (CR.mul a.re (CR.mul P (CR.mul b.im c.im)))
                                   (CR.mul P (CR.mul a.im (CR.mul b.re c.im))))) := by rw [CR.add_assoc]
        _ = CR.add (CR.mul a.re (CR.mul b.re c.re))
                   (CR.add (CR.mul a.re (CR.mul P (CR.mul b.im c.im)))
                           (CR.add (CR.mul P (CR.mul a.im (CR.mul b.im c.re)))
                                   (CR.mul P (CR.mul a.im (CR.mul b.re c.im))))) := by
              rw [← CR.add_assoc (CR.mul P (CR.mul a.im (CR.mul b.im c.re))),
                  CR.add_comm (CR.mul P (CR.mul a.im (CR.mul b.im c.re))),
                  CR.add_assoc]
        _ = CR.add (CR.add (CR.mul a.re (CR.mul b.re c.re)) (CR.mul a.re (CR.mul P (CR.mul b.im c.im))))
                   (CR.add (CR.mul P (CR.mul a.im (CR.mul b.re c.im)))
                           (CR.mul P (CR.mul a.im (CR.mul b.im c.re)))) := by
              rw [← CR.add_assoc, CR.add_comm (CR.mul P (CR.mul a.im (CR.mul b.im c.re)))]
    · -- Imag part: (a0 b0 + P a1 b1) c1 + (a0 b1 + a1 b0) c0
      --          = a0 (b0 c1 + b1 c0) + a1 (b0 c0 + P b1 c1)
      rw [cr_right_distrib, cr_right_distrib, CR.left_distrib, CR.left_distrib]
      have s1 : CR.mul (CR.mul a.re b.re) c.im = CR.mul a.re (CR.mul b.re c.im) := CR.mul_assoc _ _ _
      have s2 : CR.mul (CR.mul P (CR.mul a.im b.im)) c.im = CR.mul a.im (CR.mul P (CR.mul b.im c.im)) := by
        rw [CR.mul_assoc, CR.mul_assoc, ← CR.mul_assoc P a.im, CR.mul_comm P a.im, CR.mul_assoc]
      have s3 : CR.mul (CR.mul a.re b.im) c.re = CR.mul a.re (CR.mul b.im c.re) := CR.mul_assoc _ _ _
      have s4 : CR.mul (CR.mul a.im b.re) c.re = CR.mul a.im (CR.mul b.re c.re) := CR.mul_assoc _ _ _
      rw [s1, s2, s3, s4]
      calc
        CR.add (CR.add (CR.mul a.re (CR.mul b.re c.im)) (CR.mul a.im (CR.mul P (CR.mul b.im c.im))))
               (CR.add (CR.mul a.re (CR.mul b.im c.re)) (CR.mul a.im (CR.mul b.re c.re)))
          = CR.add (CR.mul a.re (CR.mul b.re c.im))
                   (CR.add (CR.mul a.im (CR.mul P (CR.mul b.im c.im)))
                           (CR.add (CR.mul a.re (CR.mul b.im c.re)) (CR.mul a.im (CR.mul b.re c.re)))) := by
              rw [CR.add_assoc]
        _ = CR.add (CR.mul a.re (CR.mul b.re c.im))
                   (CR.add (CR.mul a.re (CR.mul b.im c.re))
                           (CR.add (CR.mul a.im (CR.mul P (CR.mul b.im c.im)))
                                   (CR.mul a.im (CR.mul b.re c.re)))) := by
              rw [← CR.add_assoc (CR.mul a.im (CR.mul P (CR.mul b.im c.im))),
                  CR.add_comm (CR.mul a.im (CR.mul P (CR.mul b.im c.im))),
                  CR.add_assoc]
        _ = CR.add (CR.add (CR.mul a.re (CR.mul b.re c.im)) (CR.mul a.re (CR.mul b.im c.re)))
                   (CR.add (CR.mul a.im (CR.mul b.re c.re)) (CR.mul a.im (CR.mul P (CR.mul b.im c.im)))) := by
              rw [← CR.add_assoc, CR.add_comm (CR.mul a.im (CR.mul P (CR.mul b.im c.im)))]
  one_mul a := by
    simp only [qExtOne, qExtMul, CR.one_mul, cr_zero_mul, cr_mul_zero, cr_add_zero]
  left_distrib a b c := by
    simp only [qExtAdd, qExtMul]
    congr 1
    · rw [CR.left_distrib, CR.left_distrib, CR.left_distrib]
      calc
        CR.add (CR.add (CR.mul a.re b.re) (CR.mul a.re c.re))
               (CR.add (CR.mul P (CR.mul a.im b.im)) (CR.mul P (CR.mul a.im c.im)))
          = CR.add (CR.mul a.re b.re)
                   (CR.add (CR.mul a.re c.re) (CR.add (CR.mul P (CR.mul a.im b.im)) (CR.mul P (CR.mul a.im c.im)))) := by
              rw [CR.add_assoc]
        _ = CR.add (CR.mul a.re b.re)
                   (CR.add (CR.mul P (CR.mul a.im b.im)) (CR.add (CR.mul a.re c.re) (CR.mul P (CR.mul a.im c.im)))) := by
              rw [← CR.add_assoc (CR.mul a.re c.re), CR.add_comm (CR.mul a.re c.re), CR.add_assoc]
        _ = CR.add (CR.add (CR.mul a.re b.re) (CR.mul P (CR.mul a.im b.im)))
                   (CR.add (CR.mul a.re c.re) (CR.mul P (CR.mul a.im c.im))) := by rw [← CR.add_assoc]
    · rw [CR.left_distrib, CR.left_distrib]
      calc
        CR.add (CR.add (CR.mul a.re b.im) (CR.mul a.re c.im))
               (CR.add (CR.mul a.im b.re) (CR.mul a.im c.re))
          = CR.add (CR.mul a.re b.im)
                   (CR.add (CR.mul a.re c.im) (CR.add (CR.mul a.im b.re) (CR.mul a.im c.re))) := by
              rw [CR.add_assoc]
        _ = CR.add (CR.mul a.re b.im)
                   (CR.add (CR.mul a.im b.re) (CR.add (CR.mul a.re c.im) (CR.mul a.im c.re))) := by
              rw [← CR.add_assoc (CR.mul a.re c.im), CR.add_comm (CR.mul a.re c.im), CR.add_assoc]
        _ = CR.add (CR.add (CR.mul a.re b.im) (CR.mul a.im b.re))
                   (CR.add (CR.mul a.re c.im) (CR.mul a.im c.re)) := by rw [← CR.add_assoc]

theorem qConj_zero : qConj (qExtZero (R := R)) = qExtZero := by
  simp only [qConj, qExtZero, cr_neg_zero]

theorem qConj_one : qConj (qExtOne (R := R)) = qExtOne := by
  simp only [qConj, qExtOne, cr_neg_zero]

theorem qConj_add (x y : QuadExt R) : qConj (qExtAdd x y) = qExtAdd (qConj x) (qConj y) := by
  simp only [qConj, qExtAdd, cr_neg_add]

theorem qConj_neg (x : QuadExt R) : qConj (qExtNeg x) = qExtNeg (qConj x) := by
  simp only [qConj, qExtNeg]

theorem qConj_mul (P : R) (x y : QuadExt R) :
    qConj (qExtMul P x y) = qExtMul P (qConj x) (qConj y) := by
  simp only [qConj, qExtMul]
  rw [cr_neg_mul_neg, cr_neg_add, cr_mul_neg, cr_neg_mul]

end QuadExtRing

-- Pure-Init Nodup & Permutation Infrastructure for Universal Leibniz Determinant
inductive MyNodup {α : Type} : List α → Prop
  | nil : MyNodup []
  | cons {a : α} {l : List α} : a ∉ l → MyNodup l → MyNodup (a :: l)

theorem myNodup_filter {α : Type} (p : α → Bool) : ∀ {l : List α}, MyNodup l → MyNodup (l.filter p)
  | [], _ => MyNodup.nil
  | a :: l, MyNodup.cons ha hnd => by
    simp only [List.filter]
    cases hp : p a
    · exact myNodup_filter p hnd
    · apply MyNodup.cons
      · intro hmem
        exact ha (List.mem_filter.mp hmem).1
      · exact myNodup_filter p hnd

theorem myNodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y) :
    ∀ {l : List α}, MyNodup l → MyNodup (l.map f)
  | [], _ => MyNodup.nil
  | a :: l, MyNodup.cons ha hnd => by
    apply MyNodup.cons
    · intro hmem
      rcases List.mem_map.mp hmem with ⟨x, hx, hfx⟩
      exact ha (hinj x a hfx ▸ hx)
    · exact myNodup_map_inj hinj hnd

theorem myNodup_append {α : Type} : ∀ {l1 l2 : List α},
    MyNodup l1 → MyNodup l2 → (∀ x, x ∈ l1 → x ∉ l2) → MyNodup (l1 ++ l2)
  | [], _, _, h2, _ => h2
  | a :: l1, l2, MyNodup.cons ha h1, h2, hdisj => by
    apply MyNodup.cons
    · intro hmem
      cases List.mem_append.mp hmem with
      | inl h => exact ha h
      | inr h => exact hdisj a (List.Mem.head _) h
    · exact myNodup_append h1 h2 (fun x hx => hdisj x (List.Mem.tail _ hx))

theorem myNodup_range (n : Nat) : MyNodup (List.range n) := by
  induction n with
  | zero => exact MyNodup.nil
  | succ k ih =>
    rw [List.range_succ]
    apply myNodup_append ih (MyNodup.cons (by simp) MyNodup.nil)
    intro x hx hmem
    have hlt := List.mem_range.mp hx
    simp only [List.mem_singleton] at hmem
    omega

def eraseFirst {α : Type} [DecidableEq α] (x : α) : List α → List α
  | [] => []
  | a :: l => if a = x then l else a :: eraseFirst x l

theorem mem_eraseFirst_of_nodup {α : Type} [DecidableEq α] (x : α) :
    ∀ {l : List α}, MyNodup l → ∀ y, y ∈ eraseFirst x l ↔ y ∈ l ∧ y ≠ x
  | [], _, y => by simp [eraseFirst]
  | a :: l, MyNodup.cons ha hnd, y => by
    simp only [eraseFirst]
    split
    · next hax =>
      subst hax
      constructor
      · intro hy
        exact ⟨List.Mem.tail _ hy, fun heq => ha (heq ▸ hy)⟩
      · rintro ⟨hy, hne⟩
        cases hy with
        | head => exact absurd rfl hne
        | tail _ h => exact h
    · next hne =>
      constructor
      · intro hy
        cases hy with
        | head => exact ⟨List.Mem.head _, hne⟩
        | tail _ h =>
          have ⟨hl, hyn⟩ := (mem_eraseFirst_of_nodup x hnd y).mp h
          exact ⟨List.Mem.tail _ hl, hyn⟩
      · rintro ⟨hy, hyn⟩
        cases hy with
        | head => exact List.Mem.head _
        | tail _ h => exact List.Mem.tail _ ((mem_eraseFirst_of_nodup x hnd y).mpr ⟨h, hyn⟩)

theorem myNodup_eraseFirst {α : Type} [DecidableEq α] (x : α) :
    ∀ {l : List α}, MyNodup l → MyNodup (eraseFirst x l)
  | [], _ => MyNodup.nil
  | a :: l, MyNodup.cons ha hnd => by
    simp only [eraseFirst]
    split
    · exact hnd
    · apply MyNodup.cons
      · intro hmem
        exact ha ((mem_eraseFirst_of_nodup x hnd a).mp hmem).1
      · exact myNodup_eraseFirst x hnd

theorem length_eraseFirst_of_mem {α : Type} [DecidableEq α] (x : α) :
    ∀ {l : List α}, x ∈ l → (eraseFirst x l).length + 1 = l.length
  | [], h => nomatch h
  | a :: l, h => by
    simp only [eraseFirst]
    split
    · simp
    · next hne =>
      cases h with
      | head => exact absurd rfl hne
      | tail _ hl =>
        have ih := length_eraseFirst_of_mem x hl
        simp only [List.length_cons]
        omega

-- List sum & product over CR R + universal involution and bijection reindexing!
def listSum {R : Type} [CR R] : List R → R
  | [] => CR.zero
  | x :: xs => CR.add x (listSum xs)

def listProd {R : Type} [CR R] : List R → R
  | [] => CR.one
  | x :: xs => CR.mul x (listProd xs)

theorem listSum_eraseFirst {α R : Type} [DecidableEq α] [CR R] (f : α → R) (x : α) :
    ∀ {l : List α}, x ∈ l → listSum (l.map f) = CR.add (f x) (listSum ((eraseFirst x l).map f))
  | [], h => nomatch h
  | a :: l, h => by
    simp only [eraseFirst]
    split
    · next hax => subst hax; rfl
    · next hne =>
      cases h with
      | head => exact absurd rfl hne
      | tail _ hl =>
        simp only [List.map_cons, listSum]
        rw [listSum_eraseFirst f x hl, ← CR.add_assoc, CR.add_comm (f a) (f x), CR.add_assoc]

theorem listProd_eraseFirst {α R : Type} [DecidableEq α] [CR R] (f : α → R) (x : α) :
    ∀ {l : List α}, x ∈ l → listProd (l.map f) = CR.mul (f x) (listProd ((eraseFirst x l).map f))
  | [], h => nomatch h
  | a :: l, h => by
    simp only [eraseFirst]
    split
    · next hax => subst hax; rfl
    · next hne =>
      cases h with
      | head => exact absurd rfl hne
      | tail _ hl =>
        simp only [List.map_cons, listProd]
        rw [listProd_eraseFirst f x hl, ← CR.mul_assoc, CR.mul_comm (f a) (f x), CR.mul_assoc]

theorem listSum_congr {α R : Type} [CR R] {l : List α} {f g : α → R}
    (h : ∀ x ∈ l, f x = g x) : listSum (l.map f) = listSum (l.map g) := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, listSum]
    rw [h a (List.Mem.head _), ih (fun x hx => h x (List.Mem.tail _ hx))]

theorem listProd_congr {α R : Type} [CR R] {l : List α} {f g : α → R}
    (h : ∀ x ∈ l, f x = g x) : listProd (l.map f) = listProd (l.map g) := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, listProd]
    rw [h a (List.Mem.head _), ih (fun x hx => h x (List.Mem.tail _ hx))]

theorem listSum_bijection {α β R : Type} [DecidableEq α] [DecidableEq β] [CR R]
    (g : α → β) (ginv : β → α) (f : β → R) :
    ∀ (k : Nat) (l1 : List α) (l2 : List β), l1.length ≤ k →
      MyNodup l1 → MyNodup l2 →
      (∀ x ∈ l1, g x ∈ l2 ∧ ginv (g x) = x) →
      (∀ y ∈ l2, ginv y ∈ l1 ∧ g (ginv y) = y) →
      listSum (l1.map (fun x => f (g x))) = listSum (l2.map f) := by
  intro k
  induction k with
  | zero =>
    intro l1 l2 hlen _ _ _ h2
    cases l1 with
    | cons _ _ => simp at hlen
    | nil =>
      cases l2 with
      | nil => rfl
      | cons b _ => exact absurd (h2 b (List.Mem.head _)).1 (by simp)
  | succ m ih =>
    intro l1 l2 hlen hnd1 hnd2 h1 h2
    cases l1 with
    | nil =>
      cases l2 with
      | nil => rfl
      | cons b _ => exact absurd (h2 b (List.Mem.head _)).1 (by simp)
    | cons a rest =>
      cases hnd1 with
      | cons ha hndRest =>
        have hga := (h1 a (List.Mem.head _)).1
        let l2' := eraseFirst (g a) l2
        have hnd2' : MyNodup l2' := myNodup_eraseFirst (g a) hnd2
        have h1' : ∀ x ∈ rest, g x ∈ l2' ∧ ginv (g x) = x := by
          intro x hx
          have ⟨hgx, hinvx⟩ := h1 x (List.Mem.tail _ hx)
          refine ⟨(mem_eraseFirst_of_nodup (g a) hnd2 (g x)).mpr ⟨hgx, ?_⟩, hinvx⟩
          intro heq
          have hxa : x = a := by
            rw [← hinvx, heq, (h1 a (List.Mem.head _)).2]
          exact ha (hxa ▸ hx)
        have h2' : ∀ y ∈ l2', ginv y ∈ rest ∧ g (ginv y) = y := by
          intro y hy
          have ⟨hyl2, hne⟩ := (mem_eraseFirst_of_nodup (g a) hnd2 y).mp hy
          have ⟨hgy, hggy⟩ := h2 y hyl2
          cases hgy with
          | head => exact absurd (hggy.symm) hne
          | tail _ hmem => exact ⟨hmem, hggy⟩
        simp only [List.map_cons, listSum]
        rw [listSum_eraseFirst f (g a) hga]
        exact congrArg (CR.add (f (g a))) (ih rest l2' (by simp at hlen; omega) hndRest hnd2' h1' h2')

theorem listProd_bijection {α β R : Type} [DecidableEq α] [DecidableEq β] [CR R]
    (g : α → β) (ginv : β → α) (f : β → R) :
    ∀ (k : Nat) (l1 : List α) (l2 : List β), l1.length ≤ k →
      MyNodup l1 → MyNodup l2 →
      (∀ x ∈ l1, g x ∈ l2 ∧ ginv (g x) = x) →
      (∀ y ∈ l2, ginv y ∈ l1 ∧ g (ginv y) = y) →
      listProd (l1.map (fun x => f (g x))) = listProd (l2.map f) := by
  intro k
  induction k with
  | zero =>
    intro l1 l2 hlen _ _ _ h2
    cases l1 with
    | cons _ _ => simp at hlen
    | nil =>
      cases l2 with
      | nil => rfl
      | cons b _ => exact absurd (h2 b (List.Mem.head _)).1 (by simp)
  | succ m ih =>
    intro l1 l2 hlen hnd1 hnd2 h1 h2
    cases l1 with
    | nil =>
      cases l2 with
      | nil => rfl
      | cons b _ => exact absurd (h2 b (List.Mem.head _)).1 (by simp)
    | cons a rest =>
      cases hnd1 with
      | cons ha hndRest =>
        have hga := (h1 a (List.Mem.head _)).1
        let l2' := eraseFirst (g a) l2
        have hnd2' : MyNodup l2' := myNodup_eraseFirst (g a) hnd2
        have h1' : ∀ x ∈ rest, g x ∈ l2' ∧ ginv (g x) = x := by
          intro x hx
          have ⟨hgx, hinvx⟩ := h1 x (List.Mem.tail _ hx)
          refine ⟨(mem_eraseFirst_of_nodup (g a) hnd2 (g x)).mpr ⟨hgx, ?_⟩, hinvx⟩
          intro heq
          have hxa : x = a := by
            rw [← hinvx, heq, (h1 a (List.Mem.head _)).2]
          exact ha (hxa ▸ hx)
        have h2' : ∀ y ∈ l2', ginv y ∈ rest ∧ g (ginv y) = y := by
          intro y hy
          have ⟨hyl2, hne⟩ := (mem_eraseFirst_of_nodup (g a) hnd2 y).mp hy
          have ⟨hgy, hggy⟩ := h2 y hyl2
          cases hgy with
          | head => exact absurd (hggy.symm) hne
          | tail _ hmem => exact ⟨hmem, hggy⟩
        simp only [List.map_cons, listProd]
        rw [listProd_eraseFirst f (g a) hga]
        exact congrArg (CR.mul (f (g a))) (ih rest l2' (by simp at hlen; omega) hndRest hnd2' h1' h2')

theorem listLength_bijection {α β : Type} [DecidableEq α] [DecidableEq β]
    (g : α → β) (ginv : β → α) :
    ∀ (k : Nat) (l1 : List α) (l2 : List β), l1.length ≤ k →
      MyNodup l1 → MyNodup l2 →
      (∀ x ∈ l1, g x ∈ l2 ∧ ginv (g x) = x) →
      (∀ y ∈ l2, ginv y ∈ l1 ∧ g (ginv y) = y) →
      l1.length = l2.length := by
  intro k
  induction k with
  | zero =>
    intro l1 l2 hlen _ _ _ h2
    cases l1 with
    | cons _ _ => simp at hlen
    | nil =>
      cases l2 with
      | nil => rfl
      | cons b _ => exact absurd (h2 b (List.Mem.head _)).1 (by simp)
  | succ m ih =>
    intro l1 l2 hlen hnd1 hnd2 h1 h2
    cases l1 with
    | nil =>
      cases l2 with
      | nil => rfl
      | cons b _ => exact absurd (h2 b (List.Mem.head _)).1 (by simp)
    | cons a rest =>
      cases hnd1 with
      | cons ha hndRest =>
        have hga := (h1 a (List.Mem.head _)).1
        let l2' := eraseFirst (g a) l2
        have hnd2' : MyNodup l2' := myNodup_eraseFirst (g a) hnd2
        have h1' : ∀ x ∈ rest, g x ∈ l2' ∧ ginv (g x) = x := by
          intro x hx
          have ⟨hgx, hinvx⟩ := h1 x (List.Mem.tail _ hx)
          refine ⟨(mem_eraseFirst_of_nodup (g a) hnd2 (g x)).mpr ⟨hgx, ?_⟩, hinvx⟩
          intro heq
          have hxa : x = a := by
            rw [← hinvx, heq, (h1 a (List.Mem.head _)).2]
          exact ha (hxa ▸ hx)
        have h2' : ∀ y ∈ l2', ginv y ∈ rest ∧ g (ginv y) = y := by
          intro y hy
          have ⟨hyl2, hne⟩ := (mem_eraseFirst_of_nodup (g a) hnd2 y).mp hy
          have ⟨hgy, hggy⟩ := h2 y hyl2
          cases hgy with
          | head => exact absurd (hggy.symm) hne
          | tail _ hmem => exact ⟨hmem, hggy⟩
        have hlenEq := ih rest l2' (by simp only [List.length_cons] at hlen; omega) hndRest hnd2' h1' h2'
        have her := length_eraseFirst_of_mem (g a) hga
        change l2'.length + 1 = l2.length at her
        simp only [List.length_cons]
        omega

-- Permutations of {0, ..., n - 1} via filtered allLists
def allLists (len bound : Nat) : List (List Nat) :=
  match len with
  | 0 => [[]]
  | k + 1 => (List.range bound).flatMap (fun x => (allLists k bound).map (fun r => x :: r))

theorem mem_allLists (bound : Nat) : ∀ (len : Nat) (p : List Nat),
    p ∈ allLists len bound ↔ p.length = len ∧ ∀ x ∈ p, x < bound := by
  intro len
  induction len with
  | zero =>
    intro p
    simp only [allLists, List.mem_singleton]
    constructor
    · intro h; subst h; exact ⟨rfl, fun _ hx => nomatch hx⟩
    · rintro ⟨hl, _⟩; cases p with | nil => rfl | cons _ _ => simp at hl
  | succ k ih =>
    intro p
    simp only [allLists, List.mem_flatMap, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨a, ha, r, hr, hp⟩
      subst hp
      have ⟨hrl, hrb⟩ := (ih r).mp hr
      refine ⟨by simp [hrl], ?_⟩
      intro x hx
      cases hx with
      | head => exact ha
      | tail _ hxr => exact hrb x hxr
    · rintro ⟨hl, hb⟩
      cases p with
      | nil => simp at hl
      | cons a r =>
        refine ⟨a, hb a (List.Mem.head _), r, (ih r).mpr ⟨by simp at hl; exact hl, fun x hx => hb x (List.Mem.tail _ hx)⟩, rfl⟩

theorem myNodup_allLists (bound : Nat) : ∀ (len : Nat), MyNodup (allLists len bound) := by
  intro len
  induction len with
  | zero => exact MyNodup.cons (by simp) MyNodup.nil
  | succ k ih =>
    simp only [allLists]
    have hflat : ∀ (xs : List Nat), MyNodup xs →
        MyNodup (xs.flatMap (fun a => (allLists k bound).map (fun r => a :: r))) := by
      intro xs hxs
      induction hxs with
      | nil => exact MyNodup.nil
      | @cons a rest ha hndRest ihRest =>
        simp only [List.flatMap_cons]
        apply myNodup_append
        · exact myNodup_map_inj (fun _ _ h => (List.cons.inj h).2) ih
        · exact ihRest
        · intro y hy1 hy2
          rcases List.mem_map.mp hy1 with ⟨r1, _, hr1⟩
          rcases List.mem_flatMap.mp hy2 with ⟨b, hb, hyb⟩
          rcases List.mem_map.mp hyb with ⟨r2, _, hr2⟩
          have hcons : a :: r1 = b :: r2 := hr1.trans hr2.symm
          exact ha ((List.cons.inj hcons).1 ▸ hb)
    exact hflat (List.range bound) (myNodup_range bound)

def isPermBool (n : Nat) (p : List Nat) : Bool :=
  (p.length == n) && (List.range n).all (fun x => p.contains x)

def permsList (n : Nat) : List (List Nat) :=
  (allLists n n).filter (isPermBool n)

theorem myNodup_permsList (n : Nat) : MyNodup (permsList n) :=
  myNodup_filter _ (myNodup_allLists n n)

def idxOfAux (target idx : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => if x = target then idx else idxOfAux target (idx + 1) xs

def idxOf (target : Nat) (p : List Nat) : Nat := idxOfAux target 0 p

def invPerm (n : Nat) (p : List Nat) : List Nat :=
  (List.range n).map (fun x => idxOf x p)

theorem list_nodup_of_surj_nat {n : Nat} {p : List Nat}
    (hlen : p.length = n) (hsurj : ∀ x < n, x ∈ p) : MyNodup p := by
  -- Pigeonhole via eraseFirst on List.range n: if p had a duplicate, removing all elements of p
  -- would cover List.range n with fewer than n elements!
  have hcard : ∀ (k : Nat) (l target : List Nat), l.length ≤ k →
      MyNodup target → (∀ x ∈ target, x ∈ l) → target.length ≤ l.length ∧ (target.length = l.length → MyNodup l) := by
    intro k
    induction k with
    | zero =>
      intro l target hl _ hsub
      cases l with
      | cons _ _ => simp at hl
      | nil =>
        cases target with
        | nil => exact ⟨Nat.le_refl 0, fun _ => MyNodup.nil⟩
        | cons a _ => exact absurd (hsub a (List.Mem.head _)) (by simp)
    | succ m ih =>
      intro l target hl hndT hsub
      cases l with
      | nil =>
        cases target with
        | nil => exact ⟨Nat.le_refl 0, fun _ => MyNodup.nil⟩
        | cons a _ => exact absurd (hsub a (List.Mem.head _)) (by simp)
      | cons a rest =>
        by_cases haT : a ∈ target
        · let t' := eraseFirst a target
          have hsub' : ∀ x ∈ t', x ∈ rest := by
            intro x hx
            have ⟨hxT, hne⟩ := (mem_eraseFirst_of_nodup a hndT x).mp hx
            cases hsub x hxT with
            | head => exact absurd rfl hne
            | tail _ h => exact h
          have ⟨hle, hndRest⟩ := ih rest t' (by simp only [List.length_cons] at hl; omega) (myNodup_eraseFirst a hndT) hsub'
          have her := length_eraseFirst_of_mem a haT
          change t'.length + 1 = target.length at her
          refine ⟨by simp only [List.length_cons]; omega, ?_⟩
          intro heq
          have heq' : t'.length = rest.length := by simp only [List.length_cons] at heq; omega
          apply MyNodup.cons
          · intro haRest
            -- If a ∈ rest, then rest covers ALL of target (of length t'.length + 1 > rest.length)!
            have hsubAll : ∀ x ∈ target, x ∈ rest := by
              intro x hx
              by_cases hxa : x = a
              · exact hxa ▸ haRest
              · exact hsub' x ((mem_eraseFirst_of_nodup a hndT x).mpr ⟨hx, hxa⟩)
            have hleAll := (ih rest target (by simp only [List.length_cons] at hl; omega) hndT hsubAll).1
            omega
          · exact hndRest heq'
        · have hsub' : ∀ x ∈ target, x ∈ rest := by
            intro x hx
            cases hsub x hx with
            | head => exact absurd hx haT
            | tail _ h => exact h
          have hle := (ih rest target (by simp only [List.length_cons] at hl; omega) hndT hsub').1
          exact ⟨by simp only [List.length_cons]; omega, fun heq => by simp only [List.length_cons] at heq; omega⟩
  have ⟨_, hnd⟩ := hcard n p (List.range n) (by omega) (myNodup_range n) (fun x hx => hsurj x (List.mem_range.mp hx))
  exact hnd (by rw [List.length_range, hlen])

theorem idxOfAux_lt_and_getD (target : Nat) : ∀ (base : Nat) (p : List Nat),
    target ∈ p →
    base ≤ idxOfAux target base p ∧
    idxOfAux target base p < base + p.length ∧
    p.getD (idxOfAux target base p - base) 0 = target := by
  intro base p hmem
  induction p generalizing base with
  | nil => cases hmem
  | cons a rest ih =>
    simp only [idxOfAux]
    split
    · next h =>
      subst h
      refine ⟨Nat.le_refl _, by simp, ?_⟩
      simp [Nat.sub_self]
    · next hne =>
      cases hmem with
      | head => exact absurd rfl hne
      | tail _ hrest =>
        have ⟨hge, hlt, hget⟩ := ih (base + 1) hrest
        refine ⟨by omega, by simp; omega, ?_⟩
        have hpos : idxOfAux target (base + 1) rest - base = (idxOfAux target (base + 1) rest - (base + 1)) + 1 := by omega
        rw [hpos]
        exact hget

theorem getD_inj_of_nodup : ∀ {p : List Nat}, MyNodup p → ∀ {i j : Nat},
    i < p.length → j < p.length → p.getD i 0 = p.getD j 0 → i = j := by
  intro p hnd
  induction hnd with
  | nil => intro i _ hi; simp at hi
  | @cons a rest ha hndRest ih =>
    intro i j hi hj heq
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.getD_cons_zero, List.getD_cons_succ] at heq
        have hj' : j' < rest.length := by simp at hj; omega
        have hmem : rest.getD j' 0 ∈ rest := by
          have : rest.getD j' 0 = rest[j'] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
          rw [this]; exact List.getElem_mem hj'
        exact absurd (heq ▸ hmem) ha
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getD_cons_zero, List.getD_cons_succ] at heq
        have hi' : i' < rest.length := by simp at hi; omega
        have hmem : rest.getD i' 0 ∈ rest := by
          have : rest.getD i' 0 = rest[i'] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
          rw [this]; exact List.getElem_mem hi'
        exact absurd (heq.symm ▸ hmem) ha
      | succ j' =>
        simp only [List.getD_cons_succ] at heq
        exact congrArg Nat.succ (ih (by simp at hi; omega) (by simp at hj; omega) heq)

theorem mem_permsList_iff (n : Nat) (p : List Nat) :
    p ∈ permsList n ↔ p.length = n ∧ (∀ x ∈ p, x < n) ∧ (∀ x < n, x ∈ p) := by
  simp only [permsList, List.mem_filter, mem_allLists, isPermBool, Bool.and_eq_true, beq_iff_eq,
             List.all_eq_true, List.mem_range, List.contains_eq_mem, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hl, hlt⟩, ⟨_, hsurj⟩⟩; exact ⟨hl, hlt, hsurj⟩
  · rintro ⟨hl, hlt, hsurj⟩; exact ⟨⟨hl, hlt⟩, ⟨hl, hsurj⟩⟩

theorem perm_getD_lt {n : Nat} {p : List Nat} (hp : p ∈ permsList n) {i : Nat} (hi : i < n) :
    p.getD i 0 < n := by
  have ⟨hl, hlt, _⟩ := (mem_permsList_iff n p).mp hp
  have hi' : i < p.length := hl ▸ hi
  have heq : p.getD i 0 = p[i] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
  rw [heq]
  exact hlt p[i] (List.getElem_mem hi')

theorem invPerm_getD {n : Nat} (p : List Nat) {x : Nat} (hx : x < n) :
    (invPerm n p).getD x 0 = idxOf x p := by
  unfold invPerm
  have hx' : x < ((List.range n).map (fun y => idxOf y p)).length := by simp [hx]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx']
  simp

theorem perm_inv_left {n : Nat} {p : List Nat} (hp : p ∈ permsList n) {x : Nat} (hx : x < n) :
    p.getD ((invPerm n p).getD x 0) 0 = x := by
  have ⟨_, _, hsurj⟩ := (mem_permsList_iff n p).mp hp
  rw [invPerm_getD p hx]
  have ⟨_, _, hget⟩ := idxOfAux_lt_and_getD x 0 p (hsurj x hx)
  simpa [idxOf] using hget

theorem perm_inv_right {n : Nat} {p : List Nat} (hp : p ∈ permsList n) {i : Nat} (hi : i < n) :
    (invPerm n p).getD (p.getD i 0) 0 = i := by
  have ⟨hl, _, hsurj⟩ := (mem_permsList_iff n p).mp hp
  have hnd := list_nodup_of_surj_nat hl hsurj
  have hpi := perm_getD_lt hp hi
  have hinv_lt : (invPerm n p).getD (p.getD i 0) 0 < n := by
    rw [invPerm_getD p hpi]
    have ⟨_, hlt, _⟩ := idxOfAux_lt_and_getD (p.getD i 0) 0 p (hsurj _ hpi)
    simpa [idxOf, hl] using hlt
  have heq : p.getD ((invPerm n p).getD (p.getD i 0) 0) 0 = p.getD i 0 :=
    perm_inv_left hp hpi
  exact getD_inj_of_nodup hnd (hl ▸ hinv_lt) (hl ▸ hi) heq

theorem invPerm_mem_permsList {n : Nat} {p : List Nat} (hp : p ∈ permsList n) :
    invPerm n p ∈ permsList n := by
  have ⟨hl, _, hsurj⟩ := (mem_permsList_iff n p).mp hp
  rw [mem_permsList_iff]
  refine ⟨by simp [invPerm], ?_, ?_⟩
  · intro j hj
    rcases List.mem_map.mp hj with ⟨x, hx, rfl⟩
    have ⟨_, hlt, _⟩ := idxOfAux_lt_and_getD x 0 p (hsurj x (List.mem_range.mp hx))
    simpa [idxOf, hl] using hlt
  · intro i hi
    have hpi := perm_getD_lt hp hi
    have hidx : idxOf (p.getD i 0) p = i := by
      rw [← invPerm_getD p hpi]
      exact perm_inv_right hp hi
    rw [← hidx]
    exact List.mem_map.mpr ⟨p.getD i 0, List.mem_range.mpr hpi, rfl⟩

theorem invPerm_invol {n : Nat} {p : List Nat} (hp : p ∈ permsList n) :
    invPerm n (invPerm n p) = p := by
  have ⟨hl, _, _⟩ := (mem_permsList_iff n p).mp hp
  have hinv := invPerm_mem_permsList hp
  apply List.ext_getElem
  · simp [invPerm, hl]
  · intro i hi1 hi2
    have hi : i < n := by simp [invPerm] at hi1; exact hi1
    have h1 : (invPerm n (invPerm n p))[i] = (invPerm n (invPerm n p)).getD i 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1]
    have h2 : p[i] = p.getD i 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]
    rw [h1, h2]
    have hpi := perm_getD_lt hp hi
    have ⟨hlI, _, hsurjI⟩ := (mem_permsList_iff n (invPerm n p)).mp hinv
    have hndI := list_nodup_of_surj_nat hlI hsurjI
    have hLHS := perm_inv_left hinv hi
    have hRHS := perm_inv_right hp hi
    have hltLHS : (invPerm n (invPerm n p)).getD i 0 < (invPerm n p).length := by
      have h1 := perm_getD_lt (invPerm_mem_permsList hinv) hi
      omega
    have hpiL : p.getD i 0 < (invPerm n p).length := by omega
    exact getD_inj_of_nodup hndI hltLHS hpiL (hLHS.trans hRHS.symm)

-- Inversion pairs & exact pair-swap bijection invCount (invPerm n p) = invCount n p
def allPairs (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap (fun i => (List.range n).map (fun j => (i, j)))

theorem myNodup_allPairs (n : Nat) : MyNodup (allPairs n) := by
  have hflat : ∀ (xs : List Nat), MyNodup xs →
      MyNodup (xs.flatMap (fun i => (List.range n).map (fun j => (i, j)))) := by
    intro xs hxs
    induction hxs with
    | nil => exact MyNodup.nil
    | @cons a rest ha hndRest ihRest =>
      simp only [List.flatMap_cons]
      apply myNodup_append
      · exact myNodup_map_inj (fun _ _ h => (Prod.mk.inj h).2) (myNodup_range n)
      · exact ihRest
      · intro y hy1 hy2
        rcases List.mem_map.mp hy1 with ⟨j1, _, hj1⟩
        rcases List.mem_flatMap.mp hy2 with ⟨b, hb, hyb⟩
        rcases List.mem_map.mp hyb with ⟨j2, _, hj2⟩
        have heq : (a, j1) = (b, j2) := hj1.trans hj2.symm
        exact ha ((Prod.mk.inj heq).1 ▸ hb)
  exact hflat (List.range n) (myNodup_range n)

def invPairs (n : Nat) (p : List Nat) : List (Nat × Nat) :=
  (allPairs n).filter (fun (i, j) => decide (i < j ∧ p.getD j 0 < p.getD i 0))

def invCount (n : Nat) (p : List Nat) : Nat := (invPairs n p).length

theorem mem_invPairs_iff (n : Nat) (p : List Nat) (i j : Nat) :
    (i, j) ∈ invPairs n p ↔ i < n ∧ j < n ∧ i < j ∧ p.getD j 0 < p.getD i 0 := by
  simp only [invPairs, allPairs, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range,
             decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, ha, b, hb, hab⟩, hcond⟩
    cases hab
    exact ⟨ha, hb, hcond⟩
  · rintro ⟨hi, hj, hlt, hinv⟩
    exact ⟨⟨i, hi, j, hj, rfl⟩, hlt, hinv⟩

theorem invCount_invPerm {n : Nat} {p : List Nat} (hp : p ∈ permsList n) :
    invCount n (invPerm n p) = invCount n p := by
  unfold invCount
  have hinv := invPerm_mem_permsList hp
  let q := invPerm n p
  let g : Nat × Nat → Nat × Nat := fun (u, v) => (q.getD v 0, q.getD u 0)
  let ginv : Nat × Nat → Nat × Nat := fun (i, j) => (p.getD j 0, p.getD i 0)
  apply listLength_bijection g ginv (invPairs n q).length (invPairs n q) (invPairs n p)
    (Nat.le_refl _) (myNodup_filter _ (myNodup_allPairs n)) (myNodup_filter _ (myNodup_allPairs n))
  · rintro ⟨u, v⟩ huv
    have ⟨hu, hv, hlt, hq⟩ := (mem_invPairs_iff n q u v).mp huv
    refine ⟨(mem_invPairs_iff n p _ _).mpr ⟨perm_getD_lt hinv hv, perm_getD_lt hinv hu, hq, ?_⟩, ?_⟩
    · rw [perm_inv_left hp hu, perm_inv_left hp hv]; exact hlt
    · simp only [ginv, g, q, perm_inv_left hp hu, perm_inv_left hp hv]
  · rintro ⟨i, j⟩ hij
    have ⟨hi, hj, hlt, hpv⟩ := (mem_invPairs_iff n p i j).mp hij
    refine ⟨(mem_invPairs_iff n q _ _).mpr ⟨perm_getD_lt hp hj, perm_getD_lt hp hi, hpv, ?_⟩, ?_⟩
    · rw [perm_inv_right hp hi, perm_inv_right hp hj]; exact hlt
    · simp only [g, ginv, q, perm_inv_right hp hi, perm_inv_right hp hj]

-- Universal Leibniz Determinant over ANY CR S and ALL n : Nat!
def permSign {S : Type} [CR S] (n : Nat) (p : List Nat) : S :=
  match invCount n p % 2 == 0 with
  | true => CR.one
  | false => CR.neg CR.one

def detMat {S : Type} [CR S] (n : Nat) (M : Nat → Nat → S) : S :=
  listSum ((permsList n).map (fun p =>
    CR.mul (permSign n p) (listProd ((List.range n).map (fun i => M i (p.getD i 0))))))

theorem detMat_transpose {S : Type} [CR S] (n : Nat) (M : Nat → Nat → S) :
    detMat n (fun i j => M j i) = detMat n M := by
  unfold detMat
  have hterm : ∀ p ∈ permsList n,
      CR.mul (permSign (S := S) n p) (listProd ((List.range n).map (fun i => M (p.getD i 0) i))) =
      CR.mul (permSign (S := S) n (invPerm n p))
             (listProd ((List.range n).map (fun j => M j ((invPerm n p).getD j 0)))) := by
    intro p hp
    have hsgn : permSign (S := S) n p = permSign n (invPerm n p) := by
      unfold permSign
      rw [invCount_invPerm hp]
    rw [hsgn]
    apply congrArg (CR.mul _)
    have hinv := invPerm_mem_permsList hp
    have hprod := listProd_bijection (R := S) (fun i => p.getD i 0) (fun j => (invPerm n p).getD j 0)
      (fun j => M j ((invPerm n p).getD j 0)) n (List.range n) (List.range n)
      (by simp) (myNodup_range n) (myNodup_range n)
      (fun i hi => ⟨List.mem_range.mpr (perm_getD_lt hp (List.mem_range.mp hi)),
                    perm_inv_right hp (List.mem_range.mp hi)⟩)
      (fun j hj => ⟨List.mem_range.mpr (perm_getD_lt hinv (List.mem_range.mp hj)),
                    perm_inv_left hp (List.mem_range.mp hj)⟩)
    rw [← hprod]
    apply listProd_congr
    intro i hi
    rw [perm_inv_right hp (List.mem_range.mp hi)]
  rw [listSum_congr hterm]
  exact listSum_bijection (invPerm n) (invPerm n)
    (fun q => CR.mul (permSign n q) (listProd ((List.range n).map (fun j => M j (q.getD j 0)))))
    (permsList n).length (permsList n) (permsList n) (Nat.le_refl _)
    (myNodup_permsList n) (myNodup_permsList n)
    (fun p hp => ⟨invPerm_mem_permsList hp, invPerm_invol hp⟩)
    (fun p hp => ⟨invPerm_mem_permsList hp, invPerm_invol hp⟩)

theorem qConj_listSum {R : Type} [CR R] (P : R) (xs : List (QuadExt R)) :
    letI := quadExtCR P
    qConj (listSum xs) = listSum (xs.map qConj) := by
  letI := quadExtCR P
  induction xs with
  | nil => exact qConj_zero
  | cons a rest ih =>
    simp only [listSum, List.map_cons]
    change qConj (qExtAdd a (listSum rest)) = qExtAdd (qConj a) (listSum (rest.map qConj))
    rw [qConj_add, ih]

theorem qConj_listProd {R : Type} [CR R] (P : R) (xs : List (QuadExt R)) :
    letI := quadExtCR P
    qConj (listProd xs) = listProd (xs.map qConj) := by
  letI := quadExtCR P
  induction xs with
  | nil => exact qConj_one
  | cons a rest ih =>
    simp only [listProd, List.map_cons]
    change qConj (qExtMul P a (listProd rest)) = qExtMul P (qConj a) (listProd (rest.map qConj))
    rw [qConj_mul, ih]

theorem qConj_detMat {R : Type} [CR R] (P : R) (n : Nat) (M : Nat → Nat → QuadExt R) :
    letI := quadExtCR P
    qConj (detMat n M) = detMat n (fun i j => qConj (M i j)) := by
  letI := quadExtCR P
  unfold detMat
  rw [qConj_listSum, List.map_map]
  apply listSum_congr
  intro p _
  change qConj (qExtMul P (permSign (S := QuadExt R) n p) _) =
         qExtMul P (permSign (S := QuadExt R) n p) _
  rw [qConj_mul, qConj_listProd, List.map_map]
  have hsgn : qConj (permSign (S := QuadExt R) n p) = permSign (S := QuadExt R) n p := by
    unfold permSign
    cases invCount n p % 2 == 0
    · change qConj (qExtNeg qExtOne) = qExtNeg qExtOne
      rw [qConj_neg, qConj_one]
    · exact qConj_one
  rw [hsgn]
  rfl

/-- **Theorem 3.3 (Universal `sigma`-Hermitian Determinant Galois Invariance & `im(det M) = 0`).**
    For ALL `n : Nat`, ANY commutative ring `R`, ANY `P : R`, and ANY `sigma`-Hermitian matrix
    `M` over `R[Z]/(Z^2 - P)` (`qConj (M i j) = M j i`), the Leibniz determinant satisfies
    `qConj (detMat n M) = detMat n M`. Over `Int`, this forces `(detMat n M).im = 0` for ALL `n`. -/
theorem quad_ext_hermitian_det_conj_fixed_universal :
    (∀ {R : Type} [CR R] (P : R) (n : Nat) (M : Nat → Nat → QuadExt R),
      (∀ i j, qConj (M i j) = M j i) →
      letI := quadExtCR P
      qConj (detMat n M) = detMat n M) ∧
    (∀ (P : Int) (n : Nat) (M : Nat → Nat → QuadExt Int),
      (∀ i j, qConj (M i j) = M j i) →
      letI := quadExtCR P
      (detMat n M).im = 0) := by
  have h1 : ∀ {R : Type} [CR R] (P : R) (n : Nat) (M : Nat → Nat → QuadExt R),
      (∀ i j, qConj (M i j) = M j i) →
      letI := quadExtCR P
      qConj (detMat n M) = detMat n M := by
    intro R _ P n M hherm
    letI := quadExtCR P
    rw [qConj_detMat]
    have heq : (fun i j => qConj (M i j)) = (fun i j => M j i) :=
      funext (fun i => funext (fun j => hherm i j))
    rw [heq, detMat_transpose]
  refine ⟨h1, ?_⟩
  intro P n M hherm
  letI := quadExtCR P
  have hfix := h1 P n M hherm
  have him : - (detMat n M).im = (detMat n M).im := congrArg QuadExt.im hfix
  omega

-- Universal Toeplitz corollary & concrete j = 1..6 + KNS leading exponents
def toeplitzQuad (a d : Nat → Int) (i j : Nat) : QuadExt Int :=
  if j ≤ i then ⟨a (i - j), d (i - j)⟩ else ⟨a (j - i), -d (j - i)⟩

def detQuadRowLoop (P : Int) (recFn : List (List (QuadExt Int)) → QuadExt Int)
    (rest : List (List (QuadExt Int))) (c : Nat) : List (QuadExt Int) → QuadExt Int
  | [] => ⟨0, 0⟩
  | x :: xs =>
    let sub := rest.map (fun r => r.eraseIdx c)
    let term := qExtMul P x (recFn sub)
    let tail := detQuadRowLoop P recFn rest (c + 1) xs
    match c % 2 == 0 with
    | true => qExtAdd term tail
    | false => qExtAdd (qExtNeg term) tail

def detQuadCofactorAux (P : Int) : Nat → List (List (QuadExt Int)) → QuadExt Int
  | 0, _ => ⟨1, 0⟩
  | _ + 1, [] => ⟨1, 0⟩
  | _ + 1, [[x]] => x
  | fuel + 1, row0 :: rest => detQuadRowLoop P (detQuadCofactorAux P fuel) rest 0 row0

def checkKnsConcrete : Bool :=
  let a : List Int := [3, -5, 7, -11, 13, -17]
  let d : List Int := [0, 2, -4, 6, -8, 10]
  let P : Int := 23
  let mat (j : Nat) : List (List (QuadExt Int)) :=
    (List.range j).map (fun r =>
      (List.range j).map (fun c =>
        match Nat.ble c r with
        | true => ⟨a.getD (r - c) 0, d.getD (r - c) 0⟩
        | false => ⟨a.getD (c - r) 0, -(d.getD (c - r) 0)⟩))
  let detsOk := [1, 2, 3, 4, 5].all (fun j => (detQuadCofactorAux P j (mat j)).im == 0)
  let e7Exp := [1, 2, 3, 4, 5].map (fun j => 2 * j * (27 - j + 1) / 2)
  let e8Exp := [1, 2, 3, 4, 5, 6].map (fun j => 2 * j * (58 - j + 1) / 4)
  detsOk && (e7Exp == [27, 52, 75, 96, 115]) && (e8Exp == [29, 57, 84, 110, 135, 159])

/-- **Theorem 3.4 (Universal Galois-Conjugate Toeplitz `det_Z = 0` & KNS `E_7/E_8` Leading Exponents).**
    For ALL `n : Nat`, ANY `P : Int`, and ANY sequences `a, d : Nat -> Int` with `d 0 = 0`, the
    Toeplitz matrix `T_{i,j} = a_{|i-j|} + sgn(i - j) d_{|i-j|} Z` is `sigma`-Hermitian, so
    `(detMat n T).im = 0` universally. In addition, the KNS `E_7` and `E_8` leading exponent
    sequences equal `[27, 52, 75, 96, 115]` and `[29, 57, 84, 110, 135, 159]`. -/
theorem kns_toeplitz_z_cancellation_and_leading_exponents :
    (∀ (P : Int) (n : Nat) (a d : Nat → Int), d 0 = 0 →
      letI := quadExtCR P
      (detMat n (toeplitzQuad a d)).im = 0) ∧
    checkKnsConcrete = true := by
  refine ⟨?_, by decide⟩
  intro P n a d hd0
  apply quad_ext_hermitian_det_conj_fixed_universal.2 P n (toeplitzQuad a d)
  intro i j
  unfold toeplitzQuad qConj
  by_cases hji : j ≤ i
  · by_cases hij : i ≤ j
    · have heq : i = j := Nat.le_antisymm hij hji
      subst heq
      simp only [Nat.le_refl, ↓reduceIte, Nat.sub_self, hd0]
      change QuadExt.mk (a 0) (-0) = QuadExt.mk (a 0) 0
      simp
    · simp only [hji, hij, ↓reduceIte]
      rfl
  · have hij : i ≤ j := by omega
    simp only [hji, hij, ↓reduceIte]
    change QuadExt.mk (a (j - i)) (- -d (j - i)) = QuadExt.mk (a (j - i)) (d (j - i))
    rw [Int.neg_neg]

-- Pillar 3.5: F_3^2 54-cap enumeration & signed Sidon ceiling 4
def f3Add (a b : Nat) : Nat :=
  let ax := a / 3; let ay := a % 3
  let bx := b / 3; let by_ := b % 3
  ((ax + bx) % 3) * 3 + ((ay + by_) % 3)

def isCollinearF3 (a b c : Nat) : Bool :=
  f3Add (f3Add a b) c == 0

def g18Add (u v : Nat) : Nat :=
  let pu := u / 2; let su := u % 2
  let pv := v / 2; let sv := v % 2
  f3Add pu pv * 2 + ((su + sv) % 2)

-- Top-level structural recursion for F_3^2 caps & F_3^2 x Z_2 signed Sidon counts
def countCapsLoop (recFn : Nat → List Nat → Nat) (chosen : List Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | s + 1, x =>
    let ok := chosen.all (fun a => chosen.all (fun b =>
      match Nat.blt a b with | true => !isCollinearF3 a b x | false => true))
    let addHere := match ok with | true => recFn (x + 1) (x :: chosen) | false => 0
    addHere + countCapsLoop recFn chosen s (x + 1)

def countCaps : Nat → Nat → List Nat → Nat
  | 0, _, _ => 1
  | r + 1, start, chosen => countCapsLoop (countCaps r) chosen (9 - start) start

def addSidonSums (x : Nat) (m : Nat) : List Nat → Option Nat
  | [] => some m
  | y :: ys =>
    let sVal := g18Add x y
    match bitAt m sVal == 1 with
    | true => none
    | false => addSidonSums x (m + 2 ^ sVal) ys

def countSidonLoop (recFn : Nat → List Nat → Nat → Nat) (chosen : List Nat) (usedMask : Nat) :
    Nat → Nat → Nat
  | 0, _ => 0
  | s + 1, x =>
    let addHere :=
      match addSidonSums x usedMask (x :: chosen) with
      | none => 0
      | some m' => recFn (x + 1) (x :: chosen) m'
    addHere + countSidonLoop recFn chosen usedMask s (x + 1)

def countSidon : Nat → Nat → List Nat → Nat → Nat
  | 0, _, _, _ => 1
  | r + 1, start, chosen, usedMask => countSidonLoop (countSidon r) chosen usedMask (18 - start) start

def countSidon4SplitLoop (recFn : Nat → List Nat → Nat → Nat × Nat) (chosen : List Nat) (usedMask : Nat) :
    Nat → Nat → Nat × Nat
  | 0, _ => (0, 0)
  | s + 1, x =>
    let (a1, b1) :=
      match addSidonSums x usedMask (x :: chosen) with
      | none => (0, 0)
      | some m' => recFn (x + 1) (x :: chosen) m'
    let (a2, b2) := countSidon4SplitLoop recFn chosen usedMask s (x + 1)
    (a1 + a2, b1 + b2)

def countSidon4Split : Nat → Nat → List Nat → Nat → Nat × Nat
  | 0, _, chosen, _ =>
    let nEven := (chosen.filter (fun u => u % 2 == 0)).length
    (match nEven == 3 with | true => 1 | false => 0,
     match nEven == 1 with | true => 1 | false => 0)
  | r + 1, start, chosen, usedMask =>
    countSidon4SplitLoop (countSidon4Split r) chosen usedMask (18 - start) start

def checkF3CapsAndSignedSidon : Bool :=
  let caps4 := countCaps 4 0 []
  let caps5 := countCaps 5 0 []
  let s1 := countSidon 1 0 [] 0
  let s2 := countSidon 2 0 [] 0
  let s3 := countSidon 3 0 [] 0
  let s4 := countSidon 4 0 [] 0
  let s5 := countSidon 5 0 [] 0
  let (sp31, sp13) := countSidon4Split 4 0 [] 0
  (caps4 == 54) && (caps5 == 0) &&
  (s1 == 18) && (s2 == 144) && (s3 == 576) && (s4 == 432) && (s5 == 0) &&
  (sp31 == 216) && (sp13 == 216)

/-- **Theorem 3.5 (Exhaustive `F_3^2` `54`-Cap & Signed Sidon Ceiling `4` + Universal `n >= 6` Bound).**
    Exhaustively over `F_3^2` and `F_3^2 x Z_2`:
    - `F_3^2` has exactly `54` 4-point caps and `0` 5-point caps.
    - Signed Sidon set counts in `F_3^2 x Z_2` are `{1:18, 2:144, 3:576, 4:432, 5:0}`, with
      the `432` maximal 4-element sets splitting `216` `(3,1)` + `216` `(1,3)`.
    - Universally for ALL `n >= 6`, `n (n + 1) / 2 >= 21 > 18`. -/
theorem fpp_f3_plane_caps_and_signed_sidon_ceiling :
    checkF3CapsAndSignedSidon = true ∧
    (∀ n : Nat, 6 ≤ n → 18 < n * (n + 1) / 2) := by
  refine ⟨by decide, ?_⟩
  intro n hn
  have hmul : 42 ≤ n * (n + 1) := by
    have h1 := Nat.mul_le_mul hn (show 7 ≤ n + 1 by omega)
    exact h1
  omega

-- ============================================================================
-- PILLAR 4: Combinatorial Myers-Gauss-Bonnet (p, d) Phase Transition &
--           Center-Block B = J_{2k} - P_{2k} Spectrum
-- ============================================================================

/-- **Theorem 4.1 (Universal Combinatorial Myers-Gauss-Bonnet `(p, d)` Phase Transition).**
    For ANY closed triangulated surface (`2 E = 3 F`, `V = V_p + V_d`, `2 E = p V_p + d V_d`,
    `chi = V - E + F`):
    - Exact combinatorial Gauss-Bonnet identity: `6 chi = (6 - p) V_p - (d - 6) V_d`.
    - `p = 3` (`d V_d <= V_3`): `6 chi >= (2 d + 6) V_d`.
    - `p = 4` (`d V_d <= 2 V_4`): `chi >= V_d` (`V_d <= 2` on `S^2` for ALL `d`).
    - `p = 5` (`d V_d <= 2 V_5`): `12 chi >= (12 - d) V_d`, hitting exact flatness uniquely
      at `d = 12`, with sharp `S^2` (`chi = 2`) ceilings `d = 10 -> V_10 <= 12, V <= 72` and
      `d = 11 -> V_11 <= 24, V <= 156`. -/
theorem combinatorial_gauss_bonnet_phase_transition :
    (∀ (V E F Vp Vd p d chi : Int),
      2 * E = 3 * F → V = Vp + Vd → 2 * E = p * Vp + d * Vd → chi = V - E + F →
      6 * chi = (6 - p) * Vp - (d - 6) * Vd) ∧
    (∀ (V E F V3 Vd d chi : Int),
      2 * E = 3 * F → V = V3 + Vd → 2 * E = 3 * V3 + d * Vd → chi = V - E + F →
      d * Vd ≤ V3 → (2 * d + 6) * Vd ≤ 6 * chi) ∧
    (∀ (V E F V4 Vd d chi : Int),
      2 * E = 3 * F → V = V4 + Vd → 2 * E = 4 * V4 + d * Vd → chi = V - E + F →
      d * Vd ≤ 2 * V4 → Vd ≤ chi) ∧
    (∀ (V E F V5 Vd d chi : Int),
      2 * E = 3 * F → V = V5 + Vd → 2 * E = 5 * V5 + d * Vd → chi = V - E + F →
      d * Vd ≤ 2 * V5 → (12 - d) * Vd ≤ 12 * chi) ∧
    (∀ (V E F V5 V10 : Int),
      2 * E = 3 * F → V = V5 + V10 → 2 * E = 5 * V5 + 10 * V10 → 2 = V - E + F →
      10 * V10 ≤ 2 * V5 → V10 ≤ 12 ∧ V ≤ 72) ∧
    (∀ (V E F V5 V11 : Int),
      2 * E = 3 * F → V = V5 + V11 → 2 * E = 5 * V5 + 11 * V11 → 2 = V - E + F →
      11 * V11 ≤ 2 * V5 → V11 ≤ 24 ∧ V ≤ 156) := by
  have heuler : ∀ (V E F Vp Vd p d chi : Int),
      2 * E = 3 * F → V = Vp + Vd → 2 * E = p * Vp + d * Vd → chi = V - E + F →
      6 * chi = (6 - p) * Vp - (d - 6) * Vd := by
    intro V E F Vp Vd p d chi hEF hV hdeg hchi
    have h6 : 6 * chi = 6 * V - 2 * E := by omega
    rw [h6, hV, hdeg, Int.sub_mul, Int.sub_mul, Int.mul_add]
    omega
  refine ⟨heuler, ?_, ?_, ?_, ?_, ?_⟩
  · intro V E F V3 Vd d chi hEF hV hdeg hchi hbd
    have h1 := heuler V E F V3 Vd 3 d chi hEF hV hdeg hchi
    have h2 : (2 * d + 6) * Vd = 2 * (d * Vd) + 6 * Vd := by rw [Int.add_mul, Int.mul_assoc]
    have h3 : (d - 6) * Vd = d * Vd - 6 * Vd := Int.sub_mul d 6 Vd
    omega
  · intro V E F V4 Vd d chi hEF hV hdeg hchi hbd
    have h1 := heuler V E F V4 Vd 4 d chi hEF hV hdeg hchi
    have h3 : (d - 6) * Vd = d * Vd - 6 * Vd := Int.sub_mul d 6 Vd
    omega
  · intro V E F V5 Vd d chi hEF hV hdeg hchi hbd
    have h1 := heuler V E F V5 Vd 5 d chi hEF hV hdeg hchi
    have h2 : (12 - d) * Vd = 12 * Vd - d * Vd := Int.sub_mul 12 d Vd
    have h3 : (d - 6) * Vd = d * Vd - 6 * Vd := Int.sub_mul d 6 Vd
    omega
  · intro V E F V5 V10 hEF hV hdeg hchi hbd
    have h1 := heuler V E F V5 V10 5 10 2 hEF hV hdeg hchi
    omega
  · intro V E F V5 V11 hEF hV hdeg hchi hbd
    have h1 := heuler V E F V5 V11 5 11 2 hEF hV hdeg hchi
    omega

/-- **Theorem 4.2 (Universal Rational Angle-Window Equivalence `d < 12` & `d = 10` Degree Witness).**
    For ALL `d >= 1`, a strictly positive rational angle `a / b` (in units of `pi`) satisfies
    `1 / 6 < a / b < 2 / d` if and only if `d < 12`. At `d = 10`, the explicit degree choice
    `34 deg` satisfies `10 * 34 = 340 < 360`, `4 * 73 + 60 = 352 < 360`, and exact spherical
    Gauss-Bonnet total angle defect `12 * 20 + 60 * 8 = 720 = 2 * 360`. -/
theorem rational_angle_window_iff_lt_12 :
    (∀ d : Nat, 1 ≤ d →
      ((∃ a b : Nat, 0 < b ∧ b < 6 * a ∧ d * a < 2 * b) ↔ d < 12)) ∧
    (10 * 34 < 360 ∧ 4 * 73 + 60 < 360 ∧ 12 * (360 - 10 * 34) + 60 * (360 - (4 * 73 + 60)) = 720) := by
  refine ⟨?_, by decide⟩
  intro d hd
  constructor
  · rintro ⟨a, b, _, hlo, hhi⟩
    have h1 : d * a < 2 * (6 * a) := by omega
    have h2 : d * a < 12 * a := by omega
    by_cases ha : a = 0
    · subst ha; omega
    · by_cases hd12 : d < 12
      · exact hd12
      · have hge : 12 * a ≤ d * a := Nat.mul_le_mul_right a (by omega)
        omega
  · intro hlt
    refine ⟨12 + d, 12 * d, by omega, ?_, ?_⟩
    · have h1 : 6 * (12 + d) = 72 + 6 * d := by omega
      have h2 : 12 * d < 72 + 6 * d := by omega
      omega
    · have h1 : d * (12 + d) = 12 * d + d * d := by rw [Nat.mul_add, Nat.mul_comm d 12]
      have h2 : d * d < 12 * d := Nat.mul_lt_mul_of_pos_right hlt (by omega)
      omega

-- Shared closed-triangulation checker (chunked local-neighborhood check, max depth <= 35)
def sortEdge (u v : Nat) : Nat × Nat :=
  match Nat.blt u v with | true => (u, v) | false => (v, u)

def insertUniqEdge (e : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [e]
  | x :: xs =>
    match (e.1 == x.1) && (e.2 == x.2) with
    | true => x :: xs
    | false => x :: insertUniqEdge e xs

def triNbsOf (u : Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => []
  | (a, b, c) :: rest =>
    let tail := triNbsOf u rest
    match a == u with
    | true => b :: c :: tail
    | false =>
      match b == u with
      | true => a :: c :: tail
      | false =>
        match c == u with
        | true => a :: b :: tail
        | false => tail

def chunkListAux {α : Type} (k : Nat) : Nat → List α → List (List α)
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, xs => xs.take k :: chunkListAux k fuel (xs.drop k)

def chunkList {α : Type} (k : Nat) (xs : List α) : List (List α) :=
  chunkListAux k (xs.length / k + 1) xs

def collectNbsChunks (u : Nat) : List (List (Nat × Nat × Nat)) → List Nat
  | [] => []
  | ch :: rest => triNbsOf u ch ++ collectNbsChunks u rest

def sumChunkLengths {α : Type} : List (List α) → Nat
  | [] => 0
  | ch :: rest => ch.length + sumChunkLengths rest

def checkVertRange (nCenters dVal : Nat) (triChunks : List (List (Nat × Nat × Nat)))
    (u : Nat) : Nat → Bool
  | 0 => true
  | steps + 1 =>
    let raw := collectNbsChunks u triChunks
    let uniq := mergeUniqNats raw []
    let mult2 := uniq.all (fun v => countPredList (fun w => w == v) raw == 2)
    let okU :=
      match Nat.blt u nCenters with
      | true => mult2 && (uniq.length == dVal) && (uniq.all (fun w => Nat.ble nCenters w))
      | false =>
        let cNbs := uniq.filter (fun w => Nat.blt w nCenters)
        mult2 && (uniq.length == 5) && (cNbs.length == 2)
    match okU with
    | true => checkVertRange nCenters dVal triChunks (u + 1) steps
    | false => false

def checkSharpTriChunks (nVerts nCenters dVal : Nat) (triChunks : List (List (Nat × Nat × Nat))) : Bool :=
  let nonDegen := triChunks.all (fun ch => ch.all (fun (a, b, c) =>
    (Nat.blt a nVerts) && (Nat.blt b nVerts) && (Nat.blt c nVerts) && (a != b) && (b != c) && (c != a)))
  let vertsOk := checkVertRange nCenters dVal triChunks 0 nVerts
  let degSumOk := dVal * nCenters + 5 * (nVerts - nCenters) == 3 * sumChunkLengths triChunks
  nonDegen && vertsOk && degSumOk

-- Explicit 140-triangle stellated truncated dodecahedron (V=72, E=210, F=140, chi=2)
def icoFaces : List (Nat × Nat × Nat) := [
  (0, 1, 2), (0, 2, 3), (0, 3, 4), (0, 4, 5), (0, 5, 1),
  (1, 6, 2), (2, 7, 3), (3, 8, 4), (4, 9, 5), (5, 10, 1),
  (6, 7, 2), (7, 8, 3), (8, 9, 4), (9, 10, 5), (10, 6, 1),
  (11, 7, 6), (11, 8, 7), (11, 9, 8), (11, 10, 9), (11, 6, 10)
]

def icoEdges30 : List (Nat × Nat) := [
  (0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(2,3),(3,4),(4,5),(1,5),
  (1,6),(2,6),(2,7),(3,7),(3,8),(4,8),(4,9),(5,9),(5,10),(1,10),
  (6,7),(7,8),(8,9),(9,10),(6,10),(6,11),(7,11),(8,11),(9,11),(10,11)
]

def buildStellatedTruncDodecChunks : List (List (Nat × Nat × Nat)) :=
  let fEdges (fi : Nat) : List (Nat × Nat) :=
    match icoFaces.getD fi (0, 0, 0) with
    | (a, b, c) => [sortEdge a b, sortEdge b c, sortEdge c a]
  let flagId (fi k : Nat) : Nat := 12 + 3 * fi + k
  let tris555 : List (Nat × Nat × Nat) :=
    (List.range 20).map (fun fi => (flagId fi 0, flagId fi 1, flagId fi 2))
  let findFlag (fi : Nat) (e : Nat × Nat) : Option Nat :=
    let es := fEdges fi
    match (List.range 3).find? (fun k =>
      let ek := es.getD k (99, 99); (ek.1 == e.1) && (ek.2 == e.2)) with
    | some k => some (flagId fi k)
    | none => none
  let intraChunks : List (List (Nat × Nat × Nat)) :=
    (List.range 12).map (fun v =>
      (List.range 20).filterMap (fun fi =>
        let es := fEdges fi
        let inc := (List.range 3).filter (fun k =>
          let ek := es.getD k (99, 99); (ek.1 == v) || (ek.2 == v))
        match inc with
        | [k1, k2] => some (v, flagId fi k1, flagId fi k2)
        | _ => none))
  let interChunks : List (List (Nat × Nat × Nat)) :=
    (List.range 12).map (fun v =>
      icoEdges30.filterMap (fun e =>
        match (e.1 == v) || (e.2 == v) with
        | false => none
        | true =>
          let flags := (List.range 20).filterMap (fun fi => findFlag fi e)
          match flags with
          | [f1, f2] => some (v, f1, f2)
          | _ => none))
  [tris555] ++ intraChunks ++ interChunks

/-- **Theorem 4.3 (Sharp `d = 10` Sphere: Stellated Truncated Dodecahedron `V = 72, E = 210, F = 140, chi = 2`).**
    The explicit `140`-triangle stellated truncated dodecahedron is a closed triangulated 2-manifold
    with `V = 72` (`60` valence-5 + `12` valence-10), `E = 210`, `F = 140`, `chi = 2`, zero adjacent
    10-valent vertices, and every 5-valent vertex having exactly `2` non-adjacent 10-valent neighbors,
    saturating the Theorem 4.1 `S^2` ceiling `V <= 72`. -/
theorem sharp_d10_sphere_stellated_truncated_dodecahedron :
    sumChunkLengths buildStellatedTruncDodecChunks = 140 ∧ (72 : Int) - 210 + 140 = 2 ∧
    checkSharpTriChunks 72 12 10 buildStellatedTruncDodecChunks = true := by
  decide

-- Explicit L = 3 stellated (3.12.12) flat torus (V=63, E=189, F=126, chi=0)
def buildTorusL3Chunks : List (List (Nat × Nat × Nat)) :=
  let vid (x y : Nat) : Nat := 3 * (x % 3) + (y % 3)
  let baseFaces : List (Nat × Nat × Nat) :=
    (List.range 3).flatMap (fun x =>
      (List.range 3).flatMap (fun y =>
        [(vid x y, vid (x + 1) y, vid x (y + 1)),
         (vid (x + 1) (y + 1), vid x (y + 1), vid (x + 1) y)]))
  let fEdges (fi : Nat) : List (Nat × Nat) :=
    match baseFaces.getD fi (0, 0, 0) with
    | (a, b, c) => [sortEdge a b, sortEdge b c, sortEdge c a]
  let baseEdges27 : List (Nat × Nat) :=
    (List.range 3).flatMap (fun x =>
      (List.range 3).flatMap (fun y =>
        [sortEdge (vid x y) (vid (x + 1) y),
         sortEdge (vid x y) (vid x (y + 1)),
         sortEdge (vid (x + 1) y) (vid x (y + 1))]))
  let flagId (fi k : Nat) : Nat := 9 + 3 * fi + k
  let tris555 : List (Nat × Nat × Nat) :=
    (List.range 18).map (fun fi => (flagId fi 0, flagId fi 1, flagId fi 2))
  let findFlag (fi : Nat) (e : Nat × Nat) : Option Nat :=
    let es := fEdges fi
    match (List.range 3).find? (fun k =>
      let ek := es.getD k (99, 99); (ek.1 == e.1) && (ek.2 == e.2)) with
    | some k => some (flagId fi k)
    | none => none
  let intraChunks : List (List (Nat × Nat × Nat)) :=
    (List.range 9).map (fun v =>
      (List.range 18).filterMap (fun fi =>
        let es := fEdges fi
        let inc := (List.range 3).filter (fun k =>
          let ek := es.getD k (99, 99); (ek.1 == v) || (ek.2 == v))
        match inc with
        | [k1, k2] => some (v, flagId fi k1, flagId fi k2)
        | _ => none))
  let interChunks : List (List (Nat × Nat × Nat)) :=
    (List.range 9).map (fun v =>
      baseEdges27.filterMap (fun e =>
        match (e.1 == v) || (e.2 == v) with
        | false => none
        | true =>
          let flags := (List.range 18).filterMap (fun fi => findFlag fi e)
          match flags with
          | [f1, f2] => some (v, f1, f2)
          | _ => none))
  [tris555] ++ intraChunks ++ interChunks

/-- **Theorem 4.4 (Sharp `d = 12` Flat Torus: Stellated `(3.12.12)` Torus `chi = 0` & Universal `L`-Family).**
    The explicit `L = 3` stellated `(3.12.12)` triangulation is a closed 2-manifold with
    `V = 63` (`54` valence-5 + `9` valence-12), `E = 189`, `F = 126`, `chi = 0`, zero adjacent
    12-valent vertices, and every 5-valent vertex having exactly `2` non-adjacent 12-valent
    neighbors. Universally for ALL `L >= 1`, `V = 7 L^2, E = 21 L^2, F = 14 L^2` satisfies
    `chi = 0`, `2 E = 3 F`, `2 E = 5 (6 L^2) + 12 (L^2)`, and `12 V_12 = 2 V_5`. -/
theorem sharp_d12_flat_torus_stellated_3_12_12 :
    (sumChunkLengths buildTorusL3Chunks = 126 ∧ (63 : Int) - 189 + 126 = 0 ∧
     checkSharpTriChunks 63 9 12 buildTorusL3Chunks = true) ∧
    (∀ L : Int, 1 ≤ L →
      let V5 := 6 * L * L
      let V12 := L * L
      let V := V5 + V12
      let E := 21 * L * L
      let F := 14 * L * L
      V = 7 * L * L ∧ V - E + F = 0 ∧ 2 * E = 3 * F ∧
      2 * E = 5 * V5 + 12 * V12 ∧ 12 * V12 = 2 * V5) := by
  refine ⟨by decide, ?_⟩
  intro L _
  dsimp only
  have hq : ∀ c : Int, c * L * L = c * (L * L) := fun c => Int.mul_assoc c L L
  rw [hq 6, hq 7, hq 21, hq 14]
  omega

-- Pillar 4.5 & 4.6: Exact spectrum of center-block matrix B_k = J_{2k} - P_{2k}
def antipode (k : Nat) (i : Fin (2 * k)) : Fin (2 * k) :=
  if h : i.val < k then ⟨i.val + k, by omega⟩ else ⟨i.val - k, by omega⟩

theorem antipode_invol (k : Nat) (i : Fin (2 * k)) :
    antipode k (antipode k i) = i := by
  have hi := i.isLt
  unfold antipode
  by_cases h : i.val < k
  · simp only [h, ↓reduceDIte]
    have hnot : ¬ (i.val + k < k) := by omega
    simp only [hnot, ↓reduceDIte]
    exact Fin.ext (show i.val + k - k = i.val by omega)
  · simp only [h, ↓reduceDIte]
    have hlt : i.val - k < k := by omega
    simp only [hlt, ↓reduceDIte]
    exact Fin.ext (show i.val - k + k = i.val by omega)

def centerBlockB {R : Type} [CR R] (k : Nat) (X : Fin (2 * k) → R) (i : Fin (2 * k)) : R :=
  rsub (finSum X) (X (antipode k i))

theorem finSum_antipode_inv {R : Type} [CR R] (k : Nat) (X : Fin (2 * k) → R) :
    finSum (fun i : Fin (2 * k) => X (antipode k i)) = finSum X := by
  -- Split Fin (2*k) sum into lower half 0..k-1 and upper half k..2k-1, which antipode swaps!
  have hsplit : ∀ (m : Nat) (hm : m ≤ k) (f : Fin (2 * k) → R),
      finSum (fun i : Fin (k + m) => f ⟨i.val, by have := i.isLt; omega⟩) =
      CR.add (finSum (fun i : Fin k => f ⟨i.val, by have := i.isLt; omega⟩))
             (finSum (fun i : Fin m => f ⟨k + i.val, by have := i.isLt; omega⟩)) := by
    intro m hm f
    induction m with
    | zero =>
      simp only [finSum, cr_add_zero]
      rfl
    | succ j ih =>
      have hstep := ih (by omega)
      change CR.add (finSum (fun i : Fin (k + j) => f ⟨i.val, by have := i.isLt; omega⟩))
                    (f ⟨k + j, by omega⟩) =
             CR.add (finSum (fun i : Fin k => f ⟨i.val, by have := i.isLt; omega⟩))
                    (CR.add (finSum (fun i : Fin j => f ⟨k + i.val, by have := i.isLt; omega⟩))
                            (f ⟨k + j, by omega⟩))
      rw [hstep, CR.add_assoc]
  have hfull := hsplit k (Nat.le_refl k) X
  have hfullA := hsplit k (Nat.le_refl k) (fun i => X (antipode k i))
  have h2k : k + k = 2 * k := by omega
  have hcast : ∀ (f : Fin (2 * k) → R),
      finSum f = finSum (fun i : Fin (k + k) => f ⟨i.val, by have := i.isLt; omega⟩) := by
    intro f
    have : ∀ (a b : Nat) (hab : a = b) (g : Fin a → R),
        finSum g = finSum (fun i : Fin b => g ⟨i.val, by have := i.isLt; omega⟩) := by
      intro a b hab g; subst hab; rfl
    exact this (2 * k) (k + k) h2k.symm f
  rw [hcast (fun i => X (antipode k i)), hcast X, hfullA, hfull, CR.add_comm]
  congr 1
  · apply finSum_congr; intro i
    have hi := i.isLt
    have hhi : antipode k ⟨k + i.val, by omega⟩ = ⟨i.val, by omega⟩ := by
      unfold antipode
      have hnot : ¬ (k + i.val < k) := by omega
      simp only [hnot, ↓reduceDIte]
      exact Fin.ext (show k + i.val - k = i.val by omega)
    rw [hhi]
  · apply finSum_congr; intro i
    have hi := i.isLt
    have hlow : antipode k ⟨i.val, by omega⟩ = ⟨k + i.val, by omega⟩ := by
      unfold antipode
      simp only [hi, ↓reduceDIte]
      exact Fin.ext (show i.val + k = k + i.val by omega)
    rw [hlow]

/-- **Theorem 4.5 (Universal Spectrum of `B_k = J_{2k} - P_{2k}` over any Commutative Ring).**
    For ALL `k >= 1` and ANY commutative ring `R`:
    1. On the constant vector `1`, `B_k(1) = (2k - 1) * 1`.
    2. On `1^perp` (`finSum X = 0`), `B_k(X)_i = - X(antipode i)`, `finSum (B_k X) = 0`, and
       `B_k (B_k X) = X` (exact involution, eigenvalues restricted to `+-1`). -/
theorem center_block_B_spectrum_universal {R : Type} [CR R] (k : Nat) (hk : 1 ≤ k) :
    (∀ i : Fin (2 * k), centerBlockB k (fun _ => (CR.one : R)) i = finMulOfNat (2 * k - 1) CR.one) ∧
    (∀ (X : Fin (2 * k) → R), finSum X = CR.zero →
      (∀ i, centerBlockB k X i = CR.neg (X (antipode k i))) ∧
      finSum (centerBlockB k X) = CR.zero ∧
      (∀ i, centerBlockB k (centerBlockB k X) i = X i)) := by
  constructor
  · intro i
    unfold centerBlockB rsub
    rw [finSum_const]
    change CR.add (finMulOfNat (2 * k) CR.one) (CR.neg CR.one) = finMulOfNat (2 * k - 1) CR.one
    have h2k : 2 * k = (2 * k - 1) + 1 := by omega
    conv => lhs; rw [h2k]
    simp only [finMulOfNat]
    rw [CR.add_assoc, cr_add_right_neg, cr_add_zero]
  · intro X hsum
    have hact : ∀ i, centerBlockB k X i = CR.neg (X (antipode k i)) := by
      intro i
      unfold centerBlockB
      rw [hsum, cr_zero_sub]
    have hsumB : finSum (centerBlockB k X) = CR.zero := by
      rw [finSum_congr hact, finSum_neg, finSum_antipode_inv, hsum, cr_neg_zero]
    refine ⟨hact, hsumB, ?_⟩
    intro i
    change rsub (finSum (centerBlockB k X)) (centerBlockB k X (antipode k i)) = X i
    rw [hsumB, cr_zero_sub, hact (antipode k i), antipode_invol, cr_neg_neg]

/-- **Theorem 4.6 (Exact `k = 1` Rigidity of `B_k = J_{2k} - P_{2k}` over `Int`).**
    For ALL `k >= 2`, if `X : Fin (2k) -> Int` lies in `1^perp` (`finSum X = 0`) and satisfies
    the eigenvalue equation `(2k - 1) * X i = m * (B_k X i)` with `m = 1` or `m = -1`, then
    `X = 0` identically. In sharp contrast, at `k = 1` the nonzero vector `X = (1, -1) in 1^perp`
    satisfies `B_1 X = (2*1 - 1) * X`. -/
theorem center_block_forces_k_eq_1_over_Int :
    (∀ (k : Nat), 2 ≤ k → ∀ (m : Int), (m = 1 ∨ m = -1) →
      ∀ (X : Fin (2 * k) → Int), finSum X = 0 →
      (∀ i, ((2 * k - 1 : Nat) : Int) * X i = m * centerBlockB k X i) →
      ∀ i, X i = 0) ∧
    (let X1 : Fin 2 → Int := fun i => if i.val = 0 then 1 else -1
     finSum X1 = 0 ∧ (∀ i : Fin 2, centerBlockB 1 X1 i = 1 * X1 i) ∧ X1 ⟨0, by omega⟩ ≠ 0) := by
  constructor
  · intro k hk m hm X hsum heig i
    have hspec := (center_block_B_spectrum_universal (R := Int) k (by omega)).2 X hsum
    have hact := hspec.1
    have h1 := heig i
    have h2 := heig (antipode k i)
    rw [hact i] at h1
    rw [hact (antipode k i), antipode_invol] at h2
    -- h1: c * X i = m * (- X (antipode i)); h2: c * X (antipode i) = m * (- X i)
    let c : Int := ((2 * k - 1 : Nat) : Int)
    have hc : 3 ≤ c := by omega
    have hsq : c * (c * X i) = X i := by
      have hm2 : m * m = 1 := by cases hm with | inl h => rw [h]; rfl | inr h => rw [h]; rfl
      have h1' : c * X i = -(m * X (antipode k i)) := by
        change c * X i = m * (- X (antipode k i)) at h1
        rw [h1, Int.mul_neg]
      have h2' : c * X (antipode k i) = -(m * X i) := by
        change c * X (antipode k i) = m * (- X i) at h2
        rw [h2, Int.mul_neg]
      calc
        c * (c * X i) = c * (-(m * X (antipode k i))) := by rw [h1']
        _ = -(m * (c * X (antipode k i))) := by
            rw [Int.mul_neg, ← Int.mul_assoc, Int.mul_comm c m, Int.mul_assoc]
        _ = -(m * (-(m * X i))) := by rw [h2']
        _ = (m * m) * X i := by rw [Int.mul_neg, Int.neg_neg, ← Int.mul_assoc]
        _ = X i := by rw [hm2, Int.one_mul]
    have hfac : (c * c - 1) * X i = 0 := by
      rw [Int.sub_mul, Int.one_mul, Int.mul_assoc, hsq, Int.sub_self]
    have hc2 : 0 < c * c - 1 := by
      have : 9 ≤ c * c := Int.mul_le_mul hc hc (by omega) (by omega)
      omega
    have hne : c * c - 1 ≠ 0 := by omega
    cases Int.mul_eq_zero.mp hfac with
    | inl h0 => exact absurd h0 hne
    | inr hxi => exact hxi
  · refine ⟨by decide, ?_, by decide⟩
    intro ⟨v, hv⟩
    match v with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => omega

end HodgeTenslotE7GaussBonnet
