import Algebra

/-!
Block Hankel matrices of realised matrix moment sequences.

A sequence of `r × r` blocks `s k` is realised by a symmetric `Y : Mat n` and columns
`B : Fin r → Vec n` when `s k a b = ⟨B a, Y^k B b⟩`. For a coefficient array
`v : Nat → Fin r → Q` of degree at most `d`, the Krylov vector is `∑_j Y^j (B v_j)`.

* The block Hankel form is the squared length of the Krylov vector, hence nonnegative.
* A coefficient array lies in the Hankel kernel iff its Krylov vector vanishes.
* Kernels are recursively generated: shifting a kernel array one degree up gives a kernel
  array of the next Hankel matrix.
* For Gram `Y = XᵀX`, the shifted sequence is realised by `XXᵀ` and `XB` (Stieltjes case).
* `(1,0,0,0,1)` has a positive semidefinite Hankel matrix but no realisation, and `(1,-1,1)`
  is realised by a symmetric matrix but not by a Gram matrix.
-/

namespace SchattenHankel

variable {n r : Nat}

/-! ## Sums over `0, …, d - 1` -/

def nsum : Nat → (Nat → Q) → Q
  | 0, _ => 0
  | d + 1, f => nsum d f + f d

theorem nsum_congr {d : Nat} {f g : Nat → Q} (h : ∀ j, j < d → f j = g j) :
    nsum d f = nsum d g := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [nsum]
    rw [ih (fun j hj => h j (by omega)), h d (by omega)]

theorem nsum_zero (d : Nat) : nsum d (fun _ => 0) = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [nsum]; rw [ih]; grind

theorem nsum_eq_zero_of {d : Nat} {f : Nat → Q} (h : ∀ j, j < d → f j = 0) :
    nsum d f = 0 := by
  rw [nsum_congr h, nsum_zero]

theorem nsum_mul_right (d : Nat) (f : Nat → Q) (c : Q) :
    nsum d (fun j => f j * c) = nsum d f * c := by
  induction d with
  | zero => simp only [nsum]; grind
  | succ d ih => simp only [nsum]; rw [ih]; grind

theorem nsum_add (d : Nat) (f g : Nat → Q) :
    nsum d (fun j => f j + g j) = nsum d f + nsum d g := by
  induction d with
  | zero => simp only [nsum]; grind
  | succ d ih => simp only [nsum]; rw [ih]; grind

theorem nsum_mul_left (d : Nat) (c : Q) (f : Nat → Q) :
    nsum d (fun j => c * f j) = c * nsum d f := by
  induction d with
  | zero => simp only [nsum]; grind
  | succ d ih => simp only [nsum]; rw [ih]; grind

theorem nsum_shift (d : Nat) (f : Nat → Q) :
    nsum (d + 1) f = f 0 + nsum d (fun j => f (j + 1)) := by
  induction d with
  | zero => simp only [nsum]; grind
  | succ d ih =>
    rw [nsum, ih]
    simp only [nsum]
    grind

theorem nsum_fsum (d m : Nat) (f : Nat → Fin m → Q) :
    nsum d (fun j => fsum m (fun x => f j x)) = fsum m (fun x => nsum d (fun j => f j x)) := by
  induction d with
  | zero => simp only [nsum]; exact (fsum_zero m).symm
  | succ d ih =>
    simp only [nsum]
    rw [ih]
    exact (fsum_add m _ _).symm

/-! ## Linear algebra on vectors -/

theorem mv_mul (A B : Mat n) (x : Vec n) : mv (mul A B) x = mv A (mv B x) := by
  funext i
  simp only [mv, mul]
  have l : fsum n (fun k => fsum n (fun l => A i l * B l k) * x k) =
      fsum n (fun k => fsum n (fun l => A i l * B l k * x k)) :=
    fsum_congr (fun k => (fsum_mul_right n _ _).symm)
  have r : fsum n (fun l => A i l * fsum n (fun k => B l k * x k)) =
      fsum n (fun l => fsum n (fun k => A i l * (B l k * x k))) :=
    fsum_congr (fun l => (fsum_mul_left n _ _).symm)
  rw [l, r, fsum_swap]
  exact fsum_congr (fun l => fsum_congr (fun k => by grind))

theorem dot_gram (X : Mat n) (x y : Vec n) :
    dot x (mv (mul (tp X) X) y) = dot (mv X x) (mv X y) := by
  rw [mv_mul]
  simp only [dot, mv, tp]
  have l : fsum n (fun i => x i * fsum n (fun k => X k i * fsum n (fun l => X k l * y l))) =
      fsum n (fun i => fsum n (fun k => x i * (X k i * fsum n (fun l => X k l * y l)))) :=
    fsum_congr (fun i => (fsum_mul_left n _ _).symm)
  have r : fsum n (fun k => fsum n (fun i => X k i * x i) * fsum n (fun l => X k l * y l)) =
      fsum n (fun k => fsum n (fun i => X k i * x i * fsum n (fun l => X k l * y l))) :=
    fsum_congr (fun k => (fsum_mul_right n _ _).symm)
  rw [l, r, fsum_swap]
  exact fsum_congr (fun k => fsum_congr (fun i => by grind))

theorem mv_zero (Y : Mat n) : mv Y (fun _ => 0) = fun _ => 0 := by
  funext i
  simp only [mv]
  exact fsum_eq_zero_of (fun k => by grind)

theorem vpow_gram (X : Mat n) (k : Nat) (y : Vec n) :
    mv X (vpow (mul (tp X) X) k y) = vpow (mul X (tp X)) k (mv X y) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show mv X (mv (mul (tp X) X) (vpow (mul (tp X) X) k y)) =
      mv (mul X (tp X)) (vpow (mul X (tp X)) k (mv X y))
    rw [← ih, ← mv_mul, ← mv_mul, ← mul_assoc]

/-! ## Realised moment sequences and block Hankel matrices -/

/-- A sequence of `r × r` blocks. -/
abbrev Seq (r : Nat) := Nat → Fin r → Fin r → Q

/-- `s` is realised by a symmetric matrix `Y` and columns `B`. -/
def Realized (s : Seq r) (Y : Mat n) (B : Fin r → Vec n) : Prop :=
  Sym Y ∧ ∀ k a b, s k a b = dot (B a) (vpow Y k (B b))

/-- Row `(i, a)` of the block Hankel matrix `H_d = (s (i + j))_{i, j ≤ d}` applied to `v`. -/
def hank (s : Seq r) (d : Nat) (v : Nat → Fin r → Q) (i : Nat) (a : Fin r) : Q :=
  nsum (d + 1) (fun j => fsum r (fun b => s (i + j) a b * v j b))

/-- The quadratic form `vᵀ H_d v`. -/
def quad (s : Seq r) (d : Nat) (v : Nat → Fin r → Q) : Q :=
  nsum (d + 1) (fun i => fsum r (fun a => v i a * hank s d v i a))

def InKer (s : Seq r) (d : Nat) (v : Nat → Fin r → Q) : Prop :=
  ∀ i a, i ≤ d → hank s d v i a = 0

/-- The Krylov vector `∑_{j ≤ d} Y^j (∑_b v_j b B_b)`. -/
def kry (Y : Mat n) (B : Fin r → Vec n) (d : Nat) (v : Nat → Fin r → Q) : Vec n :=
  fun x => nsum (d + 1) (fun j => fsum r (fun b => v j b * vpow Y j (B b) x))

/-- Raising the degree of every coefficient by one. -/
def shift (v : Nat → Fin r → Q) : Nat → Fin r → Q
  | 0, _ => 0
  | j + 1, b => v j b

/-- Contracting a double sum against a vector. -/
theorem contract (d : Nat) (c : Nat → Fin r → Q) (u : Nat → Fin r → Vec n) (w : Vec n) :
    nsum (d + 1) (fun j => fsum r (fun b => c j b * dot (u j b) w)) =
      dot (fun x => nsum (d + 1) (fun j => fsum r (fun b => c j b * u j b x))) w := by
  simp only [dot]
  have e1 : ∀ j, fsum r (fun b => c j b * fsum n (fun x => u j b x * w x)) =
      fsum n (fun x => fsum r (fun b => c j b * u j b x) * w x) := by
    intro j
    have : ∀ b, c j b * fsum n (fun x => u j b x * w x) =
        fsum n (fun x => c j b * (u j b x * w x)) := fun b => (fsum_mul_left n _ _).symm
    rw [fsum_congr this, fsum_swap]
    refine fsum_congr (fun x => ?_)
    rw [← fsum_mul_right]
    exact fsum_congr (fun b => by grind)
  rw [nsum_congr (fun j _ => e1 j), nsum_fsum]
  exact fsum_congr (fun x => nsum_mul_right _ _ _)

theorem hank_eq {s : Seq r} {Y : Mat n} {B : Fin r → Vec n} (h : Realized s Y B)
    (d : Nat) (v : Nat → Fin r → Q) (i : Nat) (a : Fin r) :
    hank s d v i a = dot (vpow Y i (B a)) (kry Y B d v) := by
  unfold hank
  have e : ∀ j b, s (i + j) a b * v j b = v j b * dot (vpow Y j (B b)) (vpow Y i (B a)) := by
    intro j b
    rw [h.2, dot_vpow h.1, dot_comm]
    grind
  rw [nsum_congr (fun j _ => fsum_congr (fun b => e j b)), contract, dot_comm]
  rfl

theorem quad_eq {s : Seq r} {Y : Mat n} {B : Fin r → Vec n} (h : Realized s Y B)
    (d : Nat) (v : Nat → Fin r → Q) :
    quad s d v = dot (kry Y B d v) (kry Y B d v) := by
  unfold quad
  rw [nsum_congr (fun i _ => fsum_congr (fun a => by rw [hank_eq h])), contract]
  rfl

/-- The block Hankel matrix of a realised sequence is positive semidefinite. -/
theorem hankel_psd {s : Seq r} {Y : Mat n} {B : Fin r → Vec n} (h : Realized s Y B)
    (d : Nat) (v : Nat → Fin r → Q) : 0 ≤ quad s d v := by
  rw [quad_eq h]
  exact dot_self_nonneg _

/-- Kernel law: `H_d v = 0` iff the Krylov vector of `v` vanishes. -/
theorem kernel_law {s : Seq r} {Y : Mat n} {B : Fin r → Vec n} (h : Realized s Y B)
    (d : Nat) (v : Nat → Fin r → Q) : InKer s d v ↔ kry Y B d v = fun _ => 0 := by
  constructor
  · intro hk
    apply dot_self_eq_zero
    rw [← quad_eq h]
    unfold quad
    refine nsum_eq_zero_of (fun i hi => fsum_eq_zero_of (fun a => ?_))
    rw [hk i a (by omega)]
    grind
  · intro hk i a _
    rw [hank_eq h, hk]
    simp only [dot]
    exact fsum_eq_zero_of (fun x => by grind)

/-- The quadratic form vanishes exactly on the kernel. -/
theorem quad_zero_iff {s : Seq r} {Y : Mat n} {B : Fin r → Vec n} (h : Realized s Y B)
    (d : Nat) (v : Nat → Fin r → Q) : quad s d v = 0 ↔ InKer s d v := by
  rw [kernel_law h, quad_eq h]
  constructor
  · exact dot_self_eq_zero
  · intro hk
    rw [hk]
    simp only [dot]
    exact fsum_eq_zero_of (fun x => by grind)

theorem kry_shift (Y : Mat n) (B : Fin r → Vec n) (d : Nat) (v : Nat → Fin r → Q) :
    kry Y B (d + 1) (shift v) = mv Y (kry Y B d v) := by
  funext x
  simp only [kry]
  rw [nsum_shift]
  have z : fsum r (fun b => shift v 0 b * vpow Y 0 (B b) x) = 0 := by
    exact fsum_eq_zero_of (fun b => by simp only [shift]; grind)
  rw [z]
  simp only [mv, shift, vpow]
  -- expand `Y` against the Krylov sum
  have e : ∀ j, fsum r (fun b => v j b * fsum n (fun k => Y x k * vpow Y j (B b) k)) =
      fsum n (fun k => Y x k * fsum r (fun b => v j b * vpow Y j (B b) k)) := by
    intro j
    have : ∀ b, v j b * fsum n (fun k => Y x k * vpow Y j (B b) k) =
        fsum n (fun k => v j b * (Y x k * vpow Y j (B b) k)) :=
      fun b => (fsum_mul_left n _ _).symm
    rw [fsum_congr this, fsum_swap]
    refine fsum_congr (fun k => ?_)
    rw [← fsum_mul_left]
    exact fsum_congr (fun b => by grind)
  rw [nsum_congr (fun j _ => e j), nsum_fsum]
  have e2 : ∀ k, nsum (d + 1) (fun j => Y x k * fsum r (fun b => v j b * vpow Y j (B b) k)) =
      Y x k * nsum (d + 1) (fun j => fsum r (fun b => v j b * vpow Y j (B b) k)) :=
    fun k => nsum_mul_left _ _ _
  rw [fsum_congr e2, Rat.zero_add]
  rfl

/-- Recursive generation: kernel arrays of `H_d` shift to kernel arrays of `H_(d+1)`. -/
theorem recursively_generated {s : Seq r} {Y : Mat n} {B : Fin r → Vec n}
    (h : Realized s Y B) (d : Nat) (v : Nat → Fin r → Q) (hv : InKer s d v) :
    InKer s (d + 1) (shift v) := by
  rw [kernel_law h] at hv ⊢
  rw [kry_shift, hv, mv_zero]

/-- Stieltjes shift: for `Y = XᵀX`, the shifted sequence is realised by `XXᵀ` and `XB`. -/
theorem stieltjes_shift {s : Seq r} {X : Mat n} {B : Fin r → Vec n}
    (h : Realized s (mul (tp X) X) B) :
    Realized (fun k => s (k + 1)) (mul X (tp X)) (fun a => mv X (B a)) := by
  refine ⟨?_, fun k a b => ?_⟩
  · unfold Sym; rw [tp_mul]; rfl
  · show s (k + 1) a b = dot (mv X (B a)) (vpow (mul X (tp X)) k (mv X (B b)))
    rw [h.2, ← vpow_gram, ← dot_gram]
    rfl

/-- The shifted Hankel matrix of a Gram-realised sequence is positive semidefinite. -/
theorem shifted_hankel_psd {s : Seq r} {X : Mat n} {B : Fin r → Vec n}
    (h : Realized s (mul (tp X) X) B) (d : Nat) (v : Nat → Fin r → Q) :
    0 ≤ quad (fun k => s (k + 1)) d v :=
  hankel_psd (stieltjes_shift h) d v

/-! ## Boundary witnesses -/

/-- The scalar sequence `(1, 0, 0, 0, 1, 0, …)`. -/
def flat : Seq 1 := fun k _ _ => if k = 0 ∨ k = 4 then 1 else 0

/-- Its Hankel form of order two is `v₀² + v₂²`, so it is positive semidefinite. -/
theorem flat_psd (v : Nat → Fin 1 → Q) :
    quad flat 2 v = v 0 0 * v 0 0 + v 2 0 * v 2 0 := by
  simp [quad, hank, nsum, fsum, flat]
  grind

theorem flat_psd_nonneg (v : Nat → Fin 1 → Q) : 0 ≤ quad flat 2 v := by
  rw [flat_psd]
  exact Rat.add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- No symmetric rational matrix realises the moments `1, 0, 0, 0, 1`, although the
Hankel matrix of order two is positive semidefinite. -/
theorem flat_obstruction :
    ¬ ∃ (n : Nat) (Y : Mat n) (B : Fin 1 → Vec n), Sym Y ∧
      ∀ k, k ≤ 4 → flat k 0 0 = dot (B 0) (vpow Y k (B 0)) := by
  intro ⟨n, Y, B, hY, hs⟩
  let s : Seq 1 := fun k _ _ => dot (B 0) (vpow Y k (B 0))
  have hr : Realized s Y B := by
    refine ⟨hY, fun k a b => ?_⟩
    have ha : a = 0 := Fin.ext (by omega)
    have hb : b = 0 := Fin.ext (by omega)
    subst ha hb
    rfl
  have val : ∀ k, k ≤ 4 → s k 0 0 = flat k 0 0 := fun k hk => (hs k hk).symm
  -- `x` annihilates the Krylov data in degree one
  let v : Nat → Fin 1 → Q := fun j _ => if j = 1 then 1 else 0
  have hv : InKer s 1 v := by
    intro i a hi
    have ha : a = 0 := Fin.ext (by omega)
    subst ha
    have e1 := val (i + 1) (by omega)
    have e0 := val i (by omega)
    simp only [hank, nsum, fsum, v]
    simp only [flat] at e1 e0
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> simp_all <;> grind
  have hv2 := recursively_generated hr 1 v hv 2 0 (by omega)
  have e4 := val 4 (by omega)
  simp only [hank, nsum, fsum, shift, v] at hv2
  simp only [flat] at e4
  simp_all
  grind

def signSeq : Seq 1 := fun k _ _ => if k % 2 = 0 then 1 else -1
def negOne : Mat 1 := fun _ _ => -1
def oneVec : Vec 1 := fun _ => 1

theorem negOne_vpow (k : Nat) :
    vpow negOne k oneVec = fun _ => if k % 2 = 0 then 1 else -1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show mv negOne (vpow negOne k oneVec) = _
    rw [ih]
    funext i
    simp only [mv, fsum, negOne]
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · have h' : (k + 1) % 2 = 1 := by omega
      simp only [h, h']
      grind
    · have h' : (k + 1) % 2 = 0 := by omega
      simp only [h, h']
      grind

/-- `(1, -1, 1, …)` is realised by the symmetric matrix `(-1)` and the vector `(1)`. -/
theorem sign_realized : Realized signSeq negOne (fun _ => oneVec) := by
  refine ⟨rfl, fun k a b => ?_⟩
  rw [negOne_vpow]
  simp only [dot, fsum, signSeq, oneVec]
  split <;> grind

/-- No Gram matrix realises a negative first moment, so `(1, -1, 1)` has no Stieltjes
realisation. -/
theorem sign_not_gram (X : Mat n) (b : Vec n) : 0 ≤ dot b (mv (mul (tp X) X) b) := by
  rw [dot_gram]
  exact dot_self_nonneg _

end SchattenHankel
