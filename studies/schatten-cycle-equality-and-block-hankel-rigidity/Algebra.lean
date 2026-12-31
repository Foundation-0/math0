import Init

/-!
Finite sums, square rational matrices and vectors.

Matrices are functions `Fin n → Fin n → Rat`, so matrix identities are equalities of
functions and need no range side conditions.
-/

namespace SchattenHankel

abbrev Q := Rat

/-! ## Finite sums -/

def fsum : (n : Nat) → (Fin n → Q) → Q
  | 0, _ => 0
  | n + 1, f => fsum n (fun i => f i.castSucc) + f (Fin.last n)

theorem fsum_congr {n : Nat} {f g : Fin n → Q} (h : ∀ i, f i = g i) :
    fsum n f = fsum n g := by
  have : f = g := funext h
  rw [this]

theorem fsum_zero (n : Nat) : fsum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [fsum]; rw [ih]; grind

theorem fsum_eq_zero_of {n : Nat} {f : Fin n → Q} (h : ∀ i, f i = 0) : fsum n f = 0 := by
  rw [fsum_congr h, fsum_zero]

theorem fsum_add (n : Nat) (f g : Fin n → Q) :
    fsum n (fun i => f i + g i) = fsum n f + fsum n g := by
  induction n with
  | zero => simp only [fsum]; grind
  | succ n ih =>
    simp only [fsum]
    rw [ih]
    grind

theorem fsum_sub (n : Nat) (f g : Fin n → Q) :
    fsum n (fun i => f i - g i) = fsum n f - fsum n g := by
  induction n with
  | zero => simp only [fsum]; grind
  | succ n ih =>
    simp only [fsum]
    rw [ih]
    grind

theorem fsum_mul_left (n : Nat) (c : Q) (f : Fin n → Q) :
    fsum n (fun i => c * f i) = c * fsum n f := by
  induction n with
  | zero => simp only [fsum]; grind
  | succ n ih =>
    simp only [fsum]
    rw [ih]
    grind

theorem fsum_mul_right (n : Nat) (f : Fin n → Q) (c : Q) :
    fsum n (fun i => f i * c) = fsum n f * c := by
  induction n with
  | zero => simp only [fsum]; grind
  | succ n ih =>
    simp only [fsum]
    rw [ih]
    grind

theorem fsum_swap (m n : Nat) (f : Fin m → Fin n → Q) :
    fsum m (fun i => fsum n (fun j => f i j)) =
      fsum n (fun j => fsum m (fun i => f i j)) := by
  induction m with
  | zero => simp only [fsum]; exact (fsum_zero n).symm
  | succ m ih =>
    simp only [fsum]
    rw [ih (fun i j => f i.castSucc j)]
    exact (fsum_add n _ _).symm

theorem sq_nonneg (x : Q) : 0 ≤ x * x := by
  rcases Rat.le_total (a := 0) (b := x) with h | h
  · exact Rat.mul_nonneg h h
  · have h' : 0 ≤ -x := by grind
    have e : x * x = (-x) * (-x) := by grind
    rw [e]
    exact Rat.mul_nonneg h' h'

theorem fsum_nonneg {n : Nat} {f : Fin n → Q} (h : ∀ i, 0 ≤ f i) : 0 ≤ fsum n f := by
  induction n with
  | zero => exact Rat.le_refl
  | succ n ih =>
    simp only [fsum]
    exact Rat.add_nonneg (ih (fun i => h i.castSucc)) (h _)

theorem fsum_eq_zero {n : Nat} {f : Fin n → Q} (h : ∀ i, 0 ≤ f i) (z : fsum n f = 0) :
    ∀ i, f i = 0 := by
  induction n with
  | zero => intro i; exact i.elim0
  | succ n ih =>
    simp only [fsum] at z
    have h1 := fsum_nonneg (fun i => h (Fin.castSucc i))
    have h2 := h (Fin.last n)
    have a : f (Fin.last n) = 0 := by grind
    have b : fsum n (fun i => f i.castSucc) = 0 := by grind
    intro i
    induction i using Fin.lastCases with
    | last => exact a
    | cast j => exact ih (fun i => h i.castSucc) b j

/-! ## Matrices -/

abbrev Mat (n : Nat) := Fin n → Fin n → Q

variable {n : Nat}

def mul (A B : Mat n) : Mat n := fun i j => fsum n (fun k => A i k * B k j)
def tp (A : Mat n) : Mat n := fun i j => A j i
def tr (A : Mat n) : Q := fsum n (fun i => A i i)
def add (A B : Mat n) : Mat n := fun i j => A i j + B i j
def sub (A B : Mat n) : Mat n := fun i j => A i j - B i j
def zero : Mat n := fun _ _ => 0
/-- `pw A k` is the power `A^(k+1)`. -/
def pw (A : Mat n) : Nat → Mat n
  | 0 => A
  | k + 1 => mul A (pw A k)
/-- Frobenius inner product. -/
def ip (A B : Mat n) : Q := fsum n (fun i => fsum n (fun j => A i j * B i j))

def Sym (A : Mat n) : Prop := tp A = A
def Normal (A : Mat n) : Prop := mul (tp A) A = mul A (tp A)
def Gram (Y : Mat n) : Prop := ∃ X : Mat n, Y = mul (tp X) X

theorem mul_assoc (A B C : Mat n) : mul (mul A B) C = mul A (mul B C) := by
  funext i j
  simp only [mul]
  have l : fsum n (fun k => fsum n (fun l => A i l * B l k) * C k j) =
      fsum n (fun k => fsum n (fun l => A i l * B l k * C k j)) :=
    fsum_congr (fun k => (fsum_mul_right n _ _).symm)
  have r : fsum n (fun l => A i l * fsum n (fun k => B l k * C k j)) =
      fsum n (fun l => fsum n (fun k => A i l * (B l k * C k j))) :=
    fsum_congr (fun l => (fsum_mul_left n _ _).symm)
  rw [l, r, fsum_swap]
  exact fsum_congr (fun l => fsum_congr (fun k => by grind))

theorem tp_tp (A : Mat n) : tp (tp A) = A := rfl

theorem tp_mul (A B : Mat n) : tp (mul A B) = mul (tp B) (tp A) := by
  funext i j
  simp only [tp, mul]
  exact fsum_congr (fun k => by grind)

theorem tr_mul_comm (A B : Mat n) : tr (mul A B) = tr (mul B A) := by
  simp only [tr, mul]
  rw [fsum_swap]
  exact fsum_congr (fun i => fsum_congr (fun k => by grind))

theorem tr_rot (A B C : Mat n) : tr (mul A (mul B C)) = tr (mul B (mul C A)) := by
  rw [tr_mul_comm, mul_assoc]

theorem tr_tp (A : Mat n) : tr (tp A) = tr A := rfl

theorem tr_add (A B : Mat n) : tr (add A B) = tr A + tr B := fsum_add n _ _

theorem tr_sub (A B : Mat n) : tr (sub A B) = tr A - tr B := fsum_sub n _ _

theorem mul_sub_left (A B C : Mat n) : mul A (sub B C) = sub (mul A B) (mul A C) := by
  funext i j
  simp only [mul, sub]
  rw [← fsum_sub]
  exact fsum_congr (fun k => by grind)

theorem mul_sub_right (A B C : Mat n) : mul (sub A B) C = sub (mul A C) (mul B C) := by
  funext i j
  simp only [mul, sub]
  rw [← fsum_sub]
  exact fsum_congr (fun k => by grind)

theorem tp_sub (A B : Mat n) : tp (sub A B) = sub (tp A) (tp B) := rfl

theorem ip_comm (A B : Mat n) : ip A B = ip B A := by
  simp only [ip]
  exact fsum_congr (fun i => fsum_congr (fun j => by grind))

theorem ip_tr (A B : Mat n) : ip A B = tr (mul (tp A) B) := by
  simp only [ip, tr, mul, tp]
  rw [fsum_swap]

theorem ip_tp (A B : Mat n) : ip (tp A) (tp B) = ip A B := by
  simp only [ip, tp]
  rw [fsum_swap]

theorem ip_self_nonneg (A : Mat n) : 0 ≤ ip A A :=
  fsum_nonneg (fun _ => fsum_nonneg (fun _ => sq_nonneg _))

theorem ip_self_eq_zero {A : Mat n} (h : ip A A = 0) : A = zero := by
  funext i j
  have h1 := fsum_eq_zero (fun _ => fsum_nonneg (fun _ => sq_nonneg _)) h i
  have h2 := fsum_eq_zero (fun _ => sq_nonneg _) h1 j
  show A i j = 0
  grind

theorem ip_sub_sub (A B : Mat n) : ip (sub A B) (sub A B) = ip A A - 2 * ip A B + ip B B := by
  have e : ip (sub A B) (sub A B) =
      fsum n (fun i => (fsum n (fun j => A i j * A i j) - 2 * fsum n (fun j => A i j * B i j))
        + fsum n (fun j => B i j * B i j)) := by
    simp only [ip, sub]
    refine fsum_congr (fun i => ?_)
    rw [← fsum_mul_left, ← fsum_sub, ← fsum_add]
    exact fsum_congr (fun j => by grind)
  rw [e, fsum_add, fsum_sub, fsum_mul_left]
  rfl

theorem sub_eq_zero {A B : Mat n} (h : sub A B = zero) : A = B := by
  funext i j
  have := congrFun (congrFun h i) j
  simp only [sub, zero] at this
  grind

theorem sub_self (A : Mat n) : sub A A = zero := by
  funext i j
  simp only [sub, zero]
  grind

theorem mul_zero (A : Mat n) : mul A zero = zero := by
  funext i j
  simp only [mul, zero]
  have : fsum n (fun k => A i k * 0) = fsum n (fun _ => 0) := fsum_congr (fun k => by grind)
  rw [this, fsum_zero]

/-- Frobenius norm of a product written as a trace of a Gram sandwich. -/
theorem ip_mul_self (X D : Mat n) :
    ip (mul X D) (mul X D) = tr (mul (tp D) (mul (mul (tp X) X) D)) := by
  rw [ip_tr, tp_mul, mul_assoc, ← mul_assoc (tp X) X D]

/-! ## Powers -/

theorem pw_succ_right (A : Mat n) (k : Nat) : pw A (k + 1) = mul (pw A k) A := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show mul A (pw A (k + 1)) = mul (mul A (pw A k)) A
    rw [ih, mul_assoc]

theorem pw_add (A : Mat n) (a b : Nat) : mul (pw A a) (pw A b) = pw A (a + b + 1) := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih =>
    rw [show a + 1 + b + 1 = a + b + 1 + 1 by omega]
    show mul (mul A (pw A a)) (pw A b) = mul A (pw A (a + b + 1))
    rw [mul_assoc, ih]

theorem pw_sq (A : Mat n) (k : Nat) : pw (mul A A) k = pw A (2 * k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show mul (mul A A) (pw (mul A A) k) = pw A (2 * k + 3)
    rw [ih, mul_assoc]
    rfl

theorem pw_tp (A : Mat n) (k : Nat) : tp (pw A k) = pw (tp A) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show tp (mul A (pw A k)) = pw (tp A) (k + 1)
    rw [tp_mul, ih, pw_succ_right]

theorem sym_pw {A : Mat n} (h : Sym A) (k : Nat) : Sym (pw A k) := by
  unfold Sym
  rw [pw_tp, h]

theorem intertwine (X Y : Mat n) (k : Nat) :
    mul X (pw (mul Y X) k) = mul (pw (mul X Y) k) X := by
  induction k with
  | zero => exact (mul_assoc X Y X).symm
  | succ k ih =>
    show mul X (mul (mul Y X) (pw (mul Y X) k)) = mul (mul (mul X Y) (pw (mul X Y) k)) X
    rw [← mul_assoc X (mul Y X), ← mul_assoc X Y X, mul_assoc (mul X Y) X, ih, ← mul_assoc]

theorem tr_pw_cyc (X Y : Mat n) (k : Nat) : tr (pw (mul X Y) k) = tr (pw (mul Y X) k) := by
  cases k with
  | zero => exact tr_mul_comm X Y
  | succ k =>
    show tr (mul (mul X Y) (pw (mul X Y) k)) = tr (mul (mul Y X) (pw (mul Y X) k))
    rw [mul_assoc, tr_mul_comm, mul_assoc, ← intertwine, ← mul_assoc]

theorem gram_sym {Y : Mat n} (h : Gram Y) : Sym Y := by
  obtain ⟨X, rfl⟩ := h
  unfold Sym
  rw [tp_mul]
  rfl

theorem gram_sq {Y : Mat n} (h : Sym Y) : Gram (mul Y Y) := ⟨Y, by rw [h]⟩

/-! ## Vectors -/

abbrev Vec (n : Nat) := Fin n → Q

def mv (Y : Mat n) (x : Vec n) : Vec n := fun i => fsum n (fun k => Y i k * x k)
def dot (x y : Vec n) : Q := fsum n (fun i => x i * y i)
def vpow (Y : Mat n) : Nat → Vec n → Vec n
  | 0, x => x
  | k + 1, x => mv Y (vpow Y k x)

theorem dot_comm (x y : Vec n) : dot x y = dot y x :=
  fsum_congr (fun _ => by grind)

theorem dot_self_nonneg (x : Vec n) : 0 ≤ dot x x := fsum_nonneg (fun _ => sq_nonneg _)

theorem dot_self_eq_zero {x : Vec n} (h : dot x x = 0) : x = fun _ => 0 := by
  funext i
  have := fsum_eq_zero (fun _ => sq_nonneg _) h i
  grind

theorem dot_mv {Y : Mat n} (h : Sym Y) (x y : Vec n) : dot x (mv Y y) = dot (mv Y x) y := by
  simp only [dot, mv]
  have l : fsum n (fun i => x i * fsum n (fun k => Y i k * y k)) =
      fsum n (fun i => fsum n (fun k => x i * (Y i k * y k))) :=
    fsum_congr (fun i => (fsum_mul_left n _ _).symm)
  have r : fsum n (fun i => fsum n (fun k => Y i k * x k) * y i) =
      fsum n (fun i => fsum n (fun k => Y i k * x k * y i)) :=
    fsum_congr (fun i => (fsum_mul_right n _ _).symm)
  rw [l, r, fsum_swap]
  refine fsum_congr (fun i => fsum_congr (fun k => ?_))
  have e : Y k i = Y i k := congrFun (congrFun h i) k
  rw [e]
  grind

theorem vpow_add (Y : Mat n) (i j : Nat) (x : Vec n) :
    vpow Y (i + j) x = vpow Y i (vpow Y j x) := by
  induction i with
  | zero => simp [vpow]
  | succ i ih =>
    rw [Nat.succ_add]
    show mv Y (vpow Y (i + j) x) = mv Y (vpow Y i (vpow Y j x))
    rw [ih]

theorem dot_vpow {Y : Mat n} (h : Sym Y) (i j : Nat) (x y : Vec n) :
    dot x (vpow Y (i + j) y) = dot (vpow Y i x) (vpow Y j y) := by
  induction i generalizing j with
  | zero => simp [vpow]
  | succ i ih =>
    rw [Nat.add_assoc, Nat.add_comm 1 j, ih (j + 1)]
    show dot (vpow Y i x) (mv Y (vpow Y j y)) = dot (mv Y (vpow Y i x)) (vpow Y j y)
    exact dot_mv h _ _

end SchattenHankel
