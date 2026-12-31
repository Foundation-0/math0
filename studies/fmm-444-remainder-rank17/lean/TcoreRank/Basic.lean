/-!
# Finite sums, tensors and tensor rank

Everything is stated over an arbitrary `Lean.Grind.CommRing`. The ring axioms are the fields of
that class, so nothing here uses the axiom of choice.
-/

namespace TcoreRank

open Lean.Grind

theorem ite_true' {α : Type} {c : Prop} [Decidable c] (h : c) (x y : α) :
    (if c then x else y) = x := by
  simp only [h, ↓reduceIte]

theorem ite_false' {α : Type} {c : Prop} [Decidable c] (h : ¬c) (x y : α) :
    (if c then x else y) = y := by
  simp only [h, ↓reduceIte]

/-- List lookup with a default, by structural recursion. (Core `List.getD` depends on the axiom
of choice in this toolchain.) -/
def lget {α : Type} : List α → Nat → α → α
  | [], _, d => d
  | x :: _, 0, _ => x
  | _ :: xs, n + 1, d => lget xs n d

section Ring

variable {R : Type} [CommRing R]

theorem zero_add' (a : R) : 0 + a = a := by
  rw [Semiring.add_comm, Semiring.add_zero]

theorem add_add_add_comm' (a b c d : R) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Semiring.add_assoc, ← Semiring.add_assoc b, Semiring.add_comm b c, Semiring.add_assoc c,
    ← Semiring.add_assoc]

/-- `fsum n f = f 0 + f 1 + ... + f (n - 1)`. -/
def fsum : (n : Nat) → (Fin n → R) → R
  | 0, _ => 0
  | n + 1, f => fsum n (fun i => f i.castSucc) + f (Fin.last n)

theorem fsum_succ (n : Nat) (f : Fin (n + 1) → R) :
    fsum (n + 1) f = fsum n (fun i => f i.castSucc) + f (Fin.last n) := rfl

theorem fsum_congr {n : Nat} {f g : Fin n → R} (h : ∀ i, f i = g i) : fsum n f = fsum n g := by
  rw [funext h]

theorem fsum_zero : ∀ (n : Nat), fsum n (fun _ => (0 : R)) = 0
  | 0 => rfl
  | n + 1 => by rw [fsum_succ, fsum_zero n, Semiring.add_zero]

theorem fsum_add : ∀ (n : Nat) (f g : Fin n → R),
    fsum n (fun i => f i + g i) = fsum n f + fsum n g
  | 0, _, _ => by show (0 : R) = 0 + 0; rw [Semiring.add_zero]
  | n + 1, f, g => by
    rw [fsum_succ, fsum_add n, fsum_succ, fsum_succ, add_add_add_comm']

theorem mul_fsum (c : R) : ∀ (n : Nat) (f : Fin n → R),
    c * fsum n f = fsum n (fun i => c * f i)
  | 0, _ => Semiring.mul_zero c
  | n + 1, f => by rw [fsum_succ, fsum_succ, Semiring.left_distrib, mul_fsum c n]

theorem fsum_mul (c : R) (n : Nat) (f : Fin n → R) :
    fsum n f * c = fsum n (fun i => f i * c) := by
  rw [CommSemiring.mul_comm, mul_fsum]
  exact fsum_congr fun i => CommSemiring.mul_comm c (f i)

theorem fsum_comm : ∀ (n m : Nat) (f : Fin n → Fin m → R),
    fsum n (fun i => fsum m (fun j => f i j)) = fsum m (fun j => fsum n (fun i => f i j))
  | 0, m, _ => (fsum_zero m).symm
  | n + 1, m, f => by
    rw [fsum_succ, fsum_comm n m, ← fsum_add]
    rfl

theorem castSucc_ne_last {n : Nat} (i : Fin n) : i.castSucc ≠ Fin.last n := fun h =>
  Nat.ne_of_lt i.isLt (congrArg Fin.val h)

/-- A sum against a Kronecker delta picks out one term. -/
theorem fsum_delta : ∀ (n : Nat) (r : Fin n) (f : Fin n → R),
    fsum n (fun i => (if i = r then 1 else 0) * f i) = f r
  | 0, r, _ => r.elim0
  | n + 1, r, f => by
    rw [fsum_succ]
    by_cases hr : r = Fin.last n
    · subst hr
      have h0 : fsum n (fun i => (if i.castSucc = Fin.last n then (1 : R) else 0) * f i.castSucc)
          = 0 := by
        refine (fsum_congr fun i => ?_).trans (fsum_zero n)
        rw [ite_false' (castSucc_ne_last i), Semiring.zero_mul]
      rw [h0, zero_add', ite_true' rfl, Semiring.one_mul]
    · have hlt : r.val < n := by
        refine Nat.lt_of_le_of_ne (Nat.le_of_lt_succ r.isLt) fun h => hr ?_
        exact Fin.ext h
      have ih := fsum_delta n ⟨r.val, hlt⟩ (fun i => f i.castSucc)
      have hc : (⟨r.val, hlt⟩ : Fin n).castSucc = r := Fin.ext rfl
      have e : ∀ i : Fin n, (if i.castSucc = r then (1 : R) else 0) * f i.castSucc =
          (if i = ⟨r.val, hlt⟩ then (1 : R) else 0) * f i.castSucc := by
        intro i
        by_cases hi : i = ⟨r.val, hlt⟩
        · rw [ite_true' hi, ite_true' (by rw [hi, hc])]
        · refine by rw [ite_false' hi, ite_false' (c := i.castSucc = r) fun h => hi (Fin.ext (show i.val = r.val from congrArg Fin.val h))]
      have hl : ¬ (Fin.last n = r) := fun h => hr h.symm
      rw [ite_false' hl, Semiring.zero_mul, Semiring.add_zero, fsum_congr e, ih, hc]

end Ring

/-! ## Tensors -/

/-- A three-way tensor with entries in `R`. -/
abbrev Tensor (R : Type) (a b c : Nat) : Type := Fin a → Fin b → Fin c → R

section Tensors

variable {R : Type} [CommRing R]

/-- `HasRank T k`: the tensor `T` is a sum of `k` rank-one tensors `u r ⊗ v r ⊗ w r`.
Zero summands are allowed, so this means rank at most `k`. -/
def HasRank {a b c : Nat} (T : Tensor R a b c) (k : Nat) : Prop :=
  ∃ (u : Fin k → Fin a → R) (v : Fin k → Fin b → R) (w : Fin k → Fin c → R),
    ∀ i j l, T i j l = fsum k (fun r => u r i * v r j * w r l)

/-- Padding with zero summands. -/
theorem HasRank.succ {a b c k : Nat} {T : Tensor R a b c} (h : HasRank T k) : HasRank T (k + 1) := by
  obtain ⟨u, v, w, e⟩ := h
  refine ⟨fun r => if hr : r.val < k then u ⟨r.val, hr⟩ else fun _ => 0,
    fun r => if hr : r.val < k then v ⟨r.val, hr⟩ else fun _ => 0,
    fun r => if hr : r.val < k then w ⟨r.val, hr⟩ else fun _ => 0, fun i j l => ?_⟩
  rw [fsum_succ, e]
  have hl : ¬ (Fin.last k).val < k := Nat.lt_irrefl k
  simp only [hl, ↓reduceDIte, Semiring.zero_mul, Semiring.add_zero]
  refine fsum_congr fun r => ?_
  simp only [Fin.val_castSucc, r.isLt, ↓reduceDIte]

theorem HasRank.mono {a b c k : Nat} {T : Tensor R a b c} (h : HasRank T k) :
    ∀ m, HasRank T (k + m)
  | 0 => h
  | m + 1 => (h.mono m).succ

theorem HasRank.of_le {a b c k n : Nat} {T : Tensor R a b c} (h : HasRank T k) (hk : k ≤ n) :
    HasRank T n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact h.mono m

/-- Contraction in the first slot with a matrix `L`. -/
def contract1 {a a' b c : Nat} (L : Fin a' → Fin a → R) (T : Tensor R a b c) : Tensor R a' b c :=
  fun i j l => fsum a (fun i' => L i i' * T i' j l)

/-- Contraction in the second slot. -/
def contract2 {a b b' c : Nat} (L : Fin b' → Fin b → R) (T : Tensor R a b c) : Tensor R a b' c :=
  fun i j l => fsum b (fun j' => L j j' * T i j' l)

/-- Contraction in the third slot. -/
def contract3 {a b c c' : Nat} (L : Fin c' → Fin c → R) (T : Tensor R a b c) : Tensor R a b c' :=
  fun i j l => fsum c (fun l' => L l l' * T i j l')

/-- Contraction in all three slots, `(L₁ ⊗ L₂ ⊗ L₃) T`. -/
def contract {a b c a' b' c' : Nat} (L₁ : Fin a' → Fin a → R) (L₂ : Fin b' → Fin b → R)
    (L₃ : Fin c' → Fin c → R) (T : Tensor R a b c) : Tensor R a' b' c' :=
  contract1 L₁ (contract2 L₂ (contract3 L₃ T))

/-- Apply a matrix to a vector. -/
def mulVec {n m : Nat} (L : Fin m → Fin n → R) (x : Fin n → R) : Fin m → R :=
  fun i => fsum n (fun i' => L i i' * x i')

theorem mul_rearr1 (L u v w : R) : L * (u * v * w) = L * u * (v * w) := by
  rw [Semiring.mul_assoc u, ← Semiring.mul_assoc]

theorem mul_rearr2 (L u v w : R) : L * (u * v * w) = u * (L * v) * w := by
  rw [← Semiring.mul_assoc, ← Semiring.mul_assoc, CommSemiring.mul_comm L u, Semiring.mul_assoc u]

theorem mul_rearr3 (L x w : R) : L * (x * w) = x * (L * w) := by
  rw [← Semiring.mul_assoc, CommSemiring.mul_comm L x, Semiring.mul_assoc]

theorem contract1_sum {a a' b c k : Nat} (L : Fin a' → Fin a → R) {T : Tensor R a b c}
    {u : Fin k → Fin a → R} {v : Fin k → Fin b → R} {w : Fin k → Fin c → R}
    (h : ∀ i j l, T i j l = fsum k (fun r => u r i * v r j * w r l)) :
    ∀ i j l, contract1 L T i j l = fsum k (fun r => mulVec L (u r) i * v r j * w r l) := by
  intro i j l
  unfold contract1 mulVec
  rw [fsum_congr fun i' => by rw [h, mul_fsum], fsum_comm]
  refine fsum_congr fun r => ?_
  rw [Semiring.mul_assoc _ (v r j), fsum_mul]
  exact fsum_congr fun i' => mul_rearr1 _ _ _ _

theorem contract2_sum {a b b' c k : Nat} (L : Fin b' → Fin b → R) {T : Tensor R a b c}
    {u : Fin k → Fin a → R} {v : Fin k → Fin b → R} {w : Fin k → Fin c → R}
    (h : ∀ i j l, T i j l = fsum k (fun r => u r i * v r j * w r l)) :
    ∀ i j l, contract2 L T i j l = fsum k (fun r => u r i * mulVec L (v r) j * w r l) := by
  intro i j l
  unfold contract2 mulVec
  rw [fsum_congr fun j' => by rw [h, mul_fsum], fsum_comm]
  refine fsum_congr fun r => ?_
  rw [mul_fsum, fsum_mul]
  exact fsum_congr fun j' => mul_rearr2 _ _ _ _

theorem contract3_sum {a b c c' k : Nat} (L : Fin c' → Fin c → R) {T : Tensor R a b c}
    {u : Fin k → Fin a → R} {v : Fin k → Fin b → R} {w : Fin k → Fin c → R}
    (h : ∀ i j l, T i j l = fsum k (fun r => u r i * v r j * w r l)) :
    ∀ i j l, contract3 L T i j l = fsum k (fun r => u r i * v r j * mulVec L (w r) l) := by
  intro i j l
  unfold contract3 mulVec
  rw [fsum_congr fun l' => by rw [h, mul_fsum], fsum_comm]
  refine fsum_congr fun r => ?_
  rw [mul_fsum]
  exact fsum_congr fun l' => mul_rearr3 _ _ _

/-- Contracting a sum of rank-one tensors contracts each factor. -/
theorem contract_sum {a b c a' b' c' k : Nat} (L₁ : Fin a' → Fin a → R) (L₂ : Fin b' → Fin b → R)
    (L₃ : Fin c' → Fin c → R) {T : Tensor R a b c}
    {u : Fin k → Fin a → R} {v : Fin k → Fin b → R} {w : Fin k → Fin c → R}
    (h : ∀ i j l, T i j l = fsum k (fun r => u r i * v r j * w r l)) :
    ∀ i j l, contract L₁ L₂ L₃ T i j l =
      fsum k (fun r => mulVec L₁ (u r) i * mulVec L₂ (v r) j * mulVec L₃ (w r) l) :=
  contract1_sum L₁ (contract2_sum L₂ (contract3_sum L₃ h))

/-- Rank does not increase under contraction, over every commutative ring. -/
theorem HasRank.contract {a b c a' b' c' k : Nat} {T : Tensor R a b c} (h : HasRank T k)
    (L₁ : Fin a' → Fin a → R) (L₂ : Fin b' → Fin b → R) (L₃ : Fin c' → Fin c → R) :
    HasRank (contract L₁ L₂ L₃ T) k := by
  obtain ⟨u, v, w, e⟩ := h
  exact ⟨fun r => mulVec L₁ (u r), fun r => mulVec L₂ (v r), fun r => mulVec L₃ (w r),
    contract_sum L₁ L₂ L₃ e⟩

/-- The selection matrix of an index map. -/
def sel {n m : Nat} (f : Fin m → Fin n) : Fin m → Fin n → R :=
  fun i i' => if i' = f i then 1 else 0

/-- Contracting with selection matrices evaluates at the selected indices. -/
theorem contract_sel {a b c a' b' c' : Nat} (f : Fin a' → Fin a) (g : Fin b' → Fin b)
    (h : Fin c' → Fin c) (T : Tensor R a b c) :
    contract (sel f) (sel g) (sel h) T = fun i j l => T (f i) (g j) (h l) := by
  funext i j l
  simp only [contract, contract1, contract2, contract3, sel, fsum_delta]

end Tensors

end TcoreRank
