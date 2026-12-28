import QldpcKunneth.Layered

/-!
# Lifted products of arbitrary square matrices

Row and column additions bring every matrix of polynomials to diagonal form by Euclid's algorithm.
They do not change the dimension of the space of matrices killed on both sides. The logical
dimension of a lifted product is therefore a sum over pairs of diagonal entries.
-/

namespace QldpcKunneth
open Poly Cyc

/-! ## Elementary operations -/

section Elementary
variable {R ι κ ι' κ' : Type} [StarCommRing R] [FinType ι] [FinType κ] [FinType ι'] [FinType κ']

/-- Add `c` times row `i` to row `i'`. -/
def rowAdd (M : Matrix ι κ R) (i i' : ι) (c : R) : Matrix ι κ R :=
  fun x j => M x j + delta x i' * (c * M i j)

/-- Add `c` times column `j` to column `j'`. -/
def colAdd (M : Matrix ι κ R) (j j' : κ) (c : R) : Matrix ι κ R :=
  fun i x => M i x + delta x j' * (c * M i j)

/-- Matrices related by a sequence of row and column additions between different lines. -/
inductive Reach : Matrix ι κ R → Matrix ι κ R → Prop
  | refl (M) : Reach M M
  | row {M N} (i i' : ι) (c : R) : i ≠ i' → Reach M N → Reach M (rowAdd N i i' c)
  | col {M N} (j j' : κ) (c : R) : j ≠ j' → Reach M N → Reach M (colAdd N j j' c)

theorem Reach.trans {M N P : Matrix ι κ R} (h : Reach M N) (g : Reach N P) : Reach M P := by
  induction g with
  | refl => exact h
  | row i i' c hi _ ih => exact .row i i' c hi ih
  | col j j' c hj _ ih => exact .col j j' c hj ih

omit [FinType κ] in
theorem rowAdd_ne (M : Matrix ι κ R) (i i' : ι) (c : R) {x : ι} (h : x ≠ i') (j : κ) :
    rowAdd M i i' c x j = M x j := by
  show _ + _ * _ = _
  rw [delta_ne h, zero_mul, add_zero]

omit [FinType κ] in
theorem rowAdd_eq (M : Matrix ι κ R) (i i' : ι) (c : R) (j : κ) :
    rowAdd M i i' c i' j = M i' j + c * M i j := by
  show _ + _ * _ = _
  rw [delta_self, one_mul]

omit [FinType ι] in
theorem colAdd_ne (M : Matrix ι κ R) (j j' : κ) (c : R) {x : κ} (h : x ≠ j') (i : ι) :
    colAdd M j j' c i x = M i x := by
  show _ + _ * _ = _
  rw [delta_ne h, zero_mul, add_zero]

omit [FinType ι] in
theorem colAdd_eq (M : Matrix ι κ R) (j j' : κ) (c : R) (i : ι) :
    colAdd M j j' c i j' = M i j' + c * M i j := by
  show _ + _ * _ = _
  rw [delta_self, one_mul]

theorem Reach.adjoint {M N : Matrix ι κ R} (h : Reach M N) :
    Reach (QldpcKunneth.adjoint M) (QldpcKunneth.adjoint N) := by
  induction h with
  | refl => exact .refl _
  | @row N i i' c hi _ ih =>
    have e : QldpcKunneth.adjoint (rowAdd N i i' c) =
        colAdd (QldpcKunneth.adjoint N) i i' (star c) := funext fun j => funext fun x => by
      show star (N x j + delta x i' * (c * N i j)) = star (N x j) + _ * (_ * star (N i j))
      rw [star_add, star_mul, star_mul, star_delta]
    rw [e]; exact .col i i' _ hi ih
  | @col N j j' c hj _ ih =>
    have e : QldpcKunneth.adjoint (colAdd N j j' c) =
        rowAdd (QldpcKunneth.adjoint N) j j' (star c) := funext fun x => funext fun i => by
      show star (N i x + delta x j' * (c * N i j)) = star (N i x) + _ * (_ * star (N i j))
      rw [star_add, star_mul, star_mul, star_delta]
    rw [e]; exact .row j j' _ hj ih

variable [Char2 R]

omit [FinType κ] in
theorem rowAdd_rowAdd (M : Matrix ι κ R) {i i' : ι} (h : i ≠ i') (c : R) :
    rowAdd (rowAdd M i i' c) i i' c = M := funext fun x => funext fun j => by
  show rowAdd M i i' c x j + delta x i' * (c * rowAdd M i i' c i j) = _
  rw [rowAdd_ne M i i' c h]
  exact add_self_right _ _

/-! ## Invariance of the two-sided kernel -/

omit [Char2 R] in
/-- The kernel is unchanged by a row addition. -/
theorem sum_rowAdd (M : Matrix ι κ R) (i i' : ι) (c : R) (x : κ → R) (y : ι) :
    sum (fun j => rowAdd M i i' c y j * x j) =
      sum (fun j => M y j * x j) + delta y i' * (c * sum fun j => M i j * x j) := by
  simp only [rowAdd, add_mul, sum_add, mul_assoc, ← mul_sum]

omit [FinType ι'] in
omit [Char2 R] in
theorem jointKer_rowAdd {A : Matrix ι κ R} {B : Matrix ι' κ' R} {i i' : ι} (c : R)
    {Z : κ × κ' → R} (h : JointKer A B Z) : JointKer (rowAdd A i i' c) B Z :=
  ⟨h.1, fun y l => by rw [sum_rowAdd, h.2, h.2, mul_zero, mul_zero, zero_add]⟩

/-- The substitution matching a column addition. -/
def shear (j j' : κ) (c : R) (Z : κ × κ' → R) : κ × κ' → R :=
  fun p => Z p + delta p.1 j * (c * Z (j', p.2))

omit [Char2 R] [FinType κ'] in
theorem shear_isAdd (j j' : κ) (c : R) : IsAdd (shear (κ' := κ') j j' c) where
  map_add x y := funext fun p => by
    show x p + y p + delta p.1 j * (c * (x (j', p.2) + y (j', p.2))) = _
    rw [mul_add, mul_add, add_swap]; rfl
  map_zero := funext fun p => by
    show 0 + delta p.1 j * (c * 0) = 0
    rw [mul_zero, mul_zero, zero_add]

omit [FinType κ'] in
theorem shear_shear {j j' : κ} (h : j ≠ j') (c : R) (Z : κ × κ' → R) :
    shear j j' c (shear j j' c Z) = Z := funext fun p => by
  show Z p + _ + delta p.1 j * (c * (Z (j', p.2) + delta j' j * (c * Z (j', p.2)))) = Z p
  rw [delta_ne (Ne.symm h), zero_mul, add_zero, add_self_right]

omit [FinType ι] [FinType κ'] [Char2 R] in
theorem sum_shear (M : Matrix ι κ R) {j j' : κ} (c : R) (Z : κ × κ' → R)
    (i : ι) (l : κ') :
    sum (fun x => M i x * shear j j' c Z (x, l)) = sum fun x => colAdd M j j' c i x * Z (x, l) := by
  have h1 : sum (fun x => M i x * (delta x j * (c * Z (j', l)))) = M i j * (c * Z (j', l)) := by
    rw [sum_congr fun x => mul_left_comm (M i x) (delta x j) (c * Z (j', l)),
      sum_congr fun x => congrArg (· * _) (delta_comm (R := R) x j), sum_delta_mul]
  have h2 : sum (fun x => delta x j' * (c * M i j) * Z (x, l)) = c * M i j * Z (j', l) := by
    rw [sum_congr fun x => mul_assoc (delta x j') (c * M i j) (Z (x, l)),
      sum_congr fun x => congrArg (· * _) (delta_comm (R := R) x j'), sum_delta_mul]
  show sum (fun x => M i x * (Z (x, l) + delta x j * (c * Z (j', l)))) =
    sum fun x => (M i x + delta x j' * (c * M i j)) * Z (x, l)
  simp only [mul_add, add_mul, sum_add]
  rw [h1, h2]
  simp only [mul_assoc, mul_left_comm]

omit [FinType ι'] in
omit [FinType ι] in
theorem jointKer_shear {A : Matrix ι κ R} {B : Matrix ι' κ' R} {j j' : κ} (hj : j ≠ j') (c : R)
    {Z : κ × κ' → R} (h : JointKer A B Z) : JointKer (colAdd A j j' c) B (shear j j' c Z) := by
  refine ⟨fun x k => ?_, fun i l => ?_⟩
  · have e : sum (fun l => B k l * shear j j' c Z (x, l)) =
        sum (fun l => B k l * Z (x, l)) + delta x j * (c * sum fun l => B k l * Z (j', l)) := by
      show sum (fun l => B k l * (Z (x, l) + delta x j * (c * Z (j', l)))) = _
      simp only [mul_add, sum_add, mul_sum, mul_left_comm (B k _)]
    rw [e, h.1, h.1, mul_zero, mul_zero, zero_add]
  · rw [← sum_shear, shear_shear hj]
    exact h.2 i l

omit [FinType κ] [FinType ι] in
theorem colAdd_colAdd [FinType κ] (M : Matrix ι κ R) {j j' : κ} (h : j ≠ j') (c : R) :
    colAdd (colAdd M j j' c) j j' c = M := funext fun i => funext fun x => by
  show colAdd M j j' c i x + delta x j' * (c * colAdd M j j' c i j) = _
  rw [colAdd_ne M j j' c h]
  exact add_self_right _ _

omit [FinType ι'] in
/-- Elementary operations on the first matrix do not change the dimension. -/
theorem hasDim_reach {A A' : Matrix ι κ R} (hA : Reach A A') (B : Matrix ι' κ' R) {d : Nat} :
    HasDim (JointKer A' B) d → HasDim (JointKer A B) d := by
  induction hA with
  | refl => exact id
  | @row N i i' c hi _ ih =>
    refine fun h => ih (h.congr fun Z => ⟨fun h => ?_, jointKer_rowAdd c⟩)
    have := jointKer_rowAdd (i := i) (i' := i') c h
    rwa [rowAdd_rowAdd _ hi] at this
  | @col N j j' c hj _ ih =>
    refine fun h => ih (h.equiv (shear_isAdd j j' c) (shear_isAdd j j' c)
      (fun Z hZ => ⟨?_, shear_shear hj c Z⟩) fun Z hZ => ⟨jointKer_shear hj c hZ, shear_shear hj c Z⟩)
    have := jointKer_shear hj c hZ
    rwa [colAdd_colAdd _ hj] at this

omit [FinType ι] [FinType ι'] in
/-- Exchange the two factors. -/
theorem hasDim_jointKer_swap {A : Matrix ι κ R} {B : Matrix ι' κ' R} {d : Nat}
    (h : HasDim (JointKer A B) d) : HasDim (JointKer B A) d :=
  h.equiv (f := fun Z p => Z (p.2, p.1)) (g := fun Z p => Z (p.2, p.1)) ⟨fun _ _ => rfl, rfl⟩
    ⟨fun _ _ => rfl, rfl⟩ (fun _ hZ => ⟨⟨fun j k => hZ.2 k j, fun i l => hZ.1 l i⟩, rfl⟩)
    fun _ hZ => ⟨⟨fun j k => hZ.2 k j, fun i l => hZ.1 l i⟩, rfl⟩

theorem hasDim_reach_both {A A' : Matrix ι κ R} {B B' : Matrix ι' κ' R} (hA : Reach A A')
    (hB : Reach B B') {d : Nat} (h : HasDim (JointKer A' B') d) : HasDim (JointKer A B) d :=
  hasDim_reach hA B (hasDim_jointKer_swap (hasDim_reach hB A' (hasDim_jointKer_swap h)))

end Elementary

/-! ## Diagonal matrices -/

section Diagonal
variable {R : Type} [StarCommRing R]

/-- The diagonal matrix of a sequence. -/
def diag (n : Nat) (d : Nat → R) : Matrix (Fin n) (Fin n) R := fun i j => d i.val * delta i j

/-- The sum of `f` over `i < n`. -/
def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumTo f n + f n

theorem sumTo_congr {f g : Nat → Nat} : ∀ {n : Nat}, (∀ i, i < n → f i = g i) →
    sumTo f n = sumTo g n
  | 0, _ => rfl
  | n + 1, h => by
    rw [sumTo, sumTo, h n (Nat.lt_succ_self n), sumTo_congr fun i hi => h i (Nat.lt_succ_of_lt hi)]

theorem sumTo_add (f g : Nat → Nat) : ∀ n, sumTo (fun i => f i + g i) n = sumTo f n + sumTo g n
  | 0 => rfl
  | n + 1 => by
    rw [sumTo, sumTo_add f g n, sumTo, sumTo]
    simp only [Nat.add_assoc, Nat.add_left_comm]

theorem mulVec_diag (n : Nat) (d : Nat → R) (x : Fin n → R) (i : Fin n) :
    sum (fun j => diag n d i j * x j) = d i.val * x i := by
  show sum (fun j => d i.val * delta i j * x j) = _
  rw [sum_congr fun j => mul_assoc (d i.val) (delta i j) (x j), ← mul_sum, sum_delta_mul]

/-- A product over an index range splits off its last coordinate. -/
theorem hasDim_pi {V : Type} [AddMon V] [Char2 V] : ∀ (n : Nat) (S : Nat → V → Prop) (d : Nat → Nat),
    (∀ i, HasDim (S i) (d i)) →
    HasDim (fun x : Fin n → V => ∀ i, S i.val (x i)) (sumTo d n)
  | 0, _, _, _ => hasDim_zero.congr fun x => ⟨fun _ i => i.elim0, fun _ => funext fun i => i.elim0⟩
  | n + 1, S, d, h => by
    refine ((hasDim_pi n S d h).prod (h n)).equiv
      (f := fun p i => if hi : i.val < n then p.1 ⟨i.val, hi⟩ else p.2)
      (g := fun x => (fun i => x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, x (Fin.last n)))
      (IsAdd.of_add fun p q => funext fun i => ?_) ⟨fun _ _ => rfl, rfl⟩ (fun p hp => ⟨fun i => ?_, ?_⟩)
      fun x hx => ⟨⟨fun i => hx ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, hx (Fin.last n)⟩, funext fun i => ?_⟩
    · show (if hi : i.val < n then (p + q).1 ⟨i.val, hi⟩ else (p + q).2) =
        (if hi : i.val < n then p.1 ⟨i.val, hi⟩ else p.2) +
          if hi : i.val < n then q.1 ⟨i.val, hi⟩ else q.2
      by_cases hi : i.val < n
      · simp only [hi, ↓reduceDIte]; rfl
      · simp only [hi, ↓reduceDIte]; rfl
    · by_cases hi : i.val < n
      · simp only [hi, ↓reduceDIte]; exact hp.1 ⟨i.val, hi⟩
      · simp only [hi, ↓reduceDIte]
        rw [Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.le_of_not_lt hi)]; exact hp.2
    · refine Prod.ext (funext fun i => ?_) ?_
      · simp only [i.isLt, ↓reduceDIte]
      · simp only [Fin.val_last, Nat.lt_irrefl, ↓reduceDIte]
    · by_cases hi : i.val < n
      · simp only [hi, ↓reduceDIte]
      · simp only [hi, ↓reduceDIte]
        exact congrArg x (Fin.ext
          (Nat.le_antisymm (Nat.le_of_not_lt hi) (Nat.le_of_lt_succ i.isLt)))

/-- The two-sided kernel of two diagonal matrices splits into one space for each pair. -/
theorem hasDim_jointKer_diag [Char2 R] (m n : Nat) (d e : Nat → R) (g : Nat → Nat → Nat)
    (h : ∀ i j, HasDim (fun z : R => d i * z = 0 ∧ e j * z = 0) (g i j)) :
    HasDim (JointKer (diag m d) (diag n e)) (sumTo (fun i => sumTo (g i) n) m) := by
  have h1 := hasDim_pi m (fun i (x : Fin n → R) => ∀ j : Fin n, d i * x j = 0 ∧ e j.val * x j = 0)
    (fun i => sumTo (g i) n) fun i => hasDim_pi n (fun j z => d i * z = 0 ∧ e j * z = 0) (g i) (h i)
  refine h1.equiv (f := fun x p => x p.1 p.2) (g := fun Z i j => Z (i, j)) ⟨fun _ _ => rfl, rfl⟩
    ⟨fun _ _ => rfl, rfl⟩ (fun x hx => ⟨⟨fun j k => ?_, fun i l => ?_⟩, rfl⟩)
    fun Z hZ => ⟨fun i j => ⟨?_, ?_⟩, rfl⟩
  · rw [mulVec_diag n e (fun l => x j l)]; exact (hx j k).2
  · rw [mulVec_diag m d (fun j => x j l)]; exact (hx i l).1
  · exact (mulVec_diag m d (fun x => Z (x, j)) i).symm.trans (hZ.2 i j)
  · exact (mulVec_diag n e (fun x => Z (i, x)) j).symm.trans (hZ.1 i j)

end Diagonal

/-! ## Reduction to diagonal form -/

section Reduction
variable {n : Nat}

/-- Swap two rows with three additions. -/
theorem reach_swap_row {m k : Nat} (M : Matrix (Fin m) (Fin k) Poly) {i i' : Fin m} (h : i ≠ i') :
    ∃ N, Reach M N ∧ ∀ j, N i j = M i' j := by
  refine ⟨_, ((Reach.row i' i 1 (Ne.symm h) (.refl M)).row i i' 1 h).row i' i 1 (Ne.symm h),
    fun j => ?_⟩
  simp only [rowAdd_eq, rowAdd_ne _ _ _ _ h, rowAdd_ne _ _ _ _ (Ne.symm h), one_mul]
  xor_ring

theorem reach_swap_col {m k : Nat} (M : Matrix (Fin m) (Fin k) Poly) {j j' : Fin k} (h : j ≠ j') :
    ∃ N, Reach M N ∧ ∀ i, N i j = M i j' := by
  refine ⟨_, ((Reach.col j' j 1 (Ne.symm h) (.refl M)).col j j' 1 h).col j' j 1 (Ne.symm h),
    fun i => ?_⟩
  simp only [colAdd_eq, colAdd_ne _ _ _ _ h, colAdd_ne _ _ _ _ (Ne.symm h), one_mul]
  xor_ring

/-- Either every entry of a list satisfies a decidable property or one fails it. -/
theorem all_or_exists {α : Type} (p : α → Prop) [DecidablePred p] : ∀ l : List α,
    (∀ x, x ∈ l → p x) ∨ ∃ x, x ∈ l ∧ ¬p x
  | [] => Or.inl fun _ h => absurd h List.not_mem_nil
  | a :: l => by
    by_cases ha : p a
    · rcases all_or_exists p l with h | ⟨x, hx, hp⟩
      · exact Or.inl fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ ha) (h x)
      · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, hp⟩
    · exact Or.inr ⟨a, List.mem_cons_self, ha⟩

theorem all_or_exists_fin {m : Nat} (p : Fin m → Prop) [DecidablePred p] :
    (∀ x, p x) ∨ ∃ x, ¬p x :=
  (all_or_exists p (finList m)).imp (fun h x => h x (mem_finList x)) fun ⟨x, _, h⟩ => ⟨x, h⟩

/-- Reduce row zero modulo the pivot, for the columns in a list. -/
theorem clear_row {m k : Nat} : ∀ (l : List (Fin k)) (M : Matrix (Fin (m + 1)) (Fin (k + 1)) Poly),
    l.Nodup → (∀ j : Fin k, M 0 0 ∣ M 0 j.succ) → ∃ N, Reach M N ∧ (∀ i, N i 0 = M i 0) ∧
      (∀ j, j ∈ l → N 0 j.succ = 0) ∧ ∀ j : Fin k, M 0 0 ∣ N 0 j.succ
  | [], M, _, h => ⟨M, .refl M, fun _ => rfl, fun _ h => absurd h List.not_mem_nil, h⟩
  | j :: l, M, hn, h => by
    have hn := List.nodup_cons.mp hn
    obtain ⟨N, hr, h0, hl, hd⟩ := clear_row l M hn.2 h
    obtain ⟨c, hc⟩ := hd j
    have hj : (0 : Fin (k + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
    refine ⟨_, hr.col 0 j.succ c hj, fun i => ?_, fun x hx => ?_, fun x => ?_⟩
    · rw [colAdd_ne _ _ _ _ hj, h0]
    · by_cases e : x = j
      · rw [e, colAdd_eq, h0, hc, mul_comm, add_self]
      · rw [colAdd_ne _ _ _ _ fun h => e (Fin.succ_inj.mp h)]
        exact hl x ((List.mem_cons.mp hx).resolve_left e)
    · by_cases e : x = j
      · rw [e, colAdd_eq, h0, hc, mul_comm, add_self]; exact dvd_zero _
      · rw [colAdd_ne _ _ _ _ fun h => e (Fin.succ_inj.mp h)]; exact hd x

/-- Clear column zero, when row zero is already clear. -/
theorem clear_col {m k : Nat} : ∀ (l : List (Fin m)) (M : Matrix (Fin (m + 1)) (Fin (k + 1)) Poly),
    l.Nodup → (∀ j : Fin k, M 0 j.succ = 0) → (∀ i : Fin m, M 0 0 ∣ M i.succ 0) →
    ∃ N, Reach M N ∧ (∀ j, N 0 j = M 0 j) ∧ (∀ i, i ∈ l → N i.succ 0 = 0) ∧
      ∀ i : Fin m, M 0 0 ∣ N i.succ 0
  | [], M, _, _, h => ⟨M, .refl M, fun _ => rfl, fun _ h => absurd h List.not_mem_nil, h⟩
  | i :: l, M, hn, hz, h => by
    have hn := List.nodup_cons.mp hn
    obtain ⟨N, hr, h0, hl, hd⟩ := clear_col l M hn.2 hz h
    obtain ⟨c, hc⟩ := hd i
    have hi : (0 : Fin (m + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
    refine ⟨_, hr.row 0 i.succ c hi, fun j => ?_, fun x hx => ?_, fun x => ?_⟩
    · rw [rowAdd_ne _ _ _ _ hi, h0]
    · by_cases e : x = i
      · rw [e, rowAdd_eq, h0, hc, mul_comm, add_self]
      · rw [rowAdd_ne _ _ _ _ fun h => e (Fin.succ_inj.mp h)]
        exact hl x ((List.mem_cons.mp hx).resolve_left e)
    · by_cases e : x = i
      · rw [e, rowAdd_eq, h0, hc, mul_comm, add_self]; exact dvd_zero _
      · rw [rowAdd_ne _ _ _ _ fun h => e (Fin.succ_inj.mp h)]; exact hd x

/-- A matrix whose first row and column vanish away from the corner. -/
def Cleared {m k : Nat} (M : Matrix (Fin (m + 1)) (Fin (k + 1)) Poly) : Prop :=
  (∀ j : Fin k, M 0 j.succ = 0) ∧ ∀ i : Fin m, M i.succ 0 = 0

/-- With a nonzero corner, Euclid's algorithm clears the first row and column. -/
theorem clear_pivot {m k : Nat} : ∀ (s : Nat) (M : Matrix (Fin (m + 1)) (Fin (k + 1)) Poly),
    M 0 0 ≠ 0 → size (M 0 0) ≤ s → ∃ N, Reach M N ∧ Cleared N
  | 0, M, h, hs => absurd (size_eq_zero (Nat.le_antisymm hs (Nat.zero_le _))) h
  | s + 1, M, h, hs => by
    have descend : ∀ N : Matrix (Fin (m + 1)) (Fin (k + 1)) Poly, Reach M N → N 0 0 ≠ 0 →
        size (N 0 0) < size (M 0 0) → ∃ N, Reach M N ∧ Cleared N := fun N hr h0 hlt => by
      obtain ⟨P, hP, hc⟩ := clear_pivot s N h0 (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hs))
      exact ⟨P, hr.trans hP, hc⟩
    have hrem : ∀ p : Poly, p + quo p (M 0 0) * M 0 0 = rem p (M 0 0) := fun p => by
      refine (congrArg (· + quo p (M 0 0) * M 0 0) (quo_rem p h).1).trans ?_
      show quo p _ * _ + rem p _ + quo p _ * _ = _
      rw [add_comm (quo p _ * _), add_self_right]
    rcases all_or_exists_fin fun j : Fin k => rem (M 0 j.succ) (M 0 0) = 0 with hrow | ⟨j, hj⟩
    · rcases all_or_exists_fin fun i : Fin m => rem (M i.succ 0) (M 0 0) = 0 with hcol | ⟨i, hi⟩
      · obtain ⟨N, hN, h0, hz, _⟩ := clear_row (finList k) M (finList_nodup k)
          fun j => (rem_eq_zero_iff h).mp (hrow j)
        obtain ⟨P, hP, hP0, hPz, _⟩ := clear_col (finList m) N (finList_nodup m)
          (fun j => hz j (mem_finList j)) fun i => by
            rw [h0, h0]; exact (rem_eq_zero_iff h).mp (hcol i)
        exact ⟨P, hN.trans hP, fun j => by rw [hP0]; exact hz j (mem_finList j),
          fun i => hPz i (mem_finList i)⟩
      · have hne : (0 : Fin (m + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
        obtain ⟨P, hP, hsw⟩ := reach_swap_row (rowAdd M 0 i.succ (quo (M i.succ 0) (M 0 0))) hne
        have e : P 0 0 = rem (M i.succ 0) (M 0 0) := by rw [hsw, rowAdd_eq, hrem]
        refine descend P (Reach.trans (.row 0 i.succ _ hne (.refl M)) hP) (by rw [e]; exact hi) ?_
        rw [e]; exact (quo_rem _ h).2
    · have hne : (0 : Fin (k + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
      obtain ⟨P, hP, hsw⟩ := reach_swap_col (colAdd M 0 j.succ (quo (M 0 j.succ) (M 0 0))) hne
      have e : P 0 0 = rem (M 0 j.succ) (M 0 0) := by rw [hsw, colAdd_eq, hrem]
      refine descend P (Reach.trans (.col 0 j.succ _ hne (.refl M)) hP) (by rw [e]; exact hj) ?_
      rw [e]; exact (quo_rem _ h).2

theorem clear_corner {m k : Nat} (M : Matrix (Fin (m + 1)) (Fin (k + 1)) Poly) :
    ∃ N, Reach M N ∧ Cleared N := by
  by_cases h : M 0 0 = 0
  · rcases all_or_exists_fin fun j : Fin k => M 0 j.succ = 0 with hrow | ⟨j, hj⟩
    · rcases all_or_exists_fin fun i : Fin m => M i.succ 0 = 0 with hcol | ⟨i, hi⟩
      · exact ⟨M, .refl M, hrow, hcol⟩
      · obtain ⟨P, hP, hsw⟩ := reach_swap_row M (Fin.succ_ne_zero i).symm
        obtain ⟨N, hN, hc⟩ := clear_pivot _ P (by rw [hsw]; exact hi) (Nat.le_refl _)
        exact ⟨N, hP.trans hN, hc⟩
    · obtain ⟨P, hP, hsw⟩ := reach_swap_col M (Fin.succ_ne_zero j).symm
      obtain ⟨N, hN, hc⟩ := clear_pivot _ P (by rw [hsw]; exact hj) (Nat.le_refl _)
      exact ⟨N, hP.trans hN, hc⟩
  · exact clear_pivot _ M h (Nat.le_refl _)

/-- A corner entry joined to a smaller matrix. -/
def corner {m k : Nat} (p : Poly) (M : Matrix (Fin m) (Fin k) Poly) :
    Matrix (Fin (m + 1)) (Fin (k + 1)) Poly
  | ⟨0, _⟩, ⟨0, _⟩ => p
  | ⟨0, _⟩, ⟨_ + 1, _⟩ => 0
  | ⟨_ + 1, _⟩, ⟨0, _⟩ => 0
  | ⟨i + 1, hi⟩, ⟨j + 1, hj⟩ => M ⟨i, Nat.lt_of_succ_lt_succ hi⟩ ⟨j, Nat.lt_of_succ_lt_succ hj⟩

theorem delta_succ {m : Nat} (i j : Fin m) : (delta i.succ j.succ : Poly) = delta i j := by
  by_cases h : i = j
  · rw [h, delta_self, delta_self]
  · rw [delta_ne h, delta_ne fun e => h (Fin.succ_inj.mp e)]

theorem reach_corner {m k : Nat} (p : Poly) {M N : Matrix (Fin m) (Fin k) Poly} (h : Reach M N) :
    Reach (corner p M) (corner p N) := by
  induction h with
  | refl => exact .refl _
  | @row N i i' c hi _ ih =>
    have e : corner p (rowAdd N i i' c) = rowAdd (corner p N) i.succ i'.succ c := by
      refine funext fun x => funext fun y => ?_
      match x, y with
      | ⟨0, _⟩, ⟨0, _⟩ => exact (rowAdd_ne (corner p N) _ _ c (Fin.succ_ne_zero i').symm 0).symm
      | ⟨0, _⟩, ⟨y + 1, hy⟩ =>
        exact (rowAdd_ne (corner p N) _ _ c (Fin.succ_ne_zero i').symm ⟨y + 1, hy⟩).symm
      | ⟨x + 1, hx⟩, ⟨0, _⟩ =>
        show 0 = 0 + _ * (c * 0)
        rw [mul_zero, mul_zero, add_zero]
      | ⟨x + 1, hx⟩, ⟨y + 1, hy⟩ =>
        exact congrArg (N _ _ + · * (c * N i _))
          (delta_succ ⟨x, Nat.lt_of_succ_lt_succ hx⟩ i').symm
    rw [e]; exact .row _ _ c (fun e => hi (Fin.succ_inj.mp e)) ih
  | @col N j j' c hj _ ih =>
    have e : corner p (colAdd N j j' c) = colAdd (corner p N) j.succ j'.succ c := by
      refine funext fun x => funext fun y => ?_
      match x, y with
      | ⟨0, _⟩, ⟨0, _⟩ => exact (colAdd_ne (corner p N) _ _ c (Fin.succ_ne_zero j').symm 0).symm
      | ⟨x + 1, hx⟩, ⟨0, _⟩ =>
        exact (colAdd_ne (corner p N) _ _ c (Fin.succ_ne_zero j').symm ⟨x + 1, hx⟩).symm
      | ⟨0, _⟩, ⟨y + 1, hy⟩ =>
        show 0 = 0 + _ * (c * 0)
        rw [mul_zero, mul_zero, add_zero]
      | ⟨x + 1, hx⟩, ⟨y + 1, hy⟩ =>
        exact congrArg (N _ _ + · * (c * N _ j))
          (delta_succ ⟨y, Nat.lt_of_succ_lt_succ hy⟩ j').symm
    rw [e]; exact .col _ _ c (fun e => hj (Fin.succ_inj.mp e)) ih

/-- **Diagonal form.** Row and column additions diagonalise every square matrix of polynomials. -/
theorem exists_diagonal : ∀ (n : Nat) (M : Matrix (Fin n) (Fin n) Poly),
    ∃ d : Nat → Poly, Reach M (diag n d)
  | 0, M => ⟨fun _ => 0, by
      rw [show diag 0 (fun _ => 0) = M from funext fun i => i.elim0]; exact .refl M⟩
  | n + 1, M => by
    obtain ⟨N, hN, hrow, hcol⟩ := clear_corner M
    obtain ⟨d, hd⟩ := exists_diagonal n fun i j => N i.succ j.succ
    refine ⟨fun | 0 => N 0 0 | i + 1 => d i, ?_⟩
    have e1 : N = corner (N 0 0) fun i j => N i.succ j.succ := funext fun x => funext fun y =>
      match x, y with
      | ⟨0, _⟩, ⟨0, _⟩ => rfl
      | ⟨0, _⟩, ⟨y + 1, hy⟩ => hrow ⟨y, Nat.lt_of_succ_lt_succ hy⟩
      | ⟨x + 1, hx⟩, ⟨0, _⟩ => hcol ⟨x, Nat.lt_of_succ_lt_succ hx⟩
      | ⟨_ + 1, _⟩, ⟨_ + 1, _⟩ => rfl
    have e2 : corner (N 0 0) (diag n d) = diag (n + 1) fun | 0 => N 0 0 | i + 1 => d i :=
      funext fun x => funext fun y => match x, y with
      | ⟨0, _⟩, ⟨0, _⟩ => (mul_one (N 0 0)).symm
      | ⟨0, _⟩, ⟨y + 1, _⟩ => (mul_zero (N 0 0)).symm
      | ⟨x + 1, _⟩, ⟨0, _⟩ => (mul_zero (d x)).symm
      | ⟨x + 1, hx⟩, ⟨y + 1, hy⟩ => congrArg (d x * ·)
          (delta_succ ⟨x, Nat.lt_of_succ_lt_succ hx⟩ ⟨y, Nat.lt_of_succ_lt_succ hy⟩).symm
    rw [← e2]
    refine hN.trans ?_
    rw [e1]
    exact reach_corner _ hd

end Reduction

/-! ## The dimension for arbitrary square base matrices -/

section General
variable {L : Nat} (hL : 0 < L)

/-- The matrix of classes modulo `t ^ L - 1`. -/
def reduce (L : Nat) {ι κ : Type} (M : Matrix ι κ Poly) : Matrix ι κ (Cyc L) :=
  fun i j => ofPoly L (M i j)

include hL

theorem ofPoly_delta {ι : Type} [FinType ι] (i j : ι) : ofPoly L (delta i j) = delta i j := by
  by_cases h : i = j
  · rw [h, delta_self, delta_self, ofPoly_one hL]
  · rw [delta_ne h, delta_ne h]; exact (ofPoly_isAdd hL).map_zero

theorem Reach.reduce {ι κ : Type} [FinType ι] [FinType κ] {M N : Matrix ι κ Poly}
    (h : Reach M N) : Reach (QldpcKunneth.reduce L M) (QldpcKunneth.reduce L N) := by
  induction h with
  | refl => exact .refl _
  | @row N i i' c hi _ ih =>
    have e : QldpcKunneth.reduce L (rowAdd N i i' c) =
        rowAdd (QldpcKunneth.reduce L N) i i' (ofPoly L c) := funext fun x => funext fun j => by
      show ofPoly L (N x j + delta x i' * (c * N i j)) = _
      rw [ofPoly_add hL, ofPoly_mul hL, ofPoly_mul hL, ofPoly_delta hL]; rfl
    rw [e]; exact .row i i' _ hi ih
  | @col N j j' c hj _ ih =>
    have e : QldpcKunneth.reduce L (colAdd N j j' c) =
        colAdd (QldpcKunneth.reduce L N) j j' (ofPoly L c) := funext fun i => funext fun x => by
      show ofPoly L (N i x + delta x j' * (c * N i j)) = _
      rw [ofPoly_add hL, ofPoly_mul hL, ofPoly_mul hL, ofPoly_delta hL]; rfl
    rw [e]; exact .col j j' _ hj ih

theorem reduce_diag (n : Nat) (d : Nat → Poly) :
    reduce L (diag n d) = diag n fun i => ofPoly L (d i) := funext fun i => funext fun j => by
  show ofPoly L (d i.val * delta i j) = _
  rw [ofPoly_mul hL, ofPoly_delta hL]; rfl

omit hL in
theorem adjoint_diag {R : Type} [StarCommRing R] (n : Nat) (d : Nat → R) :
    adjoint (diag n d) = diag n fun i => star (d i) := funext fun i => funext fun j => by
  show star (d j.val * delta j i) = star (d i.val) * delta i j
  rw [star_mul, star_delta]
  by_cases h : i = j
  · rw [h]
  · rw [delta_ne h, delta_ne (Ne.symm h), mul_zero, mul_zero]

/-- **Lifted products of arbitrary square base matrices.** For matrices `A` and `B` of polynomials,
of sizes `m` and `n`, let `d` and `e` be the entries of any diagonal forms reached by row and column
additions. The logical dimension is twice the sum of `deg gcd(d i, e j, t ^ L - 1)`. -/
theorem lifted_product_dimension_diagonal {m n : Nat} {A : Matrix (Fin m) (Fin m) Poly}
    {B : Matrix (Fin n) (Fin n) Poly} {d e : Nat → Poly} (hA : Reach A (diag m d))
    (hB : Reach B (diag n e)) :
    logicalQubits (expand (lpX (reduce L A) (reduce L B))) (expand (lpZ (reduce L A) (reduce L B))) =
      2 * sumTo (fun i => sumTo (fun j => deg (gcd (gcd (d i) (e j)) (modulus L))) n) m := by
  have hA1 := hA.reduce hL
  have hB1 := hB.reduce hL
  rw [reduce_diag hL] at hA1 hB1
  have hA2 := hA1.adjoint
  have hB2 := hB1.adjoint
  rw [adjoint_diag] at hA2 hB2
  have h := lifted_product_dimension (reduce L A) (reduce L B)
    (hasDim_reach_both hA2 hB2 (hasDim_jointKer_diag m n _ _
      (fun i j => deg (common L (d i) (e j))) fun i j => hasDim_star_annihilator hL (d i) (e j)))
    (hasDim_reach_both hA1 hB1 (hasDim_jointKer_diag m n _ _
      (fun i j => deg (common L (d i) (e j))) fun i j => hasDim_annihilator hL (d i) (e j)))
  simp only [← Nat.two_mul] at h
  rw [Nat.add_comm (_ * L)] at h
  exact Nat.add_right_cancel h

/-- The kernel dimension of the binary expansion of one factor, from the same diagonal form. -/
theorem kernel_dimension_diagonal {n : Nat} {A : Matrix (Fin n) (Fin n) Poly} {d : Nat → Poly}
    (hA : Reach A (diag n d)) :
    HasDim (Ker (expand (reduce L A))) (sumTo (fun i => deg (gcd (d i) (modulus L))) n) := by
  have hA1 := hA.reduce hL
  rw [reduce_diag hL] at hA1
  have h0 : ∀ z : Cyc L, (0 : Cyc L) * z = 0 := zero_mul
  have h := hasDim_reach hA1 (diag 1 fun _ => (0 : Cyc L)) (hasDim_jointKer_diag n 1 _ _
    (fun i _ => deg (common L (d i) (d i))) fun i j =>
      (hasDim_annihilator hL (d i) (d i)).congr fun z => ⟨fun h => ⟨h.1, h0 z⟩, fun h => ⟨h.1, h.1⟩⟩)
  have e : sumTo (fun i => sumTo (fun _ => deg (common L (d i) (d i))) 1) n =
      sumTo (fun i => deg (gcd (d i) (modulus L))) n := sumTo_congr fun i _ => by
    show 0 + _ = _
    rw [Nat.zero_add, common_self]
  rw [e] at h
  refine hasDim_ker_expand (h.equiv (f := fun Z j => Z (j, 0)) (g := fun x p => x p.1)
    (T := fun x => mulVec (reduce L A) x = 0) ⟨fun _ _ => rfl, rfl⟩ ⟨fun _ _ => rfl, rfl⟩
    (fun Z hZ => ⟨funext fun i => hZ.2 i 0, funext fun p => ?_⟩)
    fun x hx => ⟨⟨fun j k => ?_, fun i _ => congrFun hx i⟩, rfl⟩) fun _ => Iff.rfl
  · exact congrArg (fun l => Z (p.1, l)) (Fin.ext (Nat.lt_one_iff.mp p.2.isLt).symm)
  · rw [mulVec_diag 1 (fun _ => (0 : Cyc L)) (fun _ => x j)]; exact zero_mul _

/-- The unconditional form: diagonal forms exist for every pair of square matrices. -/
theorem lifted_product_dimension_exists {m n : Nat} (A : Matrix (Fin m) (Fin m) Poly)
    (B : Matrix (Fin n) (Fin n) Poly) :
    ∃ d e : Nat → Poly, Reach A (diag m d) ∧ Reach B (diag n e) ∧
      logicalQubits (expand (lpX (reduce L A) (reduce L B)))
        (expand (lpZ (reduce L A) (reduce L B))) =
      2 * sumTo (fun i => sumTo (fun j => deg (gcd (gcd (d i) (e j)) (modulus L))) n) m := by
  obtain ⟨d, hd⟩ := exists_diagonal m A
  obtain ⟨e, he⟩ := exists_diagonal n B
  exact ⟨d, e, hd, he, lifted_product_dimension_diagonal hL hd he⟩

end General

end QldpcKunneth
