/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.

Concrete exact `mm222` bilinear rank-7 Strassen vs rank-8 naive certificates, power
amplification (`7^k < 8^k` with `343 < 512`, `2401 < 4096`, `16807 < 32768`), exact
Boolean Kronecker rectangle-partition additivity (`I_N ⊗ B`) embedded into `TensorProfile`,
a two-move Pareto boundary characterisation, and five formal sharpness / obstruction
counterexamples.

Zero `Classical.choice`, zero `sorry`, pure Lean 4 `Init`.
-/
module

public import StrassenPositivstellensatz.StrassenConverse

@[expose] public section

namespace StrassenPositivstellensatz

/-! ### Part 1: Exact `2 × 2` Matrix Multiplication Rank Certificates (`mm222`) -/

/-- Exact `2 × 2` matrix multiplication target tensor `T_{i,j,k}` (`i,j,k : Fin 4`):
index `0=(0,0), 1=(0,1), 2=(1,0), 3=(1,1)`. -/
def mm222Coeff (i j k : Fin 4) : Int :=
  match i.val, j.val, k.val with
  | 0, 0, 0 => 1
  | 1, 2, 0 => 1
  | 0, 1, 1 => 1
  | 1, 3, 1 => 1
  | 2, 0, 2 => 1
  | 3, 2, 2 => 1
  | 2, 1, 3 => 1
  | 3, 3, 3 => 1
  | _, _, _ => 0

/-- Exact integer finite sum over `Fin n`. -/
def sumIntFin : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumIntFin n (fun i => f i.castSucc) + f (Fin.last n)

/-- Exact bilinear `2 × 2` matrix multiplication evaluated on `a b : Fin 4 → Int`. -/
def mm222Eval (a b : Fin 4 → Int) (k : Fin 4) : Int :=
  match k.val with
  | 0 => a ⟨0, by decide⟩ * b ⟨0, by decide⟩ + a ⟨1, by decide⟩ * b ⟨2, by decide⟩
  | 1 => a ⟨0, by decide⟩ * b ⟨1, by decide⟩ + a ⟨1, by decide⟩ * b ⟨3, by decide⟩
  | 2 => a ⟨2, by decide⟩ * b ⟨0, by decide⟩ + a ⟨3, by decide⟩ * b ⟨2, by decide⟩
  | _ => a ⟨2, by decide⟩ * b ⟨1, by decide⟩ + a ⟨3, by decide⟩ * b ⟨3, by decide⟩

/-- A certified bilinear rank-`R` decomposition of `mm222` over `ℤ`. -/
structure MatMul22RankCert (R : Nat) where
  U : Fin R → Fin 4 → Int
  V : Fin R → Fin 4 → Int
  W : Fin R → Fin 4 → Int
  tensor_ok : ∀ (i j k : Fin 4),
    sumIntFin R (fun r => U r i * V r j * W r k) = mm222Coeff i j k

/-- Bilinear evaluation of a rank-`R` decomposition on arbitrary integer matrices `a, b`. -/
def MatMul22RankCert.eval {R : Nat} (cert : MatMul22RankCert R)
    (a b : Fin 4 → Int) (k : Fin 4) : Int :=
  sumIntFin R (fun r =>
    (sumIntFin 4 (fun i => cert.U r i * a i)) *
    (sumIntFin 4 (fun j => cert.V r j * b j)) *
    cert.W r k)

private theorem sumIntFin_add : ∀ {n : Nat} (f g : Fin n → Int),
    sumIntFin n (fun i => f i + g i) = sumIntFin n f + sumIntFin n g
  | 0, _, _ => rfl
  | n + 1, f, g => by
    simp only [sumIntFin]
    rw [sumIntFin_add (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

private theorem sumIntFin_mul_right : ∀ {n : Nat} (f : Fin n → Int) (c : Int),
    sumIntFin n (fun i => f i * c) = sumIntFin n f * c
  | 0, _, c => by simp only [sumIntFin, Int.zero_mul]
  | n + 1, f, c => by
    simp only [sumIntFin]
    rw [sumIntFin_mul_right (fun i => f i.castSucc) c, Int.add_mul]

private theorem sumIntFin_mul_left : ∀ {n : Nat} (c : Int) (f : Fin n → Int),
    sumIntFin n (fun i => c * f i) = c * sumIntFin n f
  | 0, c, _ => by simp only [sumIntFin, Int.mul_zero]
  | n + 1, c, f => by
    simp only [sumIntFin]
    rw [sumIntFin_mul_left c (fun i => f i.castSucc), Int.mul_add]

private theorem sumIntFin_zero_fn : ∀ {n : Nat} (f : Fin n → Int),
    (∀ i, f i = 0) → sumIntFin n f = 0
  | 0, _, _ => rfl
  | n + 1, f, h => by
    simp only [sumIntFin, h (Fin.last n), Int.add_zero]
    exact sumIntFin_zero_fn (fun i => f i.castSucc) (fun i => h i.castSucc)

private theorem sumIntFin_four (f : Fin 4 → Int) :
    sumIntFin 4 f = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ := by
  simp only [sumIntFin, Int.zero_add]
  rfl

private theorem sumIntFin_comm : ∀ {m n : Nat} (f : Fin m → Fin n → Int),
    sumIntFin m (fun i => sumIntFin n (fun j => f i j)) =
    sumIntFin n (fun j => sumIntFin m (fun i => f i j))
  | 0, _, _ => (sumIntFin_zero_fn (fun _ => (0 : Int)) (fun _ => rfl)).symm
  | m + 1, n, f => by
    simp only [sumIntFin]
    rw [sumIntFin_comm (fun (i : Fin m) (j : Fin n) => f i.castSucc j), ← sumIntFin_add]

private theorem sumIntFin_congr : ∀ {n : Nat} {f g : Fin n → Int},
    (∀ i, f i = g i) → sumIntFin n f = sumIntFin n g
  | 0, _, _, _ => rfl
  | n + 1, _, _, h => by
    simp only [sumIntFin]
    rw [sumIntFin_congr (fun i => h i.castSucc), h (Fin.last n)]

/-- Any certified `MatMul22RankCert R` computes `mm222` identically on ALL integer matrices. -/
theorem MatMul22RankCert.eval_eq_mm222 {R : Nat} (cert : MatMul22RankCert R)
    (a b : Fin 4 → Int) (k : Fin 4) :
    cert.eval a b k = mm222Eval a b k := by
  unfold MatMul22RankCert.eval
  -- Expand each summand over `i, j : Fin 4`
  have hexp : ∀ r : Fin R,
      (sumIntFin 4 (fun i => cert.U r i * a i)) *
      (sumIntFin 4 (fun j => cert.V r j * b j)) * cert.W r k =
      sumIntFin 4 (fun i => sumIntFin 4 (fun j =>
        (cert.U r i * cert.V r j * cert.W r k) * (a i * b j))) := by
    intro r
    rw [← sumIntFin_mul_right (fun i => cert.U r i * a i)]
    rw [← sumIntFin_mul_right (fun i => (cert.U r i * a i) * sumIntFin 4 (fun j => cert.V r j * b j))]
    apply sumIntFin_congr
    intro i
    rw [← sumIntFin_mul_left (cert.U r i * a i) (fun j => cert.V r j * b j)]
    rw [← sumIntFin_mul_right (fun j => (cert.U r i * a i) * (cert.V r j * b j)) (cert.W r k)]
    apply sumIntFin_congr
    intro j
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  rw [sumIntFin_congr hexp]
  rw [sumIntFin_comm]
  have hswap : sumIntFin 4 (fun i => sumIntFin R (fun r =>
        sumIntFin 4 (fun j => (cert.U r i * cert.V r j * cert.W r k) * (a i * b j)))) =
      sumIntFin 4 (fun i => sumIntFin 4 (fun j => mm222Coeff i j k * (a i * b j))) := by
    apply sumIntFin_congr
    intro i
    rw [sumIntFin_comm]
    apply sumIntFin_congr
    intro j
    rw [sumIntFin_mul_right (fun r => cert.U r i * cert.V r j * cert.W r k) (a i * b j)]
    rw [cert.tensor_ok i j k]
  rw [hswap]
  simp only [sumIntFin_four]
  match k with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
    simp only [mm222Coeff, mm222Eval, Int.zero_mul, Int.one_mul, Int.zero_add, Int.add_zero]

/-- Strassen's 7-multiplication factors `(U, V, W)` for `2 × 2` matrix multiplication. -/
def strassenU (r : Fin 7) (i : Fin 4) : Int :=
  match r.val, i.val with
  | 0, 0 => 1  | 0, 3 => 1
  | 1, 2 => 1  | 1, 3 => 1
  | 2, 0 => 1
  | 3, 3 => 1
  | 4, 0 => 1  | 4, 1 => 1
  | 5, 0 => -1 | 5, 2 => 1
  | 6, 1 => 1  | 6, 3 => -1
  | _, _ => 0

def strassenV (r : Fin 7) (j : Fin 4) : Int :=
  match r.val, j.val with
  | 0, 0 => 1  | 0, 3 => 1
  | 1, 0 => 1
  | 2, 1 => 1  | 2, 3 => -1
  | 3, 0 => -1 | 3, 2 => 1
  | 4, 3 => 1
  | 5, 0 => 1  | 5, 1 => 1
  | 6, 2 => 1  | 6, 3 => 1
  | _, _ => 0

def strassenW (r : Fin 7) (k : Fin 4) : Int :=
  match r.val, k.val with
  | 0, 0 => 1  | 0, 3 => 1
  | 1, 2 => 1  | 1, 3 => -1
  | 2, 1 => 1  | 2, 3 => 1
  | 3, 0 => 1  | 3, 2 => 1
  | 4, 0 => -1 | 4, 1 => 1
  | 5, 3 => 1
  | 6, 0 => 1
  | _, _ => 0

/-- Certified rank-7 Strassen bilinear decomposition of `mm222` (kernel-checked on all 64 tensor entries). -/
def strassenCert : MatMul22RankCert 7 where
  U := strassenU
  V := strassenV
  W := strassenW
  tensor_ok := by decide

/-- Naive 8-multiplication factors `(U, V, W)` for `2 × 2` matrix multiplication. -/
def naiveU (r : Fin 8) (i : Fin 4) : Int :=
  match r.val, i.val with
  | 0, 0 => 1 | 1, 1 => 1 | 2, 0 => 1 | 3, 1 => 1
  | 4, 2 => 1 | 5, 3 => 1 | 6, 2 => 1 | 7, 3 => 1
  | _, _ => 0

def naiveV (r : Fin 8) (j : Fin 4) : Int :=
  match r.val, j.val with
  | 0, 0 => 1 | 1, 2 => 1 | 2, 1 => 1 | 3, 3 => 1
  | 4, 0 => 1 | 5, 2 => 1 | 6, 1 => 1 | 7, 3 => 1
  | _, _ => 0

def naiveW (r : Fin 8) (k : Fin 4) : Int :=
  match r.val, k.val with
  | 0, 0 => 1 | 1, 0 => 1 | 2, 1 => 1 | 3, 1 => 1
  | 4, 2 => 1 | 5, 2 => 1 | 6, 3 => 1 | 7, 3 => 1
  | _, _ => 0

/-- Certified rank-8 naive bilinear decomposition of `mm222`. -/
def naiveCert : MatMul22RankCert 8 where
  U := naiveU
  V := naiveV
  W := naiveW
  tensor_ok := by decide

/-- Strassen and naive profiles for `mm222`. -/
def mm222Profile : TensorProfile := ⟨4, 4, 4, 7⟩
def mm222NaiveProfile : TensorProfile := ⟨4, 4, 4, 8⟩

/-- Exact spectral upper bound: every rational spectral point satisfies `φ(mm222) ≤ 7`. -/
theorem mm222_spectral_le_seven (φ : RatSpectralPoint TensorProfile.semiring) :
    RatQ.le (φ.eval mm222Profile) (RatQ.ofNat 7) := by
  have hle : TensorProfile.semiring.le mm222Profile (TensorProfile.semiring.smul 7 TensorProfile.one) := by
    rw [TensorProfile.semiring_smul_eq]
    exact ⟨by decide, by decide, by decide, by decide⟩
  have hmono := φ.monotone hle
  have hsmul : RatQ.eqv (φ.eval (TensorProfile.semiring.smul 7 TensorProfile.one)) (RatQ.ofNat 7) :=
    RatQ.eqv_trans (φ.map_smul TensorProfile.one 7)
      (RatQ.eqv_trans (RatQ.mul_congr (RatQ.eqv_refl _) φ.map_one) (RatQ.mul_one _))
  exact RatQ.le_of_eqv_right hsmul hmono

/-- All-powers strict Strassen amplification: `7^k < 8^k` for every `k ≥ 1`. -/
theorem pow_seven_lt_pow_eight : ∀ k : Nat, 1 ≤ k → 7 ^ k < 8 ^ k
  | 0, hk => absurd hk (by omega)
  | 1, _ => by decide
  | k + 2, _ => by
    have ih := pow_seven_lt_pow_eight (k + 1) (Nat.succ_le_succ (Nat.zero_le _))
    calc 7 ^ (k + 2) = 7 ^ (k + 1) * 7 := Nat.pow_succ 7 (k + 1)
      _ < 8 ^ (k + 1) * 7 := Nat.mul_lt_mul_of_pos_right ih (by decide)
      _ ≤ 8 ^ (k + 1) * 8 := Nat.mul_le_mul_left (8 ^ (k + 1)) (by decide)
      _ = 8 ^ (k + 2) := (Nat.pow_succ 8 (k + 1)).symm

theorem mm222_pow_rank_lt_naive (k : Nat) (hk : 1 ≤ k) :
    (TensorProfile.pow mm222Profile k).rankBound <
    (TensorProfile.pow mm222NaiveProfile k).rankBound := by
  have h1 := TensorProfile.coordVec_pow mm222Profile k ⟨3, by decide⟩
  have h2 := TensorProfile.coordVec_pow mm222NaiveProfile k ⟨3, by decide⟩
  change (TensorProfile.pow mm222Profile k).rankBound = 7 ^ k at h1
  change (TensorProfile.pow mm222NaiveProfile k).rankBound = 8 ^ k at h2
  rw [h1, h2]
  exact pow_seven_lt_pow_eight k hk

/-- Concrete exact Kronecker power separations: `7^3 = 343 < 512 = 8^3`,
`7^4 = 2401 < 4096 = 8^4`, `7^5 = 16807 < 32768 = 8^5`. -/
theorem mm222_pow3_exact :
    (TensorProfile.pow mm222Profile 3).rankBound = 343 ∧
    (TensorProfile.pow mm222NaiveProfile 3).rankBound = 512 ∧
    343 < 512 := ⟨rfl, rfl, by decide⟩

theorem mm222_pow4_exact :
    (TensorProfile.pow mm222Profile 4).rankBound = 2401 ∧
    (TensorProfile.pow mm222NaiveProfile 4).rankBound = 4096 ∧
    2401 < 4096 := ⟨rfl, rfl, by decide⟩

theorem mm222_pow5_exact :
    (TensorProfile.pow mm222Profile 5).rankBound = 16807 ∧
    (TensorProfile.pow mm222NaiveProfile 5).rankBound = 32768 ∧
    16807 < 32768 := ⟨rfl, rfl, by decide⟩

/-- Strict separation of `mm222Profile` and `mm222NaiveProfile` in `TensorProfile`. -/
theorem mm222_strict_profile_separation :
    TensorProfile.le mm222Profile mm222NaiveProfile ∧
    ¬ TensorProfile.le mm222NaiveProfile mm222Profile := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩, ?_⟩
  intro h
  have hr : 8 ≤ 7 := h.2.2.2
  omega

/-! ### Part 2: `SumOrGap` Exact Boolean Kronecker Additivity & `TensorProfile` Braid -/

abbrev BoolMat (m n : Nat) := Fin m → Fin n → Bool
abbrev BoolRect (m n : Nat) := (Fin m → Bool) × (Fin n → Bool)

def b2n : Bool → Nat
  | true => 1
  | false => 0

def natEqb (a b : Nat) : Bool := if a = b then true else false

theorem natEqb_self (a : Nat) : natEqb a a = true := by
  unfold natEqb; simp

theorem natEqb_false_of_ne {a b : Nat} (h : a ≠ b) : natEqb a b = false := by
  unfold natEqb; simp [h]

def idBoolMat (N : Nat) : BoolMat N N := fun i j => natEqb i.val j.val

def pairIdx {a b : Nat} (i : Fin a) (j : Fin b) : Fin (a * b) :=
  ⟨i.val * b + j.val, by
    have hi : i.val + 1 ≤ a := Nat.succ_le_of_lt i.isLt
    have hmul : (i.val + 1) * b ≤ a * b := Nat.mul_le_mul_right b hi
    have hb : i.val * b + j.val < (i.val + 1) * b := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_lt_add_left j.isLt _
    exact Nat.lt_of_lt_of_le hb hmul⟩

def fstIdx {a b : Nat} (i : Fin (a * b)) : Fin a :=
  ⟨i.val / b, by
    if hb : b = 0 then
      subst hb; exact Fin.elim0 i
    else
      exact (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hb)).mpr i.isLt⟩

def sndIdx {a b : Nat} (i : Fin (a * b)) : Fin b :=
  ⟨i.val % b, by
    if hb : b = 0 then
      subst hb; exact Fin.elim0 i
    else
      exact Nat.mod_lt _ (Nat.pos_of_ne_zero hb)⟩

theorem fstIdx_pairIdx {a b : Nat} (i : Fin a) (j : Fin b) : fstIdx (pairIdx i j) = i := by
  apply Fin.ext
  change (i.val * b + j.val) / b = i.val
  have hb : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
  rw [Nat.mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt j.isLt, Nat.add_zero]

theorem sndIdx_pairIdx {a b : Nat} (i : Fin a) (j : Fin b) : sndIdx (pairIdx i j) = j := by
  apply Fin.ext
  change (i.val * b + j.val) % b = j.val
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]

theorem pairIdx_fst_snd {a b : Nat} (x : Fin (a * b)) : pairIdx (fstIdx x) (sndIdx x) = x := by
  apply Fin.ext
  change x.val / b * b + x.val % b = x.val
  rw [Nat.mul_comm, Nat.div_add_mod]

def kronBool {m1 n1 m2 n2 : Nat} (A : BoolMat m1 n1) (B : BoolMat m2 n2) :
    BoolMat (m1 * m2) (n1 * n2) :=
  fun i j => A (fstIdx i) (fstIdx j) && B (sndIdx i) (sndIdx j)

def matWeight {m n : Nat} (M : BoolMat m n) : Nat :=
  sumNat m (fun i => sumNat n (fun j => b2n (M i j)))

def IsRectPartition {m n : Nat} (M : BoolMat m n) (k : Nat) (rs : Fin k → BoolRect m n) : Prop :=
  ∀ (i : Fin m) (j : Fin n),
    sumNat k (fun r => b2n ((rs r).1 i && (rs r).2 j)) = b2n (M i j)

def HasSumRankLe {m n : Nat} (M : BoolMat m n) (k : Nat) : Prop :=
  ∃ rs : Fin k → BoolRect m n, IsRectPartition M k rs

private theorem sumNat_congr : ∀ {k : Nat} {f g : Fin k → Nat},
    (∀ i, f i = g i) → sumNat k f = sumNat k g
  | 0, _, _, _ => rfl
  | k + 1, _, _, h => by
    simp only [sumNat]
    rw [sumNat_congr (fun i => h i.castSucc), h (Fin.last k)]

private theorem sumNat_zero_fn : ∀ {k : Nat} {f : Fin k → Nat},
    (∀ i, f i = 0) → sumNat k f = 0
  | 0, _, _ => rfl
  | k + 1, _, h => by
    simp only [sumNat]
    rw [sumNat_zero_fn (fun i => h i.castSucc), h (Fin.last k)]

private theorem sumNat_add : ∀ {k : Nat} (f g : Fin k → Nat),
    sumNat k (fun i => f i + g i) = sumNat k f + sumNat k g
  | 0, _, _ => rfl
  | k + 1, f, g => by
    simp only [sumNat]
    rw [sumNat_add (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

private theorem sumNat_le : ∀ {k : Nat} {f g : Fin k → Nat},
    (∀ i, f i ≤ g i) → sumNat k f ≤ sumNat k g
  | 0, _, _, _ => Nat.le_refl 0
  | k + 1, _, _, h =>
    Nat.add_le_add (sumNat_le (fun i => h i.castSucc)) (h (Fin.last k))

private theorem sumNat_const : ∀ (k c : Nat), sumNat k (fun _ => c) = k * c
  | 0, c => by simp only [sumNat, Nat.zero_mul]
  | k + 1, c => by
    simp only [sumNat, sumNat_const k c, Nat.succ_mul]

private theorem sumNat_comm : ∀ {m n : Nat} (f : Fin m → Fin n → Nat),
    sumNat m (fun i => sumNat n (fun j => f i j)) =
    sumNat n (fun j => sumNat m (fun i => f i j))
  | 0, n, _ => (sumNat_zero_fn (fun _ => rfl)).symm
  | m + 1, n, f => by
    simp only [sumNat]
    rw [sumNat_comm (fun (i : Fin m) (j : Fin n) => f i.castSucc j), ← sumNat_add]

private theorem sumNat_ite_eq : ∀ {k : Nat} (i0 : Fin k) (f : Fin k → Nat),
    sumNat k (fun i => if i = i0 then f i else 0) = f i0
  | 0, i0, _ => Fin.elim0 i0
  | k + 1, i0, f => by
    cases i0 using Fin.lastCases with
    | last =>
      simp only [sumNat, ite_true]
      have h0 : sumNat k (fun i : Fin k => if i.castSucc = Fin.last k then f i.castSucc else 0) = 0 := by
        apply sumNat_zero_fn
        intro i
        have hne : i.castSucc ≠ Fin.last k := Fin.ne_of_lt (Fin.castSucc_lt_last i)
        simp only [hne, ite_false]
      rw [h0, Nat.zero_add]
    | cast j0 =>
      have hne : Fin.last k ≠ j0.castSucc := (Fin.ne_of_lt (Fin.castSucc_lt_last j0)).symm
      simp only [sumNat, hne, ite_false, Nat.add_zero]
      have hcongr : sumNat k (fun i : Fin k => if i.castSucc = j0.castSucc then f i.castSucc else 0) =
          sumNat k (fun i : Fin k => if i = j0 then f i.castSucc else 0) := by
        apply sumNat_congr
        intro i
        if hi : i = j0 then
          subst hi; simp
        else
          have hic : i.castSucc ≠ j0.castSucc := fun heq => hi (Fin.castSucc_inj.mp heq)
          simp [hi, hic]
      rw [hcongr, sumNat_ite_eq j0]

private theorem sumNat_pos_of_mem : ∀ {k : Nat} (f : Fin k → Nat) (i : Fin k),
    0 < f i → 0 < sumNat k f
  | 0, _, i, _ => Fin.elim0 i
  | k + 1, f, i, hi => by
    simp only [sumNat]
    cases i using Fin.lastCases with
    | last => omega
    | cast j =>
      have ih := sumNat_pos_of_mem (fun x => f x.castSucc) j hi
      omega

private theorem sumNat_add_split : ∀ {p q : Nat} (g : Fin (p + q) → Nat),
    sumNat (p + q) g =
    sumNat p (fun i => g ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right p q)⟩) +
    sumNat q (fun j => g ⟨p + j.val, Nat.add_lt_add_left j.isLt p⟩)
  | _, 0, _ => by simp only [sumNat, Nat.add_zero]; rfl
  | p, q + 1, g => by
    have h := sumNat_add_split (p := p) (q := q) (fun i => g i.castSucc)
    change sumNat (p + q) (fun i => g i.castSucc) + g (Fin.last (p + q)) =
      sumNat p (fun i => g ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right p (q + 1))⟩) +
      (sumNat q (fun j => g ⟨p + j.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt p) (Nat.le_succ _)⟩) +
       g ⟨p + q, Nat.add_lt_add_left (Nat.lt_succ_self q) p⟩)
    rw [h, Nat.add_assoc]
    rfl

private theorem sumNat_prod : ∀ {a b : Nat} (f : Fin (a * b) → Nat),
    sumNat (a * b) f = sumNat a (fun i => sumNat b (fun j => f (pairIdx i j)))
  | 0, b, f => by
    have hcast : ∀ {n1 n2 : Nat} (heq : n1 = n2) (g : Fin n1 → Nat),
        sumNat n1 g = sumNat n2 (fun x => g (Fin.cast heq.symm x)) := by
      intro n1 n2 heq g; subst heq; rfl
    rw [hcast (Nat.zero_mul b) f]
    rfl
  | a + 1, b, f => by
    have hmul : (a + 1) * b = a * b + b := Nat.succ_mul a b
    have hcast : ∀ {n1 n2 : Nat} (heq : n1 = n2) (g : Fin n1 → Nat),
        sumNat n1 g = sumNat n2 (fun x => g (Fin.cast heq.symm x)) := by
      intro n1 n2 heq g; subst heq; rfl
    rw [hcast hmul f, sumNat_add_split]
    have h1 := sumNat_prod (a := a) (b := b)
      (fun x => f (Fin.cast hmul.symm ⟨x.val, Nat.lt_of_lt_of_le x.isLt (Nat.le_add_right (a * b) b)⟩))
    rw [h1]
    simp only [sumNat]
    rfl

/-- Exact weight scaling under `I_N ⊗ B`: `matWeight (I_N ⊗ B) = N * matWeight B`. -/
theorem matWeight_kron_id {m n : Nat} (N : Nat) (B : BoolMat m n) :
    matWeight (kronBool (idBoolMat N) B) = N * matWeight B := by
  unfold matWeight
  rw [sumNat_prod]
  have hinner : ∀ p : Fin N,
      sumNat m (fun i => sumNat (N * n) (fun y => b2n (kronBool (idBoolMat N) B (pairIdx p i) y))) =
      matWeight B := by
    intro p
    unfold matWeight
    apply sumNat_congr
    intro i
    rw [sumNat_prod]
    have hq : sumNat N (fun q => sumNat n (fun j =>
        b2n (kronBool (idBoolMat N) B (pairIdx p i) (pairIdx q j)))) =
      sumNat N (fun q => if q = p then sumNat n (fun j => b2n (B i j)) else 0) := by
      apply sumNat_congr
      intro q
      if hqp : q = p then
        subst hqp
        simp only [ite_true]
        apply sumNat_congr
        intro j
        simp only [kronBool, idBoolMat, fstIdx_pairIdx, sndIdx_pairIdx, natEqb_self, Bool.true_and]
      else
        simp only [hqp, ite_false]
        apply sumNat_zero_fn
        intro j
        have hne : p.val ≠ q.val := fun hv => hqp (Fin.ext hv.symm)
        simp only [kronBool, idBoolMat, fstIdx_pairIdx, sndIdx_pairIdx, natEqb_false_of_ne hne,
          Bool.false_and, b2n]
    rw [hq, sumNat_ite_eq p]
  rw [sumNat_congr hinner, sumNat_const]
  rfl

/-- `SumOrGap` upper bound: `HasSumRankLe B r → HasSumRankLe (I_N ⊗ B) (N * r)`. -/
theorem rank_sum_id_kron_upper {m n N r : Nat} (B : BoolMat m n)
    (hB : HasSumRankLe B r) : HasSumRankLe (kronBool (idBoolMat N) B) (N * r) := by
  rcases hB with ⟨rs, hrs⟩
  refine ⟨fun idx =>
    (fun x => natEqb (fstIdx x).val (fstIdx idx).val && (rs (sndIdx idx)).1 (sndIdx x),
     fun y => natEqb (fstIdx y).val (fstIdx idx).val && (rs (sndIdx idx)).2 (sndIdx y)), ?_⟩
  intro x y
  rw [sumNat_prod]
  let px := fstIdx x
  let py := fstIdx y
  let ix := sndIdx x
  let iy := sndIdx y
  if hxy : px = py then
    have hq : sumNat N (fun q => sumNat r (fun s =>
        b2n ((natEqb px.val (fstIdx (pairIdx q s)).val && (rs (sndIdx (pairIdx q s))).1 ix) &&
             (natEqb py.val (fstIdx (pairIdx q s)).val && (rs (sndIdx (pairIdx q s))).2 iy)))) =
      sumNat N (fun q => if q = px then sumNat r (fun s => b2n ((rs s).1 ix && (rs s).2 iy)) else 0) := by
      apply sumNat_congr
      intro q
      if hqp : q = px then
        subst hqp
        simp only [ite_true]
        apply sumNat_congr
        intro s
        rw [fstIdx_pairIdx, sndIdx_pairIdx, hxy, natEqb_self, Bool.true_and, Bool.true_and]
      else
        simp only [hqp, ite_false]
        apply sumNat_zero_fn
        intro s
        have hne : px.val ≠ q.val := fun hv => hqp (Fin.ext hv.symm)
        rw [fstIdx_pairIdx, natEqb_false_of_ne hne]
        rfl
    rw [hq, sumNat_ite_eq px, hrs ix iy]
    simp only [kronBool, idBoolMat, px, py, ix, iy] at hxy ⊢
    rw [hxy, natEqb_self, Bool.true_and]
  else
    have h0 : sumNat N (fun q => sumNat r (fun s =>
        b2n ((natEqb px.val (fstIdx (pairIdx q s)).val && (rs (sndIdx (pairIdx q s))).1 ix) &&
             (natEqb py.val (fstIdx (pairIdx q s)).val && (rs (sndIdx (pairIdx q s))).2 iy)))) = 0 := by
      apply sumNat_zero_fn
      intro q
      apply sumNat_zero_fn
      intro s
      rw [fstIdx_pairIdx]
      if hqp : px.val = q.val then
        have hne : py.val ≠ q.val := fun hyq => hxy (Fin.ext (hqp.trans hyq.symm))
        rw [natEqb_false_of_ne hne]
        simp only [Bool.false_and, Bool.and_false, b2n]
      else
        rw [natEqb_false_of_ne hqp]
        simp only [Bool.false_and, b2n]
    rw [h0]
    have hne : px.val ≠ py.val := fun hv => hxy (Fin.ext hv)
    simp only [kronBool, idBoolMat, px, py, natEqb_false_of_ne hne, Bool.false_and, b2n]

/-- Constructive block-activity indicator for rectangle partitions of `I_N ⊗ B`. -/
private def hasTrue {n : Nat} (f : Fin n → Bool) : Bool :=
  decide (0 < sumNat n (fun i => b2n (f i)))

private theorem exists_true_of_sumNat_pos : ∀ {n : Nat} (f : Fin n → Bool),
    0 < sumNat n (fun i => b2n (f i)) → ∃ i : Fin n, f i = true
  | 0, _, hpos => by simp [sumNat] at hpos
  | k + 1, f, hpos => by
    simp only [sumNat] at hpos
    cases hl : f (Fin.last k) with
    | true => exact ⟨Fin.last k, hl⟩
    | false =>
      have hlt : 0 < sumNat k (fun i => b2n (f i.castSucc)) := by
        rw [hl] at hpos
        change 0 < sumNat k (fun i => b2n (f i.castSucc)) + 0 at hpos
        omega
      rcases exists_true_of_sumNat_pos (fun i => f i.castSucc) hlt with ⟨j, hj⟩
      exact ⟨j.castSucc, hj⟩

private theorem hasTrue_eq_true_iff {n : Nat} (f : Fin n → Bool) :
    hasTrue f = true ↔ ∃ i : Fin n, f i = true := by
  unfold hasTrue
  constructor
  · intro h
    exact exists_true_of_sumNat_pos f (of_decide_eq_true h)
  · rintro ⟨i, hi⟩
    apply decide_eq_true
    apply sumNat_pos_of_mem _ i
    simp [hi, b2n]

private def blockActive {m n N k : Nat} (rs : Fin k → BoolRect (N * m) (N * n))
    (b : Fin N) (s : Fin k) : Bool :=
  hasTrue (fun i : Fin m => (rs s).1 (pairIdx b i)) &&
  hasTrue (fun j : Fin n => (rs s).2 (pairIdx b j))

private theorem blockActive_pairwise {m n N k : Nat} (B : BoolMat m n)
    (rs : Fin k → BoolRect (N * m) (N * n))
    (hp : IsRectPartition (kronBool (idBoolMat N) B) k rs)
    (s : Fin k) (b1 b2 : Fin N) (hne : b1 ≠ b2)
    (ha1 : blockActive rs b1 s = true) (ha2 : blockActive rs b2 s = true) : False := by
  have hr1 : ∃ i : Fin m, (rs s).1 (pairIdx b1 i) = true :=
    (hasTrue_eq_true_iff _).mp (Bool.and_eq_true_iff.mp ha1).1
  have hc2 : ∃ j : Fin n, (rs s).2 (pairIdx b2 j) = true :=
    (hasTrue_eq_true_iff _).mp (Bool.and_eq_true_iff.mp ha2).2
  rcases hr1 with ⟨i1, hi1⟩
  rcases hc2 with ⟨j2, hj2⟩
  have hcell := hp (pairIdx b1 i1) (pairIdx b2 j2)
  have hvalne : b1.val ≠ b2.val := fun hv => hne (Fin.ext hv)
  have hm0 : b2n (kronBool (idBoolMat N) B (pairIdx b1 i1) (pairIdx b2 j2)) = 0 := by
    simp only [kronBool, idBoolMat, fstIdx_pairIdx, natEqb_false_of_ne hvalne, Bool.false_and, b2n]
  rw [hm0] at hcell
  have hpos : 0 < sumNat k (fun r => b2n ((rs r).1 (pairIdx b1 i1) && (rs r).2 (pairIdx b2 j2))) := by
    apply sumNat_pos_of_mem _ s
    simp [hi1, hj2, b2n]
  omega

private theorem sumNat_bool_le_one_of_pairwise : ∀ {N : Nat} (f : Fin N → Bool),
    (∀ x y : Fin N, x ≠ y → f x = true → f y = true → False) →
    sumNat N (fun i => b2n (f i)) ≤ 1
  | 0, _, _ => Nat.zero_le 1
  | N + 1, f, h => by
    simp only [sumNat]
    cases hl : f (Fin.last N) with
    | false =>
      have ih := sumNat_bool_le_one_of_pairwise (fun i : Fin N => f i.castSucc)
        (fun x y hxy => h x.castSucc y.castSucc (fun heq => hxy (Fin.castSucc_inj.mp heq)))
      change sumNat N (fun i => b2n (f i.castSucc)) + 0 ≤ 1
      omega
    | true =>
      have hz : sumNat N (fun i : Fin N => b2n (f i.castSucc)) = 0 := by
        apply sumNat_zero_fn
        intro i
        cases hi : f i.castSucc with
        | false => rfl
        | true =>
          exact False.elim (h i.castSucc (Fin.last N) (Fin.ne_of_lt (Fin.castSucc_lt_last i)) hi hl)
      rw [hz]
      exact Nat.le_refl 1

private theorem exists_lt_of_sum_lt : ∀ {N r : Nat} (g : Fin N → Nat),
    sumNat N g < N * r → ∃ b : Fin N, g b < r
  | 0, r, _, h => by simp only [Nat.zero_mul] at h; omega
  | N + 1, r, g, h => by
    simp only [sumNat, Nat.succ_mul] at h
    if hl : g (Fin.last N) < r then
      exact ⟨Fin.last N, hl⟩
    else
      have hrest : sumNat N (fun i => g i.castSucc) < N * r := by omega
      rcases exists_lt_of_sum_lt (fun i => g i.castSucc) hrest with ⟨b, hb⟩
      exact ⟨b.castSucc, hb⟩

private theorem compact_rects {m n : Nat} : ∀ {k : Nat} (rs : Fin k → BoolRect m n) (keep : Fin k → Bool),
    ∃ c : Nat, ∃ cs : Fin c → BoolRect m n,
      c = sumNat k (fun s => b2n (keep s)) ∧
      ∀ (i : Fin m) (j : Fin n),
        sumNat c (fun r => b2n ((cs r).1 i && (cs r).2 j)) =
        sumNat k (fun s => b2n ((rs s).1 i && (rs s).2 j && keep s))
  | 0, _, _ => ⟨0, Fin.elim0, rfl, fun _ _ => rfl⟩
  | k + 1, rs, keep => by
    rcases compact_rects (fun s : Fin k => rs s.castSucc) (fun s : Fin k => keep s.castSucc) with
      ⟨ct, cst, hcount, hcell⟩
    cases hl : keep (Fin.last k) with
    | false =>
      refine ⟨ct, cst, ?_, ?_⟩
      · simp only [sumNat, hl, b2n, Nat.add_zero]; exact hcount
      · intro i j
        simp only [sumNat, hl, Bool.and_false, b2n, Nat.add_zero]
        exact hcell i j
    | true =>
      refine ⟨ct + 1, RatQ.finSnoc cst (rs (Fin.last k)), ?_, ?_⟩
      · simp only [sumNat, hl, b2n, hcount]
      · intro i j
        simp only [sumNat, RatQ.finSnoc_last, RatQ.finSnoc_castSucc, hl, Bool.and_true]
        rw [hcell i j]

/-- `SumOrGap` lower bound (`0` `Classical.choice`, pure `Init`):
if `B` has no Boolean rectangle partition of size `< r`, then `I_N ⊗ B` has no partition of size `< N * r`. -/
theorem rank_sum_id_kron_lower {m n N r : Nat} (B : BoolMat m n)
    (hB : ∀ k < r, ¬ HasSumRankLe B k) :
    ∀ k < N * r, ¬ HasSumRankLe (kronBool (idBoolMat N) B) k := by
  intro k hk hpart
  rcases hpart with ⟨rs, hp⟩
  have hone : ∀ s : Fin k, sumNat N (fun b => b2n (blockActive rs b s)) ≤ 1 := by
    intro s
    exact sumNat_bool_le_one_of_pairwise (fun b => blockActive rs b s)
      (blockActive_pairwise B rs hp s)
  have hsum_le : sumNat N (fun b => sumNat k (fun s => b2n (blockActive rs b s))) ≤ k := by
    rw [sumNat_comm]
    have hle := sumNat_le hone
    rw [sumNat_const, Nat.mul_one] at hle
    exact hle
  rcases exists_lt_of_sum_lt (fun b => sumNat k (fun s => b2n (blockActive rs b s)))
      (Nat.lt_of_le_of_lt hsum_le hk) with ⟨b, hb_lt⟩
  let restricted : Fin k → BoolRect m n :=
    fun s => (fun i => (rs s).1 (pairIdx b i), fun j => (rs s).2 (pairIdx b j))
  rcases compact_rects restricted (fun s => blockActive rs b s) with ⟨c, cs, hcount, hcells⟩
  have hpB : IsRectPartition B c cs := by
    intro i j
    rw [hcells i j]
    have hcell := hp (pairIdx b i) (pairIdx b j)
    have hm : b2n (kronBool (idBoolMat N) B (pairIdx b i) (pairIdx b j)) = b2n (B i j) := by
      simp only [kronBool, idBoolMat, fstIdx_pairIdx, sndIdx_pairIdx, natEqb_self, Bool.true_and]
    rw [hm] at hcell
    rw [← hcell]
    apply sumNat_congr
    intro s
    cases ha : blockActive rs b s with
    | true => simp [restricted]
    | false =>
      have hfalse : ((rs s).1 (pairIdx b i) && (rs s).2 (pairIdx b j)) = false := by
        cases h1 : (rs s).1 (pairIdx b i) with
        | false => rfl
        | true =>
          cases h2 : (rs s).2 (pairIdx b j) with
          | false => rfl
          | true =>
            have ht1 : hasTrue (fun x : Fin m => (rs s).1 (pairIdx b x)) = true :=
              (hasTrue_eq_true_iff _).mpr ⟨i, h1⟩
            have ht2 : hasTrue (fun y : Fin n => (rs s).2 (pairIdx b y)) = true :=
              (hasTrue_eq_true_iff _).mpr ⟨j, h2⟩
            have ha' : blockActive rs b s = true := by
              unfold blockActive; rw [ht1, ht2]; rfl
            rw [ha'] at ha; cases ha
      simp only [restricted, hfalse, Bool.false_and]
  exact hB c (hcount ▸ hb_lt) ⟨cs, hpB⟩

/-- Concrete `SumOrGap` matrix: `3 × 3` off-diagonal matrix `J_3 - I_3` (weight `6`, exact sum-rank `3`). -/
def derange3 : BoolMat 3 3 := fun i j => !(natEqb i.val j.val)

theorem derange3_weight : matWeight derange3 = 6 := by decide

theorem derange3_rank_upper : HasSumRankLe derange3 3 := by
  refine ⟨fun r => (fun i => natEqb i.val r.val, fun j => !(natEqb j.val r.val)), ?_⟩
  unfold IsRectPartition
  decide

private theorem sumNat_three (f : Fin 3 → Nat) :
    sumNat 3 f = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ := by
  simp only [sumNat, Nat.zero_add]
  rfl

private theorem derange3_bool_area_le_two :
    ∀ (r0 r1 r2 c0 c1 c2 : Bool),
      (r0 && c0) = false → (r1 && c1) = false → (r2 && c2) = false →
      (b2n (r0 && c0) + b2n (r0 && c1) + b2n (r0 && c2)) +
      (b2n (r1 && c0) + b2n (r1 && c1) + b2n (r1 && c2)) +
      (b2n (r2 && c0) + b2n (r2 && c1) + b2n (r2 && c2)) ≤ 2 := by
  decide

private theorem derange3_rect_area_le_two (R : BoolRect 3 3)
    (hdiag : ∀ i : Fin 3, (R.1 i && R.2 i) = false) :
    sumNat 3 (fun i => sumNat 3 (fun j => b2n (R.1 i && R.2 j))) ≤ 2 := by
  simp only [sumNat_three]
  exact derange3_bool_area_le_two
    (R.1 ⟨0, by decide⟩) (R.1 ⟨1, by decide⟩) (R.1 ⟨2, by decide⟩)
    (R.2 ⟨0, by decide⟩) (R.2 ⟨1, by decide⟩) (R.2 ⟨2, by decide⟩)
    (hdiag ⟨0, by decide⟩) (hdiag ⟨1, by decide⟩) (hdiag ⟨2, by decide⟩)

theorem derange3_rank_lower : ∀ k < 3, ¬ HasSumRankLe derange3 k := by
  intro k hk hpart
  rcases hpart with ⟨rs, hp⟩
  have htot : sumNat k (fun r => sumNat 3 (fun i => sumNat 3 (fun j => b2n ((rs r).1 i && (rs r).2 j)))) = 6 := by
    have hswap1 : sumNat k (fun r => sumNat 3 (fun i => sumNat 3 (fun j => b2n ((rs r).1 i && (rs r).2 j)))) =
        sumNat 3 (fun i => sumNat 3 (fun j => sumNat k (fun r => b2n ((rs r).1 i && (rs r).2 j)))) := by
      rw [sumNat_comm]
      apply sumNat_congr
      intro i
      rw [sumNat_comm]
    rw [hswap1]
    have hmatch : sumNat 3 (fun i => sumNat 3 (fun j => sumNat k (fun r => b2n ((rs r).1 i && (rs r).2 j)))) =
        matWeight derange3 := by
      unfold matWeight
      apply sumNat_congr; intro i; apply sumNat_congr; intro j; exact hp i j
    rw [hmatch, derange3_weight]
  have hbound : sumNat k (fun r => sumNat 3 (fun i => sumNat 3 (fun j => b2n ((rs r).1 i && (rs r).2 j)))) ≤ k * 2 := by
    rw [← sumNat_const k 2]
    apply sumNat_le
    intro r
    apply derange3_rect_area_le_two (rs r)
    intro i
    have hcell := hp i i
    have h0 : b2n (derange3 i i) = 0 := by simp [derange3, natEqb_self, b2n]
    rw [h0] at hcell
    cases hv : ((rs r).1 i && (rs r).2 i) with
    | false => rfl
    | true =>
      have hpos : 0 < sumNat k (fun s => b2n ((rs s).1 i && (rs s).2 i)) := by
        apply sumNat_pos_of_mem _ r; simp [hv, b2n]
      omega
  omega

/-- Exact `SumOrGap` profile of `I_N ⊗ (J_3 - I_3)`: strictly additive scaling `N · ⟨3, 3, 6, 3⟩`
for every `N : Nat`, contrasting directly with `mm222^{⊗ k}` subcubic amplification `7^k < 8^k`. -/
def sumOrGapProfile (m n w r : Nat) : TensorProfile := ⟨m, n, w, r⟩

theorem sumOrGap_kron_id_derange3_exact (N : Nat) :
    HasSumRankLe (kronBool (idBoolMat N) derange3) (N * 3) ∧
    (∀ k < N * 3, ¬ HasSumRankLe (kronBool (idBoolMat N) derange3) k) ∧
    matWeight (kronBool (idBoolMat N) derange3) = N * 6 ∧
    sumOrGapProfile (N * 3) (N * 3) (matWeight (kronBool (idBoolMat N) derange3)) (N * 3) =
      TensorProfile.smul N (sumOrGapProfile 3 3 6 3) := by
  refine ⟨rank_sum_id_kron_upper derange3 derange3_rank_upper,
          rank_sum_id_kron_lower derange3 derange3_rank_lower,
          ?_, ?_⟩
  · rw [matWeight_kron_id N derange3, derange3_weight]
  · rw [matWeight_kron_id N derange3, derange3_weight]
    rfl

theorem sumOrGap_kron_id_spectral_linear (N : Nat)
    (φ : RatSpectralPoint TensorProfile.semiring) :
    RatQ.eqv
      (φ.eval (sumOrGapProfile (N * 3) (N * 3) (matWeight (kronBool (idBoolMat N) derange3)) (N * 3)))
      (RatQ.mul (RatQ.ofNat N) (φ.eval (sumOrGapProfile 3 3 6 3))) := by
  have heq := (sumOrGap_kron_id_derange3_exact N).2.2.2
  rw [heq, ← TensorProfile.semiring_smul_eq]
  exact φ.map_smul (sumOrGapProfile 3 3 6 3) N

/-! ### Part 3: Five Formal Sharpness / Obstruction Counterexamples -/

/-- **Obstruction 1 (Catalyst Necessity on `ℕ[ℤ/2ℤ]`):**
`x = ⟨0, 2⟩` and `y = ⟨3, 0⟩` satisfy `φ(x) = 2 < 3 = φ(y)` for every spectral point and
catalytic domination `x^n * ⟨1,1⟩ ≤ y^n * ⟨1,1⟩` for all `n`, yet direct order `x^(2k+1) ≤ y^(2k+1)`
fails at EVERY odd power `2k + 1`. -/
private theorem z2_pow_x_odd : ∀ k : Nat,
    (Z2Semiring.semiring.pow ⟨0, 2⟩ (2 * k + 1)).odd = 2 ^ (2 * k + 1) ∧
    (Z2Semiring.semiring.pow ⟨0, 2⟩ (2 * k + 1)).even = 0
  | 0 => ⟨rfl, rfl⟩
  | k + 1 => by
    have ih := z2_pow_x_odd k
    have hstep : Z2Semiring.semiring.pow ⟨0, 2⟩ (2 * (k + 1) + 1) =
        Z2Semiring.mul (Z2Semiring.mul (Z2Semiring.semiring.pow ⟨0, 2⟩ (2 * k + 1)) ⟨0, 2⟩) ⟨0, 2⟩ := rfl
    rw [hstep]
    cases hp : Z2Semiring.semiring.pow ⟨0, 2⟩ (2 * k + 1) with
    | mk e o =>
      rw [hp] at ih
      rcases ih with ⟨ho, he⟩
      subst he; subst ho
      constructor
      · simp only [Z2Semiring.mul, Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero]
        calc 2 ^ (2 * k + 1) * 2 * 2
            = 2 ^ ((2 * k + 1) + 1) * 2 := by rw [← Nat.pow_succ]
          _ = 2 ^ ((2 * k + 1) + 2) := by rw [← Nat.pow_succ]
          _ = 2 ^ (2 * (k + 1) + 1) := congrArg (2 ^ ·) (by omega)
      · simp only [Z2Semiring.mul, Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero]

private theorem z2_pow_y_odd_eq_zero : ∀ n : Nat,
    (Z2Semiring.semiring.pow ⟨3, 0⟩ n).odd = 0
  | 0 => rfl
  | n + 1 => by
    change (Z2Semiring.mul (Z2Semiring.semiring.pow ⟨3, 0⟩ n) ⟨3, 0⟩).odd = 0
    simp only [Z2Semiring.mul, z2_pow_y_odd_eq_zero n, Nat.mul_zero, Nat.zero_mul, Nat.add_zero]

theorem z2_parity_obstruction :
    (∀ φ : RatSpectralPoint Z2Semiring.semiring, RatQ.le (φ.eval ⟨0, 2⟩) (φ.eval ⟨3, 0⟩)) ∧
    (∀ n : Nat, Z2Semiring.semiring.le
      (Z2Semiring.semiring.mul (Z2Semiring.semiring.pow ⟨0, 2⟩ n) Z2Semiring.catalyst)
      (Z2Semiring.semiring.mul (Z2Semiring.semiring.pow ⟨3, 0⟩ n) Z2Semiring.catalyst)) ∧
    (∀ k : Nat, ¬ Z2Semiring.semiring.le
      (Z2Semiring.semiring.pow ⟨0, 2⟩ (2 * k + 1))
      (Z2Semiring.semiring.pow ⟨3, 0⟩ (2 * k + 1))) := by
  have hspec : ∀ φ : RatSpectralPoint Z2Semiring.semiring,
      RatQ.le (φ.eval ⟨0, 2⟩) (φ.eval ⟨3, 0⟩) := by
    intro φ
    have h23 : RatQ.le (Z2Semiring.augSpectralPoint.eval ⟨0, 2⟩)
                       (Z2Semiring.augSpectralPoint.eval ⟨3, 0⟩) := by decide
    exact RatQ.le_of_eqv_right (RatQ.eqv_symm (Z2Semiring.spectral_classification φ ⟨3, 0⟩))
      (RatQ.le_of_eqv_left (RatQ.eqv_symm (Z2Semiring.spectral_classification φ ⟨0, 2⟩)) h23)
  refine ⟨hspec, (Z2Semiring.catalytic_positivstellensatz_converse ⟨0, 2⟩ ⟨3, 0⟩).mp hspec, ?_⟩
  intro k hle
  have hodd : (Z2Semiring.semiring.pow ⟨0, 2⟩ (2 * k + 1)).odd ≤
              (Z2Semiring.semiring.pow ⟨3, 0⟩ (2 * k + 1)).odd := hle.2
  rw [(z2_pow_x_odd k).1, z2_pow_y_odd_eq_zero] at hodd
  have hpos : 0 < 2 ^ (2 * k + 1) := Nat.pow_pos (by decide : 0 < 2)
  omega

/-- **Obstruction 2 (Strict Spectral Positivity of Catalyst Necessity):**
`z = ⟨1, 1, 1, 0⟩` collapses the rank coordinate so `mm222Naive^n * z ≤ mm222^n * z` holds
for ALL `n : Nat`, even though `rankBoundPoint(mm222Naive) = 8 > 7 = rankBoundPoint(mm222)`. -/
theorem zero_catalyst_collapse :
    (∀ n : Nat, TensorProfile.le
      (TensorProfile.mul (TensorProfile.pow mm222NaiveProfile n) ⟨1, 1, 1, 0⟩)
      (TensorProfile.mul (TensorProfile.pow mm222Profile n) ⟨1, 1, 1, 0⟩)) ∧
    RatQ.lt (TensorProfile.rankBoundPoint.eval mm222Profile)
            (TensorProfile.rankBoundPoint.eval mm222NaiveProfile) := by
  refine ⟨?_, by decide⟩
  intro n
  rw [TensorProfile.le_iff_coordVec]
  intro j
  rw [TensorProfile.coordVec_mul, TensorProfile.coordVec_mul,
      TensorProfile.coordVec_pow, TensorProfile.coordVec_pow]
  match j with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => exact Nat.le_refl _
  | ⟨3, _⟩ =>
    show 8 ^ n * 0 ≤ 7 ^ n * 0
    simp only [Nat.mul_zero, Nat.le_refl]

/-- **Obstruction 3 (Nonnegativity Necessity — Signed Ring Homomorphism Fails Monotonicity & Powers):**
`χ(a, b) = a - b` on `ℕ[ℤ/2ℤ]` preserves `0, 1, +, *`, yet violates nonnegativity (`χ(0,1) = -1 < 0`),
breaks order monotonicity on `⟨1, 0⟩ ≤ ⟨1, 2⟩`, and reverses inequalities under squaring on
`u = ⟨0, 3⟩, v = ⟨2, 0⟩` (`χ(u) = -3 < 2 = χ(v)` yet `χ(u^2) = 9 > 4 = χ(v^2)`). -/
def signedChar (x : Z2Semiring) : RatQ :=
  RatQ.ofInt ((x.even : Int) - (x.odd : Int))

theorem signed_hom_breaks_monotonicity_and_powers :
    RatQ.eqv (signedChar Z2Semiring.zero) RatQ.zero ∧
    RatQ.eqv (signedChar Z2Semiring.one) RatQ.one ∧
    (∀ a b : Z2Semiring, RatQ.eqv (signedChar (Z2Semiring.add a b))
      (RatQ.add (signedChar a) (signedChar b))) ∧
    (∀ a b : Z2Semiring, RatQ.eqv (signedChar (Z2Semiring.mul a b))
      (RatQ.mul (signedChar a) (signedChar b))) ∧
    RatQ.lt (signedChar Z2Semiring.gen) RatQ.zero ∧
    (Z2Semiring.le ⟨1, 0⟩ ⟨1, 2⟩ ∧ RatQ.lt (signedChar ⟨1, 2⟩) (signedChar ⟨1, 0⟩)) ∧
    (RatQ.lt (signedChar ⟨0, 3⟩) (signedChar ⟨2, 0⟩) ∧
     RatQ.lt (signedChar (Z2Semiring.mul ⟨2, 0⟩ ⟨2, 0⟩))
             (signedChar (Z2Semiring.mul ⟨0, 3⟩ ⟨0, 3⟩))) := by
  refine ⟨RatQ.eqv_refl _, RatQ.eqv_refl _, ?_, ?_, by decide, ⟨⟨by decide, by decide⟩, by decide⟩,
          ⟨by decide, by decide⟩⟩
  · intro a b
    unfold signedChar Z2Semiring.add
    have heq : (((a.even + b.even : Nat) : Int) - ((a.odd + b.odd : Nat) : Int)) =
        ((a.even : Int) - (a.odd : Int)) + ((b.even : Int) - (b.odd : Int)) := by omega
    rw [heq]
    exact RatQ.ofInt_add _ _
  · intro a b
    unfold signedChar Z2Semiring.mul
    have heq : (((a.even * b.even + a.odd * b.odd : Nat) : Int) -
                ((a.even * b.odd + a.odd * b.even : Nat) : Int)) =
        ((a.even : Int) - (a.odd : Int)) * ((b.even : Int) - (b.odd : Int)) := by
      simp only [Int.natCast_add, Int.natCast_mul, Int.sub_mul, Int.mul_sub]
      omega
    rw [heq]
    exact RatQ.ofInt_mul _ _

/-- **Obstruction 4 (Submultiplicativity Necessity — Additive Unital Functional Flips at Power `k = 4`):**
`ψ_avg(x) = (x.r1 + x.rankBound) / 2` is nonnegative, monotone, additive, and unital (`0 ↦ 0, 1 ↦ 1`),
yet fails submultiplicativity on `mm222Profile = ⟨4, 4, 4, 7⟩` (`65/2 > 121/4`), and satisfies
`ψ_avg(mm222^k) < ψ_avg((6·1)^k)` for `k = 1, 2, 3` before reversing to `2657/2 > 1296` at `k = 4`. -/
def avgFunctional (x : TensorProfile) : RatQ :=
  RatQ.div (RatQ.ofNat (x.r1 + x.rankBound)) (RatQ.ofNat 2)

theorem non_submultiplicative_breaks_power_separation :
    (∀ x : TensorProfile, RatQ.le RatQ.zero (avgFunctional x)) ∧
    RatQ.eqv (avgFunctional TensorProfile.zero) RatQ.zero ∧
    RatQ.eqv (avgFunctional TensorProfile.one) RatQ.one ∧
    (∀ x y : TensorProfile, RatQ.eqv (avgFunctional (TensorProfile.add x y))
      (RatQ.add (avgFunctional x) (avgFunctional y))) ∧
    (∀ x y : TensorProfile, TensorProfile.le x y → RatQ.le (avgFunctional x) (avgFunctional y)) ∧
    RatQ.lt (RatQ.mul (avgFunctional mm222Profile) (avgFunctional mm222Profile))
            (avgFunctional (TensorProfile.pow mm222Profile 2)) ∧
    RatQ.lt (avgFunctional (TensorProfile.pow mm222Profile 1))
            (avgFunctional (TensorProfile.pow (TensorProfile.smul 6 TensorProfile.one) 1)) ∧
    RatQ.lt (avgFunctional (TensorProfile.pow mm222Profile 2))
            (avgFunctional (TensorProfile.pow (TensorProfile.smul 6 TensorProfile.one) 2)) ∧
    RatQ.lt (avgFunctional (TensorProfile.pow mm222Profile 3))
            (avgFunctional (TensorProfile.pow (TensorProfile.smul 6 TensorProfile.one) 3)) ∧
    RatQ.lt (avgFunctional (TensorProfile.pow (TensorProfile.smul 6 TensorProfile.one) 4))
            (avgFunctional (TensorProfile.pow mm222Profile 4)) := by
  refine ⟨?_, by decide, by decide, ?_, ?_, by decide, by decide, by decide, by decide, by decide⟩
  · intro x
    exact RatQ.div_nonneg ((RatQ.ofNat_le_ofNat 0 _).mpr (Nat.zero_le _)) (by decide)
  · intro x y
    unfold avgFunctional TensorProfile.add
    have heq : (x.r1 + y.r1) + (x.rankBound + y.rankBound) =
        (x.r1 + x.rankBound) + (y.r1 + y.rankBound) := by omega
    rw [heq]
    exact RatQ.eqv_trans
      (RatQ.div_congr (RatQ.ofNat_add _ _) (RatQ.eqv_refl _))
      (RatQ.eqv_symm (RatQ.div_add_div_same _ _ _))
  · intro x y hxy
    unfold avgFunctional
    exact RatQ.mul_le_mul_of_nonneg_right (by decide)
      ((RatQ.ofNat_le_ofNat _ _).mpr (Nat.add_le_add hxy.1 hxy.2.2.2))

/-- **Obstruction 5 (Farkas Scaling Necessity `D ≥ 2` & Tight Boundary Separating Functional):**
For the single move `u_0 = mm222Profile = ⟨4, 4, 4, 7⟩ ⪯ v_0 = ⟨7, 7, 7, 5⟩`:
(a) For `x_frac = ⟨0, 0, 0, 1⟩, y_frac = ⟨2, 2, 2, 0⟩`, unit scaling `D = 1` fails for ALL `q : Fin 1 → Nat`,
    yet `CatalyticConeDom` succeeds with `D = 2, q 0 = 1` (`⟨7, 7, 7, 7⟩ ≤ ⟨8, 8, 8, 7⟩`),
    certifying `Φ_w(x_frac) ≤ Φ_w(y_frac)` for EVERY move-respecting spectral measure `w ≥ 0`.
(b) For `x_fail = ⟨0, 0, 0, 2⟩, y_fail = ⟨1, 1, 1, 0⟩`, the boundary functional `w = (2, 0, 0, 3)`
    attains tight equality `Φ_w(u_0) = 29 = Φ_w(v_0)` and strictly separates `Φ_w(y_fail) = 2 < 6 = Φ_w(x_fail)`,
    refuting `CatalyticConeDom` for ALL `D ≥ 1` and ALL `q : Fin 1 → Nat`. -/
def moveU : Fin 1 → TensorProfile := fun _ => mm222Profile
def moveV : Fin 1 → TensorProfile := fun _ => ⟨7, 7, 7, 5⟩

def boundaryWeights : Fin 4 → RatQ
  | ⟨0, _⟩ => RatQ.ofNat 2
  | ⟨1, _⟩ => RatQ.zero
  | ⟨2, _⟩ => RatQ.zero
  | ⟨3, _⟩ => RatQ.ofNat 3

theorem farkas_scaling_necessity_and_boundary_obstruction :
    (∀ q : Fin 1 → Nat,
      ¬ TensorProfile.le
          (TensorProfile.add (TensorProfile.smul 1 ⟨0, 0, 0, 1⟩)
            (TensorProfile.sumProfile 1 (fun k => TensorProfile.smul (q k) (moveV k))))
          (TensorProfile.add (TensorProfile.smul 1 ⟨2, 2, 2, 0⟩)
            (TensorProfile.sumProfile 1 (fun k => TensorProfile.smul (q k) (moveU k))))) ∧
    TensorProfile.CatalyticConeDom moveU moveV ⟨0, 0, 0, 1⟩ ⟨2, 2, 2, 0⟩ ∧
    (∀ w : Fin 4 → RatQ,
      (∀ j : Fin 4, RatQ.le RatQ.zero (w j)) →
      (∀ k : Fin 1, RatQ.le (TensorProfile.weightedSpectral w (moveU k))
                            (TensorProfile.weightedSpectral w (moveV k))) →
      RatQ.le (TensorProfile.weightedSpectral w ⟨0, 0, 0, 1⟩)
              (TensorProfile.weightedSpectral w ⟨2, 2, 2, 0⟩)) ∧
    TensorProfile.SpectralConeSeparator moveU moveV ⟨0, 0, 0, 2⟩ ⟨1, 1, 1, 0⟩ ∧
    ¬ TensorProfile.CatalyticConeDom moveU moveV ⟨0, 0, 0, 2⟩ ⟨1, 1, 1, 0⟩ := by
  have hDom : TensorProfile.CatalyticConeDom moveU moveV ⟨0, 0, 0, 1⟩ ⟨2, 2, 2, 0⟩ := by
    refine ⟨2, by decide, fun _ => 1, ?_⟩
    exact ⟨by decide, by decide, by decide, by decide⟩
  have hSep : TensorProfile.SpectralConeSeparator moveU moveV ⟨0, 0, 0, 2⟩ ⟨1, 1, 1, 0⟩ := by
    refine ⟨boundaryWeights, by decide, by decide, by decide⟩
  refine ⟨?_, hDom,
          (TensorProfile.catalytic_cone_positivstellensatz moveU moveV ⟨0, 0, 0, 1⟩ ⟨2, 2, 2, 0⟩).mpr hDom,
          hSep,
          fun hBad => TensorProfile.catalytic_cone_weak_duality hSep hBad⟩
  intro q hle
  have hr1 : 0 + (0 + q ⟨0, by decide⟩ * 7) ≤ 2 + (0 + q ⟨0, by decide⟩ * 4) := hle.1
  have hrk : 1 + (0 + q ⟨0, by decide⟩ * 5) ≤ 0 + (0 + q ⟨0, by decide⟩ * 7) := hle.2.2.2
  omega

/-- Two-move catalytic cone combining the `mm222` profile `⟨4, 4, 4, 7⟩ ⪯ ⟨7, 7, 7, 5⟩`
with the `derange3` profile `⟨3, 3, 6, 3⟩ ⪯ ⟨5, 5, 4, 4⟩`. -/
def move2U : Fin 2 → TensorProfile
  | ⟨0, _⟩ => mm222Profile
  | ⟨1, _⟩ => ⟨3, 3, 6, 3⟩

def move2V : Fin 2 → TensorProfile
  | ⟨0, _⟩ => ⟨7, 7, 7, 5⟩
  | ⟨1, _⟩ => ⟨5, 5, 4, 4⟩

def paretoWeights0 : Fin 4 → RatQ
  | ⟨0, _⟩ => RatQ.ofNat 1
  | ⟨1, _⟩ => RatQ.zero
  | ⟨2, _⟩ => RatQ.ofNat 7
  | ⟨3, _⟩ => RatQ.ofNat 12

def paretoWeights1 : Fin 4 → RatQ
  | ⟨0, _⟩ => RatQ.zero
  | ⟨1, _⟩ => RatQ.ofNat 1
  | ⟨2, _⟩ => RatQ.ofNat 7
  | ⟨3, _⟩ => RatQ.ofNat 12

/-- **Exact Two-Move Pareto Boundary Characterisation**:
relative to `move2U ⪯ move2V`, target `⟨0, 0, 1, 1⟩` is catalytically cone-dominated by
`⟨a, b, 0, 0⟩` IF AND ONLY IF `19 ≤ a ∧ 19 ≤ b`. In particular, `⟨19, 19, 0, 0⟩` is
dominated via `(D = 1, q = [3, 5])`, while `⟨18, 18, 0, 0⟩` is strictly separated by
the tight boundary measure `w = (0, 1, 7, 12)`. -/
theorem two_move_pareto_boundary :
    (∀ a b : Nat,
      TensorProfile.CatalyticConeDom move2U move2V ⟨0, 0, 1, 1⟩ ⟨a, b, 0, 0⟩ ↔
      19 ≤ a ∧ 19 ≤ b) ∧
    TensorProfile.CatalyticConeDom move2U move2V ⟨0, 0, 1, 1⟩ ⟨19, 19, 0, 0⟩ ∧
    TensorProfile.SpectralConeSeparator move2U move2V ⟨0, 0, 1, 1⟩ ⟨18, 18, 0, 0⟩ := by
  have hiff : ∀ a b : Nat,
      TensorProfile.CatalyticConeDom move2U move2V ⟨0, 0, 1, 1⟩ ⟨a, b, 0, 0⟩ ↔
      19 ≤ a ∧ 19 ≤ b := by
    intro a b
    constructor
    · intro hDom
      have hAll := (TensorProfile.catalytic_cone_positivstellensatz move2U move2V
        ⟨0, 0, 1, 1⟩ ⟨a, b, 0, 0⟩).mpr hDom
      have ha : RatQ.le (TensorProfile.weightedSpectral paretoWeights0 ⟨0, 0, 1, 1⟩)
                        (TensorProfile.weightedSpectral paretoWeights0 ⟨a, b, 0, 0⟩) :=
        hAll paretoWeights0 (by decide) (by decide)
      have hb : RatQ.le (TensorProfile.weightedSpectral paretoWeights1 ⟨0, 0, 1, 1⟩)
                        (TensorProfile.weightedSpectral paretoWeights1 ⟨a, b, 0, 0⟩) :=
        hAll paretoWeights1 (by decide) (by decide)
      have ha_eq : RatQ.eqv (TensorProfile.weightedSpectral paretoWeights0 ⟨a, b, 0, 0⟩) (RatQ.ofNat a) := by
        show ((((0 * 1 + 1 * (a : Int) * 1) * 1 + 0 * (b : Int) * 1) * 1 +
              7 * (0 : Int) * 1) * 1 + 12 * (0 : Int) * 1) * 1 = (a : Int) * 1
        omega
      have ha19 : RatQ.eqv (TensorProfile.weightedSpectral paretoWeights0 ⟨0, 0, 1, 1⟩) (RatQ.ofNat 19) := by
        decide
      have ha_nat : 19 ≤ a :=
        (RatQ.ofNat_le_ofNat 19 a).mp (RatQ.le_of_eqv_right ha_eq (RatQ.le_of_eqv_left ha19 ha))
      have hb_eq : RatQ.eqv (TensorProfile.weightedSpectral paretoWeights1 ⟨a, b, 0, 0⟩) (RatQ.ofNat b) := by
        show ((((0 * 1 + 0 * (a : Int) * 1) * 1 + 1 * (b : Int) * 1) * 1 +
              7 * (0 : Int) * 1) * 1 + 12 * (0 : Int) * 1) * 1 = (b : Int) * 1
        omega
      have hb19 : RatQ.eqv (TensorProfile.weightedSpectral paretoWeights1 ⟨0, 0, 1, 1⟩) (RatQ.ofNat 19) := by
        decide
      have hb_nat : 19 ≤ b :=
        (RatQ.ofNat_le_ofNat 19 b).mp (RatQ.le_of_eqv_right hb_eq (RatQ.le_of_eqv_left hb19 hb))
      exact ⟨ha_nat, hb_nat⟩
    · rintro ⟨ha, hb⟩
      refine ⟨1, by decide, fun k => match k with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 5, ?_⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · show 1 * 0 + (0 + 3 * 7 + 5 * 5) ≤ 1 * a + (0 + 3 * 4 + 5 * 3); omega
      · show 1 * 0 + (0 + 3 * 7 + 5 * 5) ≤ 1 * b + (0 + 3 * 4 + 5 * 3); omega
      · show 1 * 1 + (0 + 3 * 7 + 5 * 4) ≤ 1 * 0 + (0 + 3 * 4 + 5 * 6); omega
      · show 1 * 1 + (0 + 3 * 5 + 5 * 4) ≤ 1 * 0 + (0 + 3 * 7 + 5 * 3); omega
  refine ⟨hiff, (hiff 19 19).mpr ⟨Nat.le_refl 19, Nat.le_refl 19⟩, ?_⟩
  exact ⟨paretoWeights1, by decide, by decide, by decide⟩

end StrassenPositivstellensatz

end
