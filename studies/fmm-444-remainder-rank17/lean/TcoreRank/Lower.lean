import TcoreRank.SNF

/-!
# A binary lower bound

General part, valid for every binary tensor:

* `idrank`: if `Σ_{r<k} λ_r p_r q_rᵀ` is an identity matrix of size `m`, then at least `m` of
  the `λ_r` equal one;
* `slice_rank_le_weight`: for a decomposition `T = Σ a_r ⊗ b_r ⊗ c_r` and a contraction vector
  `x`, any certificate `P · T(x, ·, ·) · Q = I_m` forces at least `m` indices `r` with
  `⟨a_r, x⟩ = 1`.

Applied to the core: the seven nonzero contractions in the span of `3`, `20` and `165` (bit `i`
is coordinate `i`) are invertible modulo two, and each term is active at no more than four of
them, so `7 · 8 ≤ 4 k` and `k ≥ 14`.
-/

namespace TcoreRank

open Lean.Grind

/-! ## Natural number sums -/

/-- `nfsum n f = f 0 + ... + f (n - 1)` in `Nat`. -/
def nfsum : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => nfsum n (fun i => f i.castSucc) + f (Fin.last n)

/-- `1` for `true`, `0` for `false`. -/
def b2n (b : Bool) : Nat := if b then 1 else 0

/-- The number of indices where `g` holds. -/
def fcount (n : Nat) (g : Fin n → Bool) : Nat := nfsum n (fun i => b2n (g i))

theorem nat_add_add_add_comm (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc, ← Nat.add_assoc b, Nat.add_comm b c, Nat.add_assoc c, ← Nat.add_assoc]

theorem nfsum_add : ∀ (n : Nat) (f g : Fin n → Nat),
    nfsum n (fun i => f i + g i) = nfsum n f + nfsum n g
  | 0, _, _ => rfl
  | n + 1, f, g => by
    show nfsum n (fun i => f i.castSucc + g i.castSucc) + (f (Fin.last n) + g (Fin.last n)) = _
    rw [nfsum_add n]
    exact nat_add_add_add_comm _ _ _ _

theorem nfsum_le : ∀ (n : Nat) (f : Fin n → Nat) (c : Nat), (∀ i, f i ≤ c) → nfsum n f ≤ n * c
  | 0, _, _, _ => Nat.zero_le _
  | n + 1, f, c, h => by
    show nfsum n (fun i => f i.castSucc) + f (Fin.last n) ≤ (n + 1) * c
    rw [Nat.succ_mul]
    exact Nat.add_le_add (nfsum_le n _ c fun i => h _) (h _)

/-! ## Arithmetic in `F2` -/

/-- The Kronecker delta. -/
def delta {m : Nat} (t u : Fin m) : F2 := if t = u then 1 else 0

theorem f2_zero_mul_mul : ∀ x y : F2, F2.o * x * y = F2.o := by decide
theorem f2_mul_zero' : ∀ x y : F2, x * y * F2.o = F2.o := by decide
theorem f2_add_zero : ∀ x : F2, x + F2.o = x := by decide
theorem f2_expand : ∀ a b x d y : F2, a * b * (x + d * y) = a * b * x + d * (a * b * y) := by
  decide
theorem f2_step : ∀ s₁ s₂ c d e : F2, s₁ + F2.l * c * d = e → s₂ + F2.l * c * F2.l = F2.o →
    s₁ + d * s₂ = e := by decide

theorem f2_exists_or_all : ∀ (m : Nat) (g : Fin m → F2), (∃ u, g u = .l) ∨ (∀ u, g u = .o)
  | 0, _ => Or.inr fun u => u.elim0
  | m + 1, g => by
    rcases f2_exists_or_all m (fun u => g u.castSucc) with ⟨u, hu⟩ | hall
    · exact Or.inl ⟨u.castSucc, hu⟩
    · cases hg : g (Fin.last m) with
      | l => exact Or.inl ⟨Fin.last m, hg⟩
      | o =>
        refine Or.inr fun u => ?_
        by_cases hu : u.val < m
        · have e : (⟨u.val, hu⟩ : Fin m).castSucc = u := Fin.ext rfl
          rw [← e]; exact hall _
        · have e : u = Fin.last m :=
            Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ u.isLt) (Nat.le_of_not_lt hu))
          rw [e]; exact hg

/-! ## Deleting one index -/

/-- The `t`-th index of `Fin (m + 1)` other than `u₀`, as a number. -/
def embv {m : Nat} (u₀ : Fin (m + 1)) (t : Fin m) : Nat := if t.val < u₀.val then t.val else t.val + 1

theorem embv_lt {m : Nat} (u₀ : Fin (m + 1)) (t : Fin m) : embv u₀ t < m + 1 := by
  unfold embv
  split
  · exact Nat.lt_trans t.isLt (Nat.lt_succ_self m)
  · exact Nat.succ_lt_succ t.isLt

/-- The `t`-th index of `Fin (m + 1)` other than `u₀`. -/
def emb {m : Nat} (u₀ : Fin (m + 1)) (t : Fin m) : Fin (m + 1) := ⟨embv u₀ t, embv_lt u₀ t⟩

theorem emb_ne {m : Nat} (u₀ : Fin (m + 1)) (t : Fin m) : emb u₀ t ≠ u₀ := by
  intro h
  have hv : embv u₀ t = u₀.val := congrArg Fin.val h
  unfold embv at hv
  split at hv
  · rename_i hlt; rw [hv] at hlt; exact Nat.lt_irrefl _ hlt
  · rename_i hge; rw [← hv] at hge; exact hge (Nat.lt_succ_self _)

theorem emb_inj {m : Nat} (u₀ : Fin (m + 1)) (t u : Fin m) (h : emb u₀ t = emb u₀ u) : t = u := by
  have hv : embv u₀ t = embv u₀ u := congrArg Fin.val h
  unfold embv at hv
  split at hv <;> split at hv
  · exact Fin.ext hv
  · rename_i h1 h2
    exact absurd (Nat.lt_of_succ_lt (show u.val + 1 < u₀.val by rw [← hv]; exact h1)) h2
  · rename_i h1 h2
    exact absurd (Nat.lt_of_succ_lt (show t.val + 1 < u₀.val by rw [hv]; exact h2)) h1
  · exact Fin.ext (Nat.succ.inj hv)

theorem delta_emb {m : Nat} (u₀ : Fin (m + 1)) (t u : Fin m) :
    delta (emb u₀ t) (emb u₀ u) = delta t u := by
  unfold delta
  by_cases h : t = u
  · rw [ite_true' h, ite_true' (congrArg (emb u₀) h)]
  · rw [ite_false' h, ite_false' fun e => h (emb_inj u₀ t u e)]

theorem delta_emb_self {m : Nat} (u₀ : Fin (m + 1)) (t : Fin m) : delta (emb u₀ t) u₀ = 0 :=
  ite_false' (emb_ne u₀ t) _ _

/-! ## Identity matrices need many terms -/

/-- If `Σ_{r<k} λ_r p_r q_rᵀ = I_m` over `F2`, then `λ_r = 1` for at least `m` indices. -/
theorem idrank : ∀ (k m : Nat) (lam : Fin k → F2) (p q : Fin k → Fin m → F2),
    (∀ t u, fsum k (fun r => lam r * p r t * q r u) = delta t u) →
    m ≤ fcount k (fun r => decide (lam r = .l))
  | 0, 0, _, _, _, _ => Nat.le_refl 0
  | 0, m + 1, _, _, _, h => absurd (h ⟨0, Nat.succ_pos m⟩ ⟨0, Nat.succ_pos m⟩) (fun e => F2.noConfusion e)
  | k + 1, m, lam, p, q, h => by
    simp only [fsum_succ] at h
    show m ≤ fcount k (fun r => decide (lam r.castSucc = .l)) + b2n (decide (lam (Fin.last k) = .l))
    cases hl : lam (Fin.last k) with
    | o =>
      rw [hl] at h
      have h' : ∀ t u, fsum k (fun r => lam r.castSucc * p r.castSucc t * q r.castSucc u) =
          delta t u := fun t u => by
        have e := h t u
        rw [f2_zero_mul_mul, f2_add_zero] at e
        exact e
      exact Nat.le_trans (idrank k m _ _ _ h') (Nat.le_add_right _ _)
    | l =>
      rw [hl] at h
      rcases f2_exists_or_all m (q (Fin.last k)) with ⟨u₀, hu₀⟩ | hall
      · cases m with
        | zero => exact u₀.elim0
        | succ m =>
          have ih := idrank k m (fun r => lam r.castSucc) (fun r t => p r.castSucc (emb u₀ t))
            (fun r u => q r.castSucc (emb u₀ u) + q (Fin.last k) (emb u₀ u) * q r.castSucc u₀)
            (fun t u => by
              rw [fsum_congr fun r => f2_expand _ _ _ _ _, fsum_add, ← mul_fsum]
              have e₁ := h (emb u₀ t) (emb u₀ u)
              have e₂ := h (emb u₀ t) u₀
              rw [delta_emb] at e₁
              rw [hu₀, delta_emb_self] at e₂
              exact f2_step _ _ _ _ _ e₁ e₂)
          exact Nat.succ_le_succ ih
      · have h' : ∀ t u, fsum k (fun r => lam r.castSucc * p r.castSucc t * q r.castSucc u) =
            delta t u := fun t u => by
          have e := h t u
          rw [hall u, f2_mul_zero', f2_add_zero] at e
          exact e
        exact Nat.le_trans (idrank k m _ _ _ h') (Nat.le_add_right _ _)

/-- The bilinear pairing. -/
def dot {n : Nat} (x y : Fin n → F2) : F2 := fsum n (fun i => x i * y i)

/-- The contraction lemma: the rank of the slice `T(x, ·, ·)`, certified by `P · T(x, ·, ·) · Q = I_m`,
is at most the number of terms `r` with `⟨a_r, x⟩ = 1`. -/
theorem slice_rank_le_weight {a b c k m : Nat} {T : Tensor F2 a b c}
    {u : Fin k → Fin a → F2} {v : Fin k → Fin b → F2} {w : Fin k → Fin c → F2}
    (hT : ∀ i j l, T i j l = fsum k (fun r => u r i * v r j * w r l))
    (x : Fin a → F2) (P : Fin m → Fin b → F2) (Qt : Fin m → Fin c → F2)
    (hcert : ∀ t s, contract (fun (_ : Fin 1) i => x i) P Qt T 0 t s = delta t s) :
    m ≤ fcount k (fun r => decide (dot x (u r) = .l)) :=
  idrank k m (fun r => dot x (u r)) (fun r t => mulVec P (v r) t) (fun r s => mulVec Qt (w r) s)
    (fun t s => (contract_sum (fun (_ : Fin 1) i => x i) P Qt hT 0 t s).symm.trans (hcert t s))

theorem dot_add_left {n : Nat} (x x' z y : Fin n → F2) (hz : ∀ i, z i = x i + x' i) :
    dot z y = dot x y + dot x' y := by
  unfold dot
  rw [← fsum_add]
  exact fsum_congr fun i => by rw [hz i, Semiring.right_distrib]

/-! ## The core -/

/-- The binary vector with bit `i` of `n` as coordinate `i`. -/
def bv (n : Nat) : Fin 8 → F2 := fun i => if (n >>> i.val) % 2 = 1 then .l else .o

/-- A binary matrix read from a list of rows. -/
def binMat (L : List (List Nat)) : Fin 8 → Fin 8 → F2 :=
  fun t j => if lget (lget L t.val []) j.val 0 = 1 then .l else .o

/-- The identity matrix. -/
def idMat : Fin 8 → Fin 8 → F2 := fun t j => if t = j then 1 else 0

/-- Inverses modulo two of the contractions at `3, 20, 23, 165, 166, 177, 178`. -/
def inverses : List (List (List Nat)) :=
  [[[0, 0, 0, 0, 0, 0, 1, 0], [0, 1, 1, 0, 1, 1, 1, 1], [1, 1, 0, 0, 1, 1, 0, 0], [0, 1, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 1, 1, 0, 0], [1, 0, 0, 1, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 1, 1], [1, 1, 0, 1, 1, 0, 0, 0]], [[1, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 1, 1, 0], [0, 0, 1, 0, 1, 0, 0, 0], [0, 0, 0, 1, 1, 0, 0, 1], [0, 0, 0, 0, 1, 0, 0, 1], [0, 0, 1, 0, 1, 1, 0, 1], [0, 1, 1, 0, 1, 0, 1, 0], [0, 0, 1, 0, 0, 0, 0, 0]], [[1, 1, 0, 0, 0, 0, 0, 0], [1, 1, 0, 1, 0, 0, 1, 0], [0, 1, 0, 0, 1, 1, 1, 1], [0, 0, 0, 1, 1, 0, 1, 1], [0, 0, 0, 1, 1, 1, 1, 1], [0, 1, 0, 0, 0, 0, 0, 0], [1, 0, 1, 1, 0, 0, 1, 0], [0, 0, 1, 0, 0, 0, 1, 1]], [[0, 1, 0, 1, 0, 0, 1, 1], [1, 1, 0, 1, 0, 0, 1, 1], [0, 0, 0, 1, 0, 0, 1, 0], [1, 0, 0, 1, 0, 0, 1, 1], [1, 1, 1, 0, 0, 0, 1, 1], [1, 1, 1, 1, 1, 0, 0, 1], [1, 0, 1, 0, 1, 1, 1, 1], [0, 1, 1, 1, 0, 1, 1, 0]], [[1, 1, 0, 1, 1, 0, 0, 1], [0, 0, 1, 0, 0, 0, 0, 0], [1, 0, 1, 1, 0, 1, 1, 1], [1, 1, 0, 0, 0, 0, 1, 0], [1, 1, 0, 1, 0, 1, 1, 0], [0, 0, 0, 0, 1, 0, 0, 1], [0, 1, 0, 1, 0, 1, 0, 0], [1, 1, 0, 0, 0, 1, 1, 1]], [[0, 0, 0, 1, 1, 0, 1, 1], [1, 0, 0, 1, 1, 1, 0, 0], [1, 1, 1, 1, 1, 0, 1, 0], [0, 1, 0, 0, 1, 0, 1, 0], [0, 0, 1, 0, 1, 0, 1, 0], [1, 1, 0, 0, 0, 1, 0, 0], [1, 1, 1, 0, 0, 1, 0, 0], [1, 1, 1, 0, 0, 1, 1, 0]], [[0, 1, 0, 0, 1, 0, 1, 0], [0, 0, 1, 1, 1, 1, 0, 1], [0, 1, 1, 0, 0, 1, 0, 1], [1, 1, 0, 0, 0, 0, 0, 0], [1, 0, 1, 1, 0, 1, 0, 0], [1, 0, 1, 1, 1, 1, 0, 1], [0, 1, 0, 1, 0, 1, 0, 1], [0, 0, 0, 1, 1, 1, 0, 1]]]

/-- The core modulo two, read from the table. -/
def coreBin : Tensor F2 8 8 8 := mapT IntHom.mod2 (tab Data.coreTable)

theorem coreBin_eq : mapT IntHom.mod2 Tcore = coreBin := by rw [Tcore_eq_tab]; rfl

/-- The seven contractions are invertible: `P_x · T(x, ·, ·) · I = I`. -/
theorem inverse_certs : ∀ s : Fin 7, ∀ t u : Fin 8,
    contract (fun (_ : Fin 1) i => bv (lget [3, 20, 23, 165, 166, 177, 178] s.val 0) i)
      (binMat (lget inverses s.val [])) idMat coreBin 0 t u = delta t u := by
  decide +kernel

theorem bv_sums : (∀ i, bv 23 i = bv 3 i + bv 20 i) ∧ (∀ i, bv 166 i = bv 3 i + bv 165 i) ∧
    (∀ i, bv 177 i = bv 20 i + bv 165 i) ∧ (∀ i, bv 178 i = bv 23 i + bv 165 i) := by decide

/-- A linear functional is one at no more than four of the seven nonzero points of a
three-dimensional space. -/
theorem seven_le_four : ∀ α β γ : F2,
    b2n (decide (α = .l)) + b2n (decide (β = .l)) + b2n (decide (α + β = .l)) +
      b2n (decide (γ = .l)) + b2n (decide (α + γ = .l)) + b2n (decide (β + γ = .l)) +
      b2n (decide (α + β + γ = .l)) ≤ 4 := by decide

/-- Every binary decomposition of the core has at least 14 terms. -/
theorem coreBin_rank_ge_14 {k : Nat} (h : HasRank coreBin k) : 14 ≤ k := by
  obtain ⟨u, v, w, hT⟩ := h
  have wt : ∀ s : Fin 7, 8 ≤ fcount k (fun r =>
      decide (dot (bv (lget [3, 20, 23, 165, 166, 177, 178] s.val 0)) (u r) = .l)) := fun s =>
    slice_rank_le_weight hT _ _ _ (inverse_certs s)
  obtain ⟨s23, s166, s177, s178⟩ := bv_sums
  have total : 8 + 8 + 8 + 8 + 8 + 8 + 8 ≤ nfsum k (fun r =>
      b2n (decide (dot (bv 3) (u r) = .l)) + b2n (decide (dot (bv 20) (u r) = .l)) +
      b2n (decide (dot (bv 23) (u r) = .l)) + b2n (decide (dot (bv 165) (u r) = .l)) +
      b2n (decide (dot (bv 166) (u r) = .l)) + b2n (decide (dot (bv 177) (u r) = .l)) +
      b2n (decide (dot (bv 178) (u r) = .l))) := by
    simp only [nfsum_add]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (wt 0) (wt 1)) (wt 2)) (wt 3)) (wt 4)) (wt 5)) (wt 6)
  have each : ∀ r, b2n (decide (dot (bv 3) (u r) = .l)) + b2n (decide (dot (bv 20) (u r) = .l)) +
      b2n (decide (dot (bv 23) (u r) = .l)) + b2n (decide (dot (bv 165) (u r) = .l)) +
      b2n (decide (dot (bv 166) (u r) = .l)) + b2n (decide (dot (bv 177) (u r) = .l)) +
      b2n (decide (dot (bv 178) (u r) = .l)) ≤ 4 := fun r => by
    rw [dot_add_left _ _ _ _ s23, dot_add_left _ _ _ _ s166, dot_add_left _ _ _ _ s177,
      dot_add_left _ _ _ _ s178, dot_add_left _ _ _ _ s23]
    exact seven_le_four _ _ _
  have h4 := Nat.le_trans total (nfsum_le k _ 4 each)
  rw [Nat.mul_comm k 4] at h4
  exact Nat.le_of_mul_le_mul_left (show 4 * 14 ≤ 4 * k from h4) (by decide)

/-- The core needs at least 14 products over the two-element field. -/
theorem tcore_f2_rank_ge_14 {k : Nat} (h : HasRank (mapT IntHom.mod2 Tcore) k) : 14 ≤ k :=
  coreBin_rank_ge_14 (coreBin_eq ▸ h)

/-- The core needs at least 14 integer products. -/
theorem tcore_int_rank_ge_14 {k : Nat} (h : HasRank Tcore k) : 14 ≤ k :=
  tcore_f2_rank_ge_14 (h.map IntHom.mod2)

theorem tb_f2_rank_ge_14 {k : Nat} (h : HasRank (mapT IntHom.mod2 TB) k) : 14 ≤ k :=
  tcore_f2_rank_ge_14 ((snf_rank_equiv_f2 k).mp h)

theorem tb_int_rank_ge_14 {k : Nat} (h : HasRank TB k) : 14 ≤ k :=
  tcore_int_rank_ge_14 ((snf_rank_equiv_int k).mp h)

end TcoreRank
