import TcoreRank.Model
import TcoreRank.Field

/-!
# Projection and embedding: `TB` and `Tcore` have the same rank over every ring

`Q_m` selects eight indices (`rowSel m`) and `P_m` is the integer 16 × 8 embedding (`embedM m`).
We check `Q_m P_m = I`, `Tcore = (Q₀ ⊗ Q₁ ⊗ Q₂) TB` and `TB = (P₀ ⊗ P₁ ⊗ P₂) Tcore` over the
integers. Contraction never increases rank, so the two tensors have the same rank over every
commutative ring receiving a ring map from the integers.
-/

namespace TcoreRank

open Lean.Grind

/-- The integer embedding in slot `m`, a 16 × 8 matrix. -/
def embedM (m : Nat) : Fin 16 → Fin 8 → Int :=
  fun a i => lget (lget (lget Data.embed m []) a.val []) i.val 0

/-- `Q_m P_m = I`: selecting the chosen rows of each embedding gives the identity. -/
theorem select_embed : ∀ m : Fin 3, ∀ i i' : Fin 8,
    embedM m.val (rowSel m.val i) i' = if i = i' then 1 else 0 := by decide +kernel

theorem TB_table : ∀ a b c, TB a b c = tab Data.tbTable a b c := by decide +kernel

theorem embed_step3 : ∀ i j c,
    contract3 (embedM 2) (tab Data.coreTable : Tensor Int 8 8 8) i j c = tab Data.yTable i j c := by
  decide +kernel

theorem embed_step2 : ∀ i b c,
    contract2 (embedM 1) (tab Data.yTable : Tensor Int 8 8 16) i b c = tab Data.xTable i b c := by
  decide +kernel

theorem embed_step1 : ∀ a b c,
    contract1 (embedM 0) (tab Data.xTable : Tensor Int 8 16 16) a b c = tab Data.tbTable a b c := by
  decide +kernel

theorem Tcore_eq_tab : Tcore = tab Data.coreTable :=
  funext fun i => funext fun j => funext fun l => Tcore_table i j l

/-- The core embeds back onto the ambient remainder: `TB = (P₀ ⊗ P₁ ⊗ P₂) Tcore`. -/
theorem TB_eq_embed : TB = contract (embedM 0) (embedM 1) (embedM 2) Tcore := by
  have h3 : contract3 (embedM 2) (tab Data.coreTable : Tensor Int 8 8 8) = tab Data.yTable :=
    funext fun i => funext fun j => funext fun l => embed_step3 i j l
  have h2 : contract2 (embedM 1) (tab Data.yTable : Tensor Int 8 8 16) = tab Data.xTable :=
    funext fun i => funext fun j => funext fun l => embed_step2 i j l
  have h1 : contract1 (embedM 0) (tab Data.xTable : Tensor Int 8 16 16) = tab Data.tbTable :=
    funext fun i => funext fun j => funext fun l => embed_step1 i j l
  have hb : TB = tab Data.tbTable := funext fun i => funext fun j => funext fun l => TB_table i j l
  rw [Tcore_eq_tab, contract, h3, h2, h1, hb]

/-- The core is the projection of the ambient remainder: `Tcore = (Q₀ ⊗ Q₁ ⊗ Q₂) TB`. -/
theorem Tcore_eq_select :
    Tcore = contract (sel (rowSel 0)) (sel (rowSel 1)) (sel (rowSel 2)) TB := by
  rw [contract_sel]; rfl

/-- For every commutative ring `R` with a ring map `φ : ℤ → R`, the images of `TB` and `Tcore`
have the same rank. -/
theorem snf_rank_equiv {R : Type} [CommRing R] (φ : IntHom R) (k : Nat) :
    HasRank (mapT φ TB) k ↔ HasRank (mapT φ Tcore) k := by
  constructor
  · intro h
    have e := h.contract (sel (rowSel 0)) (sel (rowSel 1)) (sel (rowSel 2))
    rw [contract_sel] at e
    exact e
  · intro h
    have e := h.contract (mapM φ (embedM 0)) (mapM φ (embedM 1)) (mapM φ (embedM 2))
    rw [← mapT_contract, ← TB_eq_embed] at e
    exact e

theorem snf_rank_equiv_int (k : Nat) : HasRank TB k ↔ HasRank Tcore k :=
  snf_rank_equiv IntHom.id k

theorem snf_rank_equiv_f2 (k : Nat) :
    HasRank (mapT IntHom.mod2 TB) k ↔ HasRank (mapT IntHom.mod2 Tcore) k :=
  snf_rank_equiv IntHom.mod2 k

/-! ## Rank over the dyadic rationals

A decomposition of length `k` over `ℤ[1/2]` clears to `2^e T = Σ u ⊗ v ⊗ w` with integer factors,
and conversely dividing one factor of each term by `2^e` undoes this. We use the cleared form as
the definition. -/

/-- `T` has rank at most `k` over `ℤ[1/2]`. -/
def HasDyadicRank {a b c : Nat} (T : Tensor Int a b c) (k : Nat) : Prop :=
  ∃ e : Nat, HasRank (fun i j l => 2 ^ e * T i j l) k

section Scale

variable {R : Type} [CommRing R]

theorem contract_scale {a b c a' b' c' : Nat} (L₁ : Fin a' → Fin a → R) (L₂ : Fin b' → Fin b → R)
    (L₃ : Fin c' → Fin c → R) (s : R) (T : Tensor R a b c) :
    contract L₁ L₂ L₃ (fun i j l => s * T i j l) =
      fun i j l => s * contract L₁ L₂ L₃ T i j l := by
  funext i j l
  simp only [contract, contract1, contract2, contract3, mul_fsum]
  refine fsum_congr fun i' => fsum_congr fun j' => fsum_congr fun l' => ?_
  rw [mul_rearr3 (L₃ l l'), mul_rearr3 (L₂ j j'), mul_rearr3 (L₁ i i')]

end Scale

theorem snf_dyadic_equiv (k : Nat) : HasDyadicRank TB k ↔ HasDyadicRank Tcore k := by
  constructor
  · rintro ⟨e, h⟩
    refine ⟨e, ?_⟩
    have g := h.contract (sel (rowSel 0)) (sel (rowSel 1)) (sel (rowSel 2))
    rw [contract_sel] at g
    exact g
  · rintro ⟨e, h⟩
    refine ⟨e, ?_⟩
    have g := h.contract (embedM 0) (embedM 1) (embedM 2)
    rw [contract_scale, ← TB_eq_embed] at g
    exact g

end TcoreRank
