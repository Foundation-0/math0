import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Set.Card
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Verbatim Erdős #811 Definitions & Universal Lexicographic Power Blow-Up

Provides the verbatim `FormalConjectures` definitions (`IsRainbow`, `IsBalanced`,
`HasRainbowProperty`) and proves Lemma 1 (the lexicographic power blow-up for cliques,
cf. Axenovich–Clemen [AxCl24]):

If a complete graph $K_N$ ($N \ge 2$, $N \equiv 1 \pmod m$) admits a balanced
$m$-colouring avoiding rainbow copies of $K_q$, then for every $k \ge 1$ the $k$-fold
lexicographic power $K_{N^k}$ admits a balanced $m$-colouring avoiding rainbow $K_q$.
In particular, when $m = \binom{q}{2}$, $K_q$ does not have the rainbow property.
-/

open Filter SimpleGraph

namespace Erdos811

/-- A homomorphism `f : H →g G` is rainbow for an edge labeling `c` of `G` if it maps distinct
edges of `H` to edges of `G` with distinct labels. (Verbatim from `FormalConjectures`.) -/
def IsRainbow {α V K : Type*} {H : SimpleGraph α} {G : SimpleGraph V} (f : H →g G)
    (c : G.EdgeLabeling K) : Prop :=
  Function.Injective (c.pullback f)

/-- An edge colouring of $K_n$ with $m$ colours is balanced if every vertex is incident to exactly
$(n - 1)/m$ edges of each colour. (Verbatim from `FormalConjectures/ErdosProblems/811.lean`.) -/
def IsBalanced {n m : ℕ} (C : TopEdgeLabeling (Fin n) (Fin m)) : Prop :=
  ∀ (i : Fin m) (v : Fin n), ((C.labelGraph i).neighborSet v).ncard = (n - 1) / m

/-- `H` has the rainbow property if, with $m = e(H)$, for all large $n \equiv 1 \pmod m$ every
balanced $m$-colouring of $K_n$ contains a rainbow copy of `H`.
(Verbatim from `FormalConjectures/ErdosProblems/811.lean`.) -/
def HasRainbowProperty {α : Type*} [Fintype α] (H : SimpleGraph α) : Prop :=
  ∀ᶠ n in atTop, n ≡ 1 [MOD H.edgeSet.ncard] →
    ∀ C : TopEdgeLabeling (Fin n) (Fin H.edgeSet.ncard), IsBalanced C →
      ∃ f : H.Copy ⊤, IsRainbow f.toHom C

/-- Generalised vertex-type balancedness with explicit per-colour degree `d`. -/
def IsBalancedDeg {V K : Type*} [Fintype V] (C : TopEdgeLabeling V K) (d : ℕ) : Prop :=
  ∀ (k : K) (v : V), ((C.labelGraph k).neighborSet v).ncard = d

/-- Transporting a `TopEdgeLabeling` across a vertex equivalence preserves `IsBalancedDeg`. -/
theorem transport_isBalancedDeg {V W K : Type*} [Fintype V] [Fintype W]
    (e : W ≃ V) (C : TopEdgeLabeling V K) (d : ℕ) (hC : IsBalancedDeg C d) :
    IsBalancedDeg (C.pullback e.toEmbedding) d := by
  intro k w
  have heq : ((C.pullback e.toEmbedding).labelGraph k).neighborSet w
      = e ⁻¹' ((C.labelGraph k).neighborSet (e w)) := by
    ext w'
    simp only [SimpleGraph.mem_neighborSet, Set.mem_preimage, TopEdgeLabeling.labelGraph_adj]
    constructor
    · rintro ⟨hne, hcol⟩
      exact ⟨e.injective.ne hne, hcol⟩
    · rintro ⟨hne, hcol⟩
      exact ⟨fun h => hne (congrArg e h), hcol⟩
  have heq2 : e ⁻¹' ((C.labelGraph k).neighborSet (e w))
      = e.symm '' ((C.labelGraph k).neighborSet (e w)) := by
    ext x
    simp
  rw [heq, heq2, Set.ncard_image_of_injective _ e.symm.injective]
  exact hC k (e w)

/-- Transporting a `TopEdgeLabeling` across a vertex equivalence preserves rainbow-$K_q$-freeness. -/
theorem transport_noRainbow {α V W K : Type*} {H : SimpleGraph α}
    (e : W ≃ V) (C : TopEdgeLabeling V K)
    (hno : ∀ f : H.Copy ⊤, ¬ IsRainbow f.toHom C) :
    ∀ f : H.Copy ⊤, ¬ IsRainbow f.toHom (C.pullback e.toEmbedding) := by
  intro f hf
  let g : H.Copy (⊤ : SimpleGraph V) :=
    { toHom :=
        { toFun := e ∘ f
          map_rel' := fun {_ _} h => by
            have hne := f.toHom.map_rel h
            exact e.injective.ne hne }
      injective' := e.injective.comp f.injective' }
  apply hno g
  intro e1 e2 heq
  apply hf
  change C ⟨Sym2.map (e ∘ f) e1.1, _⟩ = C ⟨Sym2.map (e ∘ f) e2.1, _⟩ at heq
  change C ⟨Sym2.map e (Sym2.map f e1.1), _⟩ = C ⟨Sym2.map e (Sym2.map f e2.1), _⟩
  simpa [Sym2.map_map] using heq

/-- The edge count of `⊤ : SimpleGraph (Fin q)` is `q.choose 2`. -/
theorem top_fin_edgeSet_ncard (q : ℕ) :
    ((⊤ : SimpleGraph (Fin q)).edgeSet).ncard = q.choose 2 := by
  have h1 : ((⊤ : SimpleGraph (Fin q)).edgeSet).ncard
      = ((⊤ : SimpleGraph (Fin q)).edgeFinset).card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  rw [h1, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

/-- Helper: characterizing `IsRainbow` for a clique copy `f : (⊤ : SimpleGraph (Fin q)).Copy ⊤`
as injectivity on unordered distinct pairs. -/
theorem isRainbow_top_iff {V K : Type*} {q : ℕ} (C : TopEdgeLabeling V K)
    (f : (⊤ : SimpleGraph (Fin q)).Copy ⊤) :
    IsRainbow f.toHom C ↔
      ∀ (a b c d : Fin q) (hab : a ≠ b) (hcd : c ≠ d),
        C.get (f a) (f b) (f.injective'.ne hab) = C.get (f c) (f d) (f.injective'.ne hcd) →
        s(a, b) = s(c, d) := by
  constructor
  · intro h a b c d hab hcd hcol
    have heq : (⟨s(a, b), hab⟩ : (⊤ : SimpleGraph (Fin q)).edgeSet)
        = ⟨s(c, d), hcd⟩ := h hcol
    exact congrArg Subtype.val heq
  · intro h ⟨e1, he1⟩ ⟨e2, he2⟩ heq
    induction e1 using Sym2.inductionOn with
    | _ a b =>
      induction e2 using Sym2.inductionOn with
      | _ c d =>
        apply Subtype.ext
        exact h a b c d he1 he2 heq

/-- Lexicographic product of two `TopEdgeLabeling`s on `V` and `W` with the same colour set `K`:
edges between distinct `V`-fibres use `C1`, edges inside a single `V`-fibre use `C2`. -/
def lexProd {V W K : Type*} [DecidableEq V]
    (C1 : TopEdgeLabeling V K) (C2 : TopEdgeLabeling W K) : TopEdgeLabeling (V × W) K :=
  EdgeLabeling.mk
    (fun x y hxy =>
      if h1 : x.1 ≠ y.1 then C1.get x.1 y.1 h1
      else C2.get x.2 y.2 (fun h2 => hxy (Prod.ext (not_not.mp h1) h2)))
    (fun x y hxy => by
      by_cases h1 : x.1 ≠ y.1
      · have h1' : y.1 ≠ x.1 := h1.symm
        simp only [dite_eq_left h1, dite_eq_left h1']
        exact C1.get_comm x.1 y.1 h1'
      · have h1' : ¬ (y.1 ≠ x.1) := fun h => h1 h.symm
        simp only [dite_eq_right h1, dite_eq_right h1']
        exact C2.get_comm x.2 y.2 _)

/-- `lexProd` of a `d1`-balanced colouring on `V` and a `d2`-balanced colouring on `W`
is `(d1 * |W| + d2)`-balanced on `V × W`. -/
theorem lexProd_isBalancedDeg {V W K : Type*} [DecidableEq V] [Fintype V] [Fintype W]
    (C1 : TopEdgeLabeling V K) (C2 : TopEdgeLabeling W K) (d1 d2 : ℕ)
    (h1 : IsBalancedDeg C1 d1) (h2 : IsBalancedDeg C2 d2) :
    IsBalancedDeg (lexProd C1 C2) (d1 * Fintype.card W + d2) := by
  intro k ⟨v, w⟩
  let S1 : Set (V × W) := ((C1.labelGraph k).neighborSet v) ×ˢ Set.univ
  let S2 : Set (V × W) := ({v} : Set V) ×ˢ ((C2.labelGraph k).neighborSet w)
  have hpart : ((lexProd C1 C2).labelGraph k).neighborSet (v, w) = S1 ∪ S2 := by
    ext ⟨v', w'⟩
    simp only [SimpleGraph.mem_neighborSet, TopEdgeLabeling.labelGraph_adj,
      Set.mem_union, S1, S2, Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, and_true]
    by_cases hv : v ≠ v'
    · constructor
      · rintro ⟨_, hcol⟩
        left
        refine ⟨hv, ?_⟩
        simpa [lexProd, EdgeLabeling.get_mk, dite_eq_left hv] using hcol
      · rintro (⟨_, hcol⟩ | ⟨rfl, _⟩)
        · refine ⟨fun h => hv (congrArg Prod.fst h), ?_⟩
          simpa [lexProd, EdgeLabeling.get_mk, dite_eq_left hv] using hcol
        · exact absurd rfl hv
    · have hveq : v = v' := not_not.mp hv
      subst hveq
      constructor
      · rintro ⟨hne, hcol⟩
        right
        have hw : w ≠ w' := fun h => hne (congrArg (Prod.mk v) h)
        refine ⟨rfl, hw, ?_⟩
        simpa [lexProd, EdgeLabeling.get_mk, dite_eq_right hv] using hcol
      · rintro (⟨habs, _⟩ | ⟨_, hw, hcol⟩)
        · exact absurd rfl habs
        · refine ⟨fun h => hw (congrArg Prod.snd h), ?_⟩
          simpa [lexProd, EdgeLabeling.get_mk, dite_eq_right hv] using hcol
  have hdisj : Disjoint S1 S2 := by
    rw [Set.disjoint_left]
    rintro ⟨v', w'⟩ ⟨hv1, _⟩ ⟨hv2, _⟩
    simp only [Set.mem_singleton_iff] at hv2
    subst hv2
    exact (C1.labelGraph k).loopless.irrefl v' hv1
  rw [hpart, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
  have hS1 : S1.ncard = d1 * Fintype.card W := by
    rw [Set.ncard_prod, h1 k v, Set.ncard_univ, Nat.card_eq_fintype_card]
  have hS2 : S2.ncard = d2 := by
    rw [Set.ncard_prod, Set.ncard_singleton, one_mul, h2 k w]
  rw [hS1, hS2]

/-- `lexProd` preserves rainbow-$K_q$-freeness for every clique size `q`. -/
theorem lexProd_noRainbow {V W K : Type*} [DecidableEq V] {q : ℕ}
    (C1 : TopEdgeLabeling V K) (C2 : TopEdgeLabeling W K)
    (h1 : ∀ f : (⊤ : SimpleGraph (Fin q)).Copy ⊤, ¬ IsRainbow f.toHom C1)
    (h2 : ∀ f : (⊤ : SimpleGraph (Fin q)).Copy ⊤, ¬ IsRainbow f.toHom C2) :
    ∀ f : (⊤ : SimpleGraph (Fin q)).Copy ⊤, ¬ IsRainbow f.toHom (lexProd C1 C2) := by
  intro f hf
  rw [isRainbow_top_iff] at hf
  by_cases hconst : ∀ a b : Fin q, (f a).1 = (f b).1
  · -- All vertices lie in the same V-fibre: induces a rainbow K_q in C2!
    let g : (⊤ : SimpleGraph (Fin q)).Copy (⊤ : SimpleGraph W) :=
      { toHom :=
          { toFun := fun a => (f a).2
            map_rel' := fun {a b} hab => by
              intro h2eq
              exact hab (f.injective' (Prod.ext (hconst a b) h2eq)) }
        injective' := fun a b h2eq => f.injective' (Prod.ext (hconst a b) h2eq) }
    apply h2 g
    rw [isRainbow_top_iff]
    intro a b c d hab hcd hcol
    apply hf a b c d hab hcd
    have hfa : ¬ ((f a).1 ≠ (f b).1) := not_not.mpr (hconst a b)
    have hfc : ¬ ((f c).1 ≠ (f d).1) := not_not.mpr (hconst c d)
    simp only [lexProd, EdgeLabeling.get_mk, dite_eq_right hfa, dite_eq_right hfc]
    exact hcol
  · -- Not all vertices lie in the same V-fibre.
    push Not at hconst
    obtain ⟨a0, b0, hne0⟩ := hconst
    by_cases hinj : Function.Injective (fun a : Fin q => (f a).1)
    · -- All first coordinates are pairwise distinct: induces a rainbow K_q in C1!
      let g : (⊤ : SimpleGraph (Fin q)).Copy (⊤ : SimpleGraph V) :=
        { toHom :=
            { toFun := fun a => (f a).1
              map_rel' := fun {a b} hab => hinj.ne hab }
          injective' := hinj }
      apply h1 g
      rw [isRainbow_top_iff]
      intro a b c d hab hcd hcol
      apply hf a b c d hab hcd
      have hfa : (f a).1 ≠ (f b).1 := hinj.ne hab
      have hfc : (f c).1 ≠ (f d).1 := hinj.ne hcd
      simp only [lexProd, EdgeLabeling.get_mk, dite_eq_left hfa, dite_eq_left hfc]
      exact hcol
    · -- Two distinct vertices share their first coordinate, while a third differs: colour collision!
      unfold Function.Injective at hinj
      push Not at hinj
      obtain ⟨u, v, huv_eq, huv_ne⟩ := hinj
      -- Pick w with (f w).1 ≠ (f u).1 (either a0 or b0 works since (f a0).1 ≠ (f b0).1)
      obtain ⟨w, hwu⟩ : ∃ w : Fin q, (f w).1 ≠ (f u).1 := by
        by_cases ha : (f a0).1 ≠ (f u).1
        · exact ⟨a0, ha⟩
        · exact ⟨b0, fun h => hne0 ((not_not.mp ha).trans h.symm)⟩
      have hwv : (f w).1 ≠ (f v).1 := by rw [← huv_eq]; exact hwu
      have hne_uw : u ≠ w := fun h => hwu (congrArg (fun t => (f t).1) h.symm)
      have hne_vw : v ≠ w := fun h => hwv (congrArg (fun t => (f t).1) h.symm)
      have hcol : (lexProd C1 C2).get (f u) (f w) (f.injective'.ne hne_uw)
          = (lexProd C1 C2).get (f v) (f w) (f.injective'.ne hne_vw) := by
        have h1u : (f u).1 ≠ (f w).1 := hwu.symm
        have h1v : (f v).1 ≠ (f w).1 := hwv.symm
        simp only [lexProd, EdgeLabeling.get_mk, dite_eq_left h1u, dite_eq_left h1v]
        simp only [EdgeLabeling.get, huv_eq]
      have hsym := hf u w v w hne_uw hne_vw hcol
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨huv, _⟩ | ⟨huw, _⟩
      · exact huv_ne huv
      · exact hne_uw huw

/-- Iterated lexicographic power: given a balanced base colouring on `Fin N` with `N = d * m + 1`
avoiding rainbow `K_q`, every power `N ^ k` (`k ≥ 1`) admits a balanced `m`-colouring on
`Fin (N ^ k)` avoiding rainbow `K_q`. -/
theorem lexPower_exists {N m d q : ℕ} (hm : 0 < m) (hN : N = d * m + 1)
    (C0 : TopEdgeLabeling (Fin N) (Fin m))
    (hbal : IsBalancedDeg C0 d)
    (hno : ∀ f : (⊤ : SimpleGraph (Fin q)).Copy ⊤, ¬ IsRainbow f.toHom C0) :
    ∀ k : ℕ, 1 ≤ k →
      ∃ C : TopEdgeLabeling (Fin (N ^ k)) (Fin m),
        IsBalanced C ∧ ∀ f : (⊤ : SimpleGraph (Fin q)).Copy ⊤, ¬ IsRainbow f.toHom C := by
  intro k hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  suffices h : ∀ j : ℕ,
      ∃ C : TopEdgeLabeling (Fin (N ^ (j + 1))) (Fin m),
        IsBalancedDeg C ((N ^ (j + 1) - 1) / m) ∧
        ∀ f : (⊤ : SimpleGraph (Fin q)).Copy ⊤, ¬ IsRainbow f.toHom C by
    obtain ⟨C, hCb, hCn⟩ := h j
    exact ⟨C, hCb, hCn⟩
  intro j
  induction j with
  | zero =>
    refine ⟨C0.pullback (finCongr (pow_one N)).toEmbedding, ?_, ?_⟩
    · have hd : (N ^ 1 - 1) / m = d := by
        rw [pow_one, hN, Nat.add_sub_cancel, Nat.mul_div_cancel d hm]
      rw [hd]
      exact transport_isBalancedDeg (finCongr (pow_one N)) C0 d hbal
    · exact transport_noRainbow (finCongr (pow_one N)) C0 hno
  | succ j ih =>
    obtain ⟨Cj, hCjb, hCjn⟩ := ih
    let e1 : Fin (N ^ (j + 2)) ≃ Fin N × Fin (N ^ (j + 1)) :=
      (finCongr (by rw [pow_succ'])).trans finProdFinEquiv.symm
    let Cprod := lexProd C0 Cj
    refine ⟨Cprod.pullback e1.toEmbedding, ?_, ?_⟩
    · have hdiv : m ∣ (N ^ (j + 1) - 1) := by
        have hmod : N ^ (j + 1) ≡ 1 [MOD m] := by
          have hNmod : N ≡ 1 [MOD m] := by
            rw [hN, Nat.ModEq]
            simp [Nat.add_mod, Nat.mul_mod_left]
          simpa using hNmod.pow (j + 1)
        have hge : 1 ≤ N ^ (j + 1) := Nat.one_le_pow _ _ (by omega)
        exact (Nat.modEq_iff_dvd' hge).mp hmod.symm
      have hdeg : d * Fintype.card (Fin (N ^ (j + 1))) + (N ^ (j + 1) - 1) / m
          = (N ^ (j + 2) - 1) / m := by
        rw [Fintype.card_fin]
        obtain ⟨t, ht⟩ := hdiv
        have hge1 : 1 ≤ N ^ (j + 1) := Nat.one_le_pow _ _ (by omega)
        have hpow : N ^ (j + 2) - 1 = (d * N ^ (j + 1) + t) * m := by
          calc N ^ (j + 2) - 1
              = N * N ^ (j + 1) - 1 := by rw [pow_succ']
            _ = (d * m + 1) * N ^ (j + 1) - 1 := by rw [hN]
            _ = d * m * N ^ (j + 1) + (N ^ (j + 1) - 1) := by
                rw [add_mul, one_mul, Nat.add_sub_assoc hge1]
            _ = d * m * N ^ (j + 1) + m * t := by rw [ht]
            _ = (d * N ^ (j + 1) + t) * m := by ring
        rw [ht, hpow, Nat.mul_div_cancel_left t hm, Nat.mul_div_cancel _ hm]
      rw [← hdeg]
      exact transport_isBalancedDeg e1 Cprod _ (lexProd_isBalancedDeg C0 Cj d _ hbal hCjb)
    · exact transport_noRainbow e1 Cprod (lexProd_noRainbow C0 Cj hno hCjn)

/-- Master bridge to `¬ HasRainbowProperty (⊤ : SimpleGraph (Fin q))`:
one balanced base colouring on `Fin N` (`N = d * q.choose 2 + 1`, `d ≥ 1`) avoiding rainbow `K_q`
refutes `HasRainbowProperty (⊤ : SimpleGraph (Fin q))`. -/
theorem not_hasRainbowProperty_of_base {q N d : ℕ} (hq : 2 ≤ q) (hd : 1 ≤ d)
    (hN : N = d * q.choose 2 + 1)
    (C0 : TopEdgeLabeling (Fin N) (Fin (q.choose 2)))
    (hbal : IsBalancedDeg C0 d)
    (hno : ∀ f : (⊤ : SimpleGraph (Fin q)).Copy ⊤, ¬ IsRainbow f.toHom C0) :
    ¬ HasRainbowProperty (⊤ : SimpleGraph (Fin q)) := by
  intro hRP
  unfold HasRainbowProperty at hRP
  rw [Filter.eventually_atTop] at hRP
  obtain ⟨M, hM⟩ := hRP
  have hm : 0 < q.choose 2 := Nat.choose_pos hq
  have hN2 : 2 ≤ N := by nlinarith
  -- Choose k = M + 1 so N ^ k ≥ 2 ^ (M + 1) > M
  let k := M + 1
  have hNk_ge : M ≤ N ^ k := by
    have h1 : k < 2 ^ k := Nat.lt_two_pow_self
    have h2 : 2 ^ k ≤ N ^ k := Nat.pow_le_pow_left hN2 k
    omega
  have hNk_mod : N ^ k ≡ 1 [MOD (⊤ : SimpleGraph (Fin q)).edgeSet.ncard] := by
    rw [top_fin_edgeSet_ncard]
    have hNmod : N ≡ 1 [MOD q.choose 2] := by
      rw [hN, Nat.ModEq]
      simp [Nat.add_mod, Nat.mul_mod_left]
    simpa using hNmod.pow k
  obtain ⟨C, hCbal, hCno⟩ := lexPower_exists hm hN C0 hbal hno k (by omega)
  -- Transport colour type `Fin (q.choose 2)` to `Fin ((⊤ : SimpleGraph (Fin q)).edgeSet.ncard)`
  let ec : Fin (q.choose 2) ≃ Fin ((⊤ : SimpleGraph (Fin q)).edgeSet.ncard) :=
    finCongr (top_fin_edgeSet_ncard q).symm
  let C' : TopEdgeLabeling (Fin (N ^ k)) (Fin ((⊤ : SimpleGraph (Fin q)).edgeSet.ncard)) :=
    C.compRight ec
  have hC'bal : IsBalanced C' := by
    intro i v
    have heq : (C'.labelGraph i).neighborSet v = (C.labelGraph (ec.symm i)).neighborSet v := by
      ext w
      simp only [SimpleGraph.mem_neighborSet, TopEdgeLabeling.labelGraph_adj, C',
        EdgeLabeling.compRight_get]
      constructor
      · rintro ⟨hne, hc⟩; exact ⟨hne, by rw [← hc, Equiv.symm_apply_apply]⟩
      · rintro ⟨hne, hc⟩; exact ⟨hne, by rw [hc, Equiv.apply_symm_apply]⟩
    rw [heq, hCbal (ec.symm i) v, top_fin_edgeSet_ncard]
  obtain ⟨f, hf⟩ := hM (N ^ k) hNk_ge hNk_mod C' hC'bal
  apply hCno f
  intro e1 e2 heq
  apply hf
  show ec (C (f.toHom.mapEdgeSet e1)) = ec (C (f.toHom.mapEdgeSet e2))
  exact congrArg ec heq

end Erdos811
