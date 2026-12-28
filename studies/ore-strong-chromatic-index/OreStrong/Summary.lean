import OreStrong.Universal

/-!
# Summary

* `χ'_s(K_{p,q}) = pq` for all `p, q` (sharpness of Adnan–Wang Conjecture 1.1).
* For Ore-degree `θ = 7`, three graphs attain `χ'_s = 12 = ⌊7²/4⌋`: `K_{3,4}` and the two
  14-vertex blow-ups of the 8-cycle with weights `(1,2,3,1,1,2,3,1)` and `(2,2,2,1,2,2,2,1)`.
  The blow-ups have two non-conflicting edges, so they are not complete bipartite.
* For every `θ` from 4 to 10 an 8-cycle blow-up attains `⌊θ²/4⌋`.

These are the checked instances (`summary`).  `summary_universal` collects the general theorems:

* the blow-up `L(a,b,c,d)` has Ore-degree `a+b+c+d` and `χ'_s = (a+c)(b+d)` for all positive
  `a, b, c, d`, and it is connected and bipartite but not complete bipartite;
* for every `θ ≥ 4` such a graph attains `⌊θ²/4⌋`;
* strong colourings pull back along covering maps, and covers of connected graphs inherit the
  bound `χ'_s ≤ ⌊θ²/4⌋`.

None of this proves Conjecture 1.1, which is an upper bound for all bipartite graphs.
-/

namespace OreStrong

theorem summary :
    (∀ p q k, StrongColorable (complete p q) k ↔ p * q ≤ k) ∧
    Extremal (complete 3 4) (completeSide 3) 7 ∧
    Extremal (lift 1 2 3 1) (liftSide 1 2 3 1) 7 ∧
    Extremal (lift 2 2 2 1) (liftSide 2 2 2 1) 7 ∧
    (lift 1 2 3 1).length = 24 ∧ HasFreePair (lift 1 2 3 1) ∧
    Extremal (lift 1 1 1 1) (liftSide 1 1 1 1) 4 ∧
    Extremal (lift 1 1 2 1) (liftSide 1 1 2 1) 5 ∧
    Extremal (lift 1 2 2 1) (liftSide 1 2 2 1) 6 ∧
    Extremal (lift 2 2 2 2) (liftSide 2 2 2 2) 8 ∧
    Extremal (lift 1 3 3 2) (liftSide 1 3 3 2) 9 ∧
    Extremal (lift 2 3 3 2) (liftSide 2 3 3 2) 10 :=
  ⟨complete_exact, K34_extremal, lift7_extremal, lift7b_extremal, lift7_size, lift7_free,
   lift4_extremal, lift5_extremal, lift6_extremal, lift8_extremal, lift9_extremal,
   lift10_extremal⟩

/-- `E` is a simple connected bipartite graph, not complete bipartite, in which every edge has
degree sum `θ`, with Ore-degree `θ` and strong chromatic index exactly `m`. -/
def NoncompleteExact (E : List Edge) (side : Nat → Bool) (θ m : Nat) : Prop :=
  simpleB E = true ∧ bipartiteB E side = true ∧ Connected E ∧ ¬ IsCompleteBipartite E ∧
  (∀ u v, Adj E u v → deg E u + deg E v = θ) ∧ ore E = θ ∧ (∀ k, StrongColorable E k ↔ m ≤ k)

theorem summary_universal :
    (∀ a b c d : Nat, 1 ≤ a → 1 ≤ b → 1 ≤ c → 1 ≤ d →
      NoncompleteExact (L a b c d) (liftSide a b c d) (a + b + c + d) ((a + c) * (b + d)) ∧
      (∀ v, IsVertex (L a b c d) v ↔ v < 2 * (a + b + c + d)) ∧
      (L a b c d).length = 2 * ((a + c) * (b + d))) ∧
    (∀ θ : Nat, 4 ≤ θ → NoncompleteExact (Ltheta θ) (LthetaSide θ) θ (θ * θ / 4)) ∧
    (∀ (G H : List Edge) (f : Nat → Nat), IsCover G H f → simpleB G = true → simpleB H = true →
      (∀ v, IsVertex G v → deg G v = deg H (f v)) ∧ ore G ≤ ore H ∧
      (EdgeSurj G H f → ore G = ore H) ∧
      (∀ k g, IsStrongFn H k g → IsStrongFn G k (fun u v => g (f u) (f v))) ∧
      (∀ k, StrongColorable H k → StrongColorable G k) ∧
      (Connected H → OreBound H → OreBound G)) := by
  refine ⟨fun a b c d ha hb hc hd => ⟨⟨L_simple a b c d, L_bipartite a b c d,
    L_connected ha hb hc hd, L_not_complete_bipartite ha hb hc hd,
    fun _ _ h => L_ore_degree a b c d h, L_ore ha hb hc hd, L_exact a b c d⟩,
    L_vertex_iff ha hb hc hd, L_length a b c d⟩, fun θ hθ => ?_, fun G H f hf hG hH => ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, _⟩ := noncomplete_extremal_all_theta θ hθ
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  · exact ⟨fun _ hv => hf.deg_eq hG hH hv, hf.ore_le hG hH, hf.ore_eq hG hH,
      fun _ _ hg => strong_coloring_pullback hf hH hg, fun _ h => hf.strongColorable hG hH h,
      hf.oreBound_of_connected hG hH⟩

end OreStrong
