/-
The quadratic key on the Hodge-primitive lattice `H₀^⊥` of `E × E`:
square completion with a scaling parameter, `k²`-scaling, the squeeze
`q(v₀) ≤ q(v) = q(v₀) + (4d - t²)w²/2`, and why the gap must be strict.

Here `q = -Q` restricted to `H₀^⊥`, which is positive definite when
`4d > t²` (`NeronSeveri.hodge_index_H0`). All statements are cleared of
denominators.
-/
import NeronSeveri

namespace PrimitiveKey

open NeronSeveri

theorem bil_add_right (t d : Int) (x y z : V4) :
    bil t d x (y + z) = bil t d x y + bil t d x z := by
  simp only [bil, add_f1, add_f2, add_dg, add_gr]; grind

theorem bil_smul_right (t d k : Int) (x y : V4) :
    bil t d x (smul k y) = k * bil t d x y := by
  simp only [bil, smul_f1, smul_f2, smul_dg, smul_gr]; grind

/-- Quadratic expansion `Q(αx + βy) = α²Q(x) + 2αβB(x, y) + β²Q(y)`. -/
theorem Q_lin_comb (t d α β : Int) (x y : V4) :
    Q t d (smul α x + smul β y) =
      α * α * Q t d x + 2 * α * β * bil t d x y + β * β * Q t d y := by
  simp only [Q, bil, add_f1, add_f2, add_dg, add_gr, smul_f1, smul_f2, smul_dg, smul_gr]
  grind

/-- `k²`-scaling: `Q(kx) = k²Q(x)`. -/
theorem Q_smul (t d k : Int) (x : V4) : Q t d (smul k x) = k * k * Q t d x := by
  simp only [Q, bil, smul_f1, smul_f2, smul_dg, smul_gr]; grind

/-- Scalar form of the square completion, cleared of the division by `u`:
`(1 + hu)(a + hu·(a + 2kb + k²c)) = huk²c + ((1+hu)²a + 2(1+hu)huk·b + (huk)²c)`. -/
theorem square_completion_scalar (a b c h u k : Int) :
    (1 + h * u) * (a + h * u * (a + 2 * k * b + k * k * c)) =
      h * u * (k * k) * c +
        ((1 + h * u) * (1 + h * u) * a + 2 * (1 + h * u) * (h * u * k) * b
          + (h * u * k) * (h * u * k) * c) := by
  grind

/-- Square completion on the lattice:
`(1 + hu)(Q(z) + hu·Q(z + kv)) = huk²·Q(v) + Q((1 + hu)z + hukv)`. -/
theorem square_completion (t d h u k : Int) (z v : V4) :
    (1 + h * u) * (Q t d z + h * u * Q t d (smul 1 z + smul k v)) =
      h * u * (k * k) * Q t d v + Q t d (smul (1 + h * u) z + smul (h * u * k) v) := by
  rw [Q_lin_comb, Q_lin_comb]
  have := square_completion_scalar (Q t d z) (bil t d z v) (Q t d v) h u k
  grind

theorem H0perp_add (t d : Int) (x y : V4) (hx : bil t d H0 x = 0) (hy : bil t d H0 y = 0) :
    bil t d H0 (x + y) = 0 := by
  rw [bil_add_right, hx, hy]; rfl

theorem H0perp_smul (t d k : Int) (x : V4) (hx : bil t d H0 x = 0) :
    bil t d H0 (smul k x) = 0 := by
  rw [bil_smul_right, hx, Int.mul_zero]

theorem neg_Q_nonneg (t d : Int) (hD : 0 < disc t d) (x : V4) (hx : bil t d H0 x = 0) :
    0 ≤ -Q t d x := by
  by_cases h : x = ⟨0, 0, 0, 0⟩
  · subst h; simp [Q, bil]
  · have := hodge_index_H0 t d hD x hx h; omega

/-- The key inequality on `H₀^⊥`: for all integers `h, u, k` and `q = -Q`,
`huk²·q(v) ≤ (1 + hu)(q(z) + hu·q(z + kv))`. -/
theorem key_inequality (t d h u k : Int) (hD : 0 < disc t d)
    (z v : V4) (hz : bil t d H0 z = 0) (hv : bil t d H0 v = 0) :
    h * u * (k * k) * (-Q t d v) ≤
      (1 + h * u) * (-Q t d z + h * u * (-Q t d (smul 1 z + smul k v))) := by
  have e := square_completion t d h u k z v
  have hm : bil t d H0 (smul (1 + h * u) z + smul (h * u * k) v) = 0 :=
    H0perp_add t d _ _ (H0perp_smul t d _ z hz) (H0perp_smul t d _ v hv)
  have hn := neg_Q_nonneg t d hD _ hm
  grind

/-- `k²`-scaling torsion freeness with the sharp constant: a nonzero class of
`H₀^⊥` satisfies `-Q(kv) ≥ 2k²`. -/
theorem scaling_lower_bound (t d k : Int) (hD : 0 < disc t d) (v : V4)
    (hv : bil t d H0 v = 0) (hne : v ≠ ⟨0, 0, 0, 0⟩) : 2 * (k * k) ≤ -Q t d (smul k v) := by
  rw [Q_smul]
  have h2 := min_norm_two t d hD v hv hne
  have hk := sq_nonneg k
  have := Int.mul_le_mul_of_nonneg_left h2 hk
  grind

/-- Torsion freeness: `kv = 0` with `k ≠ 0` forces `v = 0`. -/
theorem torsion_free (k : Int) (hk : k ≠ 0) (v : V4) (h : smul k v = ⟨0, 0, 0, 0⟩) :
    v = ⟨0, 0, 0, 0⟩ := by
  obtain ⟨a, b, c, e⟩ := v
  simp only [smul, V4.mk.injEq, Int.mul_eq_zero] at h ⊢
  omega

/-- The squeeze: `4q(v) = q(2v - w·2R) + 2(4d - t²)w²`, where `2v - w·2R` lies in
the old lattice (`gr = 0`) and is orthogonal to `2R`. -/
theorem squeeze (t d : Int) (v : V4) :
    -(4 * Q t d v) = -Q t d (smul 2 v - smul v.gr (twoR t d)) + 2 * disc t d * (v.gr * v.gr) ∧
    (smul 2 v - smul v.gr (twoR t d)).gr = 0 ∧
    bil t d (smul 2 v - smul v.gr (twoR t d)) (twoR t d) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [Q, bil, smul_f1, smul_f2, smul_dg, smul_gr, sub_f1, sub_f2, sub_dg, sub_gr,
      twoR, disc]; grind
  · simp only [smul_gr, sub_gr, twoR]; grind
  · simp only [bil, smul_f1, smul_f2, smul_dg, smul_gr, sub_f1, sub_f2, sub_dg, sub_gr, twoR]
    grind

/-- A strict gap excludes a relation: if `N > 0`, `C < q` and the witness bound
gives `N·q ≤ N·C`, there is no such witness. -/
theorem strict_gap_excludes (q C N : Int) (hN : 0 < N) (hgap : C < q) (hb : N * q ≤ N * C) :
    False := by
  have := Int.mul_lt_mul_of_pos_left hgap hN
  omega

/-- Strictness is necessary: with `h = u = 1`, `k = 2` and `z = -v` the square
completion is an equality, `2(Q(-v) + Q(-v + 2v)) = 4Q(v)`, so the budget
`C = q(v)` is met by every class and no injectivity can follow. -/
theorem equality_witness (t d : Int) (v : V4) :
    (1 + 1 * 1) * (Q t d (smul (-1) v) + 1 * 1 * Q t d (smul 1 (smul (-1) v) + smul 2 v)) =
      1 * 1 * (2 * 2) * Q t d v := by
  simp only [Q, bil, smul_f1, smul_f2, smul_dg, smul_gr, add_f1, add_f2, add_dg, add_gr]
  grind

end PrimitiveKey
