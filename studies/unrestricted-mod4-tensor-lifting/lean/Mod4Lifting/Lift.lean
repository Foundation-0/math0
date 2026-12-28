/-
  Unrestricted mod-4 lifts with extra terms.

  Base terms are lifted as (u+2x, v+2y, w+2z); extra terms are ARBITRARY integer rank-one
  terms (no evenness assumption). If the total agrees with T mod 4 and the base terms agree
  with T mod 2 with parity defect β, then the extra terms sum to an even tensor 2E with
  E ≡ β + J(δ) (mod 2), and every flattening of E has F2-rank at most the number of extra
  terms. Hence a lower bound μ on the flattening rank over the coset β + im J excludes
  lifts with fewer than μ extra terms.
-/
import Mod4Lifting.Matrix
import Mod4Lifting.Rank1

namespace Mod4Lifting

/-! ### flattenings -/

def flat1 (E : Tensor) : Nat → Nat × Nat → Int := fun i jk => E i jk.1 jk.2
def flat2 (E : Tensor) : Nat → Nat × Nat → Int := fun j ik => E ik.1 j ik.2
def flat3 (E : Tensor) : Nat → Nat × Nat → Int := fun k ij => E ij.1 ij.2 k

def flatten (m : Nat) (E : Tensor) : Nat → Nat × Nat → Int :=
  match m with
  | 0 => flat1 E
  | 1 => flat2 E
  | _ + 2 => flat3 E

def Term.fl1 (t : Term) : (Nat → Int) × (Nat × Nat → Int) := (t.u, fun jk => t.v jk.1 * t.w jk.2)
def Term.fl2 (t : Term) : (Nat → Int) × (Nat × Nat → Int) := (t.v, fun ik => t.u ik.1 * t.w ik.2)
def Term.fl3 (t : Term) : (Nat → Int) × (Nat × Nat → Int) := (t.w, fun ij => t.u ij.1 * t.v ij.2)

theorem msum_map_eq {γ α β : Type} (X : List γ) (g : γ → (α → Int) × (β → Int)) (f : γ → Int)
    (a : α) (b : β) (h : ∀ t, (g t).1 a * (g t).2 b = f t) : msum (X.map g) a b = LS X f := by
  induction X with
  | nil => rfl
  | cons t X ih => rw [List.map_cons, msum_cons, LS_cons, ih, h]

theorem eval_fl1 (X : List Term) (i j k : Nat) :
    msum (X.map Term.fl1) i (j, k) = eval X i j k :=
  msum_map_eq X Term.fl1 (fun t => t.ten i j k) i (j, k) (fun t => by
    simp only [Term.fl1, Term.ten, Int.mul_assoc])

theorem eval_fl2 (X : List Term) (i j k : Nat) :
    msum (X.map Term.fl2) j (i, k) = eval X i j k :=
  msum_map_eq X Term.fl2 (fun t => t.ten i j k) j (i, k) (fun t => by
    simp only [Term.fl2, Term.ten]; grind)

theorem eval_fl3 (X : List Term) (i j k : Nat) :
    msum (X.map Term.fl3) k (i, j) = eval X i j k :=
  msum_map_eq X Term.fl3 (fun t => t.ten i j k) k (i, j) (fun t => by
    simp only [Term.fl3, Term.ten]; grind)

/-- Extra rank-one terms summing to 2E: the mode-1 flattening of E has F2-rank ≤ |X|. -/
theorem extra_terms_flat1_rank_le (X : List Term) (E : Tensor)
    (h : ∀ i j k, eval X i j k = 2 * E i j k) : F2RankLe (flat1 E) X.length := by
  have := even_sum_halves_rank_le (X.map Term.fl1) (flat1 E) (fun i jk => by
    obtain ⟨j, k⟩ := jk
    rw [eval_fl1]; exact h i j k)
  rw [List.length_map] at this; exact this

/-- mode-2 version -/
theorem extra_terms_flat2_rank_le (X : List Term) (E : Tensor)
    (h : ∀ i j k, eval X i j k = 2 * E i j k) : F2RankLe (flat2 E) X.length := by
  have := even_sum_halves_rank_le (X.map Term.fl2) (flat2 E) (fun j ik => by
    obtain ⟨i, k⟩ := ik
    rw [eval_fl2]; exact h i j k)
  rw [List.length_map] at this; exact this

/-- mode-3 version -/
theorem extra_terms_flat3_rank_le (X : List Term) (E : Tensor)
    (h : ∀ i j k, eval X i j k = 2 * E i j k) : F2RankLe (flat3 E) X.length := by
  have := even_sum_halves_rank_le (X.map Term.fl3) (flat3 E) (fun k ij => by
    obtain ⟨i, j⟩ := ij
    rw [eval_fl3]; exact h i j k)
  rw [List.length_map] at this; exact this

/-! ### the lift theorem -/

/-- **Unrestricted lift bound.** -/
theorem unrestricted_lift_bound (P : List Pert) (X : List Term) (T β : Tensor)
    (hlift : ∀ i j k, 4 ∣ eval (liftedL P ++ X) i j k - T i j k)
    (hbase : ∀ i j k, eval (baseL P) i j k - T i j k = 2 * β i j k) :
    (∀ i j k, 2 ∣ eval X i j k) ∧
    ∃ E : Tensor, (∀ i j k, eval X i j k = 2 * E i j k) ∧
      (∀ i j k, 2 ∣ E i j k - (β i j k + jacL P i j k)) ∧
      F2RankLe (flat1 E) X.length ∧ F2RankLe (flat2 E) X.length ∧
      F2RankLe (flat3 E) X.length := by
  have key : ∀ i j k, 2 ∣ eval X i j k ∧ 2 ∣ eval X i j k / 2 - (β i j k + jacL P i j k) := by
    intro i j k
    have h1 := hlift i j k
    rw [eval_append, lift_expand] at h1
    have h2 := hbase i j k
    omega
  have hE : ∀ i j k, eval X i j k = 2 * (eval X i j k / 2) :=
    fun i j k => (Int.mul_ediv_cancel' (key i j k).1).symm
  exact ⟨fun i j k => (key i j k).1, fun i j k => eval X i j k / 2, hE,
    fun i j k => (key i j k).2, extra_terms_flat1_rank_le X _ hE,
    extra_terms_flat2_rank_le X _ hE, extra_terms_flat3_rank_le X _ hE⟩

/-- **No lift below the coset flattening rank.** If, for every choice of perturbations of the
base terms `B`, no tensor of the coset β + J(δ) + 2·(anything) has mode-`m` flattening of
F2-rank ≤ Δ, then no unrestricted lift with at most Δ extra integer rank-one terms exists. -/
theorem no_lift_of_mu_gt (B : List Term) (T β : Tensor) (m Δ : Nat)
    (hbase : ∀ i j k, eval B i j k - T i j k = 2 * β i j k)
    (hmu : ∀ P : List Pert, baseL P = B → ∀ E : Tensor,
      (∀ i j k, 2 ∣ E i j k - (β i j k + jacL P i j k)) → ¬ F2RankLe (flatten m E) Δ) :
    ¬ ∃ (P : List Pert) (X : List Term), baseL P = B ∧ X.length ≤ Δ ∧
      ∀ i j k, 4 ∣ eval (liftedL P ++ X) i j k - T i j k := by
  intro hex
  obtain ⟨P, X, hB, hlen, hlift⟩ := hex
  subst hB
  obtain ⟨_, E, _, hcos, h1, h2, h3⟩ := unrestricted_lift_bound P X T β hlift hbase
  apply hmu P rfl E hcos
  have hm : F2RankLe (flatten m E) X.length := by
    match m with
    | 0 => exact h1
    | 1 => exact h2
    | _ + 2 => exact h3
  exact F2RankLe_mono hm hlen

/-- Δ = 1: coset flattening rank ≥ 2 in some mode excludes rank R + 1 lifts. -/
theorem no_unrestricted_lift_R_plus_1 (B : List Term) (T β : Tensor) (m : Nat)
    (hbase : ∀ i j k, eval B i j k - T i j k = 2 * β i j k)
    (hmu : ∀ P : List Pert, baseL P = B → ∀ E : Tensor,
      (∀ i j k, 2 ∣ E i j k - (β i j k + jacL P i j k)) → ¬ F2RankLe (flatten m E) 1) :
    ¬ ∃ (P : List Pert) (X : List Term), baseL P = B ∧ X.length ≤ 1 ∧
      ∀ i j k, 4 ∣ eval (liftedL P ++ X) i j k - T i j k :=
  no_lift_of_mu_gt B T β m 1 hbase hmu

/-- Δ = 2: coset flattening rank ≥ 3 in some mode excludes rank R + 2 lifts. -/
theorem no_unrestricted_lift_R_plus_2 (B : List Term) (T β : Tensor) (m : Nat)
    (hbase : ∀ i j k, eval B i j k - T i j k = 2 * β i j k)
    (hmu : ∀ P : List Pert, baseL P = B → ∀ E : Tensor,
      (∀ i j k, 2 ∣ E i j k - (β i j k + jacL P i j k)) → ¬ F2RankLe (flatten m E) 2) :
    ¬ ∃ (P : List Pert) (X : List Term), baseL P = B ∧ X.length ≤ 2 ∧
      ∀ i j k, 4 ∣ eval (liftedL P ++ X) i j k - T i j k :=
  no_lift_of_mu_gt B T β m 2 hbase hmu

/-! ### sharpness of the halving bound -/

def unitVec (n : Nat) : Nat → Int := fun i => if i = n then 1 else 0

def sharpX : List Term :=
  [⟨fun i => 2 * unitVec 0 i, unitVec 0, unitVec 0⟩, ⟨fun i => 2 * unitVec 1 i, unitVec 1, unitVec 1⟩]

def sharpE : Tensor := fun i j k =>
  unitVec 0 i * unitVec 0 j * unitVec 0 k + unitVec 1 i * unitVec 1 j * unitVec 1 k

/-- Two extra terms 2·e₀⊗e₀⊗e₀ + 2·e₁⊗e₁⊗e₁ halve to a tensor whose mode-1 flattening has
F2-rank exactly 2 (≤ 2 by `extra_terms_flat1_rank_le`, not ≤ 1 here). -/
theorem delta_bound_sharp :
    sharpX.length = 2 ∧ (∀ i j k, eval sharpX i j k = 2 * sharpE i j k) ∧
      F2RankLe (flat1 sharpE) 2 ∧ ¬ F2RankLe (flat1 sharpE) 1 := by
  have hev : ∀ i j k, eval sharpX i j k = 2 * sharpE i j k := by
    intro i j k
    show 2 * unitVec 0 i * unitVec 0 j * unitVec 0 k +
        (2 * unitVec 1 i * unitVec 1 j * unitVec 1 k + 0) =
      2 * (unitVec 0 i * unitVec 0 j * unitVec 0 k + unitVec 1 i * unitVec 1 j * unitVec 1 k)
    simp only [Int.mul_assoc]
    omega
  refine ⟨rfl, hev, extra_terms_flat1_rank_le sharpX sharpE hev, ?_⟩
  intro hr
  obtain ⟨L, hlen, hL⟩ := hr
  have a := hL 0 (0, 0)
  have b := hL 1 (1, 1)
  have c := hL 0 (1, 1)
  have v1 : flat1 sharpE 0 (0, 0) = 1 := by decide
  have v2 : flat1 sharpE 1 (1, 1) = 1 := by decide
  have v3 : flat1 sharpE 0 (1, 1) = 0 := by decide
  rcases L with _ | ⟨p, _ | ⟨q, rest⟩⟩
  · rw [msum_nil] at a; omega
  · rw [msum_cons, msum_nil] at a b c
    have ha : ¬ 2 ∣ p.1 0 * p.2 (0, 0) := by omega
    have hb : ¬ 2 ∣ p.1 1 * p.2 (1, 1) := by omega
    have hc : 2 ∣ p.1 0 * p.2 (1, 1) := by omega
    rcases (two_dvd_mul_iff _ _).1 hc with h | h
    · exact ha ((two_dvd_mul_iff _ _).2 (Or.inl h))
    · exact hb ((two_dvd_mul_iff _ _).2 (Or.inr h))
  · simp at hlen

end Mod4Lifting
