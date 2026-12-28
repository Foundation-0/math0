/-
  Unrestricted mod-p² lifts with extra terms, p prime.

  Base terms are lifted as (u+p·x, v+p·y, w+p·z); extra terms are ARBITRARY integer rank-one
  terms (no divisibility assumption). If the total agrees with T mod p² and the base terms agree
  with T mod p with defect β (eval B − T = p·β), then the extra terms sum to p·E with
  E ≡ −(β + J(δ)) (mod p), and every flattening of E has rank mod p at most the number of
  extra terms. Hence a lower bound μ on the flattening rank over the coset −(β + im J)
  excludes lifts with fewer than μ extra terms. (For p = 2 the sign is irrelevant.)
-/
import PrimeModP2Lifting.Matrix

namespace PrimeModP2Lifting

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

/-- Extra rank-one terms summing to p·E: the mode-1 flattening of E has rank ≤ |X| mod p. -/
theorem extra_terms_flat1_rank_le {p : Nat} (hp : IsPrime p) (X : List Term) (E : Tensor)
    (h : ∀ i j k, eval X i j k = p * E i j k) : PRankLe p (flat1 E) X.length := by
  have := prime_divisible_sum_rank_le hp (X.map Term.fl1) (flat1 E) (fun i jk => by
    obtain ⟨j, k⟩ := jk
    rw [eval_fl1]; exact h i j k)
  rw [List.length_map] at this; exact this

/-- mode-2 version -/
theorem extra_terms_flat2_rank_le {p : Nat} (hp : IsPrime p) (X : List Term) (E : Tensor)
    (h : ∀ i j k, eval X i j k = p * E i j k) : PRankLe p (flat2 E) X.length := by
  have := prime_divisible_sum_rank_le hp (X.map Term.fl2) (flat2 E) (fun j ik => by
    obtain ⟨i, k⟩ := ik
    rw [eval_fl2]; exact h i j k)
  rw [List.length_map] at this; exact this

/-- mode-3 version -/
theorem extra_terms_flat3_rank_le {p : Nat} (hp : IsPrime p) (X : List Term) (E : Tensor)
    (h : ∀ i j k, eval X i j k = p * E i j k) : PRankLe p (flat3 E) X.length := by
  have := prime_divisible_sum_rank_le hp (X.map Term.fl3) (flat3 E) (fun k ij => by
    obtain ⟨i, j⟩ := ij
    rw [eval_fl3]; exact h i j k)
  rw [List.length_map] at this; exact this

/-! ### the lift theorem -/

/-- entrywise content of a mod-p² lift: the extra terms are p·E with E ≡ −(β + J) mod p -/
theorem lift_entry {p : Nat} (P : List Pert) (X : List Term) (T β : Tensor) (i j k : Nat)
    (hlift : (p : Int) ^ 2 ∣ eval (liftedL p P ++ X) i j k - T i j k)
    (hbase : eval (baseL P) i j k - T i j k = p * β i j k) :
    ∃ e : Int, eval X i j k = p * e ∧ (p : Int) ∣ e + (β i j k + jacL P i j k) := by
  obtain ⟨c, hc⟩ := hlift
  rw [eval_append, lift_expand, Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul] at hc
  refine ⟨p * c - β i j k - jacL P i j k - p * quadL p P i j k, ?_, c - quadL p P i j k, ?_⟩
  · simp only [Int.mul_sub, ← Int.mul_assoc]
    omega
  · rw [Int.mul_sub]
    omega

/-- **Unrestricted mod-p² lift bound.** -/
theorem unrestricted_mod_p2_lift_bound {p : Nat} (hp : IsPrime p) (P : List Pert)
    (X : List Term) (T β : Tensor)
    (hlift : ∀ i j k, (p : Int) ^ 2 ∣ eval (liftedL p P ++ X) i j k - T i j k)
    (hbase : ∀ i j k, eval (baseL P) i j k - T i j k = p * β i j k) :
    (∀ i j k, (p : Int) ∣ eval X i j k) ∧
    ∃ E : Tensor, (∀ i j k, eval X i j k = p * E i j k) ∧
      (∀ i j k, (p : Int) ∣ E i j k + (β i j k + jacL P i j k)) ∧
      PRankLe p (flat1 E) X.length ∧ PRankLe p (flat2 E) X.length ∧
      PRankLe p (flat3 E) X.length := by
  have key := fun i j k => lift_entry P X T β i j k (hlift i j k) (hbase i j k)
  let E : Tensor := fun i j k => Classical.choose (key i j k)
  have hE : ∀ i j k, eval X i j k = p * E i j k :=
    fun i j k => (Classical.choose_spec (key i j k)).1
  exact ⟨fun i j k => ⟨E i j k, hE i j k⟩, E, hE,
    fun i j k => (Classical.choose_spec (key i j k)).2,
    extra_terms_flat1_rank_le hp X E hE, extra_terms_flat2_rank_le hp X E hE,
    extra_terms_flat3_rank_le hp X E hE⟩

/-- **No lift below the coset flattening rank.** If, for every choice of perturbations of the
base terms `B`, no tensor of the coset −(β + J(δ)) + p·(anything) has mode-`m` flattening of
rank ≤ Δ mod p, then no unrestricted mod-p² lift with at most Δ extra integer rank-one terms
exists. -/
theorem no_lift_of_mu_gt_p {p : Nat} (hp : IsPrime p) (B : List Term) (T β : Tensor) (m Δ : Nat)
    (hbase : ∀ i j k, eval B i j k - T i j k = p * β i j k)
    (hmu : ∀ P : List Pert, baseL P = B → ∀ E : Tensor,
      (∀ i j k, (p : Int) ∣ E i j k + (β i j k + jacL P i j k)) →
        ¬ PRankLe p (flatten m E) Δ) :
    ¬ ∃ (P : List Pert) (X : List Term), baseL P = B ∧ X.length ≤ Δ ∧
      ∀ i j k, (p : Int) ^ 2 ∣ eval (liftedL p P ++ X) i j k - T i j k := by
  intro hex
  obtain ⟨P, X, hB, hlen, hlift⟩ := hex
  subst hB
  obtain ⟨_, E, _, hcos, h1, h2, h3⟩ := unrestricted_mod_p2_lift_bound hp P X T β hlift hbase
  apply hmu P rfl E hcos
  have hm : PRankLe p (flatten m E) X.length := by
    match m with
    | 0 => exact h1
    | 1 => exact h2
    | _ + 2 => exact h3
  exact PRankLe_mono hm hlen

/-- Δ = 1: coset flattening rank ≥ 2 in some mode excludes rank R + 1 lifts mod p². -/
theorem no_unrestricted_mod_p2_lift_R_plus_1 {p : Nat} (hp : IsPrime p) (B : List Term)
    (T β : Tensor) (m : Nat)
    (hbase : ∀ i j k, eval B i j k - T i j k = p * β i j k)
    (hmu : ∀ P : List Pert, baseL P = B → ∀ E : Tensor,
      (∀ i j k, (p : Int) ∣ E i j k + (β i j k + jacL P i j k)) →
        ¬ PRankLe p (flatten m E) 1) :
    ¬ ∃ (P : List Pert) (X : List Term), baseL P = B ∧ X.length ≤ 1 ∧
      ∀ i j k, (p : Int) ^ 2 ∣ eval (liftedL p P ++ X) i j k - T i j k :=
  no_lift_of_mu_gt_p hp B T β m 1 hbase hmu

/-- Δ = 2: coset flattening rank ≥ 3 in some mode excludes rank R + 2 lifts mod p². -/
theorem no_unrestricted_mod_p2_lift_R_plus_2 {p : Nat} (hp : IsPrime p) (B : List Term)
    (T β : Tensor) (m : Nat)
    (hbase : ∀ i j k, eval B i j k - T i j k = p * β i j k)
    (hmu : ∀ P : List Pert, baseL P = B → ∀ E : Tensor,
      (∀ i j k, (p : Int) ∣ E i j k + (β i j k + jacL P i j k)) →
        ¬ PRankLe p (flatten m E) 2) :
    ¬ ∃ (P : List Pert) (X : List Term), baseL P = B ∧ X.length ≤ 2 ∧
      ∀ i j k, (p : Int) ^ 2 ∣ eval (liftedL p P ++ X) i j k - T i j k :=
  no_lift_of_mu_gt_p hp B T β m 2 hbase hmu

/-! ### specializations -/

/-- p = 2 (modulus 4); mod 2 the sign of the coset is irrelevant, so it is stated as
E ≡ β + J(δ). -/
theorem unrestricted_mod4_lift_bound (P : List Pert) (X : List Term) (T β : Tensor)
    (hlift : ∀ i j k, 4 ∣ eval (liftedL 2 P ++ X) i j k - T i j k)
    (hbase : ∀ i j k, eval (baseL P) i j k - T i j k = 2 * β i j k) :
    (∀ i j k, 2 ∣ eval X i j k) ∧
    ∃ E : Tensor, (∀ i j k, eval X i j k = 2 * E i j k) ∧
      (∀ i j k, 2 ∣ E i j k - (β i j k + jacL P i j k)) ∧
      PRankLe 2 (flat1 E) X.length ∧ PRankLe 2 (flat2 E) X.length ∧
      PRankLe 2 (flat3 E) X.length := by
  obtain ⟨h0, E, h1, h2, h3⟩ := unrestricted_mod_p2_lift_bound prime_two P X T β hlift hbase
  exact ⟨h0, E, h1, fun i j k => by have := h2 i j k; omega, h3⟩

/-- p = 3 (modulus 9): the extra terms are 3·E with E ≡ −(β + J(δ)) mod 3. -/
theorem unrestricted_mod9_lift_bound (P : List Pert) (X : List Term) (T β : Tensor)
    (hlift : ∀ i j k, 9 ∣ eval (liftedL 3 P ++ X) i j k - T i j k)
    (hbase : ∀ i j k, eval (baseL P) i j k - T i j k = 3 * β i j k) :
    (∀ i j k, 3 ∣ eval X i j k) ∧
    ∃ E : Tensor, (∀ i j k, eval X i j k = 3 * E i j k) ∧
      (∀ i j k, 3 ∣ E i j k + (β i j k + jacL P i j k)) ∧
      PRankLe 3 (flat1 E) X.length ∧ PRankLe 3 (flat2 E) X.length ∧
      PRankLe 3 (flat3 E) X.length :=
  unrestricted_mod_p2_lift_bound prime_three P X T β hlift hbase

end PrimeModP2Lifting
