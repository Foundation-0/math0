/-
SPDX-License-Identifier: MIT

Part D: Zero-log rational `RatBetTree` finite supermartingale hitting bound (a finite form of
Ville's inequality), an e-process bet-step lemma, and exact rational periodicity facts for
linear recurrences with characteristic roots that are roots of unity of order p ∈ {2, 3, 4, 6}.

Scope notes on periodicity:
- p ∈ {3, 4, 6}: genuine second-order Chebyshev recurrences
  `x_{k+2} - 2cos(2π/p) x_{k+1} + x_k = 0` with `2cos(2π/p) ∈ {-1, 0, 1}`.
- p = 2: `period2_chebyshev_periodic` uses the FIRST-ORDER recurrence `x_{k+1} + x_k = 0`
  (root `λ = -1`). The second-order Chebyshev recurrence `x_{k+2} + 2x_{k+1} + x_k = 0`
  has the repeated root `-1`; its solutions `(a + bk)(-1)^k` are not periodic when `b ≠ 0`,
  so it is NOT covered.

Prior art (see `ATTRIBUTION.md`): Ville (1939); Ramdas, Grünwald, Vovk and Shafer on
e-processes; Chebyshev polynomials at rational angles; Prony / Hankel rank deficiency.

Uses only the axioms `propext` and `Quot.sound` (checked by `VerifyAxioms.lean`).
-/

import StrassenSpectrumDSI.RatQ

namespace StrassenSpectrumDSI

/-! ### Part D1: Zero-Log Rational `RatBetTree` Supermartingale Hitting Bound -/

/-- A finite rational betting / e-process tree with rational wealth at each node
and rational transition-probability-weighted children `(p_i, child_i)`. -/
inductive RatBetTree where
  | leaf (wealth : RatQ) : RatBetTree
  | branch (wealth : RatQ) (children : List (RatQ × RatBetTree)) : RatBetTree
  deriving Repr

namespace RatBetTree

def rootWealth : RatBetTree → RatQ
  | leaf w => w
  | branch w _ => w

def listSum : List RatQ → RatQ
  | [] => RatQ.zero
  | x :: xs => RatQ.add x (listSum xs)

theorem listSum_nonneg : ∀ {xs : List RatQ},
    (∀ x ∈ xs, RatQ.le RatQ.zero x) → RatQ.le RatQ.zero (listSum xs)
  | [], _ => RatQ.le_refl RatQ.zero
  | x :: xs, h =>
    RatQ.le_of_eqv_left (RatQ.add_zero RatQ.zero)
      (RatQ.add_le_add (h x (List.Mem.head xs))
        (listSum_nonneg (fun y hy => h y (List.Mem.tail x hy))))

theorem listSum_mul_left (c : RatQ) : ∀ (xs : List RatQ),
    RatQ.eqv (listSum (xs.map (fun x => RatQ.mul c x))) (RatQ.mul c (listSum xs))
  | [] => RatQ.eqv_symm (RatQ.mul_zero c)
  | x :: xs =>
    RatQ.eqv_trans
      (RatQ.add_congr (RatQ.eqv_refl _) (listSum_mul_left c xs))
      (RatQ.eqv_symm (RatQ.mul_add c x (listSum xs)))

/-- Exact stopped hitting probability: probability of reaching wealth `≥ T` at ANY node
along a root-to-leaf path (optional stopping at hitting time `τ_T`). -/
def hitProb (t : RatBetTree) (T : RatQ) : RatQ :=
  match t with
  | leaf w => if RatQ.le T w then RatQ.one else RatQ.zero
  | branch w cs =>
    if RatQ.le T w then
      RatQ.one
    else
      hitProbList cs T
where
  hitProbList : List (RatQ × RatBetTree) → RatQ → RatQ
    | [], _ => RatQ.zero
    | (p, c) :: rest, T => RatQ.add (RatQ.mul p (hitProb c T)) (hitProbList rest T)

/-- Exact stopped expected wealth `E[W_{τ_T ∧ N}]`. -/
def stoppedExpect (t : RatBetTree) (T : RatQ) : RatQ :=
  match t with
  | leaf w => w
  | branch w cs =>
    if RatQ.le T w then
      w
    else
      stoppedExpectList cs T
where
  stoppedExpectList : List (RatQ × RatBetTree) → RatQ → RatQ
    | [], _ => RatQ.zero
    | (p, c) :: rest, T => RatQ.add (RatQ.mul p (stoppedExpect c T)) (stoppedExpectList rest T)

/-- Expected one-step child root wealth `∑ p_i · W(c_i)`. -/
def childExpectedWealth : List (RatQ × RatBetTree) → RatQ
  | [] => RatQ.zero
  | (p, c) :: rest => RatQ.add (RatQ.mul p (rootWealth c)) (childExpectedWealth rest)

/-- Sum of child transition weights `∑ p_i`. -/
def childWeightSum : List (RatQ × RatBetTree) → RatQ
  | [] => RatQ.zero
  | (p, _) :: rest => RatQ.add p (childWeightSum rest)

/-- Structural nonnegative supermartingale predicate on a finite `RatBetTree`. -/
def IsValidSuperTree : RatBetTree → Prop
  | leaf w => RatQ.le RatQ.zero w
  | branch w cs =>
    RatQ.le RatQ.zero w ∧
    RatQ.eqv (childWeightSum cs) RatQ.one ∧
    RatQ.le (childExpectedWealth cs) w ∧
    IsValidChildren cs
where
  IsValidChildren : List (RatQ × RatBetTree) → Prop
    | [] => True
    | (p, c) :: rest => RatQ.le RatQ.zero p ∧ IsValidSuperTree c ∧ IsValidChildren rest

/-- A `RatBetTree` is a rational supermartingale bounded by initial stake `z` if
it is a valid nonnegative supermartingale tree with `rootWealth t ≤ z`. -/
def IsRatSupermartingale (t : RatBetTree) (z : RatQ) : Prop :=
  IsValidSuperTree t ∧ RatQ.le (rootWealth t) z

/-- Optional Stopping Lemma: for every valid supermartingale tree `t`,
`stoppedExpect t T ≤ rootWealth t`. -/
theorem stoppedExpect_le_root :
    ∀ (t : RatBetTree) (T : RatQ), IsValidSuperTree t → RatQ.le (stoppedExpect t T) (rootWealth t)
  | leaf w, _, _ => RatQ.le_refl w
  | branch w cs, T, hvalid => by
    unfold stoppedExpect rootWealth
    if hhit : RatQ.le T w then
      simp only [hhit, ite_true]; exact RatQ.le_refl w
    else
      simp only [hhit, ite_false]
      exact RatQ.le_trans (stoppedExpectList_le cs T hvalid.2.2.2) hvalid.2.2.1
where
  stoppedExpectList_le : ∀ (cs : List (RatQ × RatBetTree)) (T : RatQ),
      IsValidSuperTree.IsValidChildren cs →
      RatQ.le (stoppedExpect.stoppedExpectList cs T) (childExpectedWealth cs)
    | [], _, _ => RatQ.le_refl RatQ.zero
    | (p, c) :: rest, T, ⟨hp, hc, hrest⟩ =>
      RatQ.add_le_add
        (RatQ.mul_le_mul_of_nonneg_left hp (stoppedExpect_le_root c T hc))
        (stoppedExpectList_le rest T hrest)

/-- Threshold Markov Lemma: for every nonnegative supermartingale tree `t` and `T > 0`,
`T · hitProb t T ≤ stoppedExpect t T`. -/
theorem mul_hitProb_le_stoppedExpect :
    ∀ (t : RatBetTree) (T : RatQ), RatQ.lt RatQ.zero T → IsValidSuperTree t →
      RatQ.le (RatQ.mul (hitProb t T) T) (stoppedExpect t T)
  | leaf w, T, _, hw => by
    unfold hitProb stoppedExpect
    if hhit : RatQ.le T w then
      simp only [hhit, ite_true]
      exact RatQ.le_of_eqv_left (RatQ.eqv_symm (RatQ.one_mul T)) hhit
    else
      simp only [hhit, ite_false]
      exact RatQ.le_of_eqv_left (RatQ.eqv_symm (RatQ.zero_mul T)) hw
  | branch w cs, T, hT, hvalid => by
    unfold hitProb stoppedExpect
    if hhit : RatQ.le T w then
      simp only [hhit, ite_true]
      exact RatQ.le_of_eqv_left (RatQ.eqv_symm (RatQ.one_mul T)) hhit
    else
      simp only [hhit, ite_false]
      exact mul_hitProbList_le cs T hT hvalid.2.2.2
where
  mul_hitProbList_le : ∀ (cs : List (RatQ × RatBetTree)) (T : RatQ),
      RatQ.lt RatQ.zero T → IsValidSuperTree.IsValidChildren cs →
      RatQ.le (RatQ.mul (hitProb.hitProbList cs T) T) (stoppedExpect.stoppedExpectList cs T)
    | [], T, _, _ => RatQ.le_of_eqv (RatQ.zero_mul T)
    | (p, c) :: rest, T, hT, ⟨hp, hc, hrest⟩ => by
      unfold hitProb.hitProbList stoppedExpect.stoppedExpectList
      have hdist := RatQ.add_mul (RatQ.mul p (hitProb c T)) (hitProb.hitProbList rest T) T
      have hterm1 : RatQ.le (RatQ.mul (RatQ.mul p (hitProb c T)) T)
          (RatQ.mul p (stoppedExpect c T)) :=
        RatQ.le_of_eqv_left (RatQ.eqv_symm (RatQ.mul_assoc p (hitProb c T) T))
          (RatQ.mul_le_mul_of_nonneg_left hp (mul_hitProb_le_stoppedExpect c T hT hc))
      exact RatQ.le_of_eqv_left (RatQ.eqv_symm hdist)
        (RatQ.add_le_add hterm1 (mul_hitProbList_le rest T hT hrest))

/-- **Theorem D1 (Exact Zero-Log Rational `RatBetTree` Finite Hitting Bound / Ville's Inequality):**
For ANY finite rational supermartingale `t : RatBetTree` bounded by initial capital `z`
and ANY threshold `T > 0`, the exact stopped hitting probability satisfies:
`hitProb t T ≤ z / T`. -/
theorem rat_bet_tree_finite_hitting_bound (t : RatBetTree) (z T : RatQ)
    (hT : RatQ.lt RatQ.zero T) (hSuper : IsRatSupermartingale t z) :
    RatQ.le (hitProb t T) (RatQ.div z T) := by
  have h1 := mul_hitProb_le_stoppedExpect t T hT hSuper.1
  have h2 := stoppedExpect_le_root t T hSuper.1
  have h3 := RatQ.le_trans h1 (RatQ.le_trans h2 hSuper.2)
  exact (RatQ.le_div_iff_of_pos hT).mpr h3

/-- Multiplicative e-process bet factor `1 + λ s`. `eStepFactor_nonneg` shows it is
nonnegative for `λ ∈ [0, 1]` and `s ≥ -1`; `eprocess_step_expect_le` bounds its expectation. -/
def eStepFactor (lam s : RatQ) : RatQ := RatQ.add RatQ.one (RatQ.mul lam s)

theorem eStepFactor_nonneg (lam s : RatQ)
    (hlam0 : RatQ.le RatQ.zero lam) (hlam1 : RatQ.le lam RatQ.one)
    (hs : RatQ.le (RatQ.neg RatQ.one) s) :
    RatQ.le RatQ.zero (eStepFactor lam s) := by
  unfold eStepFactor
  have h1 : RatQ.le (RatQ.mul lam (RatQ.neg RatQ.one)) (RatQ.mul lam s) :=
    RatQ.mul_le_mul_of_nonneg_left hlam0 hs
  have h2 : RatQ.eqv (RatQ.mul lam (RatQ.neg RatQ.one)) (RatQ.neg lam) :=
    RatQ.eqv_trans (RatQ.mul_neg lam RatQ.one) (RatQ.neg_congr (RatQ.mul_one lam))
  have h3 : RatQ.le (RatQ.neg lam) (RatQ.mul lam s) := RatQ.le_of_eqv_left h2 h1
  have h4 : RatQ.le (RatQ.sub RatQ.one lam) (RatQ.add RatQ.one (RatQ.mul lam s)) :=
    RatQ.add_le_add_left RatQ.one h3
  exact RatQ.le_trans ((RatQ.sub_nonneg_iff_le lam RatQ.one).mpr hlam1) h4

/-- Expectation bound for one e-process step: for `w ≥ 0`, `λ ≥ 0`, weights with `∑ p_i = 1`
and payoffs with `∑ p_i s_i ≤ 0`, the expected wealth `∑ p_i · w (1 + λ s_i)` is `≤ w`.
No sign condition on `p_i` and no lower bound on `s_i` is needed for this identity-based bound
(those conditions are only needed for nonnegativity, see `eStepFactor_nonneg`). -/
theorem eprocess_step_expect_le {n : Nat} (w lam : RatQ)
    (p s : Fin n → RatQ)
    (hw : RatQ.le RatQ.zero w) (hlam : RatQ.le RatQ.zero lam)
    (hpsum : RatQ.eqv (RatQ.sumFin n p) RatQ.one)
    (hnull : RatQ.le (RatQ.sumFin n (fun i => RatQ.mul (p i) (s i))) RatQ.zero) :
    RatQ.le (RatQ.sumFin n (fun i => RatQ.mul (p i) (RatQ.mul w (eStepFactor lam (s i))))) w := by
  have hexp : RatQ.eqv
      (RatQ.sumFin n (fun i => RatQ.mul (p i) (RatQ.mul w (eStepFactor lam (s i)))))
      (RatQ.mul w (RatQ.add (RatQ.sumFin n p)
        (RatQ.mul lam (RatQ.sumFin n (fun i => RatQ.mul (p i) (s i)))))) := by
    have hterm : ∀ i : Fin n, RatQ.eqv
        (RatQ.mul (p i) (RatQ.mul w (eStepFactor lam (s i))))
        (RatQ.mul w (RatQ.add (p i) (RatQ.mul lam (RatQ.mul (p i) (s i))))) := by
      intro i
      unfold eStepFactor
      have h1 : RatQ.eqv (RatQ.mul (p i) (RatQ.mul w (RatQ.add RatQ.one (RatQ.mul lam (s i)))))
          (RatQ.mul w (RatQ.mul (p i) (RatQ.add RatQ.one (RatQ.mul lam (s i))))) :=
        RatQ.eqv_trans (RatQ.eqv_symm (RatQ.mul_assoc (p i) w _))
          (RatQ.eqv_trans (RatQ.mul_congr (RatQ.mul_comm (p i) w) (RatQ.eqv_refl _))
            (RatQ.mul_assoc w (p i) _))
      have h2 : RatQ.eqv (RatQ.mul (p i) (RatQ.add RatQ.one (RatQ.mul lam (s i))))
          (RatQ.add (p i) (RatQ.mul lam (RatQ.mul (p i) (s i)))) :=
        RatQ.eqv_trans (RatQ.mul_add (p i) RatQ.one (RatQ.mul lam (s i)))
          (RatQ.add_congr (RatQ.mul_one (p i))
            (RatQ.eqv_trans (RatQ.eqv_symm (RatQ.mul_assoc (p i) lam (s i)))
              (RatQ.eqv_trans (RatQ.mul_congr (RatQ.mul_comm (p i) lam) (RatQ.eqv_refl _))
                (RatQ.mul_assoc lam (p i) (s i)))))
      exact RatQ.eqv_trans h1 (RatQ.mul_congr (RatQ.eqv_refl w) h2)
    have hsum1 := RatQ.eqv_trans (RatQ.sumFin_congr hterm) (RatQ.sumFin_mul_left w _)
    have hsum2 := RatQ.eqv_trans (RatQ.sumFin_add p (fun i => RatQ.mul lam (RatQ.mul (p i) (s i))))
      (RatQ.add_congr (RatQ.eqv_refl _) (RatQ.sumFin_mul_left lam _))
    exact RatQ.eqv_trans hsum1 (RatQ.mul_congr (RatQ.eqv_refl w) hsum2)
  have hinner : RatQ.le
      (RatQ.add (RatQ.sumFin n p) (RatQ.mul lam (RatQ.sumFin n (fun i => RatQ.mul (p i) (s i)))))
      RatQ.one := by
    have hmul_le : RatQ.le (RatQ.mul lam (RatQ.sumFin n (fun i => RatQ.mul (p i) (s i)))) RatQ.zero :=
      RatQ.le_of_eqv_right (RatQ.mul_zero lam) (RatQ.mul_le_mul_of_nonneg_left hlam hnull)
    exact RatQ.le_of_eqv_right (RatQ.add_zero RatQ.one)
      (RatQ.add_le_add (RatQ.le_of_eqv hpsum) hmul_le)
  have hle := RatQ.mul_le_mul_of_nonneg_left hw hinner
  exact RatQ.le_of_eqv_right (RatQ.mul_one w) (RatQ.le_of_eqv_left (RatQ.eqv_symm hexp) hle)

/-! ### Part D2: Rational Period-p Chebyshev Recurrences & Order-3 Hankel Determinant -/

/-- Exact order-3 Hankel determinant `det [[x_k, x_{k+1}, x_{k+2}], [x_{k+1}, x_{k+2}, x_{k+3}], [x_{k+2}, x_{k+3}, x_{k+4}]]`. -/
def hankel3Det (x : Nat → RatQ) (k : Nat) : RatQ :=
  let a := x k
  let b := x (k + 1)
  let c := x (k + 2)
  let d := x (k + 3)
  let e := x (k + 4)
  RatQ.add
    (RatQ.sub
      (RatQ.mul a (RatQ.sub (RatQ.mul c e) (RatQ.mul d d)))
      (RatQ.mul b (RatQ.sub (RatQ.mul b e) (RatQ.mul c d))))
    (RatQ.mul c (RatQ.sub (RatQ.mul b d) (RatQ.mul c c)))

/-- **Theorem D2a (Period-3 Recurrence ⇒ Periodicity & Vanishing Order-3 Hankel Determinant):**
Any rational sequence obeying the period-3 Chebyshev recurrence `x_{k+2} + x_{k+1} + x_k ≈ 0`
(since `2 cos(2π/3) = -1`) has period dividing 3 (`x_{k+3} ≈ x_k`; constant zero sequences
are included) and identically vanishing order-3 Hankel determinant (`hankel3Det x k ≈ 0`). -/
theorem period3_chebyshev_periodic_and_hankel (x : Nat → RatQ)
    (hrec : ∀ k : Nat, RatQ.eqv (RatQ.add (RatQ.add (x (k + 2)) (x (k + 1))) (x k)) RatQ.zero) :
    (∀ k : Nat, RatQ.eqv (x (k + 3)) (x k)) ∧
    (∀ k : Nat, RatQ.eqv (hankel3Det x k) RatQ.zero) := by
  have hper : ∀ k : Nat, RatQ.eqv (x (k + 3)) (x k) := by
    intro k
    have h1 := hrec k
    have h2 := hrec (k + 1)
    -- (x(k+3) + x(k+2) + x(k+1)) - (x(k+2) + x(k+1) + x(k)) ≈ 0 - 0 = 0
    have hdiff : RatQ.eqv
        (RatQ.sub (RatQ.add (RatQ.add (x (k + 3)) (x (k + 2))) (x (k + 1)))
                  (RatQ.add (RatQ.add (x (k + 2)) (x (k + 1))) (x k)))
        RatQ.zero :=
      RatQ.eqv_trans (RatQ.sub_congr h2 h1) (RatQ.sub_self RatQ.zero)
    have hsimp : RatQ.eqv
        (RatQ.sub (RatQ.add (RatQ.add (x (k + 3)) (x (k + 2))) (x (k + 1)))
                  (RatQ.add (RatQ.add (x (k + 2)) (x (k + 1))) (x k)))
        (RatQ.sub (x (k + 3)) (x k)) := by
      let A := x (k + 3)
      let B := RatQ.add (x (k + 2)) (x (k + 1))
      let C := x k
      have hl : RatQ.eqv (RatQ.add (RatQ.add A (x (k + 2))) (x (k + 1))) (RatQ.add A B) :=
        RatQ.add_assoc A (x (k + 2)) (x (k + 1))
      have hr : RatQ.eqv (RatQ.add B C) (RatQ.add C B) := RatQ.add_comm B C
      have hneg := RatQ.neg_add C B
      have hstep : RatQ.eqv (RatQ.sub (RatQ.add A B) (RatQ.add C B)) (RatQ.sub A C) :=
        RatQ.eqv_trans (RatQ.add_congr (RatQ.eqv_refl _) hneg)
          (RatQ.eqv_trans (RatQ.add_assoc A B (RatQ.add (RatQ.neg C) (RatQ.neg B)))
            (RatQ.eqv_trans (RatQ.add_congr (RatQ.eqv_refl A)
              (RatQ.eqv_trans (RatQ.eqv_symm (RatQ.add_assoc B (RatQ.neg C) (RatQ.neg B)))
                (RatQ.eqv_trans (RatQ.add_congr (RatQ.add_comm B (RatQ.neg C)) (RatQ.eqv_refl _))
                  (RatQ.eqv_trans (RatQ.add_assoc (RatQ.neg C) B (RatQ.neg B))
                    (RatQ.eqv_trans (RatQ.add_congr (RatQ.eqv_refl _) (RatQ.add_neg_cancel B))
                      (RatQ.add_zero _))))))
              (RatQ.eqv_refl _)))
      exact RatQ.eqv_trans (RatQ.sub_congr hl hr) hstep
    exact (RatQ.sub_eq_zero_iff _ _).mp (RatQ.eqv_trans (RatQ.eqv_symm hsimp) hdiff)
  refine ⟨hper, ?_⟩
  intro k
  -- Since d = x(k+3) ≈ x(k) = a and e = x(k+4) ≈ x(k+1) = b, the 3x3 Hankel matrix has row 3 ≈ row 1.
  have hd : RatQ.eqv (x (k + 3)) (x k) := hper k
  have he : RatQ.eqv (x (k + 4)) (x (k + 1)) := hper (k + 1)
  unfold hankel3Det
  let a := x k; let b := x (k + 1); let c := x (k + 2)
  have hsub : RatQ.eqv
      (RatQ.add
        (RatQ.sub
          (RatQ.mul a (RatQ.sub (RatQ.mul c (x (k + 4))) (RatQ.mul (x (k + 3)) (x (k + 3)))))
          (RatQ.mul b (RatQ.sub (RatQ.mul b (x (k + 4))) (RatQ.mul c (x (k + 3))))))
        (RatQ.mul c (RatQ.sub (RatQ.mul b (x (k + 3))) (RatQ.mul c c))))
      (RatQ.add
        (RatQ.sub
          (RatQ.mul a (RatQ.sub (RatQ.mul c b) (RatQ.mul a a)))
          (RatQ.mul b (RatQ.sub (RatQ.mul b b) (RatQ.mul c a))))
        (RatQ.mul c (RatQ.sub (RatQ.mul b a) (RatQ.mul c c)))) :=
    RatQ.add_congr
      (RatQ.sub_congr
        (RatQ.mul_congr (RatQ.eqv_refl a) (RatQ.sub_congr (RatQ.mul_congr (RatQ.eqv_refl c) he) (RatQ.mul_congr hd hd)))
        (RatQ.mul_congr (RatQ.eqv_refl b) (RatQ.sub_congr (RatQ.mul_congr (RatQ.eqv_refl b) he) (RatQ.mul_congr (RatQ.eqv_refl c) hd))))
      (RatQ.mul_congr (RatQ.eqv_refl c) (RatQ.sub_congr (RatQ.mul_congr (RatQ.eqv_refl b) hd) (RatQ.eqv_refl _)))
  -- Now use c ≈ -(a + b): in fact a*(c*b - a^2) - b*(b^2 - c*a) + c*(b*a - c^2)
  -- = -(a^3 + b^3 + c^3 - 3abc) = -(a + b + c)*(a^2 + b^2 + c^2 - ab - bc - ca).
  have hsum0 : RatQ.eqv (RatQ.add (RatQ.add c b) a) RatQ.zero := hrec k
  have hc_eq : RatQ.eqv c (RatQ.neg (RatQ.add a b)) := by
    have h1 : RatQ.eqv (RatQ.add c (RatQ.add a b)) RatQ.zero :=
      RatQ.eqv_trans (RatQ.add_congr (RatQ.eqv_refl c) (RatQ.add_comm a b))
        (RatQ.eqv_trans (RatQ.eqv_symm (RatQ.add_assoc c b a)) hsum0)
    have h2 := RatQ.sub_congr h1 (RatQ.eqv_refl (RatQ.add a b))
    exact RatQ.eqv_trans (RatQ.eqv_symm (RatQ.add_sub_cancel c (RatQ.add a b)))
      (RatQ.eqv_trans h2 (RatQ.zero_add _))
  -- Substitute c ≈ -(a + b) into the 3-term cubic polynomial and check exact vanishing via Int ring
  have hcubic : RatQ.eqv
      (RatQ.add
        (RatQ.sub
          (RatQ.mul a (RatQ.sub (RatQ.mul c b) (RatQ.mul a a)))
          (RatQ.mul b (RatQ.sub (RatQ.mul b b) (RatQ.mul c a))))
        (RatQ.mul c (RatQ.sub (RatQ.mul b a) (RatQ.mul c c))))
      RatQ.zero := by
    let nab := RatQ.neg (RatQ.add a b)
    have hsubst : RatQ.eqv
        (RatQ.add
          (RatQ.sub
            (RatQ.mul a (RatQ.sub (RatQ.mul c b) (RatQ.mul a a)))
            (RatQ.mul b (RatQ.sub (RatQ.mul b b) (RatQ.mul c a))))
          (RatQ.mul c (RatQ.sub (RatQ.mul b a) (RatQ.mul c c))))
        (RatQ.add
          (RatQ.sub
            (RatQ.mul a (RatQ.sub (RatQ.mul nab b) (RatQ.mul a a)))
            (RatQ.mul b (RatQ.sub (RatQ.mul b b) (RatQ.mul nab a))))
          (RatQ.mul nab (RatQ.sub (RatQ.mul b a) (RatQ.mul nab nab)))) :=
      RatQ.add_congr
        (RatQ.sub_congr
          (RatQ.mul_congr (RatQ.eqv_refl a) (RatQ.sub_congr (RatQ.mul_congr hc_eq (RatQ.eqv_refl b)) (RatQ.eqv_refl (RatQ.mul a a))))
          (RatQ.mul_congr (RatQ.eqv_refl b) (RatQ.sub_congr (RatQ.eqv_refl (RatQ.mul b b)) (RatQ.mul_congr hc_eq (RatQ.eqv_refl a)))))
        (RatQ.mul_congr hc_eq (RatQ.sub_congr (RatQ.eqv_refl (RatQ.mul b a)) (RatQ.mul_congr hc_eq hc_eq)))
    -- Prove -(a^3 + b^3 + (-(a+b))^3 - 3ab(-(a+b))) ≈ 0 purely in RatQ ring laws.
    -- Notice: (-(a+b))^3 = -(a^3 + 3 a^2 b + 3 a b^2 + b^3)
    -- Term 1: a * (-(a+b)*b - a^2) = -a^2 b - a b^2 - a^3
    -- Term 2: -b * (b^2 - (-(a+b))*a) = -b^3 - a^2 b - a b^2
    -- Term 3: -(a+b) * (ba - (a+b)^2) = -(a+b) * (-(a^2 + ab + b^2)) = a^3 + 2 a^2 b + 2 a b^2 + b^3.
    -- Sum = (-a^3 - a^2 b - a b^2) + (-b^3 - a^2 b - a b^2) + (a^3 + 2 a^2 b + 2 a b^2 + b^3) = 0.
    -- Simplify each of the 3 terms into a sum of monomials `a^3, a^2 b, a b^2, b^3`.
    let a3 := RatQ.mul a (RatQ.mul a a)
    let a2b := RatQ.mul (RatQ.mul a a) b
    let ab2 := RatQ.mul a (RatQ.mul b b)
    let b3 := RatQ.mul b (RatQ.mul b b)
    -- Use cleared-denominator exact integer identity directly on the numerator of the 3 terms?
    -- Expand each of the 3 terms with `RatQ.eqv`.
    have ht1 : RatQ.eqv (RatQ.mul a (RatQ.sub (RatQ.mul nab b) (RatQ.mul a a)))
        (RatQ.neg (RatQ.add (RatQ.add a2b ab2) a3)) := by
      have hm1 : RatQ.eqv (RatQ.mul nab b) (RatQ.neg (RatQ.add (RatQ.mul a b) (RatQ.mul b b))) :=
        RatQ.eqv_trans (RatQ.neg_mul (RatQ.add a b) b) (RatQ.neg_congr (RatQ.add_mul a b b))
      have hm2 : RatQ.eqv (RatQ.sub (RatQ.neg (RatQ.add (RatQ.mul a b) (RatQ.mul b b))) (RatQ.mul a a))
          (RatQ.neg (RatQ.add (RatQ.add (RatQ.mul a b) (RatQ.mul b b)) (RatQ.mul a a))) :=
        RatQ.eqv_symm (RatQ.neg_add _ _)
      have hm3 : RatQ.eqv (RatQ.mul a (RatQ.add (RatQ.add (RatQ.mul a b) (RatQ.mul b b)) (RatQ.mul a a)))
          (RatQ.add (RatQ.add a2b ab2) a3) :=
        RatQ.eqv_trans (RatQ.mul_add a _ _)
          (RatQ.add_congr
            (RatQ.eqv_trans (RatQ.mul_add a _ _)
              (RatQ.add_congr (RatQ.eqv_symm (RatQ.mul_assoc a a b)) (RatQ.eqv_refl ab2)))
            (RatQ.eqv_refl a3))
      exact RatQ.eqv_trans (RatQ.mul_congr (RatQ.eqv_refl a) (RatQ.eqv_trans (RatQ.sub_congr hm1 (RatQ.eqv_refl _)) hm2))
        (RatQ.eqv_trans (RatQ.mul_neg a _) (RatQ.neg_congr hm3))
    have ht2 : RatQ.eqv (RatQ.mul b (RatQ.sub (RatQ.mul b b) (RatQ.mul nab a)))
        (RatQ.add b3 (RatQ.add a2b ab2)) := by
      have hm1 : RatQ.eqv (RatQ.neg (RatQ.mul nab a)) (RatQ.add (RatQ.mul a a) (RatQ.mul b a)) :=
        RatQ.eqv_trans (RatQ.neg_congr (RatQ.neg_mul (RatQ.add a b) a))
          (RatQ.eqv_trans (RatQ.neg_neg _) (RatQ.add_mul a b a))
      have hm2 : RatQ.eqv (RatQ.mul b (RatQ.add (RatQ.mul b b) (RatQ.add (RatQ.mul a a) (RatQ.mul b a))))
          (RatQ.add b3 (RatQ.add a2b ab2)) := by
        have hba : RatQ.eqv (RatQ.mul b (RatQ.mul a a)) a2b := RatQ.mul_comm b (RatQ.mul a a)
        have hbb : RatQ.eqv (RatQ.mul b (RatQ.mul b a)) ab2 := by
          simp only [ab2, RatQ.eqv, RatQ.mul, Int.natCast_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
        exact RatQ.eqv_trans (RatQ.mul_add b _ _)
          (RatQ.add_congr (RatQ.eqv_refl b3)
            (RatQ.eqv_trans (RatQ.mul_add b _ _) (RatQ.add_congr hba hbb)))
      exact RatQ.eqv_trans (RatQ.mul_congr (RatQ.eqv_refl b) (RatQ.add_congr (RatQ.eqv_refl _) hm1)) hm2
    have ht3 : RatQ.eqv (RatQ.mul nab (RatQ.sub (RatQ.mul b a) (RatQ.mul nab nab)))
        (RatQ.add (RatQ.add (RatQ.add a2b ab2) a3) (RatQ.add b3 (RatQ.add a2b ab2))) := by
      have hsq : RatQ.eqv (RatQ.mul nab nab) (RatQ.mul (RatQ.add a b) (RatQ.add a b)) :=
        RatQ.eqv_trans (RatQ.neg_mul _ _)
          (RatQ.eqv_trans (RatQ.neg_congr (RatQ.mul_neg _ _)) (RatQ.neg_neg _))
      have hexp2 : RatQ.eqv (RatQ.mul (RatQ.add a b) (RatQ.add a b))
          (RatQ.add (RatQ.add (RatQ.mul a a) (RatQ.mul a b)) (RatQ.add (RatQ.mul b a) (RatQ.mul b b))) :=
        RatQ.eqv_trans (RatQ.add_mul a b (RatQ.add a b))
          (RatQ.add_congr (RatQ.mul_add a a b) (RatQ.mul_add b a b))
      -- ba - ((aa + ab) + (ba + bb)) ≈ -((aa + ab) + bb)
      have hinner : RatQ.eqv (RatQ.sub (RatQ.mul b a) (RatQ.mul nab nab))
          (RatQ.neg (RatQ.add (RatQ.add (RatQ.mul a a) (RatQ.mul a b)) (RatQ.mul b b))) := by
        let X := RatQ.add (RatQ.mul a a) (RatQ.mul a b)
        let Y := RatQ.mul b a
        let Z := RatQ.mul b b
        have hre : RatQ.eqv (RatQ.add X (RatQ.add Y Z)) (RatQ.add Y (RatQ.add X Z)) :=
          RatQ.eqv_trans (RatQ.eqv_symm (RatQ.add_assoc X Y Z))
            (RatQ.eqv_trans (RatQ.add_congr (RatQ.add_comm X Y) (RatQ.eqv_refl Z)) (RatQ.add_assoc Y X Z))
        have hneg : RatQ.eqv (RatQ.neg (RatQ.add Y (RatQ.add X Z)))
            (RatQ.add (RatQ.neg Y) (RatQ.neg (RatQ.add X Z))) := RatQ.neg_add Y (RatQ.add X Z)
        have hcancel : RatQ.eqv (RatQ.add Y (RatQ.add (RatQ.neg Y) (RatQ.neg (RatQ.add X Z))))
            (RatQ.neg (RatQ.add X Z)) :=
          RatQ.eqv_trans (RatQ.eqv_symm (RatQ.add_assoc Y (RatQ.neg Y) _))
            (RatQ.eqv_trans (RatQ.add_congr (RatQ.add_neg_cancel Y) (RatQ.eqv_refl _)) (RatQ.zero_add _))
        exact RatQ.eqv_trans (RatQ.sub_congr (RatQ.eqv_refl Y) (RatQ.eqv_trans hsq (RatQ.eqv_trans hexp2 hre)))
          (RatQ.eqv_trans (RatQ.add_congr (RatQ.eqv_refl Y) hneg) hcancel)
      -- -(a+b) * -(aa + ab + bb) ≈ (a+b) * (aa + ab + bb)
      have hpos : RatQ.eqv (RatQ.mul nab (RatQ.sub (RatQ.mul b a) (RatQ.mul nab nab)))
          (RatQ.mul (RatQ.add a b) (RatQ.add (RatQ.add (RatQ.mul a a) (RatQ.mul a b)) (RatQ.mul b b))) :=
        RatQ.eqv_trans (RatQ.mul_congr (RatQ.eqv_refl nab) hinner)
          (RatQ.eqv_trans (RatQ.neg_mul _ _)
            (RatQ.eqv_trans (RatQ.neg_congr (RatQ.mul_neg _ _)) (RatQ.neg_neg _)))
      -- Expand (a+b)*(aa + ab + bb) = (a3 + a2b + ab2) + (a2b + ab2 + b3)
      have hmul_a : RatQ.eqv (RatQ.mul a (RatQ.add (RatQ.add (RatQ.mul a a) (RatQ.mul a b)) (RatQ.mul b b)))
          (RatQ.add (RatQ.add a2b ab2) a3) := by
        have h1 := RatQ.mul_add a (RatQ.add (RatQ.mul a a) (RatQ.mul a b)) (RatQ.mul b b)
        have h2 := RatQ.mul_add a (RatQ.mul a a) (RatQ.mul a b)
        have ha2b : RatQ.eqv (RatQ.mul a (RatQ.mul a b)) a2b := RatQ.eqv_symm (RatQ.mul_assoc a a b)
        have hre : RatQ.eqv (RatQ.add (RatQ.add a3 a2b) ab2) (RatQ.add (RatQ.add a2b ab2) a3) :=
          RatQ.eqv_trans (RatQ.add_assoc a3 a2b ab2) (RatQ.add_comm a3 (RatQ.add a2b ab2))
        exact RatQ.eqv_trans h1
          (RatQ.eqv_trans (RatQ.add_congr (RatQ.eqv_trans h2 (RatQ.add_congr (RatQ.eqv_refl a3) ha2b)) (RatQ.eqv_refl ab2))
            hre)
      have hmul_b : RatQ.eqv (RatQ.mul b (RatQ.add (RatQ.add (RatQ.mul a a) (RatQ.mul a b)) (RatQ.mul b b)))
          (RatQ.add b3 (RatQ.add a2b ab2)) := by
        have h1 := RatQ.mul_add b (RatQ.add (RatQ.mul a a) (RatQ.mul a b)) (RatQ.mul b b)
        have h2 := RatQ.mul_add b (RatQ.mul a a) (RatQ.mul a b)
        have ha2b : RatQ.eqv (RatQ.mul b (RatQ.mul a a)) a2b := RatQ.mul_comm b (RatQ.mul a a)
        have hab2 : RatQ.eqv (RatQ.mul b (RatQ.mul a b)) ab2 := by
          simp only [ab2, RatQ.eqv, RatQ.mul, Int.natCast_mul, Int.mul_assoc, Int.mul_left_comm]
        exact RatQ.eqv_trans h1
          (RatQ.eqv_trans (RatQ.add_congr (RatQ.eqv_trans h2 (RatQ.add_congr ha2b hab2)) (RatQ.eqv_refl b3))
            (RatQ.add_comm _ b3))
      exact RatQ.eqv_trans hpos
        (RatQ.eqv_trans (RatQ.add_mul a b _) (RatQ.add_congr hmul_a hmul_b))
    -- Combine: (-U - V) + (U + V) ≈ 0
    let U := RatQ.add (RatQ.add a2b ab2) a3
    let V := RatQ.add b3 (RatQ.add a2b ab2)
    have hcomb : RatQ.eqv (RatQ.add (RatQ.sub (RatQ.neg U) V) (RatQ.add U V)) RatQ.zero :=
      RatQ.eqv_trans (RatQ.add_congr (RatQ.eqv_symm (RatQ.neg_add U V)) (RatQ.eqv_refl _))
        (RatQ.eqv_trans (RatQ.add_comm _ _) (RatQ.add_neg_cancel (RatQ.add U V)))
    exact RatQ.eqv_trans hsubst (RatQ.eqv_trans (RatQ.add_congr (RatQ.sub_congr ht1 ht2) ht3) hcomb)
  exact RatQ.eqv_trans hsub hcubic

/-- **Theorem D2b (Period 2, first-order recurrence):** `x_{k+1} + x_k ≈ 0` (root `λ = -1`)
implies `x_{k+2} ≈ x_k`. This is NOT the second-order Chebyshev recurrence for `p = 2`,
`x_{k+2} + 2x_{k+1} + x_k = 0`, whose repeated root `-1` gives non-periodic solutions
`(a + bk)(-1)^k`; the genuine second-order cases are `p ∈ {3, 4, 6}`. -/
theorem period2_chebyshev_periodic (x : Nat → RatQ)
    (hrec : ∀ k : Nat, RatQ.eqv (RatQ.add (x (k + 1)) (x k)) RatQ.zero) :
    ∀ k : Nat, RatQ.eqv (x (k + 2)) (x k) := by
  intro k
  have hdiff : RatQ.eqv (RatQ.sub (RatQ.add (x (k + 2)) (x (k + 1))) (RatQ.add (x (k + 1)) (x k))) RatQ.zero :=
    RatQ.eqv_trans (RatQ.sub_congr (hrec (k + 1)) (hrec k)) (RatQ.sub_self RatQ.zero)
  have hsimp : RatQ.eqv (RatQ.sub (RatQ.add (x (k + 2)) (x (k + 1))) (RatQ.add (x (k + 1)) (x k)))
      (RatQ.sub (x (k + 2)) (x k)) := by
    let A := x (k + 2); let B := x (k + 1); let C := x k
    exact RatQ.eqv_trans (RatQ.sub_congr (RatQ.eqv_refl _) (RatQ.add_comm B C))
      (RatQ.eqv_trans (RatQ.add_congr (RatQ.eqv_refl _) (RatQ.neg_add C B))
        (RatQ.eqv_trans (RatQ.add_assoc A B (RatQ.add (RatQ.neg C) (RatQ.neg B)))
          (RatQ.add_congr (RatQ.eqv_refl A)
            (RatQ.eqv_trans (RatQ.eqv_symm (RatQ.add_assoc B (RatQ.neg C) (RatQ.neg B)))
              (RatQ.eqv_trans (RatQ.add_congr (RatQ.add_comm B (RatQ.neg C)) (RatQ.eqv_refl _))
                (RatQ.eqv_trans (RatQ.add_assoc (RatQ.neg C) B (RatQ.neg B))
                  (RatQ.eqv_trans (RatQ.add_congr (RatQ.eqv_refl _) (RatQ.add_neg_cancel B))
                    (RatQ.add_zero _))))))))
  exact (RatQ.sub_eq_zero_iff _ _).mp (RatQ.eqv_trans (RatQ.eqv_symm hsimp) hdiff)

/-- **Theorem D2c (Period 4):** the Chebyshev recurrence `x_{k+2} + x_k ≈ 0`
(`2 cos(2π/4) = 0`) implies `x_{k+4} ≈ x_k`. -/
theorem period4_chebyshev_periodic (x : Nat → RatQ)
    (hrec : ∀ k : Nat, RatQ.eqv (RatQ.add (x (k + 2)) (x k)) RatQ.zero) :
    ∀ k : Nat, RatQ.eqv (x (k + 4)) (x k) := by
  intro k
  have hdiff : RatQ.eqv (RatQ.sub (RatQ.add (x (k + 4)) (x (k + 2))) (RatQ.add (x (k + 2)) (x k))) RatQ.zero :=
    RatQ.eqv_trans (RatQ.sub_congr (hrec (k + 2)) (hrec k)) (RatQ.sub_self RatQ.zero)
  have hsimp : RatQ.eqv (RatQ.sub (RatQ.add (x (k + 4)) (x (k + 2))) (RatQ.add (x (k + 2)) (x k)))
      (RatQ.sub (x (k + 4)) (x k)) := by
    let A := x (k + 4); let B := x (k + 2); let C := x k
    exact RatQ.eqv_trans (RatQ.sub_congr (RatQ.eqv_refl _) (RatQ.add_comm B C))
      (RatQ.eqv_trans (RatQ.add_congr (RatQ.eqv_refl _) (RatQ.neg_add C B))
        (RatQ.eqv_trans (RatQ.add_assoc A B (RatQ.add (RatQ.neg C) (RatQ.neg B)))
          (RatQ.add_congr (RatQ.eqv_refl A)
            (RatQ.eqv_trans (RatQ.eqv_symm (RatQ.add_assoc B (RatQ.neg C) (RatQ.neg B)))
              (RatQ.eqv_trans (RatQ.add_congr (RatQ.add_comm B (RatQ.neg C)) (RatQ.eqv_refl _))
                (RatQ.eqv_trans (RatQ.add_assoc (RatQ.neg C) B (RatQ.neg B))
                  (RatQ.eqv_trans (RatQ.add_congr (RatQ.eqv_refl _) (RatQ.add_neg_cancel B))
                    (RatQ.add_zero _))))))))
  exact (RatQ.sub_eq_zero_iff _ _).mp (RatQ.eqv_trans (RatQ.eqv_symm hsimp) hdiff)

/-- **Theorem D2d (Period 6):** the Chebyshev recurrence `x_{k+2} - x_{k+1} + x_k ≈ 0`
(`2 cos(2π/6) = 1`) implies `x_{k+6} ≈ x_k`. -/
theorem period6_chebyshev_periodic (x : Nat → RatQ)
    (hrec : ∀ k : Nat, RatQ.eqv (RatQ.add (RatQ.sub (x (k + 2)) (x (k + 1))) (x k)) RatQ.zero) :
    ∀ k : Nat, RatQ.eqv (x (k + 6)) (x k) := by
  -- First show anti-period 3: x(k+3) + x(k) ≈ 0, then apply period-2 step.
  have hanti : ∀ k : Nat, RatQ.eqv (RatQ.add (x (k + 3)) (x k)) RatQ.zero := by
    intro k
    have hsum : RatQ.eqv
        (RatQ.add (RatQ.add (RatQ.sub (x (k + 3)) (x (k + 2))) (x (k + 1)))
                  (RatQ.add (RatQ.sub (x (k + 2)) (x (k + 1))) (x k)))
        RatQ.zero :=
      RatQ.eqv_trans (RatQ.add_congr (hrec (k + 1)) (hrec k)) (RatQ.add_zero RatQ.zero)
    have hsimp : RatQ.eqv
        (RatQ.add (RatQ.add (RatQ.sub (x (k + 3)) (x (k + 2))) (x (k + 1)))
                  (RatQ.add (RatQ.sub (x (k + 2)) (x (k + 1))) (x k)))
        (RatQ.add (x (k + 3)) (x k)) := by
      let A := x (k + 3); let B := x (k + 2); let C := x (k + 1); let D := x k
      -- (A - B + C) + (B - C + D) ≈ A + D
      have h1 : RatQ.eqv (RatQ.add (RatQ.add (RatQ.sub A B) C) (RatQ.add (RatQ.sub B C) D))
          (RatQ.add (RatQ.add (RatQ.sub A B) (RatQ.add C (RatQ.sub B C))) D) :=
        RatQ.eqv_trans (RatQ.eqv_symm (RatQ.add_assoc (RatQ.add (RatQ.sub A B) C) (RatQ.sub B C) D))
          (RatQ.add_congr (RatQ.add_assoc (RatQ.sub A B) C (RatQ.sub B C)) (RatQ.eqv_refl D))
      have h2 : RatQ.eqv (RatQ.add C (RatQ.sub B C)) B :=
        RatQ.eqv_trans (RatQ.add_comm C _) (RatQ.sub_add_cancel B C)
      have h3 : RatQ.eqv (RatQ.add (RatQ.sub A B) B) A := RatQ.sub_add_cancel A B
      exact RatQ.eqv_trans h1
        (RatQ.add_congr (RatQ.eqv_trans (RatQ.add_congr (RatQ.eqv_refl _) h2) h3) (RatQ.eqv_refl D))
    exact RatQ.eqv_trans (RatQ.eqv_symm hsimp) hsum
  intro k
  have hdiff : RatQ.eqv (RatQ.sub (RatQ.add (x (k + 6)) (x (k + 3))) (RatQ.add (x (k + 3)) (x k))) RatQ.zero :=
    RatQ.eqv_trans (RatQ.sub_congr (hanti (k + 3)) (hanti k)) (RatQ.sub_self RatQ.zero)
  have hsimp : RatQ.eqv (RatQ.sub (RatQ.add (x (k + 6)) (x (k + 3))) (RatQ.add (x (k + 3)) (x k)))
      (RatQ.sub (x (k + 6)) (x k)) := by
    let A := x (k + 6); let B := x (k + 3); let C := x k
    exact RatQ.eqv_trans (RatQ.sub_congr (RatQ.eqv_refl _) (RatQ.add_comm B C))
      (RatQ.eqv_trans (RatQ.add_congr (RatQ.eqv_refl _) (RatQ.neg_add C B))
        (RatQ.eqv_trans (RatQ.add_assoc A B (RatQ.add (RatQ.neg C) (RatQ.neg B)))
          (RatQ.add_congr (RatQ.eqv_refl A)
            (RatQ.eqv_trans (RatQ.eqv_symm (RatQ.add_assoc B (RatQ.neg C) (RatQ.neg B)))
              (RatQ.eqv_trans (RatQ.add_congr (RatQ.add_comm B (RatQ.neg C)) (RatQ.eqv_refl _))
                (RatQ.eqv_trans (RatQ.add_assoc (RatQ.neg C) B (RatQ.neg B))
                  (RatQ.eqv_trans (RatQ.add_congr (RatQ.eqv_refl _) (RatQ.add_neg_cancel B))
                    (RatQ.add_zero _))))))))
  exact (RatQ.sub_eq_zero_iff _ _).mp (RatQ.eqv_trans (RatQ.eqv_symm hsimp) hdiff)

/-! ### Concrete Non-Vacuity Witnesses -/

/-- Concrete 2-level rational supermartingale `RatBetTree` starting at `z = 1`
reaching threshold `T = 20` with exact hitting probability `1/20 ≤ 1/20`. -/
def concreteSuperTree20 : RatBetTree :=
  RatBetTree.branch RatQ.one [
    (⟨1, 20, by decide⟩, RatBetTree.leaf (RatQ.ofNat 20)),
    (⟨19, 20, by decide⟩, RatBetTree.leaf RatQ.zero)
  ]

theorem concrete_rat_bet_tree_hitting_witness :
    IsRatSupermartingale concreteSuperTree20 RatQ.one ∧
    RatQ.eqv (hitProb concreteSuperTree20 (RatQ.ofNat 20)) ⟨1, 20, by decide⟩ ∧
    RatQ.le (hitProb concreteSuperTree20 (RatQ.ofNat 20)) (RatQ.div RatQ.one (RatQ.ofNat 20)) := by
  have hsuper : IsRatSupermartingale concreteSuperTree20 RatQ.one :=
    ⟨⟨by decide, by decide, by decide,
      ⟨by decide, (by decide : RatQ.le RatQ.zero (RatQ.ofNat 20)),
       ⟨by decide, (by decide : RatQ.le RatQ.zero RatQ.zero), trivial⟩⟩⟩,
     by decide⟩
  exact ⟨hsuper, by decide,
    rat_bet_tree_finite_hitting_bound concreteSuperTree20 RatQ.one (RatQ.ofNat 20) (by decide) hsuper⟩

end RatBetTree

end StrassenSpectrumDSI
