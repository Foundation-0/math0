/-
SPDX-License-Identifier: MIT

Part C: Exact algebraic separation of three classes of CLASSICAL finite-state
doubly-stochastic Markov channels (column-stochastic rational matrices acting on
probability vectors over `Fin n`), over exact ℚ in pure `Init`:
  Class 1 — depolarizing channel `K_γ = (1 - γ) I + (γ / n) J`: strict chi^2 contraction
            towards the uniform distribution, unique fixed point;
  Class 2 — block-averaging channel on `Fin 4`: idempotent, preserves orthogonal block
            supports, has a one-parameter family of fixed points;
  Class 3 — permutation channels: global chi^2 isometry; a block-swapping permutation
            leaves the marginal on the second coordinate of `Fin 2 × Fin 2` invariant.

Scope: these are classical stochastic matrices. No quantum state, environment fragment,
or catalyst is modelled. The three classes are only loosely analogous, in algebraic
structure, to decoherence (contraction to a unique fixed point), to broadcast-type
structures (idempotent block projection), and to reversible mixing (permutations);
nothing here is a statement about Quantum Darwinism or quantum Spectrum Broadcast
Structure. See `ATTRIBUTION.md` for the literature that motivates the analogy.

Uses only the axioms `propext` and `Quot.sound` (checked by `VerifyAxioms.lean`).
-/

import StrassenSpectrumDSI.Chi2DPIPolymatroid

namespace StrassenSpectrumDSI

/-! ### Channel Algebra Primitives -/

def VecEqv {n : Nat} (p q : Fin n → RatQ) : Prop :=
  ∀ i : Fin n, RatQ.eqv (p i) (q i)

def ChannelEqv {m n : Nat} (A B : Fin m → Fin n → RatQ) : Prop :=
  ∀ i j, RatQ.eqv (A i j) (B i j)

def compChannel {l m n : Nat} (A : Fin l → Fin m → RatQ) (B : Fin m → Fin n → RatQ) :
    Fin l → Fin n → RatQ :=
  fun i k => RatQ.sumFin m (fun j => RatQ.mul (A i j) (B j k))

def idChannel (n : Nat) : Fin n → Fin n → RatQ :=
  fun i j => if i = j then RatQ.one else RatQ.zero

def innerProd {n : Nat} (p q : Fin n → RatQ) : RatQ :=
  RatQ.sumFin n (fun i => RatQ.mul (p i) (q i))

def IsProbDist {n : Nat} (p : Fin n → RatQ) : Prop :=
  (∀ j : Fin n, RatQ.le RatQ.zero (p j)) ∧ RatQ.eqv (RatQ.sumFin n p) RatQ.one

def uniformDist (n : Nat) (_hn : 0 < n) : Fin n → RatQ :=
  fun _ => RatQ.div RatQ.one (RatQ.ofNat n)

theorem uniformDist_pos {n : Nat} (hn : 0 < n) : IsPosVec (uniformDist n hn) := by
  intro j
  have hnp : RatQ.lt RatQ.zero (RatQ.ofNat n) := by
    simp only [RatQ.lt, RatQ.zero, RatQ.ofNat, Int.natCast_one, Int.mul_one]
    omega
  exact RatQ.mul_pos RatQ.zero_lt_one (RatQ.inv_pos_of_pos hnp)

theorem uniformDist_isProbDist {n : Nat} (hn : 0 < n) : IsProbDist (uniformDist n hn) := by
  refine ⟨fun j => RatQ.le_of_lt (uniformDist_pos hn j), ?_⟩
  have hnp : RatQ.lt RatQ.zero (RatQ.ofNat n) := by
    simp only [RatQ.lt, RatQ.zero, RatQ.ofNat, Int.natCast_one, Int.mul_one]
    omega
  have hne := RatQ.ne_zero_of_pos hnp
  exact RatQ.eqv_trans (RatQ.sumFin_const n (RatQ.div RatQ.one (RatQ.ofNat n)))
    (RatQ.eqv_trans (RatQ.mul_comm (RatQ.ofNat n) _) (RatQ.div_mul_cancel hne))

/-! ### Class 1: General-n Depolarizing Channel -/

/-- Classical depolarizing channel on `Fin n`:
`K_γ = (1 - γ) I + (γ / n) J`, parametrized by exact rational `γ`. -/
def depolChannel (n : Nat) (_hn : 0 < n) (γ : RatQ) : Fin n → Fin n → RatQ :=
  fun i j => RatQ.add (if i = j then RatQ.sub RatQ.one γ else RatQ.zero)
                      (RatQ.div γ (RatQ.ofNat n))

theorem depolChannel_doubly_stochastic {n : Nat} (hn : 0 < n) (γ : RatQ)
    (hγ0 : RatQ.le RatQ.zero γ) (hγ1 : RatQ.le γ RatQ.one) :
    IsDoublyStochastic (depolChannel n hn γ) := by
  have hnp : RatQ.lt RatQ.zero (RatQ.ofNat n) := by
    simp only [RatQ.lt, RatQ.zero, RatQ.ofNat, Int.natCast_one, Int.mul_one]
    omega
  have hne := RatQ.ne_zero_of_pos hnp
  have h1mγ : RatQ.le RatQ.zero (RatQ.sub RatQ.one γ) := (RatQ.sub_nonneg_iff_le γ RatQ.one).mpr hγ1
  have hγn : RatQ.le RatQ.zero (RatQ.div γ (RatQ.ofNat n)) :=
    RatQ.div_nonneg hγ0 (RatQ.le_of_lt hnp)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i j
    unfold depolChannel
    have hdiag : RatQ.le RatQ.zero (if i = j then RatQ.sub RatQ.one γ else RatQ.zero) := by
      split
      · exact h1mγ
      · exact RatQ.le_refl RatQ.zero
    exact RatQ.le_of_eqv_left (RatQ.add_zero RatQ.zero) (RatQ.add_le_add hdiag hγn)
  · intro j
    have hsplit := RatQ.sumFin_add
      (fun i : Fin n => if i = j then RatQ.sub RatQ.one γ else RatQ.zero)
      (fun _ : Fin n => RatQ.div γ (RatQ.ofNat n))
    have h1 := RatQ.sumFin_ite_eq j (fun _ => RatQ.sub RatQ.one γ)
    have h2 : RatQ.eqv (RatQ.sumFin n (fun _ => RatQ.div γ (RatQ.ofNat n))) γ :=
      RatQ.eqv_trans (RatQ.sumFin_const n (RatQ.div γ (RatQ.ofNat n)))
        (RatQ.eqv_trans (RatQ.mul_comm (RatQ.ofNat n) _) (RatQ.div_mul_cancel hne))
    exact RatQ.eqv_trans hsplit
      (RatQ.eqv_trans (RatQ.add_congr h1 h2) (RatQ.sub_add_cancel RatQ.one γ))
  · intro i
    have hsplit := RatQ.sumFin_add
      (fun j : Fin n => if i = j then RatQ.sub RatQ.one γ else RatQ.zero)
      (fun _ : Fin n => RatQ.div γ (RatQ.ofNat n))
    have hcomm_ite : RatQ.eqv
        (RatQ.sumFin n (fun j : Fin n => if i = j then RatQ.sub RatQ.one γ else RatQ.zero))
        (RatQ.sub RatQ.one γ) := by
      have hc : RatQ.eqv
          (RatQ.sumFin n (fun j : Fin n => if i = j then RatQ.sub RatQ.one γ else RatQ.zero))
          (RatQ.sumFin n (fun j : Fin n => if j = i then RatQ.sub RatQ.one γ else RatQ.zero)) := by
        apply RatQ.sumFin_congr
        intro j
        if h : i = j then
          subst h; simp only [ite_true]; exact RatQ.eqv_refl _
        else
          have h' : j ≠ i := fun heq => h heq.symm
          simp only [h, h', ite_false]; exact RatQ.eqv_refl _
      exact RatQ.eqv_trans hc (RatQ.sumFin_ite_eq i (fun _ => RatQ.sub RatQ.one γ))
    have h2 : RatQ.eqv (RatQ.sumFin n (fun _ => RatQ.div γ (RatQ.ofNat n))) γ :=
      RatQ.eqv_trans (RatQ.sumFin_const n (RatQ.div γ (RatQ.ofNat n)))
        (RatQ.eqv_trans (RatQ.mul_comm (RatQ.ofNat n) _) (RatQ.div_mul_cancel hne))
    exact RatQ.eqv_trans hsplit
      (RatQ.eqv_trans (RatQ.add_congr hcomm_ite h2) (RatQ.sub_add_cancel RatQ.one γ))

/-- Exact affine action of `K_γ` on any unit-sum vector `p`:
`(K_γ p)_i ≈ (1 - γ) p_i + γ u_i`, hence `(K_γ p)_i - u_i ≈ (1 - γ)(p_i - u_i)`. -/
theorem depolChannel_apply_eqv {n : Nat} (hn : 0 < n) (γ : RatQ) (p : Fin n → RatQ)
    (hsum : RatQ.eqv (RatQ.sumFin n p) RatQ.one) (i : Fin n) :
    RatQ.eqv (applyChannel (depolChannel n hn γ) p i)
             (RatQ.add (RatQ.mul (RatQ.sub RatQ.one γ) (p i))
                       (RatQ.mul γ (uniformDist n hn i))) := by
  unfold applyChannel depolChannel uniformDist
  have h1 : RatQ.eqv
      (RatQ.sumFin n (fun j => RatQ.mul (RatQ.add (if i = j then RatQ.sub RatQ.one γ else RatQ.zero)
                                                   (RatQ.div γ (RatQ.ofNat n))) (p j)))
      (RatQ.sumFin n (fun j => RatQ.add (RatQ.mul (if i = j then RatQ.sub RatQ.one γ else RatQ.zero) (p j))
                                        (RatQ.mul (RatQ.div γ (RatQ.ofNat n)) (p j)))) :=
    RatQ.sumFin_congr (fun j => RatQ.add_mul _ _ (p j))
  have h2 := RatQ.sumFin_add
    (fun j : Fin n => RatQ.mul (if i = j then RatQ.sub RatQ.one γ else RatQ.zero) (p j))
    (fun j : Fin n => RatQ.mul (RatQ.div γ (RatQ.ofNat n)) (p j))
  have hdiag : RatQ.eqv
      (RatQ.sumFin n (fun j : Fin n => RatQ.mul (if i = j then RatQ.sub RatQ.one γ else RatQ.zero) (p j)))
      (RatQ.mul (RatQ.sub RatQ.one γ) (p i)) := by
    have hc : RatQ.eqv
        (RatQ.sumFin n (fun j : Fin n => RatQ.mul (if i = j then RatQ.sub RatQ.one γ else RatQ.zero) (p j)))
        (RatQ.sumFin n (fun j : Fin n => if j = i then RatQ.mul (RatQ.sub RatQ.one γ) (p j) else RatQ.zero)) := by
      apply RatQ.sumFin_congr
      intro j
      if h : i = j then
        subst h; simp only [ite_true]; exact RatQ.eqv_refl _
      else
        have h' : j ≠ i := fun heq => h heq.symm
        simp only [h, h', ite_false]; exact RatQ.zero_mul (p j)
    exact RatQ.eqv_trans hc (RatQ.sumFin_ite_eq i (fun j => RatQ.mul (RatQ.sub RatQ.one γ) (p j)))
  have hmix : RatQ.eqv
      (RatQ.sumFin n (fun j : Fin n => RatQ.mul (RatQ.div γ (RatQ.ofNat n)) (p j)))
      (RatQ.mul γ (RatQ.div RatQ.one (RatQ.ofNat n))) := by
    let g := RatQ.div γ (RatQ.ofNat n)
    have ha := RatQ.sumFin_mul_left g p
    have hb : RatQ.eqv (RatQ.mul g (RatQ.sumFin n p)) g :=
      RatQ.eqv_trans (RatQ.mul_congr (RatQ.eqv_refl g) hsum) (RatQ.mul_one g)
    have hc : RatQ.eqv g (RatQ.mul γ (RatQ.div RatQ.one (RatQ.ofNat n))) :=
      RatQ.eqv_trans (RatQ.mul_congr (RatQ.eqv_symm (RatQ.mul_one γ)) (RatQ.eqv_refl _))
        (RatQ.mul_assoc γ RatQ.one _)
    exact RatQ.eqv_trans ha (RatQ.eqv_trans hb hc)
  exact RatQ.eqv_trans h1 (RatQ.eqv_trans h2 (RatQ.add_congr hdiag hmix))

theorem depolChannel_centered_eqv {n : Nat} (hn : 0 < n) (γ : RatQ) (p : Fin n → RatQ)
    (hsum : RatQ.eqv (RatQ.sumFin n p) RatQ.one) (i : Fin n) :
    RatQ.eqv (RatQ.sub (applyChannel (depolChannel n hn γ) p i) (uniformDist n hn i))
             (RatQ.mul (RatQ.sub RatQ.one γ) (RatQ.sub (p i) (uniformDist n hn i))) := by
  have hact := depolChannel_apply_eqv hn γ p hsum i
  have h1 := RatQ.sub_congr hact (RatQ.eqv_refl (uniformDist n hn i))
  let pi := p i
  let ui := uniformDist n hn i
  -- ((1 - γ) pi + γ ui) - ui ≈ (1 - γ)(pi - ui)
  have halg : RatQ.eqv
      (RatQ.sub (RatQ.add (RatQ.mul (RatQ.sub RatQ.one γ) pi) (RatQ.mul γ ui)) ui)
      (RatQ.mul (RatQ.sub RatQ.one γ) (RatQ.sub pi ui)) := by
    have hr := RatQ.mul_sub (RatQ.sub RatQ.one γ) pi ui
    have hγu : RatQ.eqv (RatQ.sub (RatQ.mul γ ui) ui) (RatQ.neg (RatQ.mul (RatQ.sub RatQ.one γ) ui)) := by
      have ha : RatQ.eqv (RatQ.sub (RatQ.mul γ ui) ui) (RatQ.mul (RatQ.sub γ RatQ.one) ui) :=
        RatQ.eqv_trans (RatQ.sub_congr (RatQ.eqv_refl _) (RatQ.eqv_symm (RatQ.one_mul ui)))
          (RatQ.eqv_symm (RatQ.sub_mul γ RatQ.one ui))
      have hb : RatQ.eqv (RatQ.sub γ RatQ.one) (RatQ.neg (RatQ.sub RatQ.one γ)) := by
        exact RatQ.eqv_trans (RatQ.add_comm γ (RatQ.neg RatQ.one))
          (RatQ.eqv_trans (RatQ.add_congr (RatQ.eqv_refl _) (RatQ.eqv_symm (RatQ.neg_neg γ)))
            (RatQ.eqv_symm (RatQ.neg_add RatQ.one (RatQ.neg γ))))
      exact RatQ.eqv_trans ha (RatQ.eqv_trans (RatQ.mul_congr hb (RatQ.eqv_refl ui)) (RatQ.neg_mul _ ui))
    exact RatQ.eqv_trans (RatQ.add_assoc (RatQ.mul (RatQ.sub RatQ.one γ) pi) (RatQ.mul γ ui) (RatQ.neg ui))
      (RatQ.eqv_trans (RatQ.add_congr (RatQ.eqv_refl _) hγu) (RatQ.eqv_symm hr))
  exact RatQ.eqv_trans h1 halg

/-- **Theorem C1a (Depolarizing Channel: Exact chi^2 Contraction):**
For any `n ≥ 1`, `0 < γ ≤ 1`, and unit-sum distribution `p`:
`D_{chi^2}(K_γ p || u) ≈ (1 - γ)^2 · D_{chi^2}(p || u)`.
Whenever `D_{chi^2}(p || u) > 0`, `D_{chi^2}(K_γ p || u) < D_{chi^2}(p || u)` strictly. -/
theorem depolarizing_chi2_contraction {n : Nat} (hn : 0 < n) (γ : RatQ)
    (hγ0 : RatQ.lt RatQ.zero γ) (hγ1 : RatQ.le γ RatQ.one)
    (p : Fin n → RatQ) (hsum : RatQ.eqv (RatQ.sumFin n p) RatQ.one) :
    RatQ.eqv (chi2Div (applyChannel (depolChannel n hn γ) p) (uniformDist n hn))
             (RatQ.mul (RatQ.mul (RatQ.sub RatQ.one γ) (RatQ.sub RatQ.one γ))
                       (chi2Div p (uniformDist n hn))) ∧
    (RatQ.lt RatQ.zero (chi2Div p (uniformDist n hn)) →
      RatQ.lt (chi2Div (applyChannel (depolChannel n hn γ) p) (uniformDist n hn))
              (chi2Div p (uniformDist n hn))) := by
  have hexact : RatQ.eqv (chi2Div (applyChannel (depolChannel n hn γ) p) (uniformDist n hn))
      (RatQ.mul (RatQ.mul (RatQ.sub RatQ.one γ) (RatQ.sub RatQ.one γ))
                (chi2Div p (uniformDist n hn))) := by
    have hterm : ∀ i : Fin n, RatQ.eqv
        (chi2Term (applyChannel (depolChannel n hn γ) p i) (uniformDist n hn i))
        (RatQ.mul (RatQ.mul (RatQ.sub RatQ.one γ) (RatQ.sub RatQ.one γ))
                  (chi2Term (p i) (uniformDist n hn i))) := by
      intro i
      have hc := depolChannel_centered_eqv hn γ p hsum i
      let c := RatQ.sub RatQ.one γ
      let d := RatQ.sub (p i) (uniformDist n hn i)
      let ui := uniformDist n hn i
      have h1 : RatQ.eqv (chi2Term (applyChannel (depolChannel n hn γ) p i) ui)
          (RatQ.div (RatQ.mul (RatQ.mul c d) (RatQ.mul c d)) ui) :=
        RatQ.div_congr (RatQ.mul_congr hc hc) (RatQ.eqv_refl ui)
      have h2 : RatQ.eqv (RatQ.mul (RatQ.mul c d) (RatQ.mul c d))
          (RatQ.mul (RatQ.mul c c) (RatQ.mul d d)) := by
        simp only [RatQ.eqv, RatQ.mul, Int.natCast_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      exact RatQ.eqv_trans h1
        (RatQ.eqv_trans (RatQ.div_congr h2 (RatQ.eqv_refl ui))
          (RatQ.eqv_symm (RatQ.mul_div_assoc (RatQ.mul c c) (RatQ.mul d d) ui)))
    exact RatQ.eqv_trans (RatQ.sumFin_congr hterm)
      (RatQ.sumFin_mul_left (RatQ.mul (RatQ.sub RatQ.one γ) (RatQ.sub RatQ.one γ)) _)
  refine ⟨hexact, ?_⟩
  intro hpos
  have hc_lt1 : RatQ.lt (RatQ.sub RatQ.one γ) RatQ.one := by
    have h := RatQ.add_le_add_left RatQ.one (RatQ.le_refl (RatQ.neg γ))
    -- 1 - γ < 1 since 0 < γ
    have hdiff : RatQ.lt RatQ.zero (RatQ.sub RatQ.one (RatQ.sub RatQ.one γ)) := by
      have heq : RatQ.eqv (RatQ.sub RatQ.one (RatQ.sub RatQ.one γ)) γ := by
        have hneg : RatQ.eqv (RatQ.neg (RatQ.sub RatQ.one γ)) (RatQ.add (RatQ.neg RatQ.one) γ) :=
          RatQ.eqv_trans (RatQ.neg_add RatQ.one (RatQ.neg γ))
            (RatQ.add_congr (RatQ.eqv_refl _) (RatQ.neg_neg γ))
        exact RatQ.eqv_trans (RatQ.add_congr (RatQ.eqv_refl RatQ.one) hneg)
          (RatQ.eqv_trans (RatQ.eqv_symm (RatQ.add_assoc RatQ.one (RatQ.neg RatQ.one) γ))
            (RatQ.eqv_trans (RatQ.add_congr (RatQ.add_neg_cancel RatQ.one) (RatQ.eqv_refl γ))
              (RatQ.zero_add γ)))
      exact RatQ.lt_of_eqv_right (RatQ.eqv_symm heq) hγ0
    exact (RatQ.sub_pos_iff_lt _ _).mp hdiff
  have hc_nn : RatQ.le RatQ.zero (RatQ.sub RatQ.one γ) := (RatQ.sub_nonneg_iff_le γ RatQ.one).mpr hγ1
  have hcsq_lt1 : RatQ.lt (RatQ.mul (RatQ.sub RatQ.one γ) (RatQ.sub RatQ.one γ)) RatQ.one := by
    have h1 : RatQ.le (RatQ.mul (RatQ.sub RatQ.one γ) (RatQ.sub RatQ.one γ))
        (RatQ.mul (RatQ.sub RatQ.one γ) RatQ.one) :=
      RatQ.mul_le_mul_of_nonneg_left hc_nn (RatQ.le_of_lt hc_lt1)
    exact RatQ.lt_of_le_of_lt (RatQ.le_of_eqv_right (RatQ.mul_one _) h1) hc_lt1
  have hmul_lt := RatQ.mul_lt_mul_of_pos_right hpos hcsq_lt1
  have hlt := RatQ.lt_of_eqv_right (RatQ.one_mul _) hmul_lt
  exact RatQ.lt_of_eqv_left (RatQ.eqv_symm hexact) hlt

/-- **Theorem C1b (Depolarizing Channel: Unique Fixed Point):**
For any `n ≥ 1`, `0 < γ`, and unit-sum distribution `p`:
`K_γ p ≈ p ↔ p ≈ uniformDist n`. -/
theorem depolarizing_unique_fixed_point {n : Nat} (hn : 0 < n) (γ : RatQ)
    (hγ0 : RatQ.lt RatQ.zero γ)
    (p : Fin n → RatQ) (hsum : RatQ.eqv (RatQ.sumFin n p) RatQ.one) :
    VecEqv (applyChannel (depolChannel n hn γ) p) p ↔ VecEqv p (uniformDist n hn) := by
  constructor
  · intro hfix i
    have hact := depolChannel_apply_eqv hn γ p hsum i
    have hpeq : RatQ.eqv (RatQ.add (RatQ.mul (RatQ.sub RatQ.one γ) (p i)) (RatQ.mul γ (uniformDist n hn i))) (p i) :=
      RatQ.eqv_trans (RatQ.eqv_symm hact) (hfix i)
    -- (1 - γ) pi + γ ui ≈ pi  ==>  γ ui ≈ γ pi  ==>  pi ≈ ui
    have hsub0 : RatQ.eqv (RatQ.mul γ (RatQ.sub (uniformDist n hn i) (p i))) RatQ.zero := by
      have hdiff : RatQ.eqv
          (RatQ.sub (RatQ.add (RatQ.mul (RatQ.sub RatQ.one γ) (p i)) (RatQ.mul γ (uniformDist n hn i))) (p i))
          RatQ.zero :=
        (RatQ.sub_eq_zero_iff _ _).mpr hpeq
      have hre : RatQ.eqv
          (RatQ.sub (RatQ.add (RatQ.mul (RatQ.sub RatQ.one γ) (p i)) (RatQ.mul γ (uniformDist n hn i))) (p i))
          (RatQ.mul γ (RatQ.sub (uniformDist n hn i) (p i))) := by
        let pi := p i; let ui := uniformDist n hn i
        have h1 : RatQ.eqv (RatQ.mul (RatQ.sub RatQ.one γ) pi) (RatQ.sub pi (RatQ.mul γ pi)) :=
          RatQ.eqv_trans (RatQ.sub_mul RatQ.one γ pi) (RatQ.sub_congr (RatQ.one_mul pi) (RatQ.eqv_refl _))
        have h2 : RatQ.eqv (RatQ.sub (RatQ.add (RatQ.sub pi (RatQ.mul γ pi)) (RatQ.mul γ ui)) pi)
            (RatQ.add (RatQ.neg (RatQ.mul γ pi)) (RatQ.mul γ ui)) := by
          have ha : RatQ.eqv (RatQ.add (RatQ.sub pi (RatQ.mul γ pi)) (RatQ.mul γ ui))
              (RatQ.add pi (RatQ.add (RatQ.neg (RatQ.mul γ pi)) (RatQ.mul γ ui))) :=
            RatQ.add_assoc pi (RatQ.neg (RatQ.mul γ pi)) (RatQ.mul γ ui)
          exact RatQ.eqv_trans (RatQ.sub_congr ha (RatQ.eqv_refl pi))
            (RatQ.eqv_trans (RatQ.sub_congr (RatQ.add_comm pi _) (RatQ.eqv_refl pi))
              (RatQ.add_sub_cancel _ pi))
        have h3 : RatQ.eqv (RatQ.add (RatQ.neg (RatQ.mul γ pi)) (RatQ.mul γ ui))
            (RatQ.mul γ (RatQ.sub ui pi)) :=
          RatQ.eqv_trans (RatQ.add_comm _ _) (RatQ.eqv_symm (RatQ.mul_sub γ ui pi))
        exact RatQ.eqv_trans (RatQ.sub_congr (RatQ.add_congr h1 (RatQ.eqv_refl _)) (RatQ.eqv_refl pi))
          (RatQ.eqv_trans h2 h3)
      exact RatQ.eqv_trans (RatQ.eqv_symm hre) hdiff
    have hle1 : RatQ.le (RatQ.mul γ (RatQ.sub (uniformDist n hn i) (p i))) (RatQ.mul γ RatQ.zero) :=
      RatQ.le_of_eqv (RatQ.eqv_trans hsub0 (RatQ.eqv_symm (RatQ.mul_zero γ)))
    have hle2 : RatQ.le (RatQ.mul γ RatQ.zero) (RatQ.mul γ (RatQ.sub (uniformDist n hn i) (p i))) :=
      RatQ.le_of_eqv (RatQ.eqv_trans (RatQ.mul_zero γ) (RatQ.eqv_symm hsub0))
    have hdiff0 : RatQ.eqv (RatQ.sub (uniformDist n hn i) (p i)) RatQ.zero :=
      RatQ.le_antisymm_eqv (RatQ.le_of_mul_le_mul_left hγ0 hle1) (RatQ.le_of_mul_le_mul_left hγ0 hle2)
    exact RatQ.eqv_symm ((RatQ.sub_eq_zero_iff _ _).mp hdiff0)
  · intro hunif i
    have hc := depolChannel_centered_eqv hn γ p hsum i
    have hd0 : RatQ.eqv (RatQ.sub (p i) (uniformDist n hn i)) RatQ.zero :=
      (RatQ.sub_eq_zero_iff _ _).mpr (hunif i)
    have h0 : RatQ.eqv (RatQ.sub (applyChannel (depolChannel n hn γ) p i) (uniformDist n hn i)) RatQ.zero :=
      RatQ.eqv_trans hc (RatQ.eqv_trans (RatQ.mul_congr (RatQ.eqv_refl _) hd0) (RatQ.mul_zero _))
    exact RatQ.eqv_trans ((RatQ.sub_eq_zero_iff _ _).mp h0) (RatQ.eqv_symm (hunif i))

/-! ### Class 2: Block-Averaging Channel (Idempotent, Orthogonal Block Supports) -/

/-- Block-diagonal doubly-stochastic block-averaging channel on `Fin 4`
with orthogonal pointer blocks `{0, 1}` and `{2, 3}`. -/
def blockAvgChannel4 : Fin 4 → Fin 4 → RatQ :=
  fun i j =>
    if (i.val < 2 && j.val < 2) || (2 ≤ i.val && 2 ≤ j.val) then RatQ.half else RatQ.zero

theorem blockAvgChannel4_doubly_stochastic : IsDoublyStochastic blockAvgChannel4 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> decide

/-- **Theorem C2a (Exact Idempotence of the Block-Averaging Channel):** `B² ≈ B`. -/
theorem blockAvgChannel4_idempotent :
    ChannelEqv (compChannel blockAvgChannel4 blockAvgChannel4) blockAvgChannel4 := by
  unfold ChannelEqv
  decide

/-- **Theorem C2b (Orthogonal Support Preservation):**
Block-0 inputs remain supported on `{0,1}`, block-1 inputs remain supported on `{2,3}`,
and their images remain strictly orthogonal (`⟨B v0, B v1⟩ ≈ 0`). -/
theorem blockAvgChannel4_preserves_orthogonal_supports (v0 v1 : Fin 4 → RatQ)
    (h0 : RatQ.eqv (v0 ⟨2, by decide⟩) RatQ.zero ∧ RatQ.eqv (v0 ⟨3, by decide⟩) RatQ.zero)
    (h1 : RatQ.eqv (v1 ⟨0, by decide⟩) RatQ.zero ∧ RatQ.eqv (v1 ⟨1, by decide⟩) RatQ.zero) :
    RatQ.eqv (applyChannel blockAvgChannel4 v0 ⟨2, by decide⟩) RatQ.zero ∧
    RatQ.eqv (applyChannel blockAvgChannel4 v0 ⟨3, by decide⟩) RatQ.zero ∧
    RatQ.eqv (applyChannel blockAvgChannel4 v1 ⟨0, by decide⟩) RatQ.zero ∧
    RatQ.eqv (applyChannel blockAvgChannel4 v1 ⟨1, by decide⟩) RatQ.zero ∧
    RatQ.eqv (innerProd (applyChannel blockAvgChannel4 v0) (applyChannel blockAvgChannel4 v1))
             RatQ.zero := by
  have hz02 : RatQ.eqv (applyChannel blockAvgChannel4 v0 ⟨2, by decide⟩) RatQ.zero := by
    apply RatQ.sumFin_zero_fn
    intro j
    match j with
    | ⟨0, _⟩ => exact RatQ.zero_mul _
    | ⟨1, _⟩ => exact RatQ.zero_mul _
    | ⟨2, _⟩ => exact RatQ.eqv_trans (RatQ.mul_congr (RatQ.eqv_refl _) h0.1) (RatQ.mul_zero _)
    | ⟨3, _⟩ => exact RatQ.eqv_trans (RatQ.mul_congr (RatQ.eqv_refl _) h0.2) (RatQ.mul_zero _)
  have hz03 : RatQ.eqv (applyChannel blockAvgChannel4 v0 ⟨3, by decide⟩) RatQ.zero := by
    apply RatQ.sumFin_zero_fn
    intro j
    match j with
    | ⟨0, _⟩ => exact RatQ.zero_mul _
    | ⟨1, _⟩ => exact RatQ.zero_mul _
    | ⟨2, _⟩ => exact RatQ.eqv_trans (RatQ.mul_congr (RatQ.eqv_refl _) h0.1) (RatQ.mul_zero _)
    | ⟨3, _⟩ => exact RatQ.eqv_trans (RatQ.mul_congr (RatQ.eqv_refl _) h0.2) (RatQ.mul_zero _)
  have hz10 : RatQ.eqv (applyChannel blockAvgChannel4 v1 ⟨0, by decide⟩) RatQ.zero := by
    apply RatQ.sumFin_zero_fn
    intro j
    match j with
    | ⟨0, _⟩ => exact RatQ.eqv_trans (RatQ.mul_congr (RatQ.eqv_refl _) h1.1) (RatQ.mul_zero _)
    | ⟨1, _⟩ => exact RatQ.eqv_trans (RatQ.mul_congr (RatQ.eqv_refl _) h1.2) (RatQ.mul_zero _)
    | ⟨2, _⟩ => exact RatQ.zero_mul _
    | ⟨3, _⟩ => exact RatQ.zero_mul _
  have hz11 : RatQ.eqv (applyChannel blockAvgChannel4 v1 ⟨1, by decide⟩) RatQ.zero := by
    apply RatQ.sumFin_zero_fn
    intro j
    match j with
    | ⟨0, _⟩ => exact RatQ.eqv_trans (RatQ.mul_congr (RatQ.eqv_refl _) h1.1) (RatQ.mul_zero _)
    | ⟨1, _⟩ => exact RatQ.eqv_trans (RatQ.mul_congr (RatQ.eqv_refl _) h1.2) (RatQ.mul_zero _)
    | ⟨2, _⟩ => exact RatQ.zero_mul _
    | ⟨3, _⟩ => exact RatQ.zero_mul _
  have horth : RatQ.eqv
      (innerProd (applyChannel blockAvgChannel4 v0) (applyChannel blockAvgChannel4 v1))
      RatQ.zero := by
    apply RatQ.sumFin_zero_fn
    intro i
    match i with
    | ⟨0, _⟩ => exact RatQ.eqv_trans (RatQ.mul_congr (RatQ.eqv_refl _) hz10) (RatQ.mul_zero _)
    | ⟨1, _⟩ => exact RatQ.eqv_trans (RatQ.mul_congr (RatQ.eqv_refl _) hz11) (RatQ.mul_zero _)
    | ⟨2, _⟩ => exact RatQ.eqv_trans (RatQ.mul_congr hz02 (RatQ.eqv_refl _)) (RatQ.zero_mul _)
    | ⟨3, _⟩ => exact RatQ.eqv_trans (RatQ.mul_congr hz03 (RatQ.eqv_refl _)) (RatQ.zero_mul _)
  exact ⟨hz02, hz03, hz10, hz11, horth⟩

/-- One-parameter family of block-uniform states `(a/2, a/2, (1-a)/2, (1-a)/2)`. -/
def blockAvgFixedState (a : RatQ) : Fin 4 → RatQ :=
  fun i => if i.val < 2 then RatQ.mul RatQ.half a else RatQ.mul RatQ.half (RatQ.sub RatQ.one a)

/-- **Theorem C2c (One-Parameter Fixed-Point Family and chi^2 Preservation on It):**
Every `blockAvgFixedState a` is an EXACT fixed point of `blockAvgChannel4` and preserves
`chi2Div` identically against every reference `q`. -/
theorem blockAvgChannel4_fixed_family (a : RatQ) (q : Fin 4 → RatQ) :
    VecEqv (applyChannel blockAvgChannel4 (blockAvgFixedState a)) (blockAvgFixedState a) ∧
    RatQ.eqv (chi2Div (applyChannel blockAvgChannel4 (blockAvgFixedState a)) q)
             (chi2Div (blockAvgFixedState a) q) := by
  have hhalf_sum : ∀ x : RatQ, RatQ.eqv (RatQ.add (RatQ.mul RatQ.half x) (RatQ.mul RatQ.half x)) x := by
    intro x
    have h1 : RatQ.eqv (RatQ.add RatQ.half RatQ.half) RatQ.one := by decide
    exact RatQ.eqv_trans (RatQ.eqv_symm (RatQ.add_mul RatQ.half RatQ.half x))
      (RatQ.eqv_trans (RatQ.mul_congr h1 (RatQ.eqv_refl x)) (RatQ.one_mul x))
  have hfix : VecEqv (applyChannel blockAvgChannel4 (blockAvgFixedState a)) (blockAvgFixedState a) := by
    intro i
    match i with
    | ⟨0, _⟩ =>
      unfold applyChannel blockAvgChannel4 blockAvgFixedState
      simp only [RatQ.sumFin, Fin.last, Fin.castSucc]
      let x := RatQ.mul RatQ.half a
      let y := RatQ.mul RatQ.half (RatQ.sub RatQ.one a)
      have ha := RatQ.eqv_trans (RatQ.add_congr (RatQ.zero_add (RatQ.mul RatQ.half x)) (RatQ.eqv_refl _))
        (hhalf_sum x)
      have hb := RatQ.eqv_trans (RatQ.add_congr ha (RatQ.zero_mul y)) (RatQ.add_zero x)
      exact RatQ.eqv_trans (RatQ.add_congr hb (RatQ.zero_mul y)) (RatQ.add_zero x)
    | ⟨1, _⟩ =>
      unfold applyChannel blockAvgChannel4 blockAvgFixedState
      simp only [RatQ.sumFin, Fin.last, Fin.castSucc]
      let x := RatQ.mul RatQ.half a
      let y := RatQ.mul RatQ.half (RatQ.sub RatQ.one a)
      have ha := RatQ.eqv_trans (RatQ.add_congr (RatQ.zero_add (RatQ.mul RatQ.half x)) (RatQ.eqv_refl _))
        (hhalf_sum x)
      have hb := RatQ.eqv_trans (RatQ.add_congr ha (RatQ.zero_mul y)) (RatQ.add_zero x)
      exact RatQ.eqv_trans (RatQ.add_congr hb (RatQ.zero_mul y)) (RatQ.add_zero x)
    | ⟨2, _⟩ =>
      unfold applyChannel blockAvgChannel4 blockAvgFixedState
      simp only [RatQ.sumFin, Fin.last, Fin.castSucc]
      let x := RatQ.mul RatQ.half a
      let y := RatQ.mul RatQ.half (RatQ.sub RatQ.one a)
      have h0a := RatQ.eqv_trans (RatQ.add_congr (RatQ.zero_add (RatQ.mul RatQ.zero x)) (RatQ.zero_mul x))
        (RatQ.eqv_trans (RatQ.add_congr (RatQ.zero_mul x) (RatQ.eqv_refl _)) (RatQ.add_zero RatQ.zero))
      have hb := RatQ.eqv_trans (RatQ.add_congr h0a (RatQ.eqv_refl (RatQ.mul RatQ.half y))) (RatQ.zero_add _)
      exact RatQ.eqv_trans (RatQ.add_congr hb (RatQ.eqv_refl (RatQ.mul RatQ.half y))) (hhalf_sum y)
    | ⟨3, _⟩ =>
      unfold applyChannel blockAvgChannel4 blockAvgFixedState
      simp only [RatQ.sumFin, Fin.last, Fin.castSucc]
      let x := RatQ.mul RatQ.half a
      let y := RatQ.mul RatQ.half (RatQ.sub RatQ.one a)
      have h0a := RatQ.eqv_trans (RatQ.add_congr (RatQ.zero_add (RatQ.mul RatQ.zero x)) (RatQ.zero_mul x))
        (RatQ.eqv_trans (RatQ.add_congr (RatQ.zero_mul x) (RatQ.eqv_refl _)) (RatQ.add_zero RatQ.zero))
      have hb := RatQ.eqv_trans (RatQ.add_congr h0a (RatQ.eqv_refl (RatQ.mul RatQ.half y))) (RatQ.zero_add _)
      exact RatQ.eqv_trans (RatQ.add_congr hb (RatQ.eqv_refl (RatQ.mul RatQ.half y))) (hhalf_sum y)
  exact ⟨hfix, chi2Div_congr hfix (fun _ => RatQ.eqv_refl _)⟩

/-- Deterministic embedding `Fin 2 → Fin 4` (`0 ↦ 0`, `1 ↦ 3`), written as a 4×2
column-stochastic matrix; it preserves chi^2 (`classicalCopy2to4_preserves_chi2`). -/
def classicalCopy2to4 : Fin 4 → Fin 2 → RatQ :=
  fun i j =>
    if (i.val == 0 && j.val == 0) || (i.val == 3 && j.val == 1) then RatQ.one else RatQ.zero

theorem classicalCopy2to4_col_stochastic : IsColStochastic classicalCopy2to4 := by
  refine ⟨?_, ?_⟩ <;> decide

theorem classicalCopy2to4_preserves_chi2 (p q : Fin 2 → RatQ) :
    RatQ.eqv (chi2Div (applyChannel classicalCopy2to4 p) (applyChannel classicalCopy2to4 q))
             (chi2Div p q) := by
  have hact : ∀ (v : Fin 2 → RatQ),
      RatQ.eqv (applyChannel classicalCopy2to4 v ⟨0, by decide⟩) (v ⟨0, by decide⟩) ∧
      RatQ.eqv (applyChannel classicalCopy2to4 v ⟨1, by decide⟩) RatQ.zero ∧
      RatQ.eqv (applyChannel classicalCopy2to4 v ⟨2, by decide⟩) RatQ.zero ∧
      RatQ.eqv (applyChannel classicalCopy2to4 v ⟨3, by decide⟩) (v ⟨1, by decide⟩) := by
    intro v
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold applyChannel classicalCopy2to4
      simp only [RatQ.sumFin, Fin.last, Fin.castSucc]
      exact RatQ.eqv_trans
        (RatQ.add_congr (RatQ.eqv_trans (RatQ.zero_add _) (RatQ.one_mul _)) (RatQ.zero_mul _))
        (RatQ.add_zero _)
    · apply RatQ.sumFin_zero_fn; intro j; match j with | ⟨0, _⟩ => exact RatQ.zero_mul _ | ⟨1, _⟩ => exact RatQ.zero_mul _
    · apply RatQ.sumFin_zero_fn; intro j; match j with | ⟨0, _⟩ => exact RatQ.zero_mul _ | ⟨1, _⟩ => exact RatQ.zero_mul _
    · unfold applyChannel classicalCopy2to4
      simp only [RatQ.sumFin, Fin.last, Fin.castSucc]
      exact RatQ.eqv_trans
        (RatQ.add_congr (RatQ.eqv_trans (RatQ.zero_add _) (RatQ.zero_mul _)) (RatQ.one_mul _))
        (RatQ.zero_add _)
  have hp := hact p
  have hq := hact q
  have ht0 : RatQ.eqv (chi2Term (applyChannel classicalCopy2to4 p ⟨0, by decide⟩)
                                (applyChannel classicalCopy2to4 q ⟨0, by decide⟩))
                      (chi2Term (p ⟨0, by decide⟩) (q ⟨0, by decide⟩)) :=
    RatQ.div_congr (RatQ.mul_congr (RatQ.sub_congr hp.1 hq.1) (RatQ.sub_congr hp.1 hq.1)) hq.1
  have ht1 : RatQ.eqv (chi2Term (applyChannel classicalCopy2to4 p ⟨1, by decide⟩)
                                (applyChannel classicalCopy2to4 q ⟨1, by decide⟩)) RatQ.zero :=
    RatQ.eqv_trans
      (RatQ.div_congr (RatQ.mul_congr (RatQ.sub_congr hp.2.1 hq.2.1) (RatQ.sub_congr hp.2.1 hq.2.1)) hq.2.1)
      (by decide)
  have ht2 : RatQ.eqv (chi2Term (applyChannel classicalCopy2to4 p ⟨2, by decide⟩)
                                (applyChannel classicalCopy2to4 q ⟨2, by decide⟩)) RatQ.zero :=
    RatQ.eqv_trans
      (RatQ.div_congr (RatQ.mul_congr (RatQ.sub_congr hp.2.2.1 hq.2.2.1) (RatQ.sub_congr hp.2.2.1 hq.2.2.1)) hq.2.2.1)
      (by decide)
  have ht3 : RatQ.eqv (chi2Term (applyChannel classicalCopy2to4 p ⟨3, by decide⟩)
                                (applyChannel classicalCopy2to4 q ⟨3, by decide⟩))
                      (chi2Term (p ⟨1, by decide⟩) (q ⟨1, by decide⟩)) :=
    RatQ.div_congr (RatQ.mul_congr (RatQ.sub_congr hp.2.2.2 hq.2.2.2) (RatQ.sub_congr hp.2.2.2 hq.2.2.2)) hq.2.2.2
  unfold chi2Div
  simp only [RatQ.sumFin, Fin.last, Fin.castSucc]
  have hleft : RatQ.eqv
      (RatQ.add
        (RatQ.add
          (RatQ.add
            (RatQ.add RatQ.zero (chi2Term (applyChannel classicalCopy2to4 p ⟨0, by decide⟩)
                                          (applyChannel classicalCopy2to4 q ⟨0, by decide⟩)))
            (chi2Term (applyChannel classicalCopy2to4 p ⟨1, by decide⟩)
                      (applyChannel classicalCopy2to4 q ⟨1, by decide⟩)))
          (chi2Term (applyChannel classicalCopy2to4 p ⟨2, by decide⟩)
                    (applyChannel classicalCopy2to4 q ⟨2, by decide⟩)))
        (chi2Term (applyChannel classicalCopy2to4 p ⟨3, by decide⟩)
                  (applyChannel classicalCopy2to4 q ⟨3, by decide⟩)))
      (RatQ.add (RatQ.add RatQ.zero (chi2Term (p ⟨0, by decide⟩) (q ⟨0, by decide⟩)))
                (chi2Term (p ⟨1, by decide⟩) (q ⟨1, by decide⟩))) := by
    have s1 := RatQ.add_congr (RatQ.eqv_refl RatQ.zero) ht0
    have s2 := RatQ.eqv_trans (RatQ.add_congr s1 ht1) (RatQ.add_zero _)
    have s3 := RatQ.eqv_trans (RatQ.add_congr s2 ht2) (RatQ.add_zero _)
    exact RatQ.add_congr s3 ht3
  exact hleft

/-! ### Class 3: General-n Permutation Channels and Block-Permuting Permutations on `Fin 4` -/

/-- General permutation channel `K_σ` for any map `σ : Fin n → Fin n`. -/
def permChannel {n : Nat} (σ : Fin n → Fin n) : Fin n → Fin n → RatQ :=
  fun i j => if i = σ j then RatQ.one else RatQ.zero

theorem permChannel_doubly_stochastic {n : Nat} (σ σInv : Fin n → Fin n)
    (hleft : ∀ j, σInv (σ j) = j) (hright : ∀ i, σ (σInv i) = i) :
    IsDoublyStochastic (permChannel σ) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i j; unfold permChannel; split <;> decide
  · intro j
    exact RatQ.sumFin_ite_eq (σ j) (fun _ => RatQ.one)
  · intro i
    have hc : RatQ.eqv (RatQ.sumFin n (fun j => permChannel σ i j))
        (RatQ.sumFin n (fun j => if j = σInv i then RatQ.one else RatQ.zero)) := by
      apply RatQ.sumFin_congr
      intro j
      unfold permChannel
      if h : i = σ j then
        have hj : j = σInv i := by rw [h, hleft j]
        split
        · exact RatQ.eqv_refl _
        · contradiction
      else
        have hj : j ≠ σInv i := by intro heq; apply h; rw [heq, hright i]
        split
        · contradiction
        · exact RatQ.eqv_refl _
    exact RatQ.eqv_trans hc (RatQ.sumFin_ite_eq (σInv i) (fun _ => RatQ.one))

theorem permChannel_apply {n : Nat} (σ σInv : Fin n → Fin n)
    (hleft : ∀ j, σInv (σ j) = j) (hright : ∀ i, σ (σInv i) = i)
    (v : Fin n → RatQ) (i : Fin n) :
    RatQ.eqv (applyChannel (permChannel σ) v i) (v (σInv i)) := by
  have hc : RatQ.eqv (applyChannel (permChannel σ) v i)
      (RatQ.sumFin n (fun j => if j = σInv i then v j else RatQ.zero)) := by
    apply RatQ.sumFin_congr
    intro j
    unfold permChannel
    if h : i = σ j then
      have hj : j = σInv i := by rw [h, hleft j]
      split
      · exact RatQ.one_mul (v j)
      · contradiction
    else
      have hj : j ≠ σInv i := by intro heq; apply h; rw [heq, hright i]
      split
      · contradiction
      · exact RatQ.zero_mul (v j)
  exact RatQ.eqv_trans hc (RatQ.sumFin_ite_eq (σInv i) v)

/-- **Theorem C3a (General-n Reversible Permutation Exact chi^2 Isometry):**
For ANY `n`, ANY bijection `(σ, σInv)` on `Fin n`, and ANY vectors `p, q`,
`D_{chi^2}(K_σ p || K_σ q) ≈ D_{chi^2}(p || q)`. -/
theorem permChannel_preserves_chi2 {n : Nat} (σ σInv : Fin n → Fin n)
    (hleft : ∀ j, σInv (σ j) = j) (hright : ∀ i, σ (σInv i) = i)
    (p q : Fin n → RatQ) :
    RatQ.eqv (chi2Div (applyChannel (permChannel σ) p) (applyChannel (permChannel σ) q))
             (chi2Div p q) := by
  have h1 : RatQ.eqv (chi2Div (applyChannel (permChannel σ) p) (applyChannel (permChannel σ) q))
      (RatQ.sumFin n (fun i => chi2Term (p (σInv i)) (q (σInv i)))) :=
    chi2Div_congr (permChannel_apply σ σInv hleft hright p) (permChannel_apply σ σInv hleft hright q)
  have h2 := RatQ.sumFin_perm σInv σ hright hleft (fun j => chi2Term (p j) (q j))
  exact RatQ.eqv_trans h1 h2

/-- Concrete 4-cycle bijection `0→2→1→3→0` on `Fin 4` (maps block `{0,1}` into `{2,3}`). -/
def cyclePerm4 : Fin 4 → Fin 4
  | ⟨0, _⟩ => ⟨2, by decide⟩
  | ⟨1, _⟩ => ⟨3, by decide⟩
  | ⟨2, _⟩ => ⟨1, by decide⟩
  | ⟨3, _⟩ => ⟨0, by decide⟩

def cyclePerm4Inv : Fin 4 → Fin 4
  | ⟨0, _⟩ => ⟨3, by decide⟩
  | ⟨1, _⟩ => ⟨2, by decide⟩
  | ⟨2, _⟩ => ⟨0, by decide⟩
  | ⟨3, _⟩ => ⟨1, by decide⟩

def cycleChannel4 : Fin 4 → Fin 4 → RatQ := permChannel cyclePerm4

theorem cyclePerm4_left (j : Fin 4) : cyclePerm4Inv (cyclePerm4 j) = j := by
  match j with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl

theorem cyclePerm4_right (i : Fin 4) : cyclePerm4 (cyclePerm4Inv i) = i := by
  match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl

/-- Block-swapping permutation on `Fin 4 ≅ Fin 2 × Fin 2` (`(s, c) ↦ (1 - s, c)`, i.e.
`0↔2, 1↔3`). It exchanges the blocks `{0,1}` and `{2,3}` and fixes the second coordinate `c`. -/
def blockSwapPerm4 : Fin 4 → Fin 4
  | ⟨0, _⟩ => ⟨2, by decide⟩
  | ⟨1, _⟩ => ⟨3, by decide⟩
  | ⟨2, _⟩ => ⟨0, by decide⟩
  | ⟨3, _⟩ => ⟨1, by decide⟩

def blockSwapChannel4 : Fin 4 → Fin 4 → RatQ := permChannel blockSwapPerm4

theorem blockSwapPerm4_inv (j : Fin 4) : blockSwapPerm4 (blockSwapPerm4 j) = j := by
  match j with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl

/-- **Theorem C3b (Marginal Invariance under a Block-Swapping Permutation):**
the permutation channel `blockSwapChannel4` exchanges the blocks `{0,1} ↔ {2,3}`, preserves
`D_{chi^2}(p || q)` (as every permutation channel does), and leaves the marginal
`(p_0 + p_2, p_1 + p_3)` on the second coordinate of `Fin 2 × Fin 2` unchanged. -/
theorem block_swap_marginal_invariance (p q : Fin 4 → RatQ) :
    RatQ.eqv (chi2Div (applyChannel blockSwapChannel4 p) (applyChannel blockSwapChannel4 q))
             (chi2Div p q) ∧
    RatQ.eqv (RatQ.add (applyChannel blockSwapChannel4 p ⟨0, by decide⟩)
                       (applyChannel blockSwapChannel4 p ⟨2, by decide⟩))
             (RatQ.add (p ⟨0, by decide⟩) (p ⟨2, by decide⟩)) ∧
    RatQ.eqv (RatQ.add (applyChannel blockSwapChannel4 p ⟨1, by decide⟩)
                       (applyChannel blockSwapChannel4 p ⟨3, by decide⟩))
             (RatQ.add (p ⟨1, by decide⟩) (p ⟨3, by decide⟩)) := by
  have hiso := permChannel_preserves_chi2 blockSwapPerm4 blockSwapPerm4
    blockSwapPerm4_inv blockSwapPerm4_inv p q
  have h0 := permChannel_apply blockSwapPerm4 blockSwapPerm4 blockSwapPerm4_inv blockSwapPerm4_inv p ⟨0, by decide⟩
  have h1 := permChannel_apply blockSwapPerm4 blockSwapPerm4 blockSwapPerm4_inv blockSwapPerm4_inv p ⟨1, by decide⟩
  have h2 := permChannel_apply blockSwapPerm4 blockSwapPerm4 blockSwapPerm4_inv blockSwapPerm4_inv p ⟨2, by decide⟩
  have h3 := permChannel_apply blockSwapPerm4 blockSwapPerm4 blockSwapPerm4_inv blockSwapPerm4_inv p ⟨3, by decide⟩
  refine ⟨hiso, ?_, ?_⟩
  · exact RatQ.eqv_trans (RatQ.add_congr h0 h2) (RatQ.add_comm _ _)
  · exact RatQ.eqv_trans (RatQ.add_congr h1 h3) (RatQ.add_comm _ _)

/-! ### Theorem C4: Exact Algebraic Separation of the Three Channel Classes on `Fin 4` -/

def K_dec4 : Fin 4 → Fin 4 → RatQ := depolChannel 4 (by decide) RatQ.half

def u4 : Fin 4 → RatQ := uniformDist 4 (by decide)

/-- Non-uniform witness distribution `(1/2, 0, 1/4, 1/4)` with intra-block asymmetry. -/
def pWitness4 : Fin 4 → RatQ
  | ⟨0, _⟩ => RatQ.half
  | ⟨1, _⟩ => RatQ.zero
  | ⟨2, _⟩ => ⟨1, 4, by decide⟩
  | ⟨3, _⟩ => ⟨1, 4, by decide⟩

/-- Pointer-0 basis state `(1, 0, 0, 0)`. -/
def e0_4 : Fin 4 → RatQ
  | ⟨0, _⟩ => RatQ.one
  | _ => RatQ.zero

/-- **Theorem C4 (Algebraic Separation of Three Classical Channel Classes on `Fin 4`):**
On the shared 4-state space with uniform reference `u4`, the three classical doubly-stochastic
channels `K_dec4` (depolarizing, `γ = 1/2`), `blockAvgChannel4` (block averaging), and
`cycleChannel4` (a 4-cycle permutation) are pairwise separated by exact algebraic invariants:
1. `K_dec4`: strictly contracts `D_{chi^2}` by `(1/2)^2 = 1/4`, has unique fixed point `u4`,
   is NOT idempotent, and is NOT `chi^2`-preserving.
2. `blockAvgChannel4`: is EXACTLY idempotent (`B² ≈ B`), preserves orthogonal block supports,
   has distinct non-uniform fixed points (`blockAvgFixedState 1 ≠ blockAvgFixedState 0`), yet strictly
   contracts intra-block noise `pWitness4` (hence NOT globally `chi^2`-preserving).
3. `cycleChannel4`: is globally `chi^2`-preserving for ALL `(p, q)`, is reversible
   (`K_cyc · K_cyc⁻¹ ≈ I`), is NOT idempotent, and maps block `{0,1}` into `{2,3}`. -/
theorem three_class_channel_separation :
    -- All 3 are doubly-stochastic
    IsDoublyStochastic K_dec4 ∧
    IsDoublyStochastic blockAvgChannel4 ∧
    IsDoublyStochastic cycleChannel4 ∧
    -- Class 1 (depolarizing): strict contraction + unique fixed point + non-idempotent
    RatQ.lt (chi2Div (applyChannel K_dec4 pWitness4) u4) (chi2Div pWitness4 u4) ∧
    (∀ p, RatQ.eqv (RatQ.sumFin 4 p) RatQ.one → (VecEqv (applyChannel K_dec4 p) p ↔ VecEqv p u4)) ∧
    ¬ ChannelEqv (compChannel K_dec4 K_dec4) K_dec4 ∧
    -- Class 2 (block averaging): idempotent + multiple fixed points + intra-block strict contraction
    ChannelEqv (compChannel blockAvgChannel4 blockAvgChannel4) blockAvgChannel4 ∧
    (VecEqv (applyChannel blockAvgChannel4 (blockAvgFixedState RatQ.one)) (blockAvgFixedState RatQ.one) ∧
     VecEqv (applyChannel blockAvgChannel4 (blockAvgFixedState RatQ.zero)) (blockAvgFixedState RatQ.zero) ∧
     ¬ VecEqv (blockAvgFixedState RatQ.one) (blockAvgFixedState RatQ.zero)) ∧
    RatQ.lt (chi2Div (applyChannel blockAvgChannel4 pWitness4) u4) (chi2Div pWitness4 u4) ∧
    -- Class 3 (permutation): global chi^2 isometry + reversible + non-idempotent + moves blocks
    (∀ p q : Fin 4 → RatQ,
      RatQ.eqv (chi2Div (applyChannel cycleChannel4 p) (applyChannel cycleChannel4 q))
               (chi2Div p q)) ∧
    ChannelEqv (compChannel cycleChannel4 (permChannel cyclePerm4Inv)) (idChannel 4) ∧
    ¬ ChannelEqv (compChannel cycleChannel4 cycleChannel4) cycleChannel4 ∧
    RatQ.eqv (applyChannel cycleChannel4 e0_4 ⟨2, by decide⟩) RatQ.one := by
  have hdec_ds := depolChannel_doubly_stochastic (n := 4) (by decide) RatQ.half (by decide) (by decide)
  have hcyc_ds := permChannel_doubly_stochastic cyclePerm4 cyclePerm4Inv cyclePerm4_left cyclePerm4_right
  have hdec_strict : RatQ.lt (chi2Div (applyChannel K_dec4 pWitness4) u4) (chi2Div pWitness4 u4) := by
    decide
  have hdec_uniq : ∀ p, RatQ.eqv (RatQ.sumFin 4 p) RatQ.one →
      (VecEqv (applyChannel K_dec4 p) p ↔ VecEqv p u4) :=
    fun p hsum => depolarizing_unique_fixed_point (n := 4) (by decide) RatQ.half (by decide) p hsum
  have hdec_not_idem : ¬ ChannelEqv (compChannel K_dec4 K_dec4) K_dec4 := by
    intro h
    have h00 := h ⟨0, by decide⟩ ⟨0, by decide⟩
    exact absurd h00 (by decide)
  have hblk_fp1 := (blockAvgChannel4_fixed_family RatQ.one u4).1
  have hblk_fp0 := (blockAvgChannel4_fixed_family RatQ.zero u4).1
  have hblk_neq : ¬ VecEqv (blockAvgFixedState RatQ.one) (blockAvgFixedState RatQ.zero) := by
    intro h
    exact absurd (h ⟨0, by decide⟩) (by decide)
  have hblk_contract :
      RatQ.lt (chi2Div (applyChannel blockAvgChannel4 pWitness4) u4) (chi2Div pWitness4 u4) := by
    decide
  have hcyc_iso : ∀ p q : Fin 4 → RatQ,
      RatQ.eqv (chi2Div (applyChannel cycleChannel4 p) (applyChannel cycleChannel4 q))
               (chi2Div p q) :=
    permChannel_preserves_chi2 cyclePerm4 cyclePerm4Inv cyclePerm4_left cyclePerm4_right
  have hcyc_rev : ChannelEqv (compChannel cycleChannel4 (permChannel cyclePerm4Inv)) (idChannel 4) := by
    unfold ChannelEqv
    decide
  have hcyc_not_idem : ¬ ChannelEqv (compChannel cycleChannel4 cycleChannel4) cycleChannel4 := by
    intro h
    exact absurd (h ⟨2, by decide⟩ ⟨0, by decide⟩) (by decide)
  have hcyc_perm_blk : RatQ.eqv (applyChannel cycleChannel4 e0_4 ⟨2, by decide⟩) RatQ.one := by
    decide
  exact ⟨hdec_ds, blockAvgChannel4_doubly_stochastic, hcyc_ds,
         hdec_strict, hdec_uniq, hdec_not_idem,
         blockAvgChannel4_idempotent, ⟨hblk_fp1, hblk_fp0, hblk_neq⟩, hblk_contract,
         hcyc_iso, hcyc_rev, hcyc_not_idem, hcyc_perm_blk⟩

end StrassenSpectrumDSI
