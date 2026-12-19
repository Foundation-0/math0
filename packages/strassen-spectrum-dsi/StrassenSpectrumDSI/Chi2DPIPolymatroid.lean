/-
SPDX-License-Identifier: MIT

Part B: Exact zero-log rational chi^2-divergence data-processing inequality (DPI) with a
closed-form drop identity, and a rational polymatroid fibring identity and drop inequality.

Scope notes:
- `chi2_dpi` holds for every column-stochastic `K`, every `p`, and every strictly positive
  reference `q`, including channels with zero-mass output rows (`(Kq)_i = 0`).
- `chi2_dpi_exact_drop` additionally requires `Kq > 0` coordinatewise.
- `RatQ.inv 0 = 0` by convention; every chi^2 statement assumes `q > 0`, so this convention is
  never used to divide by zero in a hypothesis-satisfying instance except on zero-mass output
  rows, where the corresponding output term is `0` (see `chi2_row_contraction`).

Prior art (see `ATTRIBUTION.md`): Pearson chi^2 / f-divergence data processing; Fujishige
(2005) on polymatroids; the entropic fibring identity of Gowers, Green, Manners and Tao,
re-derived here for rational polymatroids without logarithms or measure theory.

Uses only the axioms `propext` and `Quot.sound` (checked by `VerifyAxioms.lean`).
-/

import StrassenSpectrumDSI.RatQ

namespace StrassenSpectrumDSI

/-! ### Part B1: Weighted Lagrange / Cauchy-Schwarz Sum-of-Squares & Exact chi^2-DPI -/

/-- Exact weighted Lagrange / Cauchy-Schwarz sum-of-squares identity over `RatQ`:
`2 * ((∑ a_j)(∑ a_j u_j^2) - (∑ a_j u_j)^2) ≈ ∑_j ∑_k a_j a_k (u_j - u_k)^2`. -/
theorem weighted_cauchy_schwarz_sos {n : Nat} (a u : Fin n → RatQ) :
    RatQ.eqv
      (RatQ.mul (RatQ.ofNat 2)
        (RatQ.sub
          (RatQ.mul (RatQ.sumFin n a) (RatQ.sumFin n (fun j => RatQ.mul (a j) (RatQ.mul (u j) (u j)))))
          (RatQ.mul (RatQ.sumFin n (fun j => RatQ.mul (a j) (u j)))
                    (RatQ.sumFin n (fun j => RatQ.mul (a j) (u j))))))
      (RatQ.sumFin n (fun j => RatQ.sumFin n (fun k =>
        RatQ.mul (RatQ.mul (a j) (a k)) (RatQ.mul (RatQ.sub (u j) (u k)) (RatQ.sub (u j) (u k)))))) := by
  let SA := RatQ.sumFin n a
  let S1 := RatQ.sumFin n (fun j => RatQ.mul (a j) (u j))
  let S2 := RatQ.sumFin n (fun j => RatQ.mul (a j) (RatQ.mul (u j) (u j)))
  -- Step 1: Expand each inner term `a_j a_k (u_j - u_k)^2 = a_j u_j^2 * a_k - 2(a_j u_j)(a_k u_k) + a_j * a_k u_k^2`
  have hterm : ∀ j k : Fin n,
      RatQ.eqv
        (RatQ.mul (RatQ.mul (a j) (a k)) (RatQ.mul (RatQ.sub (u j) (u k)) (RatQ.sub (u j) (u k))))
        (RatQ.add
          (RatQ.sub
            (RatQ.mul (RatQ.mul (a j) (RatQ.mul (u j) (u j))) (a k))
            (RatQ.mul (RatQ.ofNat 2) (RatQ.mul (RatQ.mul (a j) (u j)) (RatQ.mul (a k) (u k)))))
          (RatQ.mul (a j) (RatQ.mul (a k) (RatQ.mul (u k) (u k))))) := by
    intro j k
    -- Work purely with ring identities over RatQ via cleared-denominator Int algebra
    let aj := a j; let ak := a k; let uj := u j; let uk := u k
    have hsq : RatQ.eqv (RatQ.mul (RatQ.sub uj uk) (RatQ.sub uj uk))
        (RatQ.add (RatQ.sub (RatQ.mul uj uj) (RatQ.mul (RatQ.ofNat 2) (RatQ.mul uj uk)))
                  (RatQ.mul uk uk)) := by
      -- (uj - uk)(uj - uk) = uj*uj - 2*uj*uk + uk*uk
      have e1 : RatQ.eqv (RatQ.mul (RatQ.sub uj uk) (RatQ.sub uj uk))
          (RatQ.sub (RatQ.mul (RatQ.sub uj uk) uj) (RatQ.mul (RatQ.sub uj uk) uk)) :=
        RatQ.mul_sub (RatQ.sub uj uk) uj uk
      have e2 : RatQ.eqv (RatQ.mul (RatQ.sub uj uk) uj)
          (RatQ.sub (RatQ.mul uj uj) (RatQ.mul uk uj)) := RatQ.sub_mul uj uk uj
      have e3 : RatQ.eqv (RatQ.mul (RatQ.sub uj uk) uk)
          (RatQ.sub (RatQ.mul uj uk) (RatQ.mul uk uk)) := RatQ.sub_mul uj uk uk
      have hsub : RatQ.eqv
          (RatQ.sub (RatQ.sub (RatQ.mul uj uj) (RatQ.mul uk uj))
                    (RatQ.sub (RatQ.mul uj uk) (RatQ.mul uk uk)))
          (RatQ.add (RatQ.sub (RatQ.mul uj uj) (RatQ.mul (RatQ.ofNat 2) (RatQ.mul uj uk)))
                    (RatQ.mul uk uk)) := by
        -- Use P = uj*uj, Q = uj*uk, R = uk*uk
        have hku : RatQ.eqv (RatQ.mul uk uj) (RatQ.mul uj uk) := RatQ.mul_comm uk uj
        have hcongr := RatQ.sub_congr
          (RatQ.sub_congr (RatQ.eqv_refl (RatQ.mul uj uj)) hku)
          (RatQ.eqv_refl (RatQ.sub (RatQ.mul uj uk) (RatQ.mul uk uk)))
        let P := RatQ.mul uj uj
        let Q := RatQ.mul uj uk
        let R := RatQ.mul uk uk
        have halg : RatQ.eqv (RatQ.sub (RatQ.sub P Q) (RatQ.sub Q R))
            (RatQ.add (RatQ.sub P (RatQ.mul (RatQ.ofNat 2) Q)) R) := by
          have h2Q : RatQ.eqv (RatQ.mul (RatQ.ofNat 2) Q) (RatQ.add Q Q) := by
            have h11 : RatQ.eqv (RatQ.ofNat 2) (RatQ.add RatQ.one RatQ.one) := by decide
            exact RatQ.eqv_trans (RatQ.mul_congr h11 (RatQ.eqv_refl Q))
              (RatQ.eqv_trans (RatQ.add_mul RatQ.one RatQ.one Q)
                (RatQ.add_congr (RatQ.one_mul Q) (RatQ.one_mul Q)))
          -- (P + (-Q)) + (-(Q + (-R))) = (P + (-Q)) + ((-Q) + R) = (P + (-(Q+Q))) + R
          have hn1 : RatQ.eqv (RatQ.neg (RatQ.sub Q R)) (RatQ.add (RatQ.neg Q) R) :=
            RatQ.eqv_trans (RatQ.neg_add Q (RatQ.neg R))
              (RatQ.add_congr (RatQ.eqv_refl _) (RatQ.neg_neg R))
          have hs1 : RatQ.eqv (RatQ.sub (RatQ.sub P Q) (RatQ.sub Q R))
              (RatQ.add (RatQ.add P (RatQ.neg Q)) (RatQ.add (RatQ.neg Q) R)) :=
            RatQ.add_congr (RatQ.eqv_refl _) hn1
          have hs2 : RatQ.eqv (RatQ.add (RatQ.add P (RatQ.neg Q)) (RatQ.add (RatQ.neg Q) R))
              (RatQ.add (RatQ.add P (RatQ.add (RatQ.neg Q) (RatQ.neg Q))) R) :=
            RatQ.eqv_trans (RatQ.eqv_symm (RatQ.add_assoc (RatQ.add P (RatQ.neg Q)) (RatQ.neg Q) R))
              (RatQ.add_congr (RatQ.add_assoc P (RatQ.neg Q) (RatQ.neg Q)) (RatQ.eqv_refl R))
          have hs3 : RatQ.eqv (RatQ.add (RatQ.neg Q) (RatQ.neg Q))
              (RatQ.neg (RatQ.mul (RatQ.ofNat 2) Q)) :=
            RatQ.eqv_trans (RatQ.eqv_symm (RatQ.neg_add Q Q)) (RatQ.neg_congr (RatQ.eqv_symm h2Q))
          exact RatQ.eqv_trans hs1
            (RatQ.eqv_trans hs2 (RatQ.add_congr (RatQ.add_congr (RatQ.eqv_refl P) hs3) (RatQ.eqv_refl R)))
        exact RatQ.eqv_trans hcongr halg
      exact RatQ.eqv_trans e1 (RatQ.eqv_trans (RatQ.sub_congr e2 e3) hsub)
    have hmul := RatQ.mul_congr (RatQ.eqv_refl (RatQ.mul aj ak)) hsq
    have hdist1 := RatQ.mul_add (RatQ.mul aj ak)
      (RatQ.sub (RatQ.mul uj uj) (RatQ.mul (RatQ.ofNat 2) (RatQ.mul uj uk))) (RatQ.mul uk uk)
    have hdist2 := RatQ.mul_sub (RatQ.mul aj ak)
      (RatQ.mul uj uj) (RatQ.mul (RatQ.ofNat 2) (RatQ.mul uj uk))
    have ht1 : RatQ.eqv (RatQ.mul (RatQ.mul aj ak) (RatQ.mul uj uj))
        (RatQ.mul (RatQ.mul aj (RatQ.mul uj uj)) ak) := by
      simp only [RatQ.eqv, RatQ.mul, Int.natCast_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    have ht2 : RatQ.eqv (RatQ.mul (RatQ.mul aj ak) (RatQ.mul (RatQ.ofNat 2) (RatQ.mul uj uk)))
        (RatQ.mul (RatQ.ofNat 2) (RatQ.mul (RatQ.mul aj uj) (RatQ.mul ak uk))) := by
      simp only [RatQ.eqv, RatQ.mul, Int.natCast_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    have ht3 : RatQ.eqv (RatQ.mul (RatQ.mul aj ak) (RatQ.mul uk uk))
        (RatQ.mul aj (RatQ.mul ak (RatQ.mul uk uk))) := by
      simp only [RatQ.eqv, RatQ.mul, Int.natCast_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    exact RatQ.eqv_trans hmul
      (RatQ.eqv_trans hdist1 (RatQ.add_congr (RatQ.eqv_trans hdist2 (RatQ.sub_congr ht1 ht2)) ht3))
  -- Step 2: Sum over k, then over j
  have hsum_inner : ∀ j : Fin n,
      RatQ.eqv
        (RatQ.sumFin n (fun k =>
          RatQ.mul (RatQ.mul (a j) (a k)) (RatQ.mul (RatQ.sub (u j) (u k)) (RatQ.sub (u j) (u k)))))
        (RatQ.add
          (RatQ.sub
            (RatQ.mul (RatQ.mul (a j) (RatQ.mul (u j) (u j))) SA)
            (RatQ.mul (RatQ.ofNat 2) (RatQ.mul (RatQ.mul (a j) (u j)) S1)))
          (RatQ.mul (a j) S2)) := by
    intro j
    have hc := RatQ.sumFin_congr (fun k => hterm j k)
    have hsplit1 := RatQ.sumFin_add
      (fun k => RatQ.sub (RatQ.mul (RatQ.mul (a j) (RatQ.mul (u j) (u j))) (a k))
        (RatQ.mul (RatQ.ofNat 2) (RatQ.mul (RatQ.mul (a j) (u j)) (RatQ.mul (a k) (u k)))))
      (fun k => RatQ.mul (a j) (RatQ.mul (a k) (RatQ.mul (u k) (u k))))
    have hsplit2 := RatQ.sumFin_sub
      (fun k => RatQ.mul (RatQ.mul (a j) (RatQ.mul (u j) (u j))) (a k))
      (fun k => RatQ.mul (RatQ.ofNat 2) (RatQ.mul (RatQ.mul (a j) (u j)) (RatQ.mul (a k) (u k))))
    have hf1 := RatQ.sumFin_mul_left (RatQ.mul (a j) (RatQ.mul (u j) (u j))) a
    have hf2 : RatQ.eqv
        (RatQ.sumFin n (fun k => RatQ.mul (RatQ.ofNat 2) (RatQ.mul (RatQ.mul (a j) (u j)) (RatQ.mul (a k) (u k)))))
        (RatQ.mul (RatQ.ofNat 2) (RatQ.mul (RatQ.mul (a j) (u j)) S1)) :=
      RatQ.eqv_trans (RatQ.sumFin_mul_left (RatQ.ofNat 2) _)
        (RatQ.mul_congr (RatQ.eqv_refl _) (RatQ.sumFin_mul_left (RatQ.mul (a j) (u j)) _))
    have hf3 := RatQ.sumFin_mul_left (a j) (fun k => RatQ.mul (a k) (RatQ.mul (u k) (u k)))
    exact RatQ.eqv_trans hc
      (RatQ.eqv_trans hsplit1 (RatQ.add_congr (RatQ.eqv_trans hsplit2 (RatQ.sub_congr hf1 hf2)) hf3))
  have hsum_outer :
      RatQ.eqv
        (RatQ.sumFin n (fun j => RatQ.sumFin n (fun k =>
          RatQ.mul (RatQ.mul (a j) (a k)) (RatQ.mul (RatQ.sub (u j) (u k)) (RatQ.sub (u j) (u k))))))
        (RatQ.add
          (RatQ.sub (RatQ.mul S2 SA) (RatQ.mul (RatQ.ofNat 2) (RatQ.mul S1 S1)))
          (RatQ.mul SA S2)) := by
    have hc := RatQ.sumFin_congr hsum_inner
    have hsplit1 := RatQ.sumFin_add
      (fun j => RatQ.sub (RatQ.mul (RatQ.mul (a j) (RatQ.mul (u j) (u j))) SA)
        (RatQ.mul (RatQ.ofNat 2) (RatQ.mul (RatQ.mul (a j) (u j)) S1)))
      (fun j => RatQ.mul (a j) S2)
    have hsplit2 := RatQ.sumFin_sub
      (fun j => RatQ.mul (RatQ.mul (a j) (RatQ.mul (u j) (u j))) SA)
      (fun j => RatQ.mul (RatQ.ofNat 2) (RatQ.mul (RatQ.mul (a j) (u j)) S1))
    have hf1 := RatQ.sumFin_mul_right (fun j => RatQ.mul (a j) (RatQ.mul (u j) (u j))) SA
    have hf2 : RatQ.eqv
        (RatQ.sumFin n (fun j => RatQ.mul (RatQ.ofNat 2) (RatQ.mul (RatQ.mul (a j) (u j)) S1)))
        (RatQ.mul (RatQ.ofNat 2) (RatQ.mul S1 S1)) :=
      RatQ.eqv_trans (RatQ.sumFin_mul_left (RatQ.ofNat 2) _)
        (RatQ.mul_congr (RatQ.eqv_refl _) (RatQ.sumFin_mul_right (fun j => RatQ.mul (a j) (u j)) S1))
    have hf3 := RatQ.sumFin_mul_right a S2
    exact RatQ.eqv_trans hc
      (RatQ.eqv_trans hsplit1 (RatQ.add_congr (RatQ.eqv_trans hsplit2 (RatQ.sub_congr hf1 hf2)) hf3))
  -- Step 3: Match `2 * (SA*S2 - S1*S1) ≈ (S2*SA - 2*S1*S1) + SA*S2`
  have hfinal : RatQ.eqv
      (RatQ.mul (RatQ.ofNat 2) (RatQ.sub (RatQ.mul SA S2) (RatQ.mul S1 S1)))
      (RatQ.add (RatQ.sub (RatQ.mul S2 SA) (RatQ.mul (RatQ.ofNat 2) (RatQ.mul S1 S1)))
                (RatQ.mul SA S2)) := by
    let X := RatQ.mul SA S2
    let Y := RatQ.mul (RatQ.ofNat 2) (RatQ.mul S1 S1)
    have hcomm : RatQ.eqv (RatQ.mul S2 SA) X := RatQ.mul_comm S2 SA
    have h2X : RatQ.eqv (RatQ.mul (RatQ.ofNat 2) X) (RatQ.add X X) := by
      have h11 : RatQ.eqv (RatQ.ofNat 2) (RatQ.add RatQ.one RatQ.one) := by decide
      exact RatQ.eqv_trans (RatQ.mul_congr h11 (RatQ.eqv_refl X))
        (RatQ.eqv_trans (RatQ.add_mul RatQ.one RatQ.one X)
          (RatQ.add_congr (RatQ.one_mul X) (RatQ.one_mul X)))
    have hlhs := RatQ.eqv_trans (RatQ.mul_sub (RatQ.ofNat 2) X (RatQ.mul S1 S1))
      (RatQ.sub_congr h2X (RatQ.eqv_refl Y))
    have hrhs_c : RatQ.eqv
        (RatQ.add (RatQ.sub (RatQ.mul S2 SA) Y) X)
        (RatQ.add (RatQ.sub X Y) X) :=
      RatQ.add_congr (RatQ.sub_congr hcomm (RatQ.eqv_refl Y)) (RatQ.eqv_refl X)
    have hrearr : RatQ.eqv (RatQ.sub (RatQ.add X X) Y) (RatQ.add (RatQ.sub X Y) X) :=
      RatQ.eqv_trans (RatQ.add_assoc X X (RatQ.neg Y))
        (RatQ.eqv_trans (RatQ.add_congr (RatQ.eqv_refl X) (RatQ.add_comm X (RatQ.neg Y)))
          (RatQ.eqv_symm (RatQ.add_assoc X (RatQ.neg Y) X)))
    exact RatQ.eqv_trans hlhs (RatQ.eqv_trans hrearr (RatQ.eqv_symm hrhs_c))
  exact RatQ.eqv_trans hfinal (RatQ.eqv_symm hsum_outer)

/-- Weighted Cauchy-Schwarz inequality over `RatQ` for nonnegative weights `a_j ≥ 0`. -/
theorem weighted_cauchy_schwarz_le {n : Nat} (a u : Fin n → RatQ)
    (ha : ∀ j, RatQ.le RatQ.zero (a j)) :
    RatQ.le
      (RatQ.mul (RatQ.sumFin n (fun j => RatQ.mul (a j) (u j)))
                (RatQ.sumFin n (fun j => RatQ.mul (a j) (u j))))
      (RatQ.mul (RatQ.sumFin n a)
                (RatQ.sumFin n (fun j => RatQ.mul (a j) (RatQ.mul (u j) (u j))))) := by
  have hsos_nn : RatQ.le RatQ.zero
      (RatQ.sumFin n (fun j => RatQ.sumFin n (fun k =>
        RatQ.mul (RatQ.mul (a j) (a k)) (RatQ.mul (RatQ.sub (u j) (u k)) (RatQ.sub (u j) (u k)))))) :=
    RatQ.sumFin_nonneg (fun j => RatQ.sumFin_nonneg (fun k =>
      RatQ.mul_nonneg (RatQ.mul_nonneg (ha j) (ha k)) (RatQ.sq_nonneg (RatQ.sub (u j) (u k)))))
  have h2_nn : RatQ.le RatQ.zero
      (RatQ.mul (RatQ.ofNat 2)
        (RatQ.sub
          (RatQ.mul (RatQ.sumFin n a) (RatQ.sumFin n (fun j => RatQ.mul (a j) (RatQ.mul (u j) (u j)))))
          (RatQ.mul (RatQ.sumFin n (fun j => RatQ.mul (a j) (u j)))
                    (RatQ.sumFin n (fun j => RatQ.mul (a j) (u j)))))) :=
    RatQ.le_of_eqv_right (RatQ.eqv_symm (weighted_cauchy_schwarz_sos a u)) hsos_nn
  have h2_pos : RatQ.lt RatQ.zero (RatQ.ofNat 2) := by decide
  have hsub_nn : RatQ.le RatQ.zero
      (RatQ.sub
        (RatQ.mul (RatQ.sumFin n a) (RatQ.sumFin n (fun j => RatQ.mul (a j) (RatQ.mul (u j) (u j)))))
        (RatQ.mul (RatQ.sumFin n (fun j => RatQ.mul (a j) (u j)))
                  (RatQ.sumFin n (fun j => RatQ.mul (a j) (u j))))) :=
    RatQ.le_of_mul_le_mul_left h2_pos
      (RatQ.le_of_eqv_left (RatQ.eqv_symm (RatQ.mul_zero (RatQ.ofNat 2))) h2_nn)
  exact (RatQ.sub_nonneg_iff_le _ _).mp hsub_nn

/-! ### Channels & Exact Zero-Log chi^2-Divergence -/

/-- Action of a rational transition matrix `K : Fin m → Fin n → RatQ` on a vector `v`. -/
def applyChannel {m n : Nat} (K : Fin m → Fin n → RatQ) (v : Fin n → RatQ) : Fin m → RatQ :=
  fun i => RatQ.sumFin n (fun j => RatQ.mul (K i j) (v j))

/-- A column-stochastic rational transition matrix: `K_{ij} ≥ 0` and `∑_i K_{ij} = 1`. -/
def IsColStochastic {m n : Nat} (K : Fin m → Fin n → RatQ) : Prop :=
  (∀ i j, RatQ.le RatQ.zero (K i j)) ∧
  (∀ j, RatQ.eqv (RatQ.sumFin m (fun i => K i j)) RatQ.one)

/-- A doubly-stochastic rational transition matrix: column-stochastic and `∑_j K_{ij} = 1`. -/
def IsDoublyStochastic {m n : Nat} (K : Fin m → Fin n → RatQ) : Prop :=
  IsColStochastic K ∧ (∀ i, RatQ.eqv (RatQ.sumFin n (fun j => K i j)) RatQ.one)

/-- Strictly positive rational reference distribution `q_j > 0`. -/
def IsPosVec {n : Nat} (q : Fin n → RatQ) : Prop :=
  ∀ j, RatQ.lt RatQ.zero (q j)

/-- Single-coordinate chi^2 contribution `(p_j - q_j)^2 / q_j`. -/
def chi2Term (pj qj : RatQ) : RatQ :=
  RatQ.div (RatQ.mul (RatQ.sub pj qj) (RatQ.sub pj qj)) qj

/-- Exact zero-log rational chi^2-divergence `D_{chi^2}(p || q) = ∑_j (p_j - q_j)^2 / q_j`. -/
def chi2Div {n : Nat} (p q : Fin n → RatQ) : RatQ :=
  RatQ.sumFin n (fun j => chi2Term (p j) (q j))

theorem chi2Term_nonneg (pj qj : RatQ) (hq : RatQ.le RatQ.zero qj) :
    RatQ.le RatQ.zero (chi2Term pj qj) :=
  RatQ.div_nonneg (RatQ.sq_nonneg (RatQ.sub pj qj)) hq

theorem chi2Div_nonneg {n : Nat} (p q : Fin n → RatQ) (hq : IsPosVec q) :
    RatQ.le RatQ.zero (chi2Div p q) :=
  RatQ.sumFin_nonneg (fun j => chi2Term_nonneg (p j) (q j) (RatQ.le_of_lt (hq j)))

theorem chi2Div_congr {n : Nat} {p p' q q' : Fin n → RatQ}
    (hp : ∀ j, RatQ.eqv (p j) (p' j)) (hq : ∀ j, RatQ.eqv (q j) (q' j)) :
    RatQ.eqv (chi2Div p q) (chi2Div p' q') :=
  RatQ.sumFin_congr (fun j =>
    RatQ.div_congr
      (RatQ.mul_congr (RatQ.sub_congr (hp j) (hq j)) (RatQ.sub_congr (hp j) (hq j)))
      (hq j))

/-- Row-wise cleared-denominator chi^2 contraction identity (for any output row `i`). -/
theorem chi2_row_contraction {m n : Nat} (K : Fin m → Fin n → RatQ)
    (p q : Fin n → RatQ)
    (hKnn : ∀ i j, RatQ.le RatQ.zero (K i j))
    (hq : IsPosVec q) (i : Fin m) :
    RatQ.le (chi2Term (applyChannel K p i) (applyChannel K q i))
            (RatQ.sumFin n (fun j => RatQ.mul (K i j) (chi2Term (p j) (q j)))) := by
  let Kqi := applyChannel K q i
  have hKqi_nn : RatQ.le RatQ.zero Kqi :=
    RatQ.sumFin_nonneg (fun j => RatQ.mul_nonneg (hKnn i j) (RatQ.le_of_lt (hq j)))
  if hpos : RatQ.lt RatQ.zero Kqi then
    -- Positive row mass: apply weighted Cauchy-Schwarz with a_j = K_{ij} q_j and u_j = (p_j - q_j) / q_j
    let a : Fin n → RatQ := fun j => RatQ.mul (K i j) (q j)
    let u : Fin n → RatQ := fun j => RatQ.div (RatQ.sub (p j) (q j)) (q j)
    have ha_nn : ∀ j, RatQ.le RatQ.zero (a j) :=
      fun j => RatQ.mul_nonneg (hKnn i j) (RatQ.le_of_lt (hq j))
    have hcs := weighted_cauchy_schwarz_le a u ha_nn
    have hS1_eq : RatQ.eqv (RatQ.sumFin n (fun j => RatQ.mul (a j) (u j)))
        (RatQ.sub (applyChannel K p i) (applyChannel K q i)) := by
      have hterm_eq : ∀ j : Fin n, RatQ.eqv (RatQ.mul (a j) (u j))
          (RatQ.sub (RatQ.mul (K i j) (p j)) (RatQ.mul (K i j) (q j))) := by
        intro j
        have hqne := RatQ.ne_zero_of_pos (hq j)
        have h1 : RatQ.eqv (RatQ.mul (RatQ.mul (K i j) (q j)) (RatQ.div (RatQ.sub (p j) (q j)) (q j)))
            (RatQ.mul (K i j) (RatQ.mul (RatQ.div (RatQ.sub (p j) (q j)) (q j)) (q j))) := by
          exact RatQ.eqv_trans (RatQ.mul_assoc (K i j) (q j) _)
            (RatQ.mul_congr (RatQ.eqv_refl _) (RatQ.mul_comm (q j) _))
        have h2 : RatQ.eqv (RatQ.mul (K i j) (RatQ.mul (RatQ.div (RatQ.sub (p j) (q j)) (q j)) (q j)))
            (RatQ.mul (K i j) (RatQ.sub (p j) (q j))) :=
          RatQ.mul_congr (RatQ.eqv_refl _) (RatQ.div_mul_cancel hqne)
        exact RatQ.eqv_trans h1 (RatQ.eqv_trans h2 (RatQ.mul_sub (K i j) (p j) (q j)))
      exact RatQ.eqv_trans (RatQ.sumFin_congr hterm_eq) (RatQ.sumFin_sub _ _)
    have hS2_eq : RatQ.eqv (RatQ.sumFin n (fun j => RatQ.mul (a j) (RatQ.mul (u j) (u j))))
        (RatQ.sumFin n (fun j => RatQ.mul (K i j) (chi2Term (p j) (q j)))) := by
      apply RatQ.sumFin_congr
      intro j
      have hqne := RatQ.ne_zero_of_pos (hq j)
      let d := RatQ.sub (p j) (q j)
      -- (K_{ij} * q_j) * ((d / q_j) * (d / q_j)) ≈ K_{ij} * ((d * d) / q_j)
      have hcancel : RatQ.eqv (RatQ.mul (q j) (RatQ.mul (RatQ.div d (q j)) (RatQ.div d (q j))))
          (RatQ.div (RatQ.mul d d) (q j)) := by
        have h1 : RatQ.eqv (RatQ.mul (q j) (RatQ.mul (RatQ.div d (q j)) (RatQ.div d (q j))))
            (RatQ.mul (RatQ.mul (RatQ.div d (q j)) (q j)) (RatQ.div d (q j))) :=
          RatQ.eqv_trans (RatQ.eqv_symm (RatQ.mul_assoc (q j) _ _))
            (RatQ.mul_congr (RatQ.mul_comm (q j) _) (RatQ.eqv_refl _))
        have h2 : RatQ.eqv (RatQ.mul (RatQ.mul (RatQ.div d (q j)) (q j)) (RatQ.div d (q j)))
            (RatQ.mul d (RatQ.div d (q j))) :=
          RatQ.mul_congr (RatQ.div_mul_cancel hqne) (RatQ.eqv_refl _)
        exact RatQ.eqv_trans h1 (RatQ.eqv_trans h2 (RatQ.mul_div_assoc d d (q j)))
      exact RatQ.eqv_trans (RatQ.mul_assoc (K i j) (q j) _)
        (RatQ.mul_congr (RatQ.eqv_refl (K i j)) hcancel)
    have hcs' : RatQ.le
        (RatQ.mul (RatQ.sub (applyChannel K p i) Kqi) (RatQ.sub (applyChannel K p i) Kqi))
        (RatQ.mul (RatQ.sumFin n (fun j => RatQ.mul (K i j) (chi2Term (p j) (q j)))) Kqi) := by
      have hl := RatQ.le_of_eqv_left (RatQ.mul_congr hS1_eq hS1_eq) hcs
      have hr := RatQ.le_of_eqv_right
        (RatQ.eqv_trans (RatQ.mul_congr (RatQ.eqv_refl Kqi) hS2_eq) (RatQ.mul_comm Kqi _)) hl
      exact hr
    exact (RatQ.div_le_iff_of_pos hpos).mpr hcs'
  else
    -- Zero row mass: `Kqi ≈ 0`, so `chi2Term _ Kqi ≈ 0 ≤ RHS`
    have hKqi0 : Kqi.num = 0 := by
      have hnn : 0 ≤ Kqi.num := (RatQ.nonneg_iff_num_nonneg Kqi).mp hKqi_nn
      have hnpos : ¬ (0 < Kqi.num) := fun hp => hpos ((RatQ.pos_iff_num_pos Kqi).mpr hp)
      omega
    have h0_eq : RatQ.eqv (chi2Term (applyChannel K p i) Kqi) RatQ.zero := by
      unfold chi2Term RatQ.div RatQ.inv
      have hn1 : ¬ (0 < Kqi.num) := by omega
      have hn2 : ¬ (Kqi.num < 0) := by omega
      split
      · omega
      · exact RatQ.mul_zero _
    have hrhs_nn : RatQ.le RatQ.zero
        (RatQ.sumFin n (fun j => RatQ.mul (K i j) (chi2Term (p j) (q j)))) :=
      RatQ.sumFin_nonneg (fun j =>
        RatQ.mul_nonneg (hKnn i j) (chi2Term_nonneg (p j) (q j) (RatQ.le_of_lt (hq j))))
    exact RatQ.le_of_eqv_left (RatQ.eqv_symm h0_eq) hrhs_nn

/-- **Theorem B1 (Exact Zero-Log Rational chi^2-Divergence Data-Processing Inequality):**
For ANY column-stochastic transition matrix `K : Fin m → Fin n → RatQ`, ANY vector `p`,
and ANY strictly positive reference `q > 0`,
`D_{chi^2}(K p || K q) ≤ D_{chi^2}(p || q)`. Output rows with `(Kq)_i = 0` are allowed here
(their chi^2 term is `0`); the exact drop identity below needs `Kq > 0`. -/
theorem chi2_dpi {m n : Nat} (K : Fin m → Fin n → RatQ)
    (p q : Fin n → RatQ)
    (hK : IsColStochastic K) (hq : IsPosVec q) :
    RatQ.le (chi2Div (applyChannel K p) (applyChannel K q)) (chi2Div p q) := by
  have hrow : RatQ.le (chi2Div (applyChannel K p) (applyChannel K q))
      (RatQ.sumFin m (fun i => RatQ.sumFin n (fun j => RatQ.mul (K i j) (chi2Term (p j) (q j))))) :=
    RatQ.sumFin_le_sumFin (fun i => chi2_row_contraction K p q hK.1 hq i)
  have hswap : RatQ.eqv
      (RatQ.sumFin m (fun i => RatQ.sumFin n (fun j => RatQ.mul (K i j) (chi2Term (p j) (q j)))))
      (RatQ.sumFin n (fun j => RatQ.sumFin m (fun i => RatQ.mul (K i j) (chi2Term (p j) (q j))))) :=
    RatQ.sumFin_comm (fun i j => RatQ.mul (K i j) (chi2Term (p j) (q j)))
  have hcol : RatQ.eqv
      (RatQ.sumFin n (fun j => RatQ.sumFin m (fun i => RatQ.mul (K i j) (chi2Term (p j) (q j)))))
      (chi2Div p q) := by
    apply RatQ.sumFin_congr
    intro j
    exact RatQ.eqv_trans
      (RatQ.sumFin_mul_right (fun i => K i j) (chi2Term (p j) (q j)))
      (RatQ.eqv_trans (RatQ.mul_congr (hK.2 j) (RatQ.eqv_refl _)) (RatQ.one_mul _))
  exact RatQ.le_of_eqv_right (RatQ.eqv_trans hswap hcol) hrow

/-- Exact closed-form chi^2-DPI drop (data-processing deficit), valid when `(Kq)_i > 0` for all `i`
(see `chi2_dpi_exact_drop`, which assumes `IsPosVec (applyChannel K q)`):
`D_{chi^2}(p || q) - D_{chi^2}(Kp || Kq) ≈ ∑_i (1 / (2 (Kq)_i)) ∑_j ∑_k K_{ij} K_{ik} q_j q_k (p_j/q_j - p_k/q_k)^2`. -/
def chi2DPIDrop {m n : Nat} (K : Fin m → Fin n → RatQ) (p q : Fin n → RatQ) : RatQ :=
  RatQ.sumFin m (fun i =>
    RatQ.div
      (RatQ.sumFin n (fun j => RatQ.sumFin n (fun k =>
        RatQ.mul (RatQ.mul (RatQ.mul (K i j) (q j)) (RatQ.mul (K i k) (q k)))
          (RatQ.mul
            (RatQ.sub (RatQ.div (RatQ.sub (p j) (q j)) (q j))
                      (RatQ.div (RatQ.sub (p k) (q k)) (q k)))
            (RatQ.sub (RatQ.div (RatQ.sub (p j) (q j)) (q j))
                      (RatQ.div (RatQ.sub (p k) (q k)) (q k)))))))
      (RatQ.mul (RatQ.ofNat 2) (applyChannel K q i)))

theorem chi2_dpi_exact_drop {m n : Nat} (K : Fin m → Fin n → RatQ)
    (p q : Fin n → RatQ)
    (hK : IsColStochastic K) (hq : IsPosVec q)
    (hKq : IsPosVec (applyChannel K q)) :
    RatQ.eqv (RatQ.sub (chi2Div p q) (chi2Div (applyChannel K p) (applyChannel K q)))
             (chi2DPIDrop K p q) := by
  have hcol_sum : RatQ.eqv (chi2Div p q)
      (RatQ.sumFin m (fun i => RatQ.sumFin n (fun j => RatQ.mul (K i j) (chi2Term (p j) (q j))))) := by
    have hswap := RatQ.sumFin_comm (fun i j => RatQ.mul (K i j) (chi2Term (p j) (q j)))
    have hcol : RatQ.eqv
        (RatQ.sumFin n (fun j => RatQ.sumFin m (fun i => RatQ.mul (K i j) (chi2Term (p j) (q j)))))
        (chi2Div p q) := by
      apply RatQ.sumFin_congr
      intro j
      exact RatQ.eqv_trans
        (RatQ.sumFin_mul_right (fun i => K i j) (chi2Term (p j) (q j)))
        (RatQ.eqv_trans (RatQ.mul_congr (hK.2 j) (RatQ.eqv_refl _)) (RatQ.one_mul _))
    exact RatQ.eqv_symm (RatQ.eqv_trans hswap hcol)
  have hdiff : RatQ.eqv
      (RatQ.sub (chi2Div p q) (chi2Div (applyChannel K p) (applyChannel K q)))
      (RatQ.sumFin m (fun i =>
        RatQ.sub (RatQ.sumFin n (fun j => RatQ.mul (K i j) (chi2Term (p j) (q j))))
                 (chi2Term (applyChannel K p i) (applyChannel K q i)))) :=
    RatQ.eqv_trans (RatQ.sub_congr hcol_sum (RatQ.eqv_refl _)) (RatQ.eqv_symm (RatQ.sumFin_sub _ _))
  refine RatQ.eqv_trans hdiff (RatQ.sumFin_congr (fun i => ?_))
  let Kqi := applyChannel K q i
  let a : Fin n → RatQ := fun j => RatQ.mul (K i j) (q j)
  let u : Fin n → RatQ := fun j => RatQ.div (RatQ.sub (p j) (q j)) (q j)
  have hKqi_pos := hKq i
  have h2Kqi_pos : RatQ.lt RatQ.zero (RatQ.mul (RatQ.ofNat 2) Kqi) :=
    RatQ.mul_pos (by decide : RatQ.lt RatQ.zero (RatQ.ofNat 2)) hKqi_pos
  have h2Kqi_ne := RatQ.ne_zero_of_pos h2Kqi_pos
  have hKqi_ne := RatQ.ne_zero_of_pos hKqi_pos
  have hsos := weighted_cauchy_schwarz_sos a u
  -- S1 = Kp_i - Kq_i, S2 = ∑_j K_{ij} chi2Term(p_j, q_j)
  have hS1_eq : RatQ.eqv (RatQ.sumFin n (fun j => RatQ.mul (a j) (u j)))
      (RatQ.sub (applyChannel K p i) Kqi) := by
    have hterm_eq : ∀ j : Fin n, RatQ.eqv (RatQ.mul (a j) (u j))
        (RatQ.sub (RatQ.mul (K i j) (p j)) (RatQ.mul (K i j) (q j))) := by
      intro j
      have hqne := RatQ.ne_zero_of_pos (hq j)
      have h1 : RatQ.eqv (RatQ.mul (RatQ.mul (K i j) (q j)) (RatQ.div (RatQ.sub (p j) (q j)) (q j)))
          (RatQ.mul (K i j) (RatQ.mul (RatQ.div (RatQ.sub (p j) (q j)) (q j)) (q j))) :=
        RatQ.eqv_trans (RatQ.mul_assoc (K i j) (q j) _)
          (RatQ.mul_congr (RatQ.eqv_refl _) (RatQ.mul_comm (q j) _))
      have h2 := RatQ.mul_congr (RatQ.eqv_refl (K i j)) (RatQ.div_mul_cancel (a := RatQ.sub (p j) (q j)) hqne)
      exact RatQ.eqv_trans h1 (RatQ.eqv_trans h2 (RatQ.mul_sub (K i j) (p j) (q j)))
    exact RatQ.eqv_trans (RatQ.sumFin_congr hterm_eq) (RatQ.sumFin_sub _ _)
  have hS2_eq : RatQ.eqv (RatQ.sumFin n (fun j => RatQ.mul (a j) (RatQ.mul (u j) (u j))))
      (RatQ.sumFin n (fun j => RatQ.mul (K i j) (chi2Term (p j) (q j)))) := by
    apply RatQ.sumFin_congr
    intro j
    have hqne := RatQ.ne_zero_of_pos (hq j)
    let d := RatQ.sub (p j) (q j)
    have h1 : RatQ.eqv (RatQ.mul (q j) (RatQ.mul (RatQ.div d (q j)) (RatQ.div d (q j))))
        (RatQ.mul (RatQ.mul (RatQ.div d (q j)) (q j)) (RatQ.div d (q j))) :=
      RatQ.eqv_trans (RatQ.eqv_symm (RatQ.mul_assoc (q j) _ _))
        (RatQ.mul_congr (RatQ.mul_comm (q j) _) (RatQ.eqv_refl _))
    have h2 := RatQ.mul_congr (RatQ.div_mul_cancel (a := d) hqne) (RatQ.eqv_refl (RatQ.div d (q j)))
    exact RatQ.eqv_trans (RatQ.mul_assoc (K i j) (q j) _)
      (RatQ.mul_congr (RatQ.eqv_refl (K i j)) (RatQ.eqv_trans h1 (RatQ.eqv_trans h2 (RatQ.mul_div_assoc d d (q j)))))
  let S2_t := RatQ.sumFin n (fun j => RatQ.mul (K i j) (chi2Term (p j) (q j)))
  let D_t := RatQ.sub (applyChannel K p i) Kqi
  -- Show (S2_t - D_t^2 / Kqi) * (2 * Kqi) ≈ 2 * (Kqi * S2_t - D_t^2) ≈ SOS
  have hmul_eq : RatQ.eqv
      (RatQ.mul (RatQ.sub S2_t (chi2Term (applyChannel K p i) Kqi)) (RatQ.mul (RatQ.ofNat 2) Kqi))
      (RatQ.mul (RatQ.ofNat 2) (RatQ.sub (RatQ.mul Kqi S2_t) (RatQ.mul D_t D_t))) := by
    have hsub_m := RatQ.sub_mul S2_t (chi2Term (applyChannel K p i) Kqi) (RatQ.mul (RatQ.ofNat 2) Kqi)
    have ht1 : RatQ.eqv (RatQ.mul S2_t (RatQ.mul (RatQ.ofNat 2) Kqi))
        (RatQ.mul (RatQ.ofNat 2) (RatQ.mul Kqi S2_t)) := by
      simp only [RatQ.eqv, RatQ.mul, Int.natCast_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    have ht2 : RatQ.eqv (RatQ.mul (chi2Term (applyChannel K p i) Kqi) (RatQ.mul (RatQ.ofNat 2) Kqi))
        (RatQ.mul (RatQ.ofNat 2) (RatQ.mul D_t D_t)) := by
      have ha : RatQ.eqv
          (RatQ.mul (RatQ.div (RatQ.mul D_t D_t) Kqi) (RatQ.mul (RatQ.ofNat 2) Kqi))
          (RatQ.mul (RatQ.ofNat 2) (RatQ.mul (RatQ.div (RatQ.mul D_t D_t) Kqi) Kqi)) := by
        simp only [RatQ.eqv, RatQ.mul, Int.natCast_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      exact RatQ.eqv_trans ha (RatQ.mul_congr (RatQ.eqv_refl _) (RatQ.div_mul_cancel hKqi_ne))
    exact RatQ.eqv_trans hsub_m
      (RatQ.eqv_trans (RatQ.sub_congr ht1 ht2) (RatQ.eqv_symm (RatQ.mul_sub (RatQ.ofNat 2) _ _)))
  have hsos' : RatQ.eqv
      (RatQ.mul (RatQ.ofNat 2) (RatQ.sub (RatQ.mul Kqi S2_t) (RatQ.mul D_t D_t)))
      (RatQ.sumFin n (fun j => RatQ.sumFin n (fun k =>
        RatQ.mul (RatQ.mul (a j) (a k)) (RatQ.mul (RatQ.sub (u j) (u k)) (RatQ.sub (u j) (u k)))))) :=
    RatQ.eqv_trans
      (RatQ.mul_congr (RatQ.eqv_refl _)
        (RatQ.sub_congr (RatQ.mul_congr (RatQ.eqv_refl Kqi) (RatQ.eqv_symm hS2_eq))
          (RatQ.mul_congr (RatQ.eqv_symm hS1_eq) (RatQ.eqv_symm hS1_eq))))
      hsos
  have hdiv_step := RatQ.div_congr (RatQ.eqv_trans hmul_eq hsos') (RatQ.eqv_refl (RatQ.mul (RatQ.ofNat 2) Kqi))
  exact RatQ.eqv_trans (RatQ.eqv_symm (RatQ.mul_div_cancel h2Kqi_ne)) hdiv_step

/-! ### Part B2: Rational Polymatroid and Fibring Identity -/

/-- Characteristic bitmask representation of subsets of `Fin n`. -/
abbrev SetMask (n : Nat) := Fin n → Bool

namespace SetMask

def empty {n : Nat} : SetMask n := fun _ => false
def union {n : Nat} (A B : SetMask n) : SetMask n := fun i => A i || B i
def inter {n : Nat} (A B : SetMask n) : SetMask n := fun i => A i && B i
def subset {n : Nat} (A B : SetMask n) : Prop := ∀ i, A i = true → B i = true

theorem union_comm {n : Nat} (A B : SetMask n) : union A B = union B A := by
  funext i; simp only [union, Bool.or_comm]

theorem union_assoc {n : Nat} (A B C : SetMask n) : union (union A B) C = union A (union B C) := by
  funext i; simp only [union, Bool.or_assoc]

theorem union_self {n : Nat} (A : SetMask n) : union A A = A := by
  funext i; simp only [union, Bool.or_self]

theorem subset_union_left {n : Nat} (A B : SetMask n) : subset A (union A B) := by
  intro i h; simp only [union, h, Bool.true_or]

theorem subset_union_right {n : Nat} (A B : SetMask n) : subset B (union A B) := by
  intro i h; simp only [union, h, Bool.or_true]

theorem subset_inter_union_right {n : Nat} (A B C : SetMask n) :
    subset C (inter (union A C) (union B C)) := by
  intro i h; simp only [inter, union, h, Bool.or_true, Bool.and_self]

theorem union_union_right {n : Nat} (A B C : SetMask n) :
    union (union A C) (union B C) = union (union A B) C := by
  funext i
  simp only [union]
  cases A i <;> cases B i <;> cases C i <;> rfl

end SetMask

/-- A finite rational polymatroid `(Fin n, h : 2^[n] → ℚ)` (zero `Real.log`, zero `MeasureTheory`). -/
structure RatPolymatroid (n : Nat) where
  h : SetMask n → RatQ
  h_empty : RatQ.eqv (h SetMask.empty) RatQ.zero
  h_mono : ∀ A B : SetMask n, SetMask.subset A B → RatQ.le (h A) (h B)
  h_submod : ∀ A B : SetMask n,
    RatQ.le (RatQ.add (h (SetMask.union A B)) (h (SetMask.inter A B)))
            (RatQ.add (h A) (h B))

namespace RatPolymatroid

/-- Conditional polymatroid rank `h(A | C) := h(A ∪ C) - h(C)`. -/
def condRank {n : Nat} (P : RatPolymatroid n) (A C : SetMask n) : RatQ :=
  RatQ.sub (P.h (SetMask.union A C)) (P.h C)

/-- Conditional polymatroid mutual information `I_h(A : B | C) := h(A ∪ C) + h(B ∪ C) - h(A ∪ B ∪ C) - h(C)`. -/
def condMutualInfo {n : Nat} (P : RatPolymatroid n) (A B C : SetMask n) : RatQ :=
  RatQ.sub
    (RatQ.add (P.h (SetMask.union A C)) (P.h (SetMask.union B C)))
    (RatQ.add (P.h (SetMask.union (SetMask.union A B) C)) (P.h C))

/-- Polymatroid Ruzsa-type distance `d_h(X, Y; S) := h(S) - (1/2) h(X) - (1/2) h(Y)`. -/
def ruzsaDist {n : Nat} (P : RatPolymatroid n) (X Y S : SetMask n) : RatQ :=
  RatQ.sub (P.h S) (RatQ.add (RatQ.mul RatQ.half (P.h X)) (RatQ.mul RatQ.half (P.h Y)))

/-- Conditional (fiber) Ruzsa-type distance `h(S | U ∪ V) - (1/2) h(X | U) - (1/2) h(Y | V)`. -/
def condRuzsaDist {n : Nat} (P : RatPolymatroid n) (X Y U V S : SetMask n) : RatQ :=
  RatQ.sub (P.condRank S (SetMask.union U V))
    (RatQ.add (RatQ.mul RatQ.half (P.condRank X U)) (RatQ.mul RatQ.half (P.condRank Y V)))

/-- Conditional polymatroid rank is always nonnegative. -/
theorem condRank_nonneg {n : Nat} (P : RatPolymatroid n) (A C : SetMask n) :
    RatQ.le RatQ.zero (P.condRank A C) :=
  (RatQ.sub_nonneg_iff_le _ _).mpr (P.h_mono C (SetMask.union A C) (SetMask.subset_union_right A C))

/-- **Theorem B2a (Conditional Mutual Information Nonnegativity):**
In every rational polymatroid, `I_h(A : B | C) ≥ 0`. -/
theorem condMutualInfo_nonneg {n : Nat} (P : RatPolymatroid n) (A B C : SetMask n) :
    RatQ.le RatQ.zero (P.condMutualInfo A B C) := by
  have hsub := P.h_submod (SetMask.union A C) (SetMask.union B C)
  rw [SetMask.union_union_right A B C] at hsub
  have hmono := P.h_mono C (SetMask.inter (SetMask.union A C) (SetMask.union B C))
    (SetMask.subset_inter_union_right A B C)
  have hle : RatQ.le (RatQ.add (P.h (SetMask.union (SetMask.union A B) C)) (P.h C))
      (RatQ.add (P.h (SetMask.union A C)) (P.h (SetMask.union B C))) :=
    RatQ.le_trans (RatQ.add_le_add_left _ hmono) hsub
  exact (RatQ.sub_nonneg_iff_le _ _).mpr hle

/-- **Theorem B2b (Exact Polymatroid Chain Rule):**
`h(A ∪ B | C) ≈ h(A | C) + h(B | A ∪ C)`. -/
theorem polymatroid_chain_rule {n : Nat} (P : RatPolymatroid n) (A B C : SetMask n) :
    RatQ.eqv (P.condRank (SetMask.union A B) C)
             (RatQ.add (P.condRank A C) (P.condRank B (SetMask.union A C))) := by
  unfold condRank
  have hunion : SetMask.union B (SetMask.union A C) = SetMask.union (SetMask.union A B) C := by
    funext i; simp only [SetMask.union]; cases A i <;> cases B i <;> cases C i <;> rfl
  rw [hunion]
  let X := P.h (SetMask.union (SetMask.union A B) C)
  let Y := P.h (SetMask.union A C)
  let Z := P.h C
  have h1 : RatQ.eqv (RatQ.add (RatQ.sub Y Z) (RatQ.sub X Y))
      (RatQ.add (RatQ.add X (RatQ.neg Z)) (RatQ.add Y (RatQ.neg Y))) := by
    simp only [RatQ.eqv, RatQ.add, RatQ.sub, RatQ.neg, Int.natCast_mul, Int.add_mul,
      Int.mul_add, Int.neg_mul, Int.mul_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    omega
  have h2 : RatQ.eqv (RatQ.add (RatQ.add X (RatQ.neg Z)) (RatQ.add Y (RatQ.neg Y)))
      (RatQ.sub X Z) :=
    RatQ.eqv_trans (RatQ.add_congr (RatQ.eqv_refl _) (RatQ.add_neg_cancel Y)) (RatQ.add_zero _)
  exact RatQ.eqv_symm (RatQ.eqv_trans h1 h2)

/-- Functional determinacy lifting: if `h(B ∪ W) ≈ h(B)`, then `h(A ∪ B ∪ W) ≈ h(A ∪ B)`. -/
theorem polymatroid_det_union {n : Nat} (P : RatPolymatroid n) (A B W : SetMask n)
    (hdet : RatQ.eqv (P.h (SetMask.union B W)) (P.h B)) :
    RatQ.eqv (P.h (SetMask.union (SetMask.union A B) W)) (P.h (SetMask.union A B)) := by
  have hge : RatQ.le (P.h (SetMask.union A B)) (P.h (SetMask.union (SetMask.union A B) W)) :=
    P.h_mono _ _ (SetMask.subset_union_left (SetMask.union A B) W)
  have hsub := P.h_submod (SetMask.union A B) (SetMask.union B W)
  have hu : SetMask.union (SetMask.union A B) (SetMask.union B W) =
      SetMask.union (SetMask.union A B) W := by
    funext i; simp only [SetMask.union]; cases A i <;> cases B i <;> cases W i <;> rfl
  have hBsub : SetMask.subset B (SetMask.inter (SetMask.union A B) (SetMask.union B W)) := by
    intro i hb; simp only [SetMask.inter, SetMask.union, hb, Bool.or_true, Bool.true_or, Bool.and_self]
  rw [hu] at hsub
  have hle1 : RatQ.le (RatQ.add (P.h (SetMask.union (SetMask.union A B) W)) (P.h B))
      (RatQ.add (P.h (SetMask.union A B)) (P.h (SetMask.union B W))) :=
    RatQ.le_trans (RatQ.add_le_add_left _ (P.h_mono _ _ hBsub)) hsub
  have hle2 : RatQ.le (RatQ.add (P.h (SetMask.union (SetMask.union A B) W)) (P.h B))
      (RatQ.add (P.h (SetMask.union A B)) (P.h B)) :=
    RatQ.le_of_eqv_right (RatQ.add_congr (RatQ.eqv_refl _) hdet) hle1
  exact RatQ.le_antisymm_eqv (RatQ.le_of_add_le_add_right hle2) hge

/-- **Theorem B2c (Exact Zero-Log Rational Polymatroid Fibring Identity):**
Rational-polymatroid analogue of the entropic fibring identity of Gowers, Green, Manners and Tao:
Under determinacy of base projections `U|X`, `V|Y`, `W|S`, and homomorphism determinacy `W|(U∪V)`,
`d_h(X, Y; S) ≈ d_h(U, V; W) + d_h^{fiber}(X|U, Y|V; S|U∪V) + I_h(S : U ∪ V | W)`. -/
theorem polymatroid_fibring_identity {n : Nat} (P : RatPolymatroid n)
    (X Y U V S W : SetMask n)
    (hUX : RatQ.eqv (P.h (SetMask.union X U)) (P.h X))
    (hVY : RatQ.eqv (P.h (SetMask.union Y V)) (P.h Y))
    (hWS : RatQ.eqv (P.h (SetMask.union S W)) (P.h S))
    (hWUV : RatQ.eqv (P.h (SetMask.union (SetMask.union U V) W)) (P.h (SetMask.union U V))) :
    RatQ.eqv
      (P.ruzsaDist X Y S)
      (RatQ.add (RatQ.add (P.ruzsaDist U V W) (P.condRuzsaDist X Y U V S))
                (P.condMutualInfo S (SetMask.union U V) W)) := by
  have hWSUV : RatQ.eqv (P.h (SetMask.union (SetMask.union S (SetMask.union U V)) W))
      (P.h (SetMask.union S (SetMask.union U V))) :=
    P.polymatroid_det_union S (SetMask.union U V) W hWUV
  unfold ruzsaDist condRuzsaDist condRank condMutualInfo
  -- Substitute the 5 determinacy equivalences so only 7 base RatQ variables remain
  let hX := P.h X; let hY := P.h Y; let hU := P.h U; let hV := P.h V
  let hS := P.h S; let hW := P.h W; let hUV := P.h (SetMask.union U V)
  let hSUV := P.h (SetMask.union S (SetMask.union U V))
  have hrhs_c : RatQ.eqv
      (RatQ.add
        (RatQ.add
          (RatQ.sub hW (RatQ.add (RatQ.mul RatQ.half hU) (RatQ.mul RatQ.half hV)))
          (RatQ.sub (RatQ.sub hSUV hUV)
            (RatQ.add (RatQ.mul RatQ.half (RatQ.sub (P.h (SetMask.union X U)) hU))
                      (RatQ.mul RatQ.half (RatQ.sub (P.h (SetMask.union Y V)) hV)))))
        (RatQ.sub
          (RatQ.add (P.h (SetMask.union S W)) (P.h (SetMask.union (SetMask.union U V) W)))
          (RatQ.add (P.h (SetMask.union (SetMask.union S (SetMask.union U V)) W)) hW)))
      (RatQ.add
        (RatQ.add
          (RatQ.sub hW (RatQ.add (RatQ.mul RatQ.half hU) (RatQ.mul RatQ.half hV)))
          (RatQ.sub (RatQ.sub hSUV hUV)
            (RatQ.add (RatQ.mul RatQ.half (RatQ.sub hX hU))
                      (RatQ.mul RatQ.half (RatQ.sub hY hV)))))
        (RatQ.sub (RatQ.add hS hUV) (RatQ.add hSUV hW))) :=
    RatQ.add_congr
      (RatQ.add_congr (RatQ.eqv_refl _)
        (RatQ.sub_congr (RatQ.eqv_refl _)
          (RatQ.add_congr
            (RatQ.mul_congr (RatQ.eqv_refl _) (RatQ.sub_congr hUX (RatQ.eqv_refl _)))
            (RatQ.mul_congr (RatQ.eqv_refl _) (RatQ.sub_congr hVY (RatQ.eqv_refl _))))))
      (RatQ.sub_congr (RatQ.add_congr hWS hWUV) (RatQ.add_congr hWSUV (RatQ.eqv_refl _)))
  -- Now prove the pure rational cancellation algebra using step-by-step RatQ ring laws
  have hc1 : RatQ.eqv
      (RatQ.add (RatQ.mul RatQ.half hU) (RatQ.mul RatQ.half (RatQ.sub hX hU)))
      (RatQ.mul RatQ.half hX) :=
    RatQ.eqv_trans (RatQ.eqv_symm (RatQ.mul_add RatQ.half hU (RatQ.sub hX hU)))
      (RatQ.mul_congr (RatQ.eqv_refl _)
        (RatQ.eqv_trans (RatQ.add_comm hU _) (RatQ.sub_add_cancel hX hU)))
  have hc2 : RatQ.eqv
      (RatQ.add (RatQ.mul RatQ.half hV) (RatQ.mul RatQ.half (RatQ.sub hY hV)))
      (RatQ.mul RatQ.half hY) :=
    RatQ.eqv_trans (RatQ.eqv_symm (RatQ.mul_add RatQ.half hV (RatQ.sub hY hV)))
      (RatQ.mul_congr (RatQ.eqv_refl _)
        (RatQ.eqv_trans (RatQ.add_comm hV _) (RatQ.sub_add_cancel hY hV)))
  have hsum_half : RatQ.eqv
      (RatQ.add
        (RatQ.add (RatQ.mul RatQ.half hU) (RatQ.mul RatQ.half hV))
        (RatQ.add (RatQ.mul RatQ.half (RatQ.sub hX hU)) (RatQ.mul RatQ.half (RatQ.sub hY hV))))
      (RatQ.add (RatQ.mul RatQ.half hX) (RatQ.mul RatQ.half hY)) := by
    let A := RatQ.mul RatQ.half hU
    let B := RatQ.mul RatQ.half hV
    let C := RatQ.mul RatQ.half (RatQ.sub hX hU)
    let D := RatQ.mul RatQ.half (RatQ.sub hY hV)
    have hrearr : RatQ.eqv (RatQ.add (RatQ.add A B) (RatQ.add C D))
        (RatQ.add (RatQ.add A C) (RatQ.add B D)) :=
      RatQ.eqv_trans (RatQ.add_assoc A B (RatQ.add C D))
        (RatQ.eqv_trans (RatQ.add_congr (RatQ.eqv_refl A)
          (RatQ.eqv_trans (RatQ.eqv_symm (RatQ.add_assoc B C D))
            (RatQ.eqv_trans (RatQ.add_congr (RatQ.add_comm B C) (RatQ.eqv_refl D))
              (RatQ.add_assoc C B D))))
          (RatQ.eqv_symm (RatQ.add_assoc A C (RatQ.add B D))))
    exact RatQ.eqv_trans hrearr (RatQ.add_congr hc1 hc2)
  have hsub_combine : ∀ a b c d : RatQ,
      RatQ.eqv (RatQ.add (RatQ.sub a b) (RatQ.sub c d))
               (RatQ.sub (RatQ.add a c) (RatQ.add b d)) := by
    intro a b c d
    have hrearr : RatQ.eqv (RatQ.add (RatQ.add a (RatQ.neg b)) (RatQ.add c (RatQ.neg d)))
        (RatQ.add (RatQ.add a c) (RatQ.add (RatQ.neg b) (RatQ.neg d))) :=
      RatQ.eqv_trans (RatQ.add_assoc a (RatQ.neg b) (RatQ.add c (RatQ.neg d)))
        (RatQ.eqv_trans (RatQ.add_congr (RatQ.eqv_refl a)
          (RatQ.eqv_trans (RatQ.eqv_symm (RatQ.add_assoc (RatQ.neg b) c (RatQ.neg d)))
            (RatQ.eqv_trans (RatQ.add_congr (RatQ.add_comm (RatQ.neg b) c) (RatQ.eqv_refl (RatQ.neg d)))
              (RatQ.add_assoc c (RatQ.neg b) (RatQ.neg d)))))
          (RatQ.eqv_symm (RatQ.add_assoc a c (RatQ.add (RatQ.neg b) (RatQ.neg d)))))
    exact RatQ.eqv_trans hrearr (RatQ.add_congr (RatQ.eqv_refl _) (RatQ.eqv_symm (RatQ.neg_add b d)))
  have hpart1 : RatQ.eqv
      (RatQ.add
        (RatQ.sub hW (RatQ.add (RatQ.mul RatQ.half hU) (RatQ.mul RatQ.half hV)))
        (RatQ.sub (RatQ.sub hSUV hUV)
          (RatQ.add (RatQ.mul RatQ.half (RatQ.sub hX hU))
                    (RatQ.mul RatQ.half (RatQ.sub hY hV)))))
      (RatQ.sub (RatQ.add hW (RatQ.sub hSUV hUV))
        (RatQ.add (RatQ.mul RatQ.half hX) (RatQ.mul RatQ.half hY))) :=
    RatQ.eqv_trans (hsub_combine _ _ _ _)
      (RatQ.sub_congr (RatQ.eqv_refl _) hsum_half)
  -- Finally: (hW + (hSUV - hUV) - M) + ((hS + hUV) - (hSUV + hW)) ≈ hS - M
  let M := RatQ.add (RatQ.mul RatQ.half hX) (RatQ.mul RatQ.half hY)
  have hcancel_SW : RatQ.eqv
      (RatQ.add (RatQ.sub (RatQ.add hW (RatQ.sub hSUV hUV)) M)
                (RatQ.sub (RatQ.add hS hUV) (RatQ.add hSUV hW)))
      (RatQ.sub hS M) := by
    have h1 := hsub_combine (RatQ.add hW (RatQ.sub hSUV hUV)) M (RatQ.add hS hUV) (RatQ.add hSUV hW)
    have hnum : RatQ.eqv
        (RatQ.add (RatQ.add hW (RatQ.sub hSUV hUV)) (RatQ.add hS hUV))
        (RatQ.add hS (RatQ.add hSUV hW)) := by
      have ha : RatQ.eqv (RatQ.add (RatQ.sub hSUV hUV) (RatQ.add hS hUV)) (RatQ.add hS hSUV) := by
        have hre : RatQ.eqv (RatQ.add (RatQ.sub hSUV hUV) (RatQ.add hS hUV))
            (RatQ.add hS (RatQ.add (RatQ.sub hSUV hUV) hUV)) :=
          RatQ.eqv_trans (RatQ.eqv_symm (RatQ.add_assoc _ hS hUV))
            (RatQ.eqv_trans (RatQ.add_congr (RatQ.add_comm _ hS) (RatQ.eqv_refl hUV))
              (RatQ.add_assoc hS _ hUV))
        exact RatQ.eqv_trans hre (RatQ.add_congr (RatQ.eqv_refl hS) (RatQ.sub_add_cancel hSUV hUV))
      exact RatQ.eqv_trans (RatQ.add_assoc hW (RatQ.sub hSUV hUV) (RatQ.add hS hUV))
        (RatQ.eqv_trans (RatQ.add_congr (RatQ.eqv_refl hW) ha)
          (RatQ.eqv_trans (RatQ.eqv_symm (RatQ.add_assoc hW hS hSUV))
            (RatQ.eqv_trans (RatQ.add_congr (RatQ.add_comm hW hS) (RatQ.eqv_refl hSUV))
              (RatQ.eqv_trans (RatQ.add_assoc hS hW hSUV)
                (RatQ.add_congr (RatQ.eqv_refl hS) (RatQ.add_comm hW hSUV))))))
    have h2 : RatQ.eqv
        (RatQ.sub (RatQ.add hS (RatQ.add hSUV hW)) (RatQ.add M (RatQ.add hSUV hW)))
        (RatQ.sub hS M) := by
      let K := RatQ.add hSUV hW
      have hneg := RatQ.neg_add M K
      have ha : RatQ.eqv (RatQ.add (RatQ.add hS K) (RatQ.neg (RatQ.add M K)))
          (RatQ.add (RatQ.add hS (RatQ.neg M)) (RatQ.add K (RatQ.neg K))) :=
        RatQ.eqv_trans (RatQ.add_congr (RatQ.eqv_refl _) hneg)
          (RatQ.eqv_trans (RatQ.add_assoc hS K (RatQ.add (RatQ.neg M) (RatQ.neg K)))
            (RatQ.eqv_trans (RatQ.add_congr (RatQ.eqv_refl hS)
              (RatQ.eqv_trans (RatQ.eqv_symm (RatQ.add_assoc K (RatQ.neg M) (RatQ.neg K)))
                (RatQ.eqv_trans (RatQ.add_congr (RatQ.add_comm K (RatQ.neg M)) (RatQ.eqv_refl _))
                  (RatQ.add_assoc (RatQ.neg M) K (RatQ.neg K)))))
              (RatQ.eqv_symm (RatQ.add_assoc hS (RatQ.neg M) (RatQ.add K (RatQ.neg K))))))
      exact RatQ.eqv_trans ha
        (RatQ.eqv_trans (RatQ.add_congr (RatQ.eqv_refl _) (RatQ.add_neg_cancel K)) (RatQ.add_zero _))
    exact RatQ.eqv_trans h1 (RatQ.eqv_trans (RatQ.sub_congr hnum (RatQ.eqv_refl _)) h2)
  exact RatQ.eqv_symm
    (RatQ.eqv_trans hrhs_c
      (RatQ.eqv_trans (RatQ.add_congr hpart1 (RatQ.eqv_refl _)) hcancel_SW))

/-- **Theorem B2d (Exact Polymatroid Fibring Drop Inequality):**
`d_h(U, V; W) + d_h^{fiber}(X|U, Y|V; S|U∪V) ≤ d_h(X, Y; S)`, with exact equality iff
`I_h(S : U ∪ V | W) ≈ 0`. -/
theorem polymatroid_fibring_drop_le {n : Nat} (P : RatPolymatroid n)
    (X Y U V S W : SetMask n)
    (hUX : RatQ.eqv (P.h (SetMask.union X U)) (P.h X))
    (hVY : RatQ.eqv (P.h (SetMask.union Y V)) (P.h Y))
    (hWS : RatQ.eqv (P.h (SetMask.union S W)) (P.h S))
    (hWUV : RatQ.eqv (P.h (SetMask.union (SetMask.union U V) W)) (P.h (SetMask.union U V))) :
    RatQ.le (RatQ.add (P.ruzsaDist U V W) (P.condRuzsaDist X Y U V S))
            (P.ruzsaDist X Y S) ∧
    (RatQ.eqv (RatQ.add (P.ruzsaDist U V W) (P.condRuzsaDist X Y U V S)) (P.ruzsaDist X Y S) ↔
      RatQ.eqv (P.condMutualInfo S (SetMask.union U V) W) RatQ.zero) := by
  have hid := P.polymatroid_fibring_identity X Y U V S W hUX hVY hWS hWUV
  have hmi := P.condMutualInfo_nonneg S (SetMask.union U V) W
  let baseFib := RatQ.add (P.ruzsaDist U V W) (P.condRuzsaDist X Y U V S)
  let I := P.condMutualInfo S (SetMask.union U V) W
  constructor
  · have h1 : RatQ.le baseFib (RatQ.add baseFib I) :=
      RatQ.le_of_eqv_left (RatQ.add_zero baseFib) (RatQ.add_le_add_left baseFib hmi)
    exact RatQ.le_of_eqv_right (RatQ.eqv_symm hid) h1
  · constructor
    · intro heq
      have h1 : RatQ.eqv (RatQ.add baseFib I) (RatQ.add baseFib RatQ.zero) :=
        RatQ.eqv_trans (RatQ.eqv_symm hid) (RatQ.eqv_trans (RatQ.eqv_symm heq) (RatQ.eqv_symm (RatQ.add_zero baseFib)))
      have h2 := RatQ.sub_congr h1 (RatQ.eqv_refl baseFib)
      have hl : RatQ.eqv (RatQ.sub (RatQ.add baseFib I) baseFib) I :=
        RatQ.eqv_trans (RatQ.sub_congr (RatQ.add_comm baseFib I) (RatQ.eqv_refl baseFib))
          (RatQ.add_sub_cancel I baseFib)
      have hr : RatQ.eqv (RatQ.sub (RatQ.add baseFib RatQ.zero) baseFib) RatQ.zero :=
        RatQ.eqv_trans (RatQ.sub_congr (RatQ.add_comm baseFib RatQ.zero) (RatQ.eqv_refl baseFib))
          (RatQ.add_sub_cancel RatQ.zero baseFib)
      exact RatQ.eqv_trans (RatQ.eqv_symm hl) (RatQ.eqv_trans h2 hr)
    · intro hI0
      exact RatQ.eqv_trans (RatQ.eqv_symm (RatQ.add_zero baseFib))
        (RatQ.eqv_trans (RatQ.add_congr (RatQ.eqv_refl baseFib) (RatQ.eqv_symm hI0)) (RatQ.eqv_symm hid))

end RatPolymatroid

/-! ### Concrete Non-Vacuity Witness: Linear-Rank Polymatroid over ℚ^4 with Strict Fibring Drop = 1 -/

private def boolNat (b : Bool) : Nat := if b then 1 else 0

/-- Exact subspace-rank function of the 6 subspaces in `ℚ^4`:
`0: X = span(e0,e2)`, `1: Y = span(e1,e3)`, `2: U = span(e0)`, `3: V = span(e1)`,
`4: S = span(e0,e1)`, `5: W = span(e0+e1)`. -/
def concreteFibringRankNat (A : SetMask 6) : Nat :=
  let h0 := A ⟨0, by decide⟩ || A ⟨2, by decide⟩ || A ⟨4, by decide⟩
  let h1 := A ⟨1, by decide⟩ || A ⟨3, by decide⟩ || A ⟨4, by decide⟩
  let hW := A ⟨5, by decide⟩
  let h2 := A ⟨0, by decide⟩
  let h3 := A ⟨1, by decide⟩
  Nat.min 2 (boolNat h0 + boolNat h1 + boolNat hW) + boolNat h2 + boolNat h3

private theorem min2_submod (a0 a1 aW b0 b1 bW : Bool) :
    Nat.min 2 (boolNat (a0 || b0) + boolNat (a1 || b1) + boolNat (aW || bW)) +
      Nat.min 2 (boolNat (a0 && b0) + boolNat (a1 && b1) + boolNat (aW && bW)) ≤
    Nat.min 2 (boolNat a0 + boolNat a1 + boolNat aW) +
      Nat.min 2 (boolNat b0 + boolNat b1 + boolNat bW) := by
  cases a0 <;> cases a1 <;> cases aW <;> cases b0 <;> cases b1 <;> cases bW <;> decide

private theorem boolNat_mono (a b : Bool) (h : a = true → b = true) : boolNat a ≤ boolNat b := by
  cases a <;> cases b <;> simp_all [boolNat]

private theorem boolNat_mod (a b : Bool) :
    boolNat (a || b) + boolNat (a && b) = boolNat a + boolNat b := by
  cases a <;> cases b <;> rfl

private theorem min2_mono {x y : Nat} (h : x ≤ y) : Nat.min 2 x ≤ Nat.min 2 y := by
  simp only [Nat.min_def]
  split <;> split <;> omega

private theorem or3_mono {a b c a' b' c' : Bool}
    (ha : a = true → a' = true) (hb : b = true → b' = true) (hc : c = true → c' = true) :
    (a || b || c) = true → (a' || b' || c') = true := by
  cases a <;> cases b <;> cases c <;> intro h
  · cases h
  · simp [hc rfl]
  · simp [hb rfl]
  · simp [hb rfl]
  · simp [ha rfl]
  · simp [ha rfl]
  · simp [ha rfl]
  · simp [ha rfl]

/-- Concrete 6-variable linear-rank `RatPolymatroid 6` witnessing strict fibring drop `I_h = 1`. -/
def concreteFibringPolymatroid : RatPolymatroid 6 where
  h := fun A => RatQ.ofNat (concreteFibringRankNat A)
  h_empty := by decide
  h_mono := fun A B hsub => by
    simp only [RatQ.le, RatQ.ofNat, Int.natCast_one, Int.mul_one]
    have hm0 := boolNat_mono _ _ (or3_mono (hsub ⟨0, by decide⟩) (hsub ⟨2, by decide⟩) (hsub ⟨4, by decide⟩))
    have hm1 := boolNat_mono _ _ (or3_mono (hsub ⟨1, by decide⟩) (hsub ⟨3, by decide⟩) (hsub ⟨4, by decide⟩))
    have hmW := boolNat_mono _ _ (hsub ⟨5, by decide⟩)
    have hm2 := boolNat_mono _ _ (hsub ⟨0, by decide⟩)
    have hm3 := boolNat_mono _ _ (hsub ⟨1, by decide⟩)
    have hmin := min2_mono (Nat.add_le_add (Nat.add_le_add hm0 hm1) hmW)
    dsimp only [concreteFibringRankNat]
    omega
  h_submod := fun A B => by
    simp only [RatQ.le, RatQ.add, RatQ.ofNat, Int.natCast_one, Int.mul_one, Nat.mul_one]
    have hdist : ∀ x y z u v w : Bool,
        ((x || u) || (y || v) || (z || w)) = ((x || y || z) || (u || v || w)) := by
      intro x y z u v w; cases x <;> cases y <;> cases z <;> cases u <;> cases v <;> cases w <;> rfl
    have hdist_and : ∀ x y z u v w : Bool,
        boolNat ((x && u) || (y && v) || (z && w)) ≤ boolNat ((x || y || z) && (u || v || w)) := by
      intro x y z u v w; cases x <;> cases y <;> cases z <;> cases u <;> cases v <;> cases w <;> decide
    have hu0 := hdist (A ⟨0, by decide⟩) (A ⟨2, by decide⟩) (A ⟨4, by decide⟩)
                      (B ⟨0, by decide⟩) (B ⟨2, by decide⟩) (B ⟨4, by decide⟩)
    have hu1 := hdist (A ⟨1, by decide⟩) (A ⟨3, by decide⟩) (A ⟨4, by decide⟩)
                      (B ⟨1, by decide⟩) (B ⟨3, by decide⟩) (B ⟨4, by decide⟩)
    have hi0 := hdist_and (A ⟨0, by decide⟩) (A ⟨2, by decide⟩) (A ⟨4, by decide⟩)
                          (B ⟨0, by decide⟩) (B ⟨2, by decide⟩) (B ⟨4, by decide⟩)
    have hi1 := hdist_and (A ⟨1, by decide⟩) (A ⟨3, by decide⟩) (A ⟨4, by decide⟩)
                          (B ⟨1, by decide⟩) (B ⟨3, by decide⟩) (B ⟨4, by decide⟩)
    have hmin_le : Nat.min 2
        (boolNat ((A ⟨0, by decide⟩ && B ⟨0, by decide⟩) || (A ⟨2, by decide⟩ && B ⟨2, by decide⟩) ||
                  (A ⟨4, by decide⟩ && B ⟨4, by decide⟩)) +
         boolNat ((A ⟨1, by decide⟩ && B ⟨1, by decide⟩) || (A ⟨3, by decide⟩ && B ⟨3, by decide⟩) ||
                  (A ⟨4, by decide⟩ && B ⟨4, by decide⟩)) +
         boolNat (A ⟨5, by decide⟩ && B ⟨5, by decide⟩)) ≤
      Nat.min 2
        (boolNat ((A ⟨0, by decide⟩ || A ⟨2, by decide⟩ || A ⟨4, by decide⟩) &&
                  (B ⟨0, by decide⟩ || B ⟨2, by decide⟩ || B ⟨4, by decide⟩)) +
         boolNat ((A ⟨1, by decide⟩ || A ⟨3, by decide⟩ || A ⟨4, by decide⟩) &&
                  (B ⟨1, by decide⟩ || B ⟨3, by decide⟩ || B ⟨4, by decide⟩)) +
         boolNat (A ⟨5, by decide⟩ && B ⟨5, by decide⟩)) :=
      min2_mono (Nat.add_le_add (Nat.add_le_add hi0 hi1) (Nat.le_refl _))
    have hmin := min2_submod
      (A ⟨0, by decide⟩ || A ⟨2, by decide⟩ || A ⟨4, by decide⟩)
      (A ⟨1, by decide⟩ || A ⟨3, by decide⟩ || A ⟨4, by decide⟩)
      (A ⟨5, by decide⟩)
      (B ⟨0, by decide⟩ || B ⟨2, by decide⟩ || B ⟨4, by decide⟩)
      (B ⟨1, by decide⟩ || B ⟨3, by decide⟩ || B ⟨4, by decide⟩)
      (B ⟨5, by decide⟩)
    have hm2 := boolNat_mod (A ⟨0, by decide⟩) (B ⟨0, by decide⟩)
    have hm3 := boolNat_mod (A ⟨1, by decide⟩) (B ⟨1, by decide⟩)
    dsimp only [concreteFibringRankNat, SetMask.union, SetMask.inter]
    rw [hu0, hu1]
    omega

/-- Non-vacuity witness: the concrete 6-variable polymatroid satisfies all 4 fibring
determinacy conditions required by `polymatroid_fibring_drop_le` (stated explicitly below)
and realizes a strictly positive fibring drop `I_h(S : U ∪ V | W) = 1`. -/
theorem concrete_fibring_strict_drop_witness :
    let mX : SetMask 6 := fun i => i.val == 0
    let mY : SetMask 6 := fun i => i.val == 1
    let mU : SetMask 6 := fun i => i.val == 2
    let mV : SetMask 6 := fun i => i.val == 3
    let mS : SetMask 6 := fun i => i.val == 4
    let mW : SetMask 6 := fun i => i.val == 5
    RatQ.eqv (concreteFibringPolymatroid.h (SetMask.union mX mU)) (concreteFibringPolymatroid.h mX) ∧
    RatQ.eqv (concreteFibringPolymatroid.h (SetMask.union mY mV)) (concreteFibringPolymatroid.h mY) ∧
    RatQ.eqv (concreteFibringPolymatroid.h (SetMask.union mS mW)) (concreteFibringPolymatroid.h mS) ∧
    RatQ.eqv (concreteFibringPolymatroid.h (SetMask.union (SetMask.union mU mV) mW))
      (concreteFibringPolymatroid.h (SetMask.union mU mV)) ∧
    RatQ.eqv (concreteFibringPolymatroid.condMutualInfo mS (SetMask.union mU mV) mW) RatQ.one ∧
    RatQ.lt (RatQ.add (concreteFibringPolymatroid.ruzsaDist mU mV mW)
                      (concreteFibringPolymatroid.condRuzsaDist mX mY mU mV mS))
            (concreteFibringPolymatroid.ruzsaDist mX mY mS) := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

end StrassenSpectrumDSI
