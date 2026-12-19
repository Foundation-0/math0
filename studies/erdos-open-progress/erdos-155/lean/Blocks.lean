import Cyclic
import Phase

/-!
## Seven consecutive phases on a modular Sidon set

Use lifted points to take successive blocks of seven around the circle. Summing a
seven-point bound over all starting marks counts each d-step gap 7-d times.
-/

namespace Cyclic155

open Finset

variable {t M : ℕ} {a : Fin t → ℕ}

private theorem turn_sum (k : Fin t) {j d : ℕ} (hjd : j + d ≤ t) :
    turn (turn k j) d = turn k (j + d) := by
  apply Fin.ext
  rw [turn_val _ (show d ≤ t by omega), turn_val _ hjd, turn_val _ (show j ≤ t by omega)]
  split_ifs <;> omega

private theorem point_sum (h : Ordered M a) (k : Fin t) {j d : ℕ}
    (hjd : j + d ≤ t) (hd : 0 < d) :
    point M a k j + gap M a d (turn k j) = point M a k (j + d) := by
  have hh := gap_add h hd (by omega) (turn k j)
  unfold point at *
  rw [turn_sum k hjd, turn_val k (by omega : j ≤ t)] at hh
  split_ifs at * <;> omega

private theorem triangle_sum (f : ℕ → ℤ) :
    (∑ i ∈ range 7, ∑ j ∈ range i, f (i-j)) =
    ∑ d ∈ Icc (1 : ℕ) 6, (7-(d:ℤ)) * f d := by
  rw [show Icc (1 : ℕ) 6 = ({1,2,3,4,5,6} : Finset ℕ) by decide]
  norm_num [sum_range_succ]
  ring

private def ordinate (M : ℕ) (a : Fin t → ℕ) (k : Fin t) (i : ℕ) : ℤ :=
  6 * ((point M a k i : ℤ) - (i : ℤ) * t)

private theorem ordinate_diff (h : Ordered M a) (k : Fin t) {i j : ℕ}
    (hi : i ≤ t) (hj : j < i) :
    ordinate M a k i - ordinate M a k j =
    6 * ((gap M a (i-j) (turn k j) : ℤ) - ((i-j : ℕ) : ℤ) * t) := by
  have hp := point_sum h k (j := j) (d := i-j) (by omega) (by omega)
  rw [Nat.add_sub_of_le hj.le] at hp
  unfold ordinate
  rw [← hp, Nat.cast_add, Nat.cast_sub hj.le]
  ring

private theorem ordinate_total (dist : ℕ → ℤ → ℤ) (h : Ordered M a) {i j : ℕ}
    (hi : i ≤ t) (hj : j < i) :
    (∑ k, dist t (ordinate M a k i - ordinate M a k j)) =
    ∑ k, dist t (6 * ((gap M a (i-j) k : ℤ) - ((i-j : ℕ) : ℤ) * t)) := by
  let e := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (turn_inj (show j ≤ t by omega)))
  exact sum_equiv e (fun _ => by simp) (fun k _ => congrArg (dist t) (ordinate_diff h k hi hj))

theorem blocks_core (dist : ℕ → ℤ → ℤ)
    (seven : ∀ {t : ℕ}, 0 < t → ∀ y : ℕ → ℤ,
      (∑ i ∈ range 7, ∑ j ∈ range i, dist t (y i - y j)) ≤ 24*(t:ℤ))
    (h : Ordered M a) (ht : 7 ≤ t) :
    (∑ d ∈ Icc (1 : ℕ) 6, (7-(d:ℤ)) *
      ∑ k, dist t (6 * ((gap M a d k : ℤ) - (d : ℤ) * t))) ≤ 24*(t:ℤ)*t := by
  let f (d : ℕ) := ∑ k, dist t (6 * ((gap M a d k : ℤ) - (d : ℤ) * t))
  let E (k : Fin t) (i j : ℕ) := dist t (ordinate M a k i - ordinate M a k j)
  change (∑ d ∈ Icc (1 : ℕ) 6, (7-(d:ℤ)) * f d) ≤ _
  rw [← triangle_sum]
  calc
    _ = ∑ i ∈ range 7, ∑ j ∈ range i, ∑ k, E k i j := by
      refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
      exact (ordinate_total dist h (by have := mem_range.mp hi; omega) (mem_range.mp hj)).symm
    _ = ∑ k, ∑ i ∈ range 7, ∑ j ∈ range i, E k i j := by
      rw [sum_comm (s := range 7) (t := univ) (f := fun i k => ∑ j ∈ range i, E k i j) |>.symm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ _k : Fin t, 24*(t:ℤ) := sum_le_sum (fun k _ => seven (by omega) (ordinate M a k))
    _ = 24*(t:ℤ)*t := by rw [sum_const, card_fin, nsmul_eq_mul, mul_comm]

/-- All six gap layers satisfy the seven-phase bound simultaneously. -/
theorem blocks_bound (h : Ordered M a) (ht : 7 ≤ t) :
    (∑ d ∈ Icc (1 : ℕ) 6, (7-(d:ℤ)) *
      ∑ k, Phase.dist t (6 * ((gap M a d k : ℤ) - (d : ℤ) * t))) ≤ 24*(t:ℤ)*t :=
  blocks_core Phase.dist (fun hh y => Phase.seven hh y) h ht


/-- The six individual near-uniformity estimates cannot coexist with the
summed bound over consecutive seven-point blocks. -/
lemma incompatible {b : ℕ} (h : Ordered M a) (ht : 1000000000 ≤ t)
    (hb : b = t/100000000+1)
    (hlo : ∀ d ∈ Finset.Icc (1:ℕ) 6, 7*(t:ℤ)*t-9-1000000*(b:ℤ)*t ≤
      6 * ∑ i : Fin t, Phase.dist t (6*((gap M a d i:ℤ)-(d:ℤ)*t))) : False := by
  let f (d : ℕ) : ℤ := ∑ i : Fin t, Phase.dist t (6*((gap M a d i:ℤ)-(d:ℤ)*t))
  let L : ℤ := 7*(t:ℤ)*t-9-1000000*(b:ℤ)*t
  have hw : (∑ d ∈ Icc (1:ℕ) 6, (7-(d:ℤ))) = 21 := by
    rw [show Icc 1 6 = ({1,2,3,4,5,6} : Finset ℕ) by decide]
    norm_num
  have hs : 21 * L ≤ 6 * (∑ d ∈ Icc (1:ℕ) 6, (7-(d:ℤ)) * f d) := by
    rw [← hw, sum_mul, mul_sum]
    refine sum_le_sum fun d hd => ?_
    rw [mul_left_comm 6]
    apply mul_le_mul_of_nonneg_left (hlo d hd)
    have := mem_Icc.mp hd
    omega
  have hu := blocks_bound h (by omega)
  change (∑ d ∈ Icc (1:ℕ) 6, (7-(d:ℤ)) * f d) ≤ 24*(t:ℤ)*t at hu
  have ht' : 1000000000 ≤ (t:ℤ) := by omega
  have hb' : 21000000*(b:ℤ) ≤ (t:ℤ) := by omega
  unfold L at hs
  nlinarith only [hs, hu, ht', mul_le_mul_of_nonneg_right hb' (show 0 ≤ (t:ℤ) by omega)]

end Cyclic155

#print axioms Cyclic155.blocks_bound
#print axioms Cyclic155.incompatible
