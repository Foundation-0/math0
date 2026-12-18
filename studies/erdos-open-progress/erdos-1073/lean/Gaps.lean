import Erdos1073Partial
import Mathlib.RingTheory.Int.Basic

/-!
For gaps a,b ≥ 2 the backward and forward product polynomials have
nonzero integer resultant. The two cutoffs -3/8 and -5/8 separate
complex roots even when just one of the degrees is two.
-/

open Polynomial Finset
noncomputable section
namespace Gaps

def F (a : ℕ) : ℤ[X] := (∏ i ∈ range a, (X - C (i : ℤ))) - C 1
def G (b : ℕ) : ℤ[X] := (∏ i ∈ range b, (X - C (-(i : ℤ) - 1))) - C 1

@[simp] theorem degreeF (a : ℕ) : (F a).natDegree = a := by
  rw [F, natDegree_sub_C, natDegree_finsetProd_X_sub_C_eq_card, card_range]

@[simp] theorem degreeG (b : ℕ) : (G b).natDegree = b := by
  rw [G, natDegree_sub_C, natDegree_finsetProd_X_sub_C_eq_card, card_range]

theorem norm_exclusion {m k : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (hk : 1 ≤ k) (hm : k ≤ m) (hb : 1 < ∏ i ∈ range k, (c + i))
    (f : ℕ → ℂ) (hf : ∀ i : ℕ, c + i ≤ ‖f i‖) :
    (∏ i ∈ range m, f i) ≠ 1 := by
  have hlt : 1 < ‖∏ i ∈ range m, f i‖ := by
    rw [norm_prod]
    refine hb.trans_le ?_
    calc
      _ ≤ ∏ i ∈ range k, ‖f i‖ := prod_le_prod (fun i _ => by positivity) (fun i _ => hf i)
      _ ≤ ∏ i ∈ range m, ‖f i‖ := by
        refine prod_le_prod_of_subset_of_one_le (range_mono hm) (fun _ _ => norm_nonneg _) ?_
        intro i _ hi
        have h1 : (1 : ℝ) ≤ i := by
          exact_mod_cast hk.trans (le_of_not_gt (fun h => hi (mem_range.mpr h)))
        exact (show (1:ℝ) ≤ c + i by linarith).trans (hf i)
  intro he
  rw [he, norm_one] at hlt
  exact hlt.false

theorem left_exclusion {m k : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (hk : 1 ≤ k) (hm : k ≤ m) (hb : 1 < ∏ i ∈ range k, (c + i))
    (z : ℂ) (hz : z.re ≤ -c) :
    (∏ i ∈ range m, (z - i)) ≠ 1 := by
  apply norm_exclusion hc hk hm hb
  intro i
  apply le_trans _ (Complex.abs_re_le_norm _)
  simp only [Complex.sub_re, Complex.natCast_re]
  exact (show c + i ≤ -(z.re - i) by linarith).trans (neg_le_abs _)

theorem right_exclusion {m k : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (hk : 1 ≤ k) (hm : k ≤ m) (hb : 1 < ∏ i ∈ range k, (c + i))
    (z : ℂ) (hz : c ≤ z.re + 1) :
    (∏ i ∈ range m, (z + i + 1)) ≠ 1 := by
  apply norm_exclusion hc hk hm hb
  intro i
  apply le_trans _ (Complex.re_le_norm _)
  simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]
  linarith

theorem separated (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (z : ℂ) :
    (∏ i ∈ range a, (z - i)) ≠ 1 ∨ (∏ i ∈ range b, (z + i + 1)) ≠ 1 := by
  have c2 : 1 < ∏ i ∈ range 2, ((5 : ℝ)/8 + i) := by norm_num [prod_range_succ]
  have c3 : 1 < ∏ i ∈ range 3, ((3 : ℝ)/8 + i) := by norm_num [prod_range_succ]
  by_cases h : 3 ≤ a
  · rcases le_total z.re (-(3/8)) with hz|hz
    · exact .inl (left_exclusion (by norm_num) (by decide) h c3 z hz)
    · exact .inr (right_exclusion (by norm_num) (by decide) hb c2 z (by linarith))
  by_cases h' : 3 ≤ b
  · rcases le_total z.re (-(5/8)) with hz|hz
    · exact .inl (left_exclusion (by norm_num) (by decide) ha c2 z hz)
    · exact .inr (right_exclusion (by norm_num) (by decide) h' c3 z (by linarith))
  rw [show a = 2 by omega, show b = 2 by omega]
  apply not_and_or.mp
  rintro ⟨hf,hg⟩
  norm_num [prod_range_succ] at hf hg
  have hz : z = -(1/2) := by linear_combination (hg - hf) / 4
  rw [hz] at hf
  norm_num at hf

theorem resultant_ne (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    (F a).resultant (G b) a b ≠ 0 := by
  let ι := Int.castRingHom ℂ
  have h : IsCoprime ((F a).map ι) ((G b).map ι) := by
    apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).mpr
    intro z
    have aux : ∀ i : ℕ, z - (-(i : ℂ) - 1) = z + i + 1 := by intro i; ring
    simpa [F, G, Polynomial.map_prod, Polynomial.eval_prod, ι, sub_eq_zero, aux, add_assoc] using
      separated a b ha hb z
  have hne := Polynomial.resultant_ne_zero _ _ h
  rw [natDegree_map_eq_of_injective ι.injective_int, natDegree_map_eq_of_injective ι.injective_int,
      degreeF, degreeG, resultant_map_map] at hne
  intro he
  exact hne ((congrArg ι he).trans (map_zero ι))

#print axioms resultant_ne

open Matrix

theorem row_divisibility {N : ℕ} (A : Matrix (Fin N) (Fin N) ℤ)
    (s : Finset (Fin N)) (p : ℤ) (h : ∀ i ∈ s, ∀ j, p ∣ A i j) :
    p ^ #s ∣ A.det := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  rw [← Finset.prod_const]
  refine dvd_trans ?_ (prod_dvd_prod_of_subset s univ _ (subset_univ s))
  exact Finset.prod_dvd_prod_of_dvd _ _ (fun i hi => h i hi (σ i))

theorem vandermonde_prime {p N : ℕ} [Fact p.Prime] (v : Fin N → ℤ)
    (hinj : Function.Injective (fun i => (v i : ZMod p))) :
    ¬ (p : ℤ) ∣ (vandermonde v).det := by
  let ι := Int.castRingHom (ZMod p)
  have hm : ι.mapMatrix (vandermonde v) = vandermonde (fun i => (v i : ZMod p)) := by
    ext i j
    simp [ι, vandermonde_apply]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change ι (vandermonde v).det ≠ 0
  rw [RingHom.map_det, hm]
  exact det_vandermonde_ne_zero_iff.mpr hinj

theorem eval_column (f : ℤ[X]) {N : ℕ} (z : ℤ) (h : f.natDegree < N) :
    (∑ i : Fin N, z ^ (i:ℕ) * f.coeff i) = f.eval z := by
  rw [eval_eq_sum_range' h, ← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl (fun _ _ => mul_comm ..)

theorem shifted_column (f : ℤ[X]) {n N : ℕ} (hf : f.natDegree ≤ n)
    (z : ℤ) (j : ℕ) (hj : j + n < N) :
    (∑ i : Fin N, z ^ (i:ℕ) *
      (if (i:ℕ) ∈ Set.Icc j (j+n) then f.coeff ((i:ℕ)-j) else 0)) =
      z ^ j * f.eval z := by
  have hd : (X ^ j * f).natDegree < N :=
    natDegree_mul_le.trans_lt (by rw [natDegree_X_pow]; omega)
  rw [← eval_X_pow, ← eval_mul, ← eval_column _ _ hd]
  apply sum_congr rfl
  intro i _
  simp only [coeff_X_pow_mul', Set.mem_Icc, ite_and]
  split_ifs <;> try rfl
  rw [coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < i.val - j)]

theorem sylvester_eval_div {a b : ℕ} (f g : ℤ[X]) (hf : f.natDegree ≤ a)
    (hg : g.natDegree ≤ b) (v : Fin (a+b) → ℤ) (p : ℤ) (i : Fin (a+b))
    (h1 : p ∣ f.eval (v i)) (h2 : p ∣ g.eval (v i)) (j : Fin (a+b)) :
    p ∣ (vandermonde v * sylvester f g a b) i j := by
  rw [Matrix.mul_apply]
  induction j using Fin.addCases with
  | left j =>
    simp only [vandermonde_apply, sylvester, of_apply, Fin.addCases_left]
    rw [shifted_column g hg _ j.val (by omega)]
    exact dvd_mul_of_dvd_right h2 _
  | right j =>
    simp only [vandermonde_apply, sylvester, of_apply, Fin.addCases_right]
    rw [shifted_column f hf _ j.val (by omega)]
    exact dvd_mul_of_dvd_right h1 _

/-- Select and lift all the common residues and extend to a full Vandermonde
matrix. Its determinant is prime to p. The selected rows of its product with
the Sylvester matrix each contribute a factor p. -/
theorem common_roots_dvd {a b p : ℕ} [Fact p.Prime]
    (f g : ℤ[X]) (hf : f.natDegree ≤ a) (hg : g.natDegree ≤ b)
    (s : Finset ℕ) (hs : s ⊆ range p) (hc : #s ≤ a+b) (hp : a+b ≤ p)
    (hr : ∀ n ∈ s, (p : ℤ) ∣ f.eval (n:ℤ) ∧ (p : ℤ) ∣ g.eval (n:ℤ)) :
    (p : ℤ) ^ #s ∣ f.resultant g a b := by
  obtain ⟨t, hst, htp, ht⟩ := Finset.exists_subsuperset_card_eq hs hc (by rwa [card_range])
  let e : Fin (a+b) ≃ t := (equivFinOfCardEq ht).symm
  let v : Fin (a+b) → ℤ := fun i => (e i).val
  let I := univ.filter fun i => (e i).val ∈ s
  have hI : #I = #s := by
    apply card_bij (fun i _ => (e i).val)
    · exact fun i hi => (mem_filter.mp hi).2
    · exact fun i _ j _ hij => e.injective (Subtype.ext hij)
    · intro x hx
      obtain ⟨i,hi⟩ := e.surjective ⟨x,hst hx⟩
      refine ⟨i, mem_filter.mpr ⟨mem_univ _,?_⟩, ?_⟩
      · simpa [hi] using hx
      · simp [hi]
  have hv : Function.Injective (fun i => (v i : ZMod p)) := by
    intro i j he
    have h1 := mem_range.mp (htp (e i).property)
    have h2 := mem_range.mp (htp (e j).property)
    apply e.injective
    apply Subtype.ext
    simpa [v,ZMod.val_natCast_of_lt h1,ZMod.val_natCast_of_lt h2] using congrArg ZMod.val he
  have hprime : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using Fact.out (p := p.Prime))
  apply hprime.pow_dvd_of_dvd_mul_left _ (vandermonde_prime v hv)
  rw [resultant, ← Matrix.det_mul, ← hI]
  apply row_divisibility
  intro i hi
  obtain ⟨h1,h2⟩ := hr _ (mem_filter.mp hi).2
  exact sylvester_eval_div f g hf hg v _ i h1 h2

#print axioms common_roots_dvd

theorem roots_bound {a p : ℕ} [Fact p.Prime] (ha : 0 < a)
    (s : Finset ℕ) (hs : s ⊆ range p) (hr : ∀ n ∈ s, (p : ℤ) ∣ (F a).eval (n:ℤ)) :
    #s ≤ a := by
  let ι := Int.castRingHom (ZMod p)
  let f := (F a).map ι
  have hdeg : f.natDegree = a := by
    unfold f F
    rw [Polynomial.map_sub,Polynomial.map_C, natDegree_sub_C, Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      natDegree_finsetProd_X_sub_C_eq_card, card_range]
  let z : s → ZMod p := fun i => ι i.val
  have hinj : Function.Injective z := by
    intro i j h
    have hi := mem_range.mp (hs i.property)
    have hj := mem_range.mp (hs j.property)
    apply Subtype.ext
    simpa [ι,z,ZMod.val_natCast_of_lt hi,ZMod.val_natCast_of_lt hj] using congrArg ZMod.val h
  have heval : ∀ i, f.eval (z i) = 0 := by
    intro i
    change eval (ι (i.val:ℤ)) ((F a).map ι) = 0
    rw [eval_map_apply]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hr _ i.property)
  by_contra! h
  have hzero := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero f hinj heval
    (by simpa [hdeg] using h)
  rw [hzero, natDegree_zero] at hdeg
  omega

open Nat

theorem gap_roots {p n a b : ℕ} (ha : a ≤ n)
    (h1 : p ∣ (n-a)! + 1) (h2 : p ∣ n ! + 1) (h3 : p ∣ (n+b)! + 1) :
    (p : ℤ) ∣ (F a).eval (n:ℤ) ∧ (p : ℤ) ∣ (G b).eval (n:ℤ) := by
  have cast_dvd {t : ℕ} (h : p ∣ t+1) : (p:ℤ) ∣ (t:ℤ) + 1 := by exact_mod_cast h
  have hleft : (p : ℤ) ∣ (n.descFactorial a : ℤ) - 1 := by
    have h := dvd_mul_of_dvd_left (cast_dvd h1) (n.descFactorial a : ℤ)
    rw [add_mul, one_mul, ← Nat.cast_mul, factorial_mul_descFactorial ha] at h
    simpa only [add_sub_add_left_eq_sub] using dvd_sub h (cast_dvd h2)
  have hright : (p : ℤ) ∣ ((n+1).ascFactorial b : ℤ) - 1 := by
    have h := dvd_mul_of_dvd_left (cast_dvd h2) ((n+1).ascFactorial b : ℤ)
    rw [add_mul, one_mul, ← Nat.cast_mul, factorial_mul_ascFactorial] at h
    simpa only [add_sub_add_left_eq_sub] using dvd_sub h (cast_dvd h3)
  constructor
  · simp only [F,eval_sub,Polynomial.eval_prod,eval_X,eval_C]
    rw [descFactorial_eq_prod_range, Nat.cast_prod] at hleft
    have he : (∏ i ∈ range a, ((n - i : ℕ) : ℤ)) = ∏ i ∈ range a, ((n:ℤ) - i) :=
      Finset.prod_congr rfl (fun i hi => Nat.cast_sub (le_trans (mem_range.mp hi).le ha))
    rwa [he] at hleft
  · simp only [G,eval_sub,Polynomial.eval_prod,eval_X,eval_C]
    rw [ascFactorial_eq_prod_range, Nat.cast_prod] at hright
    have he : (∏ i ∈ range b, ((n + 1 + i : ℕ) : ℤ)) =
        ∏ i ∈ range b, ((n:ℤ) - (-(i:ℤ) - 1)) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      push_cast
      ring
    rwa [he] at hright

/-- Each distinct centre for the same pair of gaps contributes a factor of p. -/
theorem centers_dvd {a b p : ℕ} [Fact p.Prime] (ha : 2 ≤ a) (s : Finset ℕ)
    (hs : ∀ n ∈ s, a ≤ n ∧ p ∣ (n-a)! + 1 ∧ p ∣ n ! + 1 ∧ p ∣ (n+b)! + 1) :
    (p:ℤ) ^ #s ∣ (F a).resultant (G b) a b := by
  by_cases h : s.Nonempty
  · have hl : ∀ n ∈ s, n+b < p := fun n hn =>
      Erdos1073Partial.lt_of_prime_dvd Fact.out (dvd_refl p) (hs n hn).2.2.2
    have hr := fun n hn => gap_roots (hs n hn).1 (hs n hn).2.1 (hs n hn).2.2.1 (hs n hn).2.2.2
    have hrng : s ⊆ range p := fun n hn => mem_range.mpr (by have := hl n hn; omega)
    have hc := roots_bound (a := a) (by omega) s hrng (fun n hn => (hr n hn).1)
    obtain ⟨n,hn⟩ := h
    have := hl n hn
    have := (hs n hn).1
    exact common_roots_dvd _ _ (degreeF a).le (degreeG b).le s hrng (by omega) (by omega) hr
  · simp [not_nonempty_iff_eq_empty.mp h]

#print axioms centers_dvd

theorem coeff_prod_bound (u : ℕ → ℤ) (hu : ∀ i, |u i| ≤ (i:ℤ) + 1) (a k : ℕ) :
    |(∏ i ∈ range a, (X - C (u i))).coeff k| ≤ ((a + 1)! : ℤ) := by
  induction a generalizing k with
  | zero =>
    simp [coeff_one]
    split <;> norm_num
  | succ a ih =>
    let f := ∏ i ∈ range a, (X - C (u i))
    have hx : |(f * X).coeff k| ≤ ((a+1)! : ℤ) := by
      cases k with
      | zero => simp
      | succ k => rw [coeff_mul_X]; exact ih k
    rw [prod_range_succ, mul_sub, coeff_sub, coeff_mul_C]
    refine (abs_sub _ _).trans ((add_le_add (d := ((a+1)!:ℤ) * ((a:ℤ)+1)) hx ?_).trans ?_)
    · rw [abs_mul]
      exact mul_le_mul (ih k) (hu a) (abs_nonneg _) (by positivity)
    · rw [factorial_succ (a+1)]
      push_cast
      exact le_of_eq (by ring)

theorem coeff_bound (u : ℕ → ℤ) (hu : ∀ i, |u i| ≤ (i:ℤ) + 1) (a k : ℕ) :
    |((∏ i ∈ range a, (X - C (u i))) - C 1).coeff k| ≤ ((a + 1)! : ℤ) + 1 := by
  rw [coeff_sub]
  exact (abs_sub _ _).trans (add_le_add (coeff_prod_bound u hu a k)
    (by rw [coeff_C]; split <;> norm_num))

theorem abs_det_le {N : ℕ} (A : Matrix (Fin N) (Fin N) ℤ) (B : ℤ)
    (h : ∀ i j, |A i j| ≤ B) : |A.det| ≤ (N ! : ℤ) * B^N := by
  rw [Matrix.det_apply']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin N), B^N := by
      refine sum_le_sum fun σ _ => ?_
      have hsign : |((Equiv.Perm.sign σ : ℤˣ) : ℤ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
      rw [abs_mul, Int.cast_id, hsign, one_mul, Finset.abs_prod]
      exact (prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => h (σ i) i)).trans_eq
        (by simp)
    _ = _ := by simp [Fintype.card_perm]

theorem det_bound {a b H : ℕ} (ha : a ≤ H) (hb : b ≤ H) :
    ((F a).resultant (G b) a b).natAbs ≤ (a+b)! * ((H+1)!+1)^(a+b) := by
  apply Int.ofNat_le.mp
  rw [Int.natCast_natAbs, Nat.cast_mul, Nat.cast_pow, Nat.cast_add ((H+1)!), Nat.cast_one]
  apply abs_det_le
  intro i j
  have hf : ∀ k, |(F a).coeff k| ≤ ((H+1)! : ℤ) + 1 := fun k =>
    (coeff_bound (fun i => (i:ℤ)) (by intro i; simp) a k).trans
      (by exact_mod_cast Nat.add_le_add_right (factorial_le (Nat.add_le_add_right ha 1)) 1)
  have hg : ∀ k, |(G b).coeff k| ≤ ((H+1)! : ℤ) + 1 := fun k =>
    (coeff_bound (fun i => -(i:ℤ)-1) (by intro i; rw [abs_of_nonpos (by omega)]; omega) b k).trans
      (by exact_mod_cast Nat.add_le_add_right (factorial_le (Nat.add_le_add_right hb 1)) 1)
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvester, of_apply, Fin.addCases_left]
    split
    · exact hg _
    · rw [abs_zero]; positivity
  | right j =>
    simp only [sylvester, of_apply, Fin.addCases_right]
    split
    · exact hf _
    · rw [abs_zero]; positivity

theorem det_pow_bound {a b H : ℕ} (hH : 2 ≤ H) (ha : a ≤ H) (hb : b ≤ H) :
    ((F a).resultant (G b) a b).natAbs ≤ H^(10*H^2) := by
  have h : 1 ≤ H := by omega
  have h1 : 2*H ≤ H^2 := by nlinarith
  have c1 : (a+b)! ≤ H^(4*H) := by
    refine (factorial_le_pow _).trans ?_
    calc
      _ ≤ (H^2)^(2*H) := by
        refine (Nat.pow_le_pow_left (show a+b ≤ H^2 by omega) (a+b)).trans ?_
        exact Nat.pow_le_pow_right (by positivity) (by omega)
      _ = _ := by rw [← pow_mul]; ring_nf
  have c2 : (H+1)!+1 ≤ H^(4*H) := by
    apply Nat.succ_le_of_lt
    calc
      _ ≤ (H+1)^(H+1) := factorial_le_pow _
      _ < (H^2)^(H+1) := Nat.pow_lt_pow_left (by omega) (by omega)
      _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right h (by omega)
  refine (det_bound ha hb).trans ((Nat.mul_le_mul c1 (Nat.pow_le_pow_left c2 (a+b))).trans ?_)
  rw [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right h (by nlinarith)

/-- Explicit fixed-gap aggregate bound, without any analytic estimates. -/
theorem sum_centers {a b H : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (haH : a ≤ H) (hbH : b ≤ H)
    (T : Finset ℕ) (hp : ∀ p ∈ T, p.Prime ∧ H ≤ p)
    (s : ℕ → Finset ℕ)
    (hs : ∀ p ∈ T, ∀ n ∈ s p, a ≤ n ∧ p ∣ (n-a)! + 1 ∧ p ∣ n ! + 1 ∧ p ∣ (n+b)! + 1) :
    ∑ p ∈ T, #(s p) ≤ 10*H^2 := by
  let d := (F a).resultant (G b) a b
  have hd : 0 < d.natAbs := Int.natAbs_pos.mpr (resultant_ne a b ha hb)
  have hdvd : (∏ p ∈ T, p ^ #(s p)) ∣ d.natAbs := by
    rw [← Int.natCast_dvd, Nat.cast_prod]
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro p hpt q hqt hne
      exact (Nat.coprime_pow_primes _ _ (hp _ hpt).1 (hp _ hqt).1 hne).isCoprime
    · intro p hpt
      have : Fact p.Prime := ⟨(hp p hpt).1⟩
      rw [Nat.cast_pow]
      exact centers_dvd ha _ (hs _ hpt)
  apply (Nat.pow_le_pow_iff_right (show 1 < H by omega)).mp
  rw [← prod_pow_eq_pow_sum]
  exact (prod_le_prod' (fun p hpt => Nat.pow_le_pow_left (hp p hpt).2 (#(s p)))).trans
    ((Nat.le_of_dvd hd hdvd).trans (det_pow_bound (by omega) haH hbH))

#print axioms sum_centers
end Gaps
