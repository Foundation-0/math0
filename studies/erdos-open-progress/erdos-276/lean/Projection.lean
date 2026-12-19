import Mathlib.Data.Nat.Fib.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Choose
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Finset.Prod

/-!
# Erdős 276. Projection of a hypothetical finite cover onto unit classes.

The step permutation, periodicity and existence of ranks below are adapted
from Erdos276.lean in this directory.
The remaining arguments take place in the naturals. The projection
theorem is a necessary condition on finite covers. The hypotheses of the
conditional existence result at the end are not established here.
-/
namespace Projection

def Lucas (a : ℕ → ℕ) : Prop := ∀ n, a (n + 2) = a (n + 1) + a n
/-- `(x, y) ↦ (y, x + y)`, a permutation of `(ZMod m)²`. -/
def step (m : ℕ) : Equiv.Perm (ZMod m × ZMod m) where
  toFun p := (p.2, p.1 + p.2)
  invFun p := (p.2 - p.1, p.1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

lemma step_pow_apply (m : ℕ) (a : ℕ → ℕ) (ha : Lucas a) (k : ℕ) :
    (step m ^ k) ((a 0 : ZMod m), (a 1 : ZMod m)) = ((a k : ZMod m), (a (k + 1) : ZMod m)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    have h2 : a (k + 1 + 1) = a (k + 1) + a k := ha k
    simp only [step, Equiv.coe_fn_mk, h2, Nat.cast_add]
    ext <;> simp [add_comm]

/-- For `m > 0`, `step m` has positive order `N` and every Lucas sequence satisfies
`a (N * t) ≡ a 0` and `a (N * t + 1) ≡ a 1` modulo `m`. -/
lemma periodic (m : ℕ) (hm : 0 < m) (a : ℕ → ℕ) (ha : Lucas a) :
    ∃ N > 0, ∀ t, ((a (N * t) : ZMod m) = a 0 ∧ (a (N * t + 1) : ZMod m) = a 1) := by
  have : NeZero m := ⟨hm.ne'⟩
  refine ⟨orderOf (step m), orderOf_pos _, fun t => ?_⟩
  have h := step_pow_apply m a ha (orderOf (step m) * t)
  rw [pow_mul, pow_orderOf_eq_one, one_pow, Equiv.Perm.one_apply] at h
  exact ⟨(Prod.ext_iff.mp h).1.symm, (Prod.ext_iff.mp h).2.symm⟩

/-- Every `m > 0` divides some `fib N` with `N > 0`. -/
lemma exists_fib_dvd (m : ℕ) (hm : 0 < m) : ∃ N > 0, m ∣ Nat.fib N := by
  have ha : Lucas (fun k => Nat.fib k) := fun n => by
    show Nat.fib (n + 2) = Nat.fib (n + 1) + Nat.fib n
    rw [Nat.fib_add_two]; ring
  obtain ⟨N, hN, hper⟩ := periodic m hm (fun k => Nat.fib k) ha
  refine ⟨N, hN, ?_⟩
  have h := (hper 1).1
  simp only [mul_one, Nat.fib_zero, Nat.cast_zero] at h
  exact (ZMod.natCast_eq_zero_iff _ _).mp h

/-- **Rank of apparition.** For `m > 0` there is `z > 0` with `m ∣ fib k ↔ z ∣ k`. -/
theorem fib_dvd_iff_rank (m : ℕ) (hm : 0 < m) : ∃ z > 0, ∀ k, m ∣ Nat.fib k ↔ z ∣ k := by
  classical
  have hex : ∃ N, 0 < N ∧ m ∣ Nat.fib N := by
    obtain ⟨N, hN, h⟩ := exists_fib_dvd m hm; exact ⟨N, hN, h⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, fun k => ⟨fun hk => ?_, fun hk => ?_⟩⟩
  · rcases Nat.eq_zero_or_pos k with h0 | hpos
    · simp [h0]
    · set z := Nat.find hex with hz
      have hzspec := Nat.find_spec hex
      have hg : m ∣ Nat.fib (Nat.gcd k z) := by
        rw [Nat.fib_gcd]; exact Nat.dvd_gcd hk hzspec.2
      have hgpos : 0 < Nat.gcd k z := Nat.gcd_pos_of_pos_left _ hpos
      have hle : z ≤ Nat.gcd k z := Nat.find_min' hex ⟨hgpos, hg⟩
      have hge : Nat.gcd k z ≤ z := Nat.le_of_dvd hzspec.1 (Nat.gcd_dvd_right k z)
      have heq : Nat.gcd k z = z := le_antisymm hge hle
      rw [← heq]; exact Nat.gcd_dvd_left k z
  · exact dvd_trans (Nat.find_spec hex).2 (Nat.fib_dvd _ _ hk)

/-- The rank on the positive naturals, extended by zero at zero. -/
noncomputable def rank (m : ℕ) : ℕ :=
  if h : 0 < m then Classical.choose (fib_dvd_iff_rank m h) else 0

theorem rank_spec {m : ℕ} (hm : 0 < m) :
    0 < rank m ∧ ∀ k, m ∣ Nat.fib k ↔ rank m ∣ k := by
  unfold rank
  rw [dif_pos hm]
  exact Classical.choose_spec (fib_dvd_iff_rank m hm)

theorem rank_dvd {p m : ℕ} (hp : 0 < p) (hm : 0 < m) (h : p ∣ m) :
    rank p ∣ rank m :=
  ((rank_spec hp).2 _).mp (h.trans (((rank_spec hm).2 _).mpr (dvd_refl _)))

section Shifts
variable {a : ℕ → ℕ} (ha : Lucas a) (h01 : (a 0).Coprime (a 1))
  {p : ℕ} (hp : p.Prime)
include ha

lemma addition (n k : ℕ) :
    a (n + k) + a n * Nat.fib k = a n * Nat.fib (k + 1) + a (n+1) * Nat.fib k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => simp
    | 1, _ => simp [Nat.fib_add_two, Nat.add_comm]
    | k + 2, ih =>
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      rw [← Nat.add_assoc, ha, Nat.add_assoc n k 1,
          show k + 2 + 1 = k + 1 + 2 by omega,
          Nat.fib_add_two (n := k + 1), Nat.fib_add_two (n := k)]
      rw [Nat.fib_add_two (n := k)] at h1
      linarith

include hp in
lemma same_residue_dvd {r n : ℕ} (heq : r ≡ n [MOD rank p]) (hle : r ≤ n) :
    p ∣ a r ↔ p ∣ a n := by
  have hk := ((rank_spec hp.pos).2 _).mpr ((Nat.modEq_iff_dvd' hle).mp heq)
  have hun : ¬ p ∣ Nat.fib (n - r + 1) := by
    intro hc
    exact hp.not_dvd_one (by
      simpa [(Nat.fib_coprime_fib_succ (n-r)).gcd_eq_one] using Nat.dvd_gcd hk hc)
  have h := addition ha r (n-r)
  rw [Nat.add_sub_of_le hle] at h
  rw [Nat.dvd_add_iff_left (m := a n) (dvd_mul_of_dvd_right hk (a r)), h,
      ← Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hk (a (r+1))), hp.dvd_mul]
  simp [hun]

include h01 in
lemma consecutive (n : ℕ) : (a n).Coprime (a (n+1)) := by
  induction n with
  | zero => exact h01
  | succ n ih =>
    rw [show n.succ + 1 = n + 2 by omega, ha, Nat.add_comm (a (n + 1)),
        Nat.coprime_add_self_right]
    exact ih.symm

include h01 hp in
lemma zeros_congruent {r n : ℕ} (hr : p ∣ a r) (hn : p ∣ a n) (hle : r ≤ n) :
    r ≡ n [MOD rank p] := by
  rw [Nat.modEq_iff_dvd' hle, ← (rank_spec hp.pos).2]
  have h := addition ha r (n-r)
  rw [Nat.add_sub_of_le hle] at h
  have hsum := dvd_add hn (dvd_mul_of_dvd_left hr (Nat.fib (n-r)))
  rw [h, ← Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hr _), hp.dvd_mul] at hsum
  exact hsum.resolve_left (fun h' => hp.not_dvd_one (by
    simpa [(consecutive ha h01 r).gcd_eq_one] using Nat.dvd_gcd hr h'))

include h01 hp in
theorem one_root {r s : ℕ} (hr : r < rank p) (hs : s < rank p)
    (hr' : p ∣ a r) (hs' : p ∣ a s) : r = s := by
  rcases le_total r s with h | h
  · exact (zeros_congruent ha h01 hp hr' hs' h).eq_of_lt_of_lt hr hs
  · exact ((zeros_congruent ha h01 hp hs' hr' h).eq_of_lt_of_lt hs hr).symm
end Shifts

/-- Remove from d all factors supported on Q. The bound K need not be minimal. -/
lemma split_rank (Q d : ℕ) (hd : 0 < d) :
    ∃ b K : ℕ, 0 < K ∧ b.Coprime Q ∧ d ∣ b * Q ^ K := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    by_cases h : d.Coprime Q
    · exact ⟨d, 1, Nat.zero_lt_one, h, dvd_mul_right _ _⟩
    obtain ⟨p,hp,hpd,hpQ⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    obtain ⟨b,K,hK,hb,hdv⟩ := ih (d/p) (Nat.div_lt_self hd hp.one_lt)
      (Nat.div_pos (Nat.le_of_dvd hd hpd) hp.pos)
    refine ⟨b, K+1, by omega, hb, ?_⟩
    have hmul := Nat.mul_dvd_mul hdv hpQ
    rwa [pow_succ, ← Nat.mul_assoc, ← Nat.div_mul_cancel hpd]

lemma reduced_modulus_dvd {z n t : ℕ} (hz : 0 < z) (h : z ∣ n * t) :
    z / Nat.gcd z n ∣ t := by
  have hg := Nat.gcd_pos_of_pos_left n hz
  apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
  apply Nat.dvd_of_mul_dvd_mul_left hg
  rw [← Nat.mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  exact h

/-- The part of the rank visible in the Q-coordinates. -/
noncomputable def reduced (p r : ℕ) := rank p / Nat.gcd (rank p) r

/-- The projection of the root r modulo the rank of p hits j. -/
def Hits (a : ℕ → ℕ) (Q p j : ℕ) : Prop :=
  ∃ r, r < rank p ∧ p ∣ a r ∧ (Nat.gcd (rank p) r).Coprime Q ∧
    (∃ k : ℕ, reduced p r ∣ Q ^ k) ∧ j ≡ r [MOD reduced p r]

theorem projection {a : ℕ → ℕ} (ha : Lucas a) {m : ℕ} (hm : 0 < m)
    {Q j : ℕ} (hj : j.Coprime Q) :
    ∃ n, n.Coprime Q ∧ ∀ p : ℕ, p.Prime → p ∣ m → (p ∣ a n ↔ Hits a Q p j) := by
  obtain ⟨b,K,hK,hb,hmaster⟩ := split_rank Q (rank m) (rank_spec hm).1
  obtain ⟨n,h0,hjK⟩ := Nat.chineseRemainder (hb.pow_right K) 0 j
  have hbn : b ∣ n := Nat.modEq_zero_iff_dvd.mp h0
  have hunit : n.Coprime Q := by
    rw [Nat.coprime_iff_gcd_eq_one, (hjK.of_dvd (dvd_pow_self Q hK.ne')).gcd_eq]
    exact hj.gcd_eq_one
  refine ⟨n, hunit, fun p hp hpm => ?_⟩
  have hzp := (rank_spec hp.pos).1
  have hz := (rank_dvd hp.pos hm hpm).trans hmaster
  constructor
  · intro hn
    let r := n % rank p
    have hmod : r ≡ n [MOD rank p] := Nat.mod_modEq n (rank p)
    have hgc : Nat.gcd (rank p) r = Nat.gcd (rank p) n := by
      rw [Nat.gcd_comm, hmod.gcd_eq, Nat.gcd_comm]
    have he : reduced p r ∣ Q ^ K := by
      unfold reduced
      rw [hgc]
      exact reduced_modulus_dvd hzp (hz.trans (Nat.mul_dvd_mul_right hbn _))
    exact ⟨r, Nat.mod_lt _ hzp, (same_residue_dvd ha hp hmod (Nat.mod_le _ _)).mpr hn,
      Nat.Coprime.of_dvd_left (by rw [hgc]; exact Nat.gcd_dvd_right _ _) hunit,
      ⟨K, he⟩, (hjK.symm.of_dvd he).trans
        (hmod.symm.of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)))⟩
  · rintro ⟨r,hr,hpr,hcop,⟨k,he⟩,hjmod⟩
    have hgb := (hcop.pow_right K).dvd_of_dvd_mul_right ((Nat.gcd_dvd_left _ _).trans hz)
    have hdb : (reduced p r).Coprime b :=
      Nat.Coprime.of_dvd_left he (hb.pow_right k).symm
    have hdK := hdb.dvd_of_dvd_mul_left
      ((Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)).trans hz)
    have hdn := (hjK.of_dvd hdK).trans hjmod
    have hgn : n ≡ r [MOD Nat.gcd (rank p) r] :=
      (Nat.modEq_zero_iff_dvd.mpr (hgb.trans hbn)).trans
        (Nat.modEq_zero_iff_dvd.mpr (Nat.gcd_dvd_right _ _)).symm
    have hnr : n ≡ r [MOD rank p] := by
      have hdg := Nat.Coprime.of_dvd_left he (hcop.pow_right k).symm
      have hl := Nat.mod_lcm hdn hgn
      rw [hdg.lcm_eq_mul] at hl
      unfold reduced at hl
      rwa [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)] at hl
    rcases le_total r n with h | h
    · exact (same_residue_dvd ha hp hnr.symm h).mp hpr
    · exact (same_residue_dvd ha hp hnr h).mpr hpr

/-- Every prime dividing the initial term can be removed on the projected slice. -/
def Anchored (a : ℕ → ℕ) (Q : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ a 0 → ¬ (rank p).Coprime Q

lemma hits_nonanchor {a : ℕ → ℕ} (ha : Lucas a) (h01 : (a 0).Coprime (a 1))
    {Q p j : ℕ} (hQ : Anchored a Q) (hp : p.Prime) (hit : Hits a Q p j) :
    ¬ p ∣ a 0 := by
  obtain ⟨r,hr,hpr,hcop,-⟩ := hit
  intro h
  have hz := one_root ha h01 hp hr (rank_spec hp.pos).1 hpr h
  rw [hz, Nat.gcd_zero_right] at hcop
  exact hQ p hp h hcop

/-- A projected nonanchor class has nontrivial denominator. -/
lemma nontrivial {a : ℕ → ℕ} (ha : Lucas a) {p r : ℕ} (hp : p.Prime)
    (hn : ¬ p ∣ a 0) (hpr : p ∣ a r) : 1 < reduced p r := by
  have hk := Nat.gcd_dvd_left (rank p) r
  have hz := (rank_spec hp.pos).1
  have hpos : 0 < reduced p r :=
    Nat.div_pos (Nat.le_of_dvd hz hk) (Nat.gcd_pos_of_pos_left _ hz)
  by_contra! h
  have he : Nat.gcd (rank p) r = rank p :=
    Nat.eq_of_dvd_of_div_eq_one hk (show reduced p r = 1 by omega)
  have hd := Nat.gcd_dvd_right (rank p) r
  rw [he] at hd
  exact hn ((same_residue_dvd ha hp (Nat.modEq_zero_iff_dvd.mpr hd).symm
    (Nat.zero_le r)).mpr hpr)

/-- A hypothetical cover must cover every unit class by projected nonanchor roots. -/
theorem necessary {a : ℕ → ℕ} (ha : Lucas a) (h01 : (a 0).Coprime (a 1))
    {Q m : ℕ} (hQ : Anchored a Q) (hm : 0 < m)
    (hcover : ∀ n, ¬ m.Coprime (a n)) (j : ℕ) (hj : j.Coprime Q) :
    ∃ p ∈ m.primeFactors, (¬ p ∣ a 0) ∧ Hits a Q p j := by
  obtain ⟨n, -, hn⟩ := projection ha hm hj
  obtain ⟨p, hp, hpm, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp (hcover n)
  have hit := (hn p hp hpm).mp hpn
  exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpm, hm.ne'⟩, hits_nonanchor ha h01 hQ hp hit, hit⟩

/-- The target statement, with explicit coprimality of the seed pair. -/
def Goal276 : Prop :=
  ∃ a : ℕ → ℕ, Lucas a ∧ (a 0).Coprime (a 1) ∧ (∀ n, 1 < a n ∧ ¬ (a n).Prime) ∧
    ∀ m > 1, ∃ n, m.Coprime (a n)

/-- Avoidance in the projected problem suffices for the original fixed-seed problem. -/
theorem yes_of_avoidance {a : ℕ → ℕ} (ha : Lucas a) (h01 : (a 0).Coprime (a 1))
    (hcomp : ∀ n, 1 < a n ∧ ¬ (a n).Prime) {Q : ℕ} (hQ : Anchored a Q)
    (havoids : ∀ S : Finset ℕ, ∃ j, j.Coprime Q ∧
      ∀ p ∈ S, p.Prime → (¬ p ∣ a 0) → ¬ Hits a Q p j) : Goal276 := by
  refine ⟨a,ha,h01,hcomp,fun m hm => ?_⟩
  by_contra! h
  obtain ⟨j,hj,hj'⟩ := havoids m.primeFactors
  obtain ⟨p,hp,h0,hh⟩ := necessary ha h01 hQ (by omega : 0 < m) h j hj
  exact hj' p hp (Nat.mem_primeFactors.mp hp).1 h0 hh

/-- A prime at the initial index with rank a multiple of q gives Anchored. -/
lemma anchored_prime {a : ℕ → ℕ} {q : ℕ} (hq : q.Prime)
    (ht : (a 0).Prime) (hr : q ∣ rank (a 0)) : Anchored a q := by
  intro p hp h
  rw [(Nat.prime_dvd_prime_iff_eq hp ht).mp h]
  exact fun hc => (hq.coprime_iff_not_dvd.mp hc.symm) hr

lemma cover_of_tail {a : ℕ → ℕ} (ha : Lucas a) {m s : ℕ} (hm : 0 < m)
    (ht : ∀ n, s ≤ n → ¬ m.Coprime (a n)) : ∀ n, ¬ m.Coprime (a n) := by
  intro n hn
  have hx : Lucas (fun k => a (n + k)) := by
    intro k
    simpa only [← Nat.add_assoc] using ha (n+k)
  obtain ⟨N,hN,hper⟩ := periodic m hm _ hx
  have h0 : (a (n + N * s) : ZMod m) = a n := (hper s).1
  have heq := (ZMod.natCast_eq_natCast_iff _ _ _).mp h0
  apply ht (n + N*s) (le_trans (Nat.le_mul_of_pos_left s hN) (Nat.le_add_left _ _))
  apply Nat.Coprime.symm
  rw [Nat.coprime_iff_gcd_eq_one, heq.gcd_eq]
  exact hn.symm.gcd_eq_one

lemma necessary_finset {a : ℕ → ℕ} (ha : Lucas a) (h01 : (a 0).Coprime (a 1))
    {Q s : ℕ} (hQ : Anchored a Q) {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    (hc : ∀ n, s ≤ n → ∃ p ∈ P, p ∣ a n) (j : ℕ) (hj : j.Coprime Q) :
    ∃ p ∈ P, (¬ p ∣ a 0) ∧ Hits a Q p j := by
  let m := ∏ p ∈ P, p
  have hm : 0 < m := Finset.prod_pos (fun p hp => (hP p hp).pos)
  have ht : ∀ n, s ≤ n → ¬ m.Coprime (a n) := by
    intro n hn
    obtain ⟨p,hp,hpn⟩ := hc n hn
    exact Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p,hP p hp,Finset.dvd_prod_of_mem (fun p => p) hp,hpn⟩
  have h := necessary ha h01 hQ hm (cover_of_tail ha hm ht) j hj
  rwa [show m.primeFactors = P from Nat.primeFactors_prod hP] at h

/-- Surviving unit classes at level d. The test concerns only nontrivial
projected denominators dividing q^d. -/
def Free (a : ℕ → ℕ) (P : Finset ℕ) (q d t : ℕ) : Prop :=
  t < q ^ d ∧ t.Coprime q ∧
  ∀ p ∈ P, ∀ r < rank p, p ∣ a r → (Nat.gcd (rank p) r).Coprime q →
    1 < reduced p r → reduced p r ∣ q ^ d → ¬ t ≡ r [MOD reduced p r]

/-- A surviving class t at level d forces one prime of rank divisible by q^(d+1)
for each lift. The prime's reduced denominator is itself divisible by q^(d+1). -/
lemma lift_hit {a : ℕ → ℕ} (ha : Lucas a) (h01 : (a 0).Coprime (a 1))
    {q d s : ℕ} (hq : q.Prime) (hd : 0 < d) (hQ : Anchored a q)
    {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    (hc : ∀ n, s ≤ n → ∃ p ∈ P, p ∣ a n)
    {t : ℕ} (ht : Free a P q d t) (i : ℕ) :
    ∃ p ∈ P, q ^ (d+1) ∣ rank p ∧
      ∃ r < rank p, p ∣ a r ∧ t + q ^ d * i ≡ r [MOD q ^ (d+1)] := by
  have hmod : t + q ^ d * i ≡ t [MOD q ^ d] := Nat.add_mul_mod_self_left _ _ _
  have hunit : (t + q ^ d * i).Coprime q := by
    rw [Nat.coprime_iff_gcd_eq_one, (hmod.of_dvd (dvd_pow_self _ hd.ne')).gcd_eq]
    exact ht.2.1.gcd_eq_one
  obtain ⟨p,hp,hn,r,hr,hpr,hcop,⟨k,he⟩,hcon⟩ :=
    necessary_finset ha h01 hQ hP hc _ hunit
  have hne : ¬ reduced p r ∣ q ^ d := fun hv =>
    ht.2.2 p hp r hr hpr hcop (nontrivial ha (hP p hp) hn hpr) hv
      ((hmod.symm.of_dvd hv).trans hcon)
  obtain ⟨u,-,hu⟩ := (Nat.dvd_prime_pow hq).mp he
  have hlarge : q ^ (d+1) ∣ reduced p r := by
    rw [hu]
    apply pow_dvd_pow
    by_contra! h
    exact hne (hu.symm ▸ pow_dvd_pow q (by omega : u ≤ d))
  exact ⟨p,hp,hlarge.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)),r,hr,hpr,
    hcon.of_dvd hlarge⟩

theorem lift_count {a : ℕ → ℕ} (ha : Lucas a) (h01 : (a 0).Coprime (a 1))
    {q d s : ℕ} (hq : q.Prime) (hd : 0 < d) (hQ : Anchored a q)
    {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    (hc : ∀ n, s ≤ n → ∃ p ∈ P, p ∣ a n)
    (T : Finset ℕ) (hT : ∀ t ∈ T, Free a P q d t) :
    T.card * q ≤ (P.filter fun p => q ^ (d+1) ∣ rank p).card := by
  let S := T ×ˢ Finset.range q
  let R := P.filter fun p => q ^ (d+1) ∣ rank p
  let value (x : ↥S) := x.val.1 + q ^ d * x.val.2
  have limit (x : ↥S) : value x < q ^ (d+1) := by
    obtain ⟨ht,hi⟩ := Finset.mem_product.mp x.property
    have hx := (hT _ ht).1
    have hmul := Nat.mul_le_mul_left (q^d) (Nat.succ_le_of_lt (Finset.mem_range.mp hi))
    rw [Nat.mul_succ] at hmul
    rw [pow_succ]
    unfold value
    omega
  have existence (x : ↥S) : ∃ p : ↥R, ∃ r < rank p.val,
      p.val ∣ a r ∧ value x ≡ r [MOD q ^ (d+1)] := by
    obtain ⟨p,hp,hbig,hrest⟩ := lift_hit ha h01 hq hd hQ hP hc
      (hT _ (Finset.mem_product.mp x.property).1) x.val.2
    exact ⟨⟨p,Finset.mem_filter.mpr ⟨hp,hbig⟩⟩,hrest⟩
  choose f hf using existence
  have inj : Function.Injective f := by
    intro x y hxy
    have hfx := hf x
    rw [hxy] at hfx
    obtain ⟨r,hr,hpr,hxr⟩ := hfx
    obtain ⟨w,hw,hpw,hyw⟩ := hf y
    have hp := hP _ (Finset.mem_filter.mp (f y).property).1
    rw [one_root ha h01 hp hr hw hpr hpw] at hxr
    have heq := (hxr.trans hyw.symm).eq_of_lt_of_lt (limit x) (limit y)
    have heq1 := congrArg (fun z => z % (q^d)) heq
    simp only [value, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (hT _ (Finset.mem_product.mp x.property).1).1,
      Nat.mod_eq_of_lt (hT _ (Finset.mem_product.mp y.property).1).1] at heq1
    unfold value at heq
    rw [heq1] at heq
    exact Subtype.ext (Prod.ext heq1
      (Nat.mul_left_cancel (pow_pos hq.pos d) (Nat.add_left_cancel heq)))
  have hcard := Finset.card_le_card_of_injective inj
  simpa only [S,R,Finset.card_product,Finset.card_range] using hcard

/-- B need only contain the primes that could hit at the first level.
A bound on its cardinality yields a lower bound on the number of distinct
primes in the cover with rank divisible by q². -/
theorem square_count {a : ℕ → ℕ} (ha : Lucas a) (h01 : (a 0).Coprime (a 1))
    {q s : ℕ} (hq : q.Prime) (hQ : Anchored a q)
    {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    (hc : ∀ n, s ≤ n → ∃ p ∈ P, p ∣ a n)
    (B : Finset ℕ) (hB : ∀ p ∈ P, ∀ r < rank p, p ∣ a r →
      (Nat.gcd (rank p) r).Coprime q → reduced p r = q → p ∈ B) :
    (q - 1 - B.card) * q ≤ (P.filter fun p => q ^ 2 ∣ rank p).card := by
  classical
  let T := (Finset.Ico 1 q).filter (Free a P q 1)
  let U := (Finset.Ico 1 q).filter (fun t => ¬ Free a P q 1 t)
  have hT (t : ℕ) (ht : t ∈ T) : Free a P q 1 t := (Finset.mem_filter.mp ht).2
  have hU (t : ↥U) : 1 ≤ t.val ∧ t.val < q :=
    Finset.mem_Ico.mp (Finset.mem_filter.mp t.property).1
  have hex (t : ↥U) : ∃ p : ↥B, p.val ∈ P ∧ ∃ r < rank p.val,
      p.val ∣ a r ∧ t.val ≡ r [MOD q] := by
    by_contra h
    obtain ⟨ht,ht'⟩ := hU t
    apply (Finset.mem_filter.mp t.property).2
    refine ⟨by simpa using ht', (hq.coprime_iff_not_dvd.mpr
      (fun hv => ht'.not_ge (Nat.le_of_dvd ht hv))).symm, ?_⟩
    intro p hp r hr hpr hcop hgt hv hmod
    rw [pow_one] at hv
    have heq := (hq.eq_one_or_self_of_dvd _ hv).resolve_left hgt.ne'
    rw [heq] at hmod
    exact h ⟨⟨p,hB p hp r hr hpr hcop heq⟩,hp,r,hr,hpr,hmod⟩
  choose f hf using hex
  have inj : Function.Injective f := by
    intro x y hxy
    have hh := hf x
    rw [hxy] at hh
    obtain ⟨hp,r,hr,hpr,hxr⟩ := hh
    obtain ⟨-,w,hw,hpw,hyw⟩ := hf y
    rw [one_root ha h01 (hP _ hp) hr hw hpr hpw] at hxr
    exact Subtype.ext ((hxr.trans hyw.symm).eq_of_lt_of_lt (hU x).2 (hU y).2)
  have hcard : U.card ≤ B.card := Finset.card_le_card_of_injective inj
  have hsum : T.card + U.card = q - 1 := by
    rw [← Nat.card_Ico]
    exact Finset.card_filter_add_card_filter_not _
  apply le_trans (Nat.mul_le_mul_right q (show q - 1 - B.card ≤ T.card by omega))
  exact lift_count ha h01 hq Nat.zero_lt_one hQ hP hc T hT

end Projection

#print axioms Projection.rank_spec
#print axioms Projection.one_root
#print axioms Projection.projection
#print axioms Projection.necessary
#print axioms Projection.yes_of_avoidance
#print axioms Projection.anchored_prime
#print axioms Projection.cover_of_tail
#print axioms Projection.necessary_finset
#print axioms Projection.lift_count
#print axioms Projection.square_count
