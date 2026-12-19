import Projection

/-!
# Pairwise coprime terms from finitely many surviving classes

For a prime q and positive d, use one distinct residue modulo q^d per term.
Keep only residues missed by all projected classes at depths less than d
and by all projections from a prescribed finite prime set Z at depth d.
The terms can be chosen as far along the sequence as desired.
-/
namespace Projection

/-- The forward direction of projection with extra control of the index. -/
lemma project_after {a : ℕ → ℕ} (ha : Lucas a) {m : ℕ} (hm : 0 < m)
    {q j : ℕ} (hq : q.Prime) (hj : j.Coprime q) (d s : ℕ) :
    ∃ n, s ≤ n ∧ n ≡ j [MOD q^d] ∧
      ∀ p : ℕ, p.Prime → p ∣ m → p ∣ a n → Hits a q p j := by
  obtain ⟨b,K,hK,hb,hmaster⟩ := split_rank q (rank m) (rank_spec hm).1
  have hbpos : 0 < b := by
    by_contra! h
    rw [show b = 0 by omega, Nat.coprime_zero_left] at hb
    exact hq.ne_one hb
  obtain ⟨x,h0,hjK⟩ := Nat.chineseRemainder (hb.pow_right (K+d)) 0 j
  let n := x + (b * q^(K+d)) * s
  have hbig : s ≤ n :=
    le_trans (Nat.le_mul_of_pos_left s (Nat.mul_pos hbpos (pow_pos hq.pos _)))
      (Nat.le_add_left _ _)
  have hx : n ≡ x [MOD b * q^(K+d)] := Nat.add_mul_mod_self_left _ _ _
  have hbn := Nat.modEq_zero_iff_dvd.mp ((hx.of_dvd (dvd_mul_right b _)).trans h0)
  have hnj := (hx.of_dvd (dvd_mul_left (q^(K+d)) b)).trans hjK
  have hnk := hnj.of_dvd (pow_dvd_pow q (Nat.le_add_right K d))
  have hunit : n.Coprime q := by
    rw [Nat.coprime_iff_gcd_eq_one, (hnk.of_dvd (dvd_pow_self q hK.ne')).gcd_eq]
    exact hj.gcd_eq_one
  refine ⟨n, hbig, hnj.of_dvd (pow_dvd_pow q (Nat.le_add_left d K)), fun p hp hpm hn => ?_⟩
  have hzp := (rank_spec hp.pos).1
  have hz := (rank_dvd hp.pos hm hpm).trans hmaster
  let r := n % rank p
  have hmod : r ≡ n [MOD rank p] := Nat.mod_modEq n (rank p)
  have hgc : Nat.gcd (rank p) r = Nat.gcd (rank p) n := by
    rw [Nat.gcd_comm, hmod.gcd_eq, Nat.gcd_comm]
  have he : reduced p r ∣ q ^ K := by
    unfold reduced
    rw [hgc]
    exact reduced_modulus_dvd hzp (hz.trans (Nat.mul_dvd_mul_right hbn _))
  exact ⟨r, Nat.mod_lt _ hzp, (same_residue_dvd ha hp hmod (Nat.mod_le _ _)).mpr hn,
    Nat.Coprime.of_dvd_left (by rw [hgc]; exact Nat.gcd_dvd_right _ _) hunit,
    ⟨K, he⟩, (hnk.symm.of_dvd he).trans
      (hmod.symm.of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)))⟩

/-- For a unit residue j, the two requirements concern shallow roots
at every prime and deeper roots at the finitely many primes in Z. -/
def Survives (a : ℕ → ℕ) (Z : Finset ℕ) (q d j : ℕ) : Prop :=
  j < q^d ∧ j.Coprime q ∧
    ∀ p : ℕ, p.Prime → ∀ r < rank p, p ∣ a r →
      (Nat.gcd (rank p) r).Coprime q → 1 < reduced p r →
      (reduced p r ∣ q^(d-1) → ¬ j ≡ r [MOD reduced p r]) ∧
      (p ∈ Z → (∃ k : ℕ, reduced p r ∣ q^k) → q^d ∣ reduced p r →
        ¬ j ≡ r [MOD q^d])

/-- A projected hit on a survivor forces every actual hit at that
prime to agree with the survivor modulo q^d. -/
theorem hit_rigidity {a : ℕ → ℕ} (ha : Lucas a) (h01 : (a 0).Coprime (a 1))
    {q d : ℕ} (hq : q.Prime) (hQ : Anchored a q)
    {Z : Finset ℕ} {j p : ℕ} (hj : Survives a Z q d j) (hp : p.Prime)
    (hit : Hits a q p j) :
    p ∉ Z ∧ ∀ n, p ∣ a n → j ≡ n [MOD q^d] := by
  have h0 := hits_nonanchor ha h01 hQ hp hit
  obtain ⟨r,hr,hpr,hcop,⟨k,he⟩,hcon⟩ := hit
  have hfree := hj.2.2 p hp r hr hpr hcop (nontrivial ha hp h0 hpr)
  obtain ⟨u,-,hu⟩ := (Nat.dvd_prime_pow hq).mp he
  have hlarge : q ^ d ∣ reduced p r := by
    rw [hu]
    apply pow_dvd_pow
    by_contra! h
    exact hfree.1 (hu.symm ▸ pow_dvd_pow q (by omega : u ≤ d-1)) hcon
  have hjr := hcon.of_dvd hlarge
  refine ⟨fun hz => hfree.2 hz ⟨k,he⟩ hlarge hjr, fun n hn => ?_⟩
  have hrn : r ≡ n [MOD rank p] := by
    rcases le_total r n with h | h
    · exact zeros_congruent ha h01 hp hpr hn h
    · exact (zeros_congruent ha h01 hp hn hpr h).symm
  exact hjr.trans (hrn.of_dvd (hlarge.trans
    (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))))

/-- Choose one term of index at least s per survivor. All chosen
terms avoid Z, and distinct labels give pairwise coprime terms. -/
theorem selection {a : ℕ → ℕ} (ha : Lucas a) (h01 : (a 0).Coprime (a 1))
    {q d s : ℕ} (hq : q.Prime) (hQ : Anchored a q)
    (hs : ∀ n, s ≤ n → 0 < a n) {Z : Finset ℕ} (hZ : ∀ p ∈ Z, Nat.Prime p)
    (S : Finset ℕ) (hS : ∀ j ∈ S, Survives a Z q d j) :
    ∃ f : ℕ → ℕ, (∀ j ∈ S, s ≤ f j ∧ f j ≡ j [MOD q^d] ∧ ∀ p ∈ Z, ¬ p ∣ a (f j)) ∧
      ∀ j ∈ S, ∀ i ∈ S, j ≠ i → (a (f j)).Coprime (a (f i)) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => s, by simp, by simp⟩
  | @insert j S hjS ih =>
    have hj := hS j (Finset.mem_insert_self _ _)
    have hSm (i) (hi : i ∈ S) := hS i (Finset.mem_insert_of_mem hi)
    obtain ⟨f,hf,hpair⟩ := ih hSm
    let m := (∏ p ∈ Z, p) * ∏ i ∈ S, a (f i)
    have hm : 0 < m := Nat.mul_pos (Finset.prod_pos fun p hp => (hZ p hp).pos)
      (Finset.prod_pos fun i hi => hs _ (hf i hi).1)
    obtain ⟨n,hn,hmod,hproj⟩ := project_after ha hm hq hj.2.1 d s
    have avoid (p : ℕ) (hp : p ∈ Z) : ¬ p ∣ a n := by
      intro hpn
      have hpm : p ∣ m := dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun t => t) hp) _
      exact (hit_rigidity ha h01 hq hQ hj (hZ p hp) (hproj p (hZ p hp) hpm hpn)).1 hp
    have fresh (i : ℕ) (hi : i ∈ S) : (a n).Coprime (a (f i)) := by
      apply Nat.coprime_of_dvd
      intro p hp hn' hi'
      have hpm : p ∣ m := dvd_mul_of_dvd_right
        (hi'.trans (Finset.dvd_prod_of_mem (fun t => a (f t)) hi)) _
      have he := (hit_rigidity ha h01 hq hQ hj hp (hproj p hp hpm hn')).2 _ hi'
      have hji := (he.trans (hf i hi).2.1).eq_of_lt_of_lt hj.1 (hSm i hi).1
      exact hjS (hji.symm ▸ hi)
    have hne (i) (hi : i ∈ S) : i ≠ j := fun h => hjS (h ▸ hi)
    refine ⟨Function.update f j n, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · rw [Function.update_self]
        exact ⟨hn,hmod,avoid⟩
      · rw [Function.update_of_ne (hne i hi)]
        exact hf i hi
    · intro t ht i hi hti
      rcases Finset.mem_insert.mp ht with rfl | ht
      · rcases Finset.mem_insert.mp hi with h | hi
        · exact (hti h.symm).elim
        · rw [Function.update_self, Function.update_of_ne (hne i hi)]
          exact fresh i hi
      · rw [Function.update_of_ne (hne t ht)]
        rcases Finset.mem_insert.mp hi with hieq | hi
        · rw [hieq, Function.update_self]
          exact (fresh t ht).symm
        · rw [Function.update_of_ne (hne i hi)]
          exact hpair t ht i hi hti

end Projection

#print axioms Projection.project_after
#print axioms Projection.hit_rigidity
#print axioms Projection.selection
