import FiniteGroupsSylow.Cauchy

/-!
# Sylow's theorems

The main step is `exists_larger`: a subgroup of order `p ^ k` with `p ^ (k + 1)` dividing `|G|` lies
in a subgroup of order `p ^ (k + 1)`. Starting from the trivial subgroup this gives existence, and
starting from any `p`-subgroup it gives containment. Conjugacy and counting come from the
fixed-point congruence. No theorem here has a bound on the size of the group.
-/

namespace FiniteGroupsSylow

universe u v

open Subgroup

variable {G : Type u} [Group G]

/-- A finite group has finitely many subgroups. -/
noncomputable instance [Fintype G] : Fintype (Subgroup G) :=
  .ofInjective Subgroup.mem fun _ _ h => Subgroup.ext fun x => iff_of_eq (congrFun h x)

/-- A group acts on its subgroups by conjugation. -/
def subgroupAction (G : Type u) [Group G] : GroupAction G (Subgroup G) where
  smul g H := H.conj g
  one_smul H := Subgroup.ext fun x => by simp [conj]
  mul_smul a b H := Subgroup.ext fun x => by simp [conj, mul_assoc]

theorem conj_eq_self {g : G} {H : Subgroup G} : H.conj g = H ↔ H.normalizer.mem g := by
  constructor
  · intro h x
    have h1 : (H.conj g).mem (g * x * g⁻¹) ↔ H.mem x := by simp [conj, mul_assoc]
    rw [h] at h1; exact h1.symm
  · intro h
    refine Subgroup.ext fun x => ?_
    show H.mem (g⁻¹ * x * g) ↔ _
    rw [h]; simp [mul_assoc]

theorem normal_iff_conj {H : Subgroup G} : H.Normal ↔ ∀ g, H.conj g = H := by
  constructor
  · intro h g
    refine conj_eq_self.2 fun x => ⟨fun hx => h.conj_mem x hx g, fun hx => ?_⟩
    have := h.conj_mem' hx g
    simpa [mul_assoc] using this
  · intro h
    exact ⟨fun a ha g => (conj_eq_self.1 (h g) a).1 ha⟩

section Finite

variable [Fintype G]

/-- For finite `H` one inclusion already puts `g` into the normalizer. -/
theorem mem_normalizer_of_le {H : Subgroup G} {g : G} (h : ∀ x, H.mem x → H.mem (g⁻¹ * x * g)) :
    H.normalizer.mem g := by
  refine conj_eq_self.1 (eq_of_order_le (H := H) (K := H.conj g) h ?_).symm
  rw [order_conj]; exact Nat.le_refl _

omit [Fintype G] in
/-- The subgroup `K` fixes the coset `g H` exactly when `g⁻¹ K g ≤ H`. -/
theorem fixed_coset {H K : Subgroup G} {g : G} :
    ((cosetAction H).comp K.incl).Fixed (H.cos g) ↔ ∀ x, K.mem x → H.mem (g⁻¹ * x * g) := by
  constructor
  · intro h x hx
    have h1 := cos_eq.1 (Eq.symm (h ⟨x, hx⟩ : H.cos (x * g) = H.cos g))
    rwa [← mul_assoc] at h1
  · intro h x
    exact (cos_eq.2 (by rw [← mul_assoc]; exact h x.1 x.2) : H.cos g = H.cos (x.1 * g)).symm

/-- `[N(H) : H] ≡ [G : H] mod p` for a subgroup `H` of order `p ^ k`. In the form used here the
normalizer has `|H| * m` elements with `m ≡ [G : H]`. -/
theorem order_normalizer_mod {p k : Nat} (hp : IsPrime p) {H : Subgroup G} (h : H.order = p ^ k) :
    ∃ m, H.normalizer.order = H.order * m ∧ H.index % p = m % p := by
  refine ⟨_, ?_, ((cosetAction H).comp H.incl).card_fixed_mod hp (H.size_eq_order.trans h)⟩
  rw [← H.card_union_cosets]
  refine card_congr fun g => ?_
  rw [fixed_coset]
  refine ⟨fun hg x hx => ?_, mem_normalizer_of_le⟩
  have := (H.normalizer.inv_mem hg x).1 hx
  rwa [inv_inv] at this

/-- **The step to a larger `p`-subgroup.** A subgroup of order `p ^ k` with `p ^ (k + 1)` dividing
`|G|` is a normal subgroup of a subgroup of order `p ^ (k + 1)`. -/
theorem exists_larger {p k : Nat} (hp : IsPrime p) {H : Subgroup G} (h : H.order = p ^ k)
    (hd : p ^ (k + 1) ∣ size G) :
    ∃ K : Subgroup G, H ≤ K ∧ K ≤ H.normalizer ∧ K.order = p ^ (k + 1) := by
  obtain ⟨m, hm, hmod⟩ := order_normalizer_mod hp h
  have h1 : p ∣ H.index := by
    rw [← H.lagrange, h, Nat.pow_succ] at hd
    exact Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos hp.pos) hd
  have h2 : p ∣ m := Nat.dvd_of_mod_eq_zero (by rw [← hmod, Nat.mod_eq_zero_of_dvd h1])
  let N := H.normalizer
  let H' : Subgroup {x // N.mem x} := H.comap N.incl
  haveI hn : H'.Normal := ⟨fun a ha g => (g.2 a.1).1 ha⟩
  have ho : H'.order = H.order := card_eq_of_bij Subtype.val (fun _ hx => hx)
    (fun _ _ _ _ => Subtype.ext) fun y hy => ⟨⟨y, H.le_normalizer y hy⟩, hy, rfl⟩
  have h3 : size H'.Cosets = m := by
    have h4 := H'.lagrange
    rw [ho, size_eq_order, show N.order = _ from hm] at h4
    exact Nat.eq_of_mul_eq_mul_left H.order_pos h4
  obtain ⟨q, hq⟩ := cauchy (G := H'.Cosets) hp (h3 ▸ h2)
  refine ⟨((powers q).comap H'.proj).map N.incl, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨⟨x, H.le_normalizer x hx⟩, H'.le_comap_proj _ _ hx, rfl⟩
  · rintro _ ⟨x, _, rfl⟩; exact x.2
  · rw [order_map_of_inj fun _ _ => Subtype.ext, order_comap H'.proj_surj, ker_proj, ho, h,
      order_powers, hq, Nat.pow_succ]

/-- Every subgroup of order `p ^ k` lies in one of order `p ^ a`, for each `a ≥ k` with
`p ^ a ∣ |G|`. -/
theorem exists_subgroup_above {p k a : Nat} (hp : IsPrime p) {H : Subgroup G} (h : H.order = p ^ k)
    (hka : k ≤ a) (hd : p ^ a ∣ size G) : ∃ K : Subgroup G, H ≤ K ∧ K.order = p ^ a := by
  induction a with
  | zero =>
    obtain rfl : k = 0 := by omega
    exact ⟨H, fun _ hx => hx, h⟩
  | succ a ih =>
    rcases Nat.lt_or_eq_of_le hka with hlt | rfl
    · obtain ⟨K, h1, h2⟩ := ih (by omega) (Nat.dvd_trans ⟨p, Nat.pow_succ ..⟩ hd)
      obtain ⟨L, h3, _, h4⟩ := exists_larger hp h2 hd
      exact ⟨L, fun x hx => h3 x (h1 x hx), h4⟩
    · exact ⟨H, fun _ hx => hx, h⟩

/-- **Sylow I.** When `p ^ a` divides `|G|`, there is a subgroup of order `p ^ a`. -/
theorem sylow_one {p a : Nat} (hp : IsPrime p) (h : p ^ a ∣ size G) :
    ∃ H : Subgroup G, H.order = p ^ a := by
  obtain ⟨K, _, hK⟩ := exists_subgroup_above (H := bot G) (k := 0) hp order_bot (Nat.zero_le a) h
  exact ⟨K, hK⟩

/-- A Sylow `p`-subgroup: its order is the full power of `p` in `|G|`. -/
def IsSylow (p : Nat) (P : Subgroup G) : Prop := ∃ v m, size G = p ^ v * m ∧ ¬ p ∣ m ∧ P.order = p ^ v

theorem isSylow_iff_index {p : Nat} (hp : IsPrime p) {P : Subgroup G} :
    IsSylow p P ↔ (∃ k, P.order = p ^ k) ∧ ¬ p ∣ P.index := by
  constructor
  · rintro ⟨v, m, h1, h2, h3⟩
    refine ⟨⟨v, h3⟩, ?_⟩
    have := P.lagrange
    rw [h1, h3] at this
    rwa [Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.pos) this]
  · rintro ⟨⟨k, h1⟩, h2⟩
    exact ⟨k, P.index, by rw [← h1, P.lagrange], h2, h1⟩

theorem IsSylow.order_eq {p v m : Nat} (hp : IsPrime p) {P : Subgroup G} (h : IsSylow p P)
    (hG : size G = p ^ v * m) (hm : ¬ p ∣ m) : P.order = p ^ v := by
  obtain ⟨w, k, h1, h2, h3⟩ := h
  rw [h3, (hp.split_unique (h1.symm.trans hG) h2 hm).1]

/-- Sylow subgroups exist for every prime, also for primes that do not divide `|G|`. -/
theorem exists_sylow {p : Nat} (hp : IsPrime p) (G : Type u) [Group G] [Fintype G] :
    ∃ P : Subgroup G, IsSylow p P := by
  obtain ⟨v, m, h1, h2⟩ := hp.exists_split (size_pos (1 : G))
  obtain ⟨P, hP⟩ := sylow_one (G := G) hp ⟨m, h1⟩
  exact ⟨P, v, m, h1, h2, hP⟩

/-- **Sylow II, containment.** Every `p`-subgroup lies in a Sylow `p`-subgroup. -/
theorem sylow_two_containment {p k : Nat} (hp : IsPrime p) {H : Subgroup G} (h : H.order = p ^ k) :
    ∃ P : Subgroup G, H ≤ P ∧ IsSylow p P := by
  obtain ⟨v, m, h1, h2⟩ := hp.exists_split (size_pos (1 : G))
  have hd : p ^ k ∣ p ^ v := by
    have : p ^ k ∣ p ^ v * m := by rw [← h1, ← h]; exact H.order_dvd
    exact (hp.pow_coprime h2).dvd_of_dvd_mul_right this
  obtain ⟨j, hj, e⟩ := hp.dvd_pow hd
  obtain ⟨K, h3, h4⟩ := exists_subgroup_above hp (h.trans e) hj ⟨m, h1⟩
  exact ⟨K, h3, v, m, h1, h2, h4⟩

/-- A `p`-subgroup lies in a conjugate of any given Sylow `p`-subgroup. -/
theorem le_conj_of_sylow {p k : Nat} (hp : IsPrime p) {H P : Subgroup G} (h : H.order = p ^ k)
    (hP : IsSylow p P) : ∃ g, H ≤ P.conj g := by
  have h1 := ((cosetAction P).comp H.incl).card_fixed_mod hp (H.size_eq_order.trans h)
  have h2 : 0 < card ((cosetAction P).comp H.incl).Fixed := by
    refine Nat.pos_of_ne_zero fun h0 => ((isSylow_iff_index hp).1 hP).2 ?_
    rw [h0, Nat.zero_mod] at h1
    exact Nat.dvd_of_mod_eq_zero h1
  obtain ⟨c, hc⟩ := card_pos.1 h2
  obtain ⟨g, rfl⟩ := P.cos_surj c
  exact ⟨g, fixed_coset.1 hc⟩

/-- **Sylow II, conjugacy.** Any two Sylow `p`-subgroups are conjugate. -/
theorem sylow_two_conjugate {p : Nat} (hp : IsPrime p) {P Q : Subgroup G} (hP : IsSylow p P)
    (hQ : IsSylow p Q) : ∃ g, Q = P.conj g := by
  obtain ⟨v, m, h1, h2, h3⟩ := hQ
  obtain ⟨g, hg⟩ := le_conj_of_sylow hp h3 hP
  refine ⟨g, eq_of_order_le hg ?_⟩
  rw [order_conj, hP.order_eq hp h1 h2, h3]; exact Nat.le_refl _

theorem IsSylow.conj {p : Nat} {P : Subgroup G} (h : IsSylow p P) (g : G) : IsSylow p (P.conj g) := by
  obtain ⟨v, m, h1, h2, h3⟩ := h
  exact ⟨v, m, h1, h2, by rw [order_conj, h3]⟩

/-- The number of Sylow `p`-subgroups. -/
noncomputable def sylowCount (p : Nat) (G : Type u) [Group G] [Fintype G] : Nat :=
  card fun P : Subgroup G => IsSylow p P

theorem sylowCount_pos {p : Nat} (hp : IsPrime p) : 0 < sylowCount p G := card_pos.2 (exists_sylow hp G)

/-- The Sylow subgroups form one orbit, so `n_p * |N(P)| = |G|`. -/
theorem sylowCount_mul_normalizer {p : Nat} (hp : IsPrime p) {P : Subgroup G} (hP : IsSylow p P) :
    sylowCount p G * P.normalizer.order = size G := by
  rw [← (subgroupAction G).orbit_stabilizer P]
  congr 1
  · refine card_congr fun Q => ⟨fun hQ => ?_, by rintro ⟨g, rfl⟩; exact hP.conj g⟩
    obtain ⟨g, rfl⟩ := sylow_two_conjugate hp hP hQ
    exact ⟨g, rfl⟩
  · exact card_congr fun g => conj_eq_self.symm

/-- `n_p` is the index of the normalizer. -/
theorem sylowCount_eq_index {p : Nat} (hp : IsPrime p) {P : Subgroup G} (hP : IsSylow p P) :
    sylowCount p G = P.normalizer.index := by
  refine Nat.eq_of_mul_eq_mul_right P.normalizer.order_pos ?_
  rw [sylowCount_mul_normalizer hp hP, Nat.mul_comm, P.normalizer.lagrange]

/-- **Sylow III, divisibility.** With `|G| = p ^ v * m` and `p ∤ m`, the number `n_p` divides `m`. -/
theorem sylow_three_dvd {p v m : Nat} (hp : IsPrime p) (hG : size G = p ^ v * m) (hm : ¬ p ∣ m) :
    sylowCount p G ∣ m := by
  obtain ⟨P, hP⟩ := exists_sylow hp G
  obtain ⟨c, hc⟩ := order_dvd_of_le P.le_normalizer
  have h1 := sylowCount_mul_normalizer hp hP
  rw [hc, hP.order_eq hp hG hm, hG, ← Nat.mul_assoc, Nat.mul_comm _ (p ^ v), Nat.mul_assoc] at h1
  exact ⟨c, (Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.pos) h1).symm⟩

/-- A Sylow subgroup that is normalized by another one is equal to it. -/
theorem sylow_eq_of_normalizes {p : Nat} (hp : IsPrime p) {P Q : Subgroup G} (hP : IsSylow p P)
    (hQ : IsSylow p Q) (h : P ≤ Q.normalizer) : P = Q := by
  let N := Q.normalizer
  have ho : ∀ K : Subgroup G, K ≤ N → (K.comap N.incl).order = K.order := fun K hK =>
    card_eq_of_bij Subtype.val (fun _ hx => hx) (fun _ _ _ _ => Subtype.ext)
      fun y hy => ⟨⟨y, hK y hy⟩, hy, rfl⟩
  have hs : ∀ K : Subgroup G, K ≤ N → IsSylow p K → IsSylow p (K.comap N.incl) := by
    intro K hK hKs
    obtain ⟨⟨k, h1⟩, h2⟩ := (isSylow_iff_index hp).1 hKs
    refine (isSylow_iff_index hp).2 ⟨⟨k, (ho K hK).trans h1⟩, fun hd => h2 ?_⟩
    obtain ⟨c, hc⟩ := order_dvd_of_le hK
    have h3 := (K.comap N.incl).lagrange
    rw [ho K hK, size_eq_order, hc] at h3
    rw [Nat.eq_of_mul_eq_mul_left K.order_pos h3] at hd
    have h4 := N.lagrange
    rw [hc, ← K.lagrange, Nat.mul_assoc] at h4
    exact (Nat.eq_of_mul_eq_mul_left K.order_pos h4) ▸ Nat.dvd_trans hd (Nat.dvd_mul_right _ _)
  obtain ⟨g, hg⟩ := sylow_two_conjugate hp (hs Q Q.le_normalizer hQ) (hs P h hP)
  have hc := conj_eq_self.2 g.2
  refine Subgroup.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · have h1 : ((Q.comap N.incl).conj g).mem ⟨x, h x hx⟩ := hg ▸ hx
    exact hc ▸ (show (Q.conj g.1).mem x from h1)
  · have h1 : (Q.conj g.1).mem x := hc.symm ▸ hx
    have h2 : ((Q.comap N.incl).conj g).mem ⟨x, Q.le_normalizer x hx⟩ := h1
    rw [← hg] at h2; exact h2

/-- **Sylow III, congruence.** `n_p ≡ 1 mod p`. -/
theorem sylow_three_mod {p : Nat} (hp : IsPrime p) : sylowCount p G % p = 1 := by
  obtain ⟨P, hP⟩ := exists_sylow hp G
  let A : GroupAction {x // P.mem x} {Q : Subgroup G // IsSylow p Q} :=
    { smul := fun g Q => ⟨Q.1.conj g.1, Q.2.conj g.1⟩
      one_smul := fun Q => Subtype.ext ((subgroupAction G).one_smul Q.1)
      mul_smul := fun a b Q => Subtype.ext ((subgroupAction G).mul_smul a.1 b.1 Q.1) }
  obtain ⟨⟨k, hk⟩, _⟩ := (isSylow_iff_index hp).1 hP
  have h1 := A.card_fixed_mod hp (P.size_eq_order.trans hk)
  rw [size_subtype] at h1
  have h2 : card A.Fixed = 1 := by
    rw [← card_eq_one (⟨P, hP⟩ : {Q : Subgroup G // IsSylow p Q})]
    refine card_congr fun Q => ⟨fun hQ => ?_, ?_⟩
    · refine Subtype.ext (sylow_eq_of_normalizes hp hP Q.2 fun x hx => ?_).symm
      exact conj_eq_self.1 (congrArg Subtype.val (hQ ⟨x, hx⟩))
    · rintro rfl g
      exact Subtype.ext (conj_eq_self.2 (P.le_normalizer _ g.2))
  rw [sylowCount, h1, h2, Nat.mod_eq_of_lt hp.1]

/-- **Sylow III, uniqueness.** There is one Sylow `p`-subgroup exactly when it is normal. -/
theorem sylow_three_unique {p : Nat} (hp : IsPrime p) {P : Subgroup G} (hP : IsSylow p P) :
    sylowCount p G = 1 ↔ P.Normal := by
  rw [normal_iff_conj]
  constructor
  · intro h g
    refine eq_of_card_le (s := fun Q => Q = P) (t := fun Q : Subgroup G => IsSylow p Q)
      (by rintro _ rfl; exact hP) ?_ _ (hP.conj g)
    rw [card_eq_one]; exact Nat.le_of_eq h
  · intro h
    rw [← card_eq_one P]
    refine card_congr fun Q => ⟨fun hQ => ?_, by rintro rfl; exact hP⟩
    obtain ⟨g, rfl⟩ := sylow_two_conjugate hp hP hQ
    exact h g

end Finite

end FiniteGroupsSylow
