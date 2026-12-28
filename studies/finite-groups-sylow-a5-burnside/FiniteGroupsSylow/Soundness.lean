import FiniteGroupsSylow.Checker

/-!
# Soundness of the certificate checker

For each kind there is a statement about groups, and a proof that an accepted certificate implies
it. The proofs use the general theorems of the other files.
-/

namespace FiniteGroupsSylow

open Subgroup

theorem ensure_ok {b : Bool} {c : FaultCode} {k : CheckResult} :
    ensure b c k = .ok ↔ b = true ∧ k = .ok := by
  cases b <;> simp [ensure]

theorem allB_iff {n : Nat} {p : Nat → Bool} : allB n p = true ↔ ∀ i, i < n → p i = true := by
  simp [allB]

theorem anyB_iff {n : Nat} {p : Nat → Bool} : anyB n p = true ↔ ∃ i, i < n ∧ p i = true := by
  simp [anyB]

theorem imp_iff {a b : Bool} : imp a b = true ↔ (a = true → b = true) := by
  cases a <;> cases b <;> decide

theorem allLt_iff {b : Nat} {l : List Nat} : allLt b l = true ↔ ∀ x, x ∈ l → x < b := by
  simp [allLt]

theorem nodupB_iff {l : List Nat} : nodupB l = true ↔ l.Nodup := by
  induction l with
  | nil => simp [nodupB]
  | cons a l ih => simp [nodupB, ih]

theorem at0_lt {b : Nat} {l : List Nat} (h : allLt b l = true) {i : Nat} (hi : i < l.length) :
    at0 l i < b := by
  rw [at0, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact allLt_iff.1 h _ (List.getElem_mem hi)

theorem at0_mem {l : List Nat} {i : Nat} (hi : i < l.length) : at0 l i ∈ l := by
  rw [at0, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact List.getElem_mem hi

theorem exists_at0 {l : List Nat} {x : Nat} (h : x ∈ l) : ∃ i, i < l.length ∧ at0 l i = x := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  exact ⟨i, hi, by rw [at0, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl⟩

theorem entry_lt {b n w : Nat} {t : List Nat} (h : allLt b t = true) (hl : t.length = n * w)
    {i j : Nat} (hi : i < n) (hj : j < w) : entry w t i j < b := by
  refine at0_lt h (hl ▸ ?_)
  have := Nat.mul_le_mul_right w (show i + 1 ≤ n from hi)
  rw [Nat.succ_mul] at this
  omega

/-- Reading the packed table is reading the list. -/
theorem look_eq {w : Nat} {t : List Nat} (h : allLt w t = true) : look w t = entry w t := by
  have key : ∀ (t : List Nat) (k : Nat), allLt w t = true → pack w t / w ^ k % w = t.getD k 0 := by
    intro t
    induction t with
    | nil => intro k _; simp [pack]
    | cons a l ih =>
      intro k h
      simp only [allLt, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
      have hw : 0 < w := by omega
      cases k with
      | zero => simp [pack, Nat.mod_eq_of_lt h.1]
      | succ k =>
        rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul, pack, Nat.add_mul_div_left _ _ hw,
          Nat.div_eq_of_lt h.1, Nat.zero_add, ih k h.2]
        simp
  funext i j
  exact key t _ h

/-! ## Elements, tables and lists -/

/-- The elements of a group given by a table with `n` rows: the numbers below `n`. -/
structure Elt (n : Nat) where
  /-- The number of the row. -/
  idx : Fin n
  deriving DecidableEq

namespace Elt

variable {n : Nat}

/-- The number of the row, as a natural number. -/
def val (a : Elt n) : Nat := a.idx.1

theorem lt (a : Elt n) : a.val < n := a.idx.2

/-- The element with a given number. -/
def of (i : Nat) (h : i < n) : Elt n := ⟨⟨i, h⟩⟩

theorem ext {a b : Elt n} (h : a.val = b.val) : a = b := by
  cases a; cases b; exact congrArg _ (Fin.ext h)

theorem val_of (i : Nat) (h : i < n) : (of i h).val = i := rfl

instance : Fintype (Elt n) where
  elems := (List.finRange n).map Elt.mk
  nodup := nodup_map_of_inj (List.nodup_finRange n) fun _ _ _ _ h => Elt.mk.inj h
  complete a := List.mem_map.2 ⟨a.idx, List.mem_finRange _, rfl⟩

theorem size_eq (n : Nat) : size (Elt n) = n := by simp [size, Fintype.elems]

theorem elems_map_val (n : Nat) : (Fintype.elems (α := Elt n)).map val = List.range n := by
  refine List.ext_getElem (by simp [Fintype.elems]) fun i h1 h2 => ?_
  simp [Fintype.elems, val]

end Elt

/-- The table `t` lists the products of the group. -/
def Realizes {n : Nat} (I : Group (Elt n)) (t : List Nat) : Prop :=
  ∀ a b : Elt n, (a * b).val = entry n t a.val b.val

/-- The list holds exactly the members of the subgroup. -/
def Lists {n : Nat} [Group (Elt n)] (H : Subgroup (Elt n)) (h : List Nat) : Prop :=
  ∀ a, H.mem a ↔ a.val ∈ h

theorem countB_eq_card {n : Nat} (p : Nat → Bool) : countB n p = card fun a : Elt n => p a.val = true := by
  rw [countB, ← Elt.elems_map_val, List.filter_map, List.length_map, card_eq_count, count]
  congr 1

theorem card_mem_eq {n : Nat} {l : List Nat} (h : allLt n l = true) (hn : l.Nodup) :
    card (fun a : Elt n => a.val ∈ l) = l.length := by
  let m : List (Elt n) := l.pmap Elt.of (allLt_iff.1 h)
  have hm : m.map Elt.val = l := by
    simp only [m, List.map_pmap]
    exact (List.pmap_eq_map (f := id) ..).trans (List.map_id _)
  rw [← hm] at hn ⊢
  rw [List.length_map]
  refine card_eq_length (nodup_of_map hn) fun x => ⟨List.mem_map_of_mem, fun hx => ?_⟩
  obtain ⟨y, hy, e⟩ := List.mem_map.1 hx
  exact Elt.ext e ▸ hy

theorem order_eq_length {n : Nat} [Group (Elt n)] {H : Subgroup (Elt n)} {h : List Nat}
    (hH : Lists H h) (h1 : allLt n h = true) (h2 : h.Nodup) : H.order = h.length :=
  (card_congr hH).trans (card_mem_eq h1 h2)

/-- A table that passed the tests of `withGroup`, with the range tests before them. -/
structure GroupOk (n e : Nat) (t v : List Nat) : Prop where
  length_t : t.length = n * n
  length_v : v.length = n
  lt_e : e < n
  lt_t : allLt n t = true
  lt_v : allLt n v = true
  one_mul : ∀ a, a < n → entry n t e a = a
  inv_mul : ∀ a, a < n → entry n t (at0 v a) a = e
  assoc : ∀ a, a < n → ∀ b, b < n → ∀ c, c < n →
    entry n t (entry n t a b) c = entry n t a (entry n t b c)

theorem withGroup_ok {n e : Nat} {t v : List Nat} {k : CheckResult} (hs : tableShape n t v = true)
    (he : e < n) (ht : allLt n t = true) (hv : allLt n v = true) (h : withGroup n e t v k = .ok) :
    GroupOk n e t v ∧ k = .ok := by
  simp only [withGroup, look_eq ht, ensure_ok, allB_iff, beq_iff_eq] at h
  simp only [tableShape, Bool.and_eq_true, beq_iff_eq] at hs
  exact ⟨⟨hs.1, hs.2, he, ht, hv, h.1, h.2.1, h.2.2.1⟩, h.2.2.2⟩

/-- The group given by a table. -/
@[instance_reducible] def tableGroup {n e : Nat} {t v : List Nat} (h : GroupOk n e t v) : Group (Elt n) where
  mul a b := .of (entry n t a.val b.val) (entry_lt h.lt_t h.length_t a.lt b.lt)
  one := .of e h.lt_e
  inv a := .of (at0 v a.val) (at0_lt h.lt_v (h.length_v ▸ a.lt))
  mul_assoc a b c := Elt.ext (h.assoc _ a.lt _ b.lt _ c.lt)
  one_mul a := Elt.ext (h.one_mul _ a.lt)
  inv_mul a := Elt.ext (h.inv_mul _ a.lt)

section Table

variable {n e : Nat} {t v : List Nat} (h : GroupOk n e t v)

theorem realizes : Realizes (tableGroup h) t := fun _ _ => rfl

theorem val_mul (a b : Elt n) : letI := tableGroup h; (a * b).val = entry n t a.val b.val := rfl
theorem val_one : letI := tableGroup h; (1 : Elt n).val = e := rfl
theorem val_inv (a : Elt n) : letI := tableGroup h; (a⁻¹).val = at0 v a.val := rfl
theorem val_conj (g x : Elt n) : letI := tableGroup h; (g * x * g⁻¹).val = conjB n t v g.val x.val := by
  rw [conjB, look_eq h.lt_t]; rfl

theorem val_eq_one (a : Elt n) : letI := tableGroup h; a = 1 ↔ a.val = e :=
  ⟨fun e => by rw [e]; rfl, fun e => Elt.ext e⟩

/-- The listed elements form a subgroup. -/
theorem withSubgroup_ok {s : List Nat} {k : CheckResult} (hs : allLt n s = true)
    (h1 : withSubgroup n e t s k = .ok) :
    letI := tableGroup h
    (∃ H : Subgroup (Elt n), Lists H s ∧ H.order = s.length) ∧ k = .ok := by
  letI := tableGroup h
  simp only [withSubgroup, look_eq h.lt_t, ensure_ok, nodupB_iff, List.contains_iff_mem, List.all_eq_true] at h1
  obtain ⟨h1, h2, h3, h4⟩ := h1
  have hm : ∀ {a b : Elt n}, a.val ∈ s → b.val ∈ s → (a * b).val ∈ s := fun ha hb => h3 _ ha _ hb
  let H : Subgroup (Elt n) :=
    { mem := fun a => a.val ∈ s
      one_mem := h2
      mul_mem := hm
      inv_mem := fun {a} ha => by
        have h5 : a⁻¹ = a ^ (orderOf a - 1) := inv_eq_of_mul (by
          have h6 := pow_orderOf a
          have h7 := orderOf_pos a
          rw [show orderOf a = 1 + (orderOf a - 1) by omega, pow_add, pow_one] at h6
          exact h6)
        rw [h5]
        generalize orderOf a - 1 = m
        induction m with
        | zero => exact h2
        | succ m ih => exact hm ih ha }
  exact ⟨⟨H, fun _ => Iff.rfl, order_eq_length (fun _ => Iff.rfl) hs h1⟩, h4⟩

end Table

/-! ## What an accepted certificate means -/

/-- Kind 1: the table is a group, and `ab = 1` exactly when it is abelian. -/
def GroupValid (n ab : Nat) (t : List Nat) : Prop :=
  ∃ I : Group (Elt n), Realizes I t ∧ (IsAbelian (Elt n) ↔ ab = 1)

/-- Kind 2: `h` is a subgroup of index `k`, and `|h| * k = n`. -/
def LagrangeValid (n k : Nat) (t h : List Nat) : Prop :=
  ∃ (I : Group (Elt n)) (H : Subgroup (Elt n)), Realizes I t ∧ Lists H h ∧ H.order = h.length ∧
    H.index = k ∧ h.length * k = n

/-- Kind 3: `h` is a normal subgroup, and the quotient is isomorphic to the second group. -/
def QuotientValid (n m : Nat) (t q h : List Nat) : Prop :=
  ∃ (I : Group (Elt n)) (J : Group (Elt m)) (H : Subgroup (Elt n)) (_ : H.Normal),
    Realizes I t ∧ Realizes J q ∧ Lists H h ∧ Isomorphic H.Cosets (Elt m)

/-- Kind 4: an action with `k` orbits whose elements have `s = k * n` fixed points in total. -/
def BurnsideValid (n m k s : Nat) (t a : List Nat) : Prop :=
  ∃ (I : Group (Elt n)) (A : GroupAction (Elt n) (Elt m)), Realizes I t ∧
    (∀ g x, (A.smul g x).val = entry m a g.val x.val) ∧ size A.Orbits = k ∧
    (sum fun g => card (A.fixedBy g)) = s ∧ k * n = s

/-- Kind 5: `s` is the number of necklaces or of bracelets. -/
def NecklaceValid (n k d s : Nat) : Prop :=
  ∃ _ : NeZero n, if d = 1 then bracelets n k = s else necklaces n k = s

/-- Kind 6: two conjugate Sylow `p`-subgroups, and the number of all of them. -/
def SylowValid (n p a m s : Nat) (t h h' : List Nat) : Prop :=
  ∃ (I : Group (Elt n)) (P Q : Subgroup (Elt n)) (g : Elt n), Realizes I t ∧ Lists P h ∧ Lists Q h' ∧
    IsPrime p ∧ n = p ^ a * m ∧ ¬ p ∣ m ∧ IsSylow p P ∧ IsSylow p Q ∧ Q = P.conj g ∧
    sylowCount p (Elt n) = s ∧ s ∣ m ∧ s % p = 1

/-- Kind 7: the group is not simple, because `h` is a normal subgroup. -/
def NormalValid (n : Nat) (t h : List Nat) : Prop :=
  ∃ (I : Group (Elt n)) (H : Subgroup (Elt n)), Realizes I t ∧ Lists H h ∧ H.Normal ∧
    H.order = h.length ∧ h.length ≠ 1 ∧ h.length ≠ n ∧ ¬ IsSimple (Elt n)

/-- Kind 8: no group of order `n` is simple. -/
def OrderValid (n : Nat) : Prop := ∀ (G : Type) [Group G] [Fintype G], size G = n → ¬ IsSimple G

/-- Kind 9: there are `k` conjugacy classes, with the listed representatives and sizes. -/
def ClassesValid (n k : Nat) (t r s : List Nat) : Prop :=
  ∃ (I : Group (Elt n)) (rep : Fin k → Elt n), Realizes I t ∧ (∀ i, (rep i).val = at0 r i.1) ∧
    (∀ x, ∃ i, conjClass (rep i) x) ∧ (∀ i j, conjClass (rep i) (rep j) → i = j) ∧
    (∀ i, card (conjClass (rep i)) = at0 s i.1) ∧ size (ConjClasses (Elt n)) = k

/-- Kind 10: every group of order `n` whose classes other than `{1}` have the listed sizes is
simple. -/
def SimpleValid (n : Nat) (s : List Nat) : Prop :=
  ∀ (G : Type) [Group G] [Fintype G], size G = n → HasClassSizes G s → IsSimple G

/-- Kind 11: `d` divides the order of the group, and no subgroup has order `d`. -/
def NoSubgroupValid (n d : Nat) (t : List Nat) : Prop :=
  ∃ I : Group (Elt n), Realizes I t ∧ d ∣ n ∧ ∀ H : Subgroup (Elt n), H.order ≠ d

/-- Kind 12: two groups that are not isomorphic, since they have `a` and `b` elements of order `k`. -/
def SpectrumValid (n k a b : Nat) (t t' : List Nat) : Prop :=
  ∃ I J : Group (Elt n), Realizes I t ∧ Realizes J t' ∧
    card (fun x : Elt n => @orderOf _ I x = k) = a ∧ card (fun x : Elt n => @orderOf _ J x = k) = b ∧
    ¬ @Isomorphic (Elt n) (Elt n) I J

/-- Kind 13: the group is solvable, and its derived series reaches `1` after at most `k` steps. -/
def TowerValid (n k : Nat) (t : List Nat) : Prop :=
  ∃ I : Group (Elt n), Realizes I t ∧ derivedSeries (Elt n) k = bot (Elt n)

/-! ## The proofs -/

theorem checkGroup_sound {n e ab : Nat} {t v : List Nat} (h : checkGroup n e ab t v = .ok) :
    GroupValid n ab t := by
  simp only [checkGroup, ensure_ok, Bool.and_eq_true] at h
  obtain ⟨hs, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h⟩ := h
  obtain ⟨hg, h⟩ := withGroup_ok hs (allLt_iff.1 h1 e (.head _)) h3 h4 h
  refine ⟨tableGroup hg, realizes hg, ?_⟩
  simp only [look_eq h3, ensure_ok, beq_iff_eq, and_true] at h
  have h5 : (allB n fun a => allB n fun b => entry n t a b == entry n t b a) = true ↔ ab = 1 := by
    rw [h, beq_iff_eq]
  rw [← h5]
  simp only [allB_iff, beq_iff_eq]
  exact ⟨fun ha a hla b hlb => congrArg Elt.val (ha (.of a hla) (.of b hlb)),
    fun ha a b => Elt.ext (ha _ a.lt _ b.lt)⟩

theorem filter_length_one {l : List Nat} {p : Nat → Bool} (h : (l.filter p).length = 1) :
    ∃ x, x ∈ l ∧ p x = true ∧ ∀ y, y ∈ l → p y = true → y = x := by
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 h
  have h1 : ∀ y, y ∈ l.filter p ↔ y = x := fun y => by rw [hx, List.mem_singleton]
  simp only [List.mem_filter] at h1
  exact ⟨x, ((h1 x).2 rfl).1, ((h1 x).2 rfl).2, fun y h2 h3 => (h1 y).1 ⟨h2, h3⟩⟩

theorem nodup_of_filter {l : List Nat} {n : Nat} {p : Nat → Nat → Bool} (hl : allLt n l = true)
    (hr : ∀ x, x < n → p x x = true) (h : ∀ g, g < n → (l.filter fun a => p a g).length = 1) :
    l.Nodup := by
  rw [List.nodup_iff_count]
  intro a
  by_cases ha : a ∈ l
  · have h1 := h a (allLt_iff.1 hl a ha)
    have h2 : l.count a ≤ (l.filter fun b => p b a).length := by
      rw [List.count, ← List.countP_eq_length_filter]
      refine List.countP_mono_left fun b _ hb => ?_
      rw [beq_iff_eq.1 hb]; exact hr a (allLt_iff.1 hl a ha)
    omega
  · rw [List.count_eq_zero_of_not_mem ha]; exact Nat.zero_le _

/-- A list that meets each class of a surjection exactly once counts the classes. -/
theorem size_of_transversal {n : Nat} {Y : Type} [Fintype Y] {r : List Nat} (f : Elt n → Y)
    (hf : ∀ y, ∃ x, f x = y) {p : Nat → Nat → Bool} (hr : allLt n r = true)
    (hp : ∀ x y : Elt n, p x.val y.val = true ↔ f x = f y)
    (h : ∀ g, g < n → (r.filter fun a => p a g).length = 1) : size Y = r.length := by
  have h1 : r.Nodup := nodup_of_filter hr (fun x hx => (hp (.of x hx) (.of x hx)).2 rfl) h
  rw [← card_mem_eq hr h1, ← card_univ]
  refine (card_eq_of_bij f (fun _ _ => trivial) (fun x y hx hy e => ?_) fun y _ => ?_).symm
  · obtain ⟨z, _, _, hz⟩ := filter_length_one (h y.val y.lt)
    exact Elt.ext ((hz _ hx ((hp x y).2 e)).trans (hz _ hy ((hp y y).2 rfl)).symm)
  · obtain ⟨x, rfl⟩ := hf y
    obtain ⟨z, h2, h3, _⟩ := filter_length_one (h x.val x.lt)
    have hz := allLt_iff.1 hr z h2
    exact ⟨.of z hz, h2, (hp (.of z hz) x).1 h3⟩

theorem checkLagrange_sound {n e k : Nat} {t v h r : List Nat} (hc : checkLagrange n e k t v h r = .ok) :
    LagrangeValid n k t h := by
  simp only [checkLagrange, ensure_ok, Bool.and_eq_true] at hc
  obtain ⟨hs, ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, hc⟩ := hc
  obtain ⟨hg, hc⟩ := withGroup_ok hs (allLt_iff.1 h1 e (.head _)) h2 h3 hc
  letI := tableGroup hg
  obtain ⟨⟨H, hH, ho⟩, hc⟩ := withSubgroup_ok hg h4 hc
  simp only [look_eq h2, ensure_ok, allB_iff, beq_iff_eq, and_true] at hc
  have hi : H.index = k := by
    rw [← hc.1]
    refine size_of_transversal H.cos H.cos_surj h5 (fun x y => ?_) hc.2
    rw [cos_eq, hH, List.contains_iff_mem]; exact Iff.rfl
  refine ⟨_, H, realizes hg, hH, ho, hi, ?_⟩
  rw [← ho, ← hi, H.lagrange, Elt.size_eq]

theorem checkQuotient_sound {n e m d : Nat} {t v q w f h : List Nat}
    (hc : checkQuotient n e m d t v q w f h = .ok) : QuotientValid n m t q h := by
  simp only [checkQuotient, ensure_ok, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨hs, hs'⟩, hf⟩, ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, hc⟩ := hc
  obtain ⟨hg, hc⟩ := withGroup_ok hs (allLt_iff.1 h1 e (.head _)) h3 h4 hc
  obtain ⟨hq, hc⟩ := withGroup_ok hs' (allLt_iff.1 h2 d (.head _)) h5 h6 hc
  simp only [look_eq h3, look_eq h5, ensure_ok, allB_iff, beq_iff_eq, and_true, List.contains_iff_mem] at hc
  obtain ⟨hm, hsu, hk⟩ := hc
  letI := tableGroup hg
  letI := tableGroup hq
  let F : Hom (Elt n) (Elt m) :=
    ⟨fun a => .of (at0 f a.val) (at0_lt h7 (hf ▸ a.lt)), fun a b => Elt.ext (hm _ a.lt _ b.lt)⟩
  refine ⟨_, _, F.ker, inferInstance, realizes hg, realizes hq, fun a => ?_,
    first_isomorphism_surjective F fun y => ?_⟩
  · have h9 := hk a.val a.lt
    rw [Hom.mem_ker, val_eq_one hq]
    show at0 f a.val = d ↔ _
    rw [← beq_iff_eq, ← h9, List.contains_iff_mem]
  · obtain ⟨i, hi, e⟩ := exists_at0 (hsu y.val y.lt)
    exact ⟨.of i (hf ▸ hi), Elt.ext e⟩

theorem list_sum_eq_sum {n : Nat} (f : Nat → Nat) : ((List.range n).map f).sum = sum fun a : Elt n => f a.val := by
  rw [← Elt.elems_map_val, List.map_map]; rfl

theorem checkBurnside_sound {n e m k s : Nat} {t v a r : List Nat}
    (hc : checkBurnside n e m k s t v a r = .ok) : BurnsideValid n m k s t a := by
  simp only [checkBurnside, ensure_ok, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨hs, ha⟩, ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, hc⟩ := hc
  obtain ⟨hg, hc⟩ := withGroup_ok hs (allLt_iff.1 h1 e (.head _)) h2 h3 hc
  simp only [look_eq h2, look_eq h4, ensure_ok, allB_iff, beq_iff_eq, and_true] at hc
  obtain ⟨hone, hmul, hk, hr, hsum⟩ := hc
  letI := tableGroup hg
  let A : GroupAction (Elt n) (Elt m) :=
    { smul := fun g x => .of (entry m a g.val x.val) (entry_lt h4 ha g.lt x.lt)
      one_smul := fun x => Elt.ext (hone _ x.lt)
      mul_smul := fun g h x => Elt.ext (hmul _ g.lt _ h.lt _ x.lt) }
  have ho : size A.Orbits = k := by
    rw [← hk]
    refine size_of_transversal A.cls Quotient.exists_rep h5
      (p := fun y x => anyB n fun g => entry m a g y == x) (fun x y => ?_) hr
    simp only [anyB_iff, beq_iff_eq, A.cls_eq]
    exact ⟨fun ⟨g, hg, e⟩ => ⟨.of g hg, Elt.ext e⟩, fun ⟨g, e⟩ => ⟨g.val, g.lt, congrArg Elt.val e⟩⟩
  have hf : (sum fun g => card (A.fixedBy g)) = s := by
    rw [← hsum, list_sum_eq_sum]
    refine sum_congr fun g => ?_
    rw [countB_eq_card]
    refine card_congr fun x => ?_
    rw [beq_iff_eq]
    exact ⟨fun h => congrArg Elt.val h, fun h => Elt.ext h⟩
  refine ⟨_, A, realizes hg, fun _ _ => rfl, ho, hf, ?_⟩
  rw [← hf, ← A.burnside, ho, Elt.size_eq]

theorem cycles_reflection_eq {n : Nat} [NeZero n] (a : Z n) :
    cycles (Dih.action n) ⟨a, true⟩ = reflectionCycles n a.val.1 := by
  unfold reflectionCycles
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · obtain ⟨c, rfl⟩ : ∃ c, n = 2 * c := ⟨n / 2, by omega⟩
    rw [cycles_reflection_even]
    have h2 : 2 * c / 2 = c := by omega
    simp [h2]
  · obtain ⟨c, rfl⟩ : ∃ c, n = 2 * c + 1 := ⟨n / 2, by omega⟩
    rw [cycles_reflection_odd]
    have h2 : (2 * c + 1) / 2 = c := by omega
    simp [h, h2]

theorem checkNecklace_sound {n k d s : Nat} {c : List Nat} (hc : checkNecklace n k d s c = .ok) :
    NecklaceValid n k d s := by
  simp only [checkNecklace, ensure_ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_true] at hc
  obtain ⟨⟨⟨hn, _⟩, _⟩, rfl, hs⟩ := hc
  haveI : NeZero n := ⟨by omega⟩
  refine ⟨inferInstance, ?_⟩
  by_cases hd : d = 1
  · simp only [cycleList, hd, beq_self_eq_true, ↓reduceIte, List.map_append, List.sum_append, List.map_map,
      List.length_append, List.length_map, List.length_range] at hs ⊢
    have h1 := bracelet_sum n k
    rw [sum_congr fun a => by rw [cycles_reflection_eq a], Z.sum_eq fun i => k ^ reflectionCycles n i] at h1
    refine Nat.eq_of_mul_eq_mul_right (m := 2 * n) (by omega) (h1.trans ?_)
    rw [Nat.two_mul]; exact hs
  · simp only [cycleList, beq_eq_false_iff_ne.2 hd, Bool.false_eq_true, ↓reduceIte, List.append_nil,
      List.map_map, List.length_map, List.length_range, hd] at hs ⊢
    exact Nat.eq_of_mul_eq_mul_right hn ((necklace_formula n k).trans hs)

theorem checkSylow_sound {n e p a m s g : Nat} {t v h h' z : List Nat}
    (hc : checkSylow n e p a m s g t v h h' z = .ok) : SylowValid n p a m s t h h' := by
  simp only [checkSylow, ensure_ok, Bool.and_eq_true] at hc
  obtain ⟨hs, ⟨⟨⟨⟨⟨⟨h1, _⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, hc⟩ := hc
  obtain ⟨hg, hc⟩ := withGroup_ok hs (allLt_iff.1 h1 e (.head _)) h2 h3 hc
  simp only [ensure_ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hc
  obtain ⟨hp, ⟨hn, hm⟩, hc⟩ := hc
  letI := tableGroup hg
  obtain ⟨⟨P, hP, hPo⟩, hc⟩ := withSubgroup_ok hg h4 hc
  obtain ⟨⟨Q, hQ, hQo⟩, hc⟩ := withSubgroup_ok hg h5 hc
  simp only [conjB, look_eq h2, ensure_ok, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem, nodupB_iff,
    allB_iff, and_true] at hc
  obtain ⟨⟨hl, hl'⟩, hconj, hz, hN, hsz⟩ := hc
  have hm' : ¬ p ∣ m := fun hd => hm (Nat.mod_eq_zero_of_dvd hd)
  have hG : size (Elt n) = p ^ a * m := (Elt.size_eq n).trans hn
  have sP : IsSylow p P := ⟨a, m, hG, hm', hPo.trans hl⟩
  have sQ : IsSylow p Q := ⟨a, m, hG, hm', hQo.trans hl'⟩
  let g' : Elt n := .of g (allLt_iff.1 h1 g (.tail _ (.head _)))
  have hPQ : Q = P.conj g' := by
    refine (eq_of_order_le (fun x hx => ?_) ?_).symm
    · have h7 := hconj _ ((hP _).1 hx)
      have h8 : Q.mem (g' * (g'⁻¹ * x * g') * g'⁻¹) := (hQ _).2 h7
      simpa [mul_assoc] using h8
    · rw [order_conj, hQo, hPo, hl, hl']; exact Nat.le_refl _
  have hNl : Lists P.normalizer z := by
    intro x
    have h7 := hN x.val x.lt
    have h8 : P.normalizer.mem x ↔ ∀ y, P.mem y → P.mem (x * y * x⁻¹) := by
      refine ⟨fun hx y hy => (hx y).1 hy, fun hx => ?_⟩
      have := mem_normalizer_of_le (H := P) (g := x⁻¹) fun y hy => by rw [inv_inv]; exact hx y hy
      exact P.normalizer.inv_mem_iff.1 this
    rw [h8, ← List.contains_iff_mem, h7, List.all_eq_true]
    simp only [List.contains_iff_mem]
    exact ⟨fun hx y hy => (hP _).1 (hx (.of y (allLt_iff.1 h4 y hy)) ((hP _).2 hy)),
      fun hx y hy => (hP _).2 (hx y.val ((hP y).1 hy))⟩
  have hcount : sylowCount p (Elt n) = s := by
    have h7 := sylowCount_mul_normalizer hp sP
    rw [order_eq_length hNl h6 hz, Elt.size_eq] at h7
    refine Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero fun h0 => ?_) (h7.trans hsz.symm)
    rw [h0, Nat.mul_zero] at hsz
    have := g'.lt; omega
  refine ⟨_, P, Q, g', realizes hg, hP, hQ, hp, hn, hm', sP, sQ, hPQ, hcount, ?_, ?_⟩
  · rw [← hcount]; exact sylow_three_dvd hp hG hm'
  · rw [← hcount]; exact sylow_three_mod hp

theorem checkNormal_sound {n e : Nat} {t v h : List Nat} (hc : checkNormal n e t v h = .ok) :
    NormalValid n t h := by
  simp only [checkNormal, ensure_ok, Bool.and_eq_true] at hc
  obtain ⟨hs, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hc⟩ := hc
  obtain ⟨hg, hc⟩ := withGroup_ok hs (allLt_iff.1 h1 e (.head _)) h2 h3 hc
  letI := tableGroup hg
  obtain ⟨⟨H, hH, ho⟩, hc⟩ := withSubgroup_ok hg h4 hc
  simp only [conjB, look_eq h2, ensure_ok, allB_iff, List.all_eq_true, List.contains_iff_mem, Bool.and_eq_true, bne_iff_ne,
    and_true] at hc
  obtain ⟨h5, h6, h7⟩ := hc
  have hN : H.Normal := ⟨fun x hx g => (hH _).2 (h5 g.val g.lt _ ((hH x).1 hx))⟩
  exact ⟨_, H, realizes hg, hH, hN, ho, h6, h7,
    not_simple_of_normal hN (by rw [ho]; exact h6) (by rw [ho, Elt.size_eq]; exact h7)⟩

theorem checkOrder_sound {n method p q a : Nat} (hc : checkOrder n method p q a = .ok) : OrderValid n := by
  intro G _ _ hG
  simp only [checkOrder, ensure_ok, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
    bne_iff_ne] at hc
  obtain ⟨_, ⟨⟨hp, hq⟩, ha⟩, hc⟩ := hc
  split at hc
  · rename_i h0
    subst h0
    have hq := hq.resolve_left (by decide)
    simp only [ensure_ok, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, allB_iff, imp_iff, and_true] at hc
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
    exact not_simple_of_no_candidate hp (Nat.dvd_of_mod_eq_zero h2) hq h1 (Nat.dvd_of_mod_eq_zero h3)
      (fun d hd h5 h6 h7 => h4 d hd ⟨⟨Nat.mod_eq_zero_of_dvd h5, h6⟩, Nat.mod_eq_zero_of_dvd h7⟩) hG
  · split at hc
    · simp only [ensure_ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_true] at hc
      exact not_simple_prime_pow hp hc.1 (hG.trans hc.2)
    · rename_i h1
      have hq := hq.resolve_left h1
      split at hc
      · simp only [ensure_ok, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, allB_iff, Bool.or_eq_true,
          and_true] at hc
        obtain ⟨⟨⟨h2, h3⟩, h4⟩, h5⟩ := hc
        exact not_simple_pow_mul hp hq h2 (by omega) (fun j h6 h7 => (h5 j h7).resolve_left (by omega))
          (hG.trans h4)
      · rename_i h2
        simp only [ensure_ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_true] at hc
        rename_i h3 _ _
        obtain ⟨⟨h4, h5⟩, h6⟩ := hc
        have hm : method = 3 := by
          have := allLt_iff.1 (‹allLt (maxOrder + 1) [n, p, q, a] = true ∧ allLt 4 [method] = true›.2) method (.head _)
          omega
        exact not_simple_pqr hp hq (ha.resolve_left fun h => h hm) h4 h5 (hG.trans h6)

theorem checkClasses_sound {n e k : Nat} {t v l r s : List Nat} (hc : checkClasses n e k t v l r s = .ok) :
    ClassesValid n k t r s := by
  simp only [checkClasses, ensure_ok, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨hs, hl⟩, hr⟩, _⟩, ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, hc⟩ := hc
  obtain ⟨hg, hc⟩ := withGroup_ok hs (allLt_iff.1 h1 e (.head _)) h2 h3 hc
  simp only [conjB, look_eq h2, ensure_ok, allB_iff, anyB_iff, beq_iff_eq, and_true] at hc
  obtain ⟨h6, h7, h8, h9⟩ := hc
  letI := tableGroup hg
  let rep : Fin k → Elt n := fun i => .of (at0 r i.1) (at0_lt h5 (hr ▸ i.2))
  have hlab : ∀ x y : Elt n, conjClass x y → at0 l y.val = at0 l x.val := by
    rintro x _ ⟨g, rfl⟩; exact h7 g.val g.lt x.val x.lt
  have hrep : ∀ i, at0 l (rep i).val = i.1 := fun i => h6 i.1 i.2
  have hcov : ∀ x, ∃ i, i.1 = at0 l x.val ∧ conjClass (rep i) x := fun x => by
    obtain ⟨g, hg, e⟩ := h8 x.val x.lt
    exact ⟨⟨at0 l x.val, at0_lt h4 (hl ▸ x.lt)⟩, rfl, .of g hg, Elt.ext e⟩
  have hinj : ∀ i j, conjClass (rep i) (rep j) → i = j := fun i j hij =>
    Fin.ext (by rw [← hrep i, ← hrep j]; exact (hlab _ _ hij).symm)
  refine ⟨_, rep, realizes hg, fun _ => rfl, fun x => (hcov x).elim fun i hi => ⟨i, hi.2⟩, hinj,
    fun i => ?_, ?_⟩
  · rw [← h9 i.1 i.2, countB_eq_card]
    refine card_congr fun x => ?_
    rw [beq_iff_eq]
    refine ⟨fun hx => (hlab _ _ hx).trans (hrep i), fun hx => ?_⟩
    obtain ⟨j, hj, hx'⟩ := hcov x
    obtain rfl : j = i := Fin.ext (hj.trans hx)
    exact hx'
  · rw [← size_fin k]
    refine (size_eq_of_bij (fun i => (conjAction (Elt n)).cls (rep i))
      (fun i j h => hinj i j ((conjAction (Elt n)).cls_eq.1 h)) fun c => ?_).symm
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    obtain ⟨i, _, hi⟩ := hcov x
    exact ⟨i, (conjAction (Elt n)).cls_eq.2 hi⟩

theorem checkSimple_sound {n : Nat} {s : List Nat} (hc : checkSimple n s = .ok) : SimpleValid n s := by
  simp only [checkSimple, ensure_ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, imp_iff,
    beq_iff_eq, Bool.or_eq_true, and_true] at hc
  obtain ⟨⟨⟨h1, _⟩, _⟩, _, h2⟩ := hc
  intro G _ _ hG hs
  refine simple_of_class_sizes hs (hG ▸ h1) fun x hx hd => ?_
  rw [hG] at hd ⊢
  exact (h2 x hx (Nat.mod_eq_zero_of_dvd hd)).imp (fun h => by rw [h]) id

theorem checkNoSubgroup_sound {n e d : Nat} {t v r s : List Nat}
    (hc : checkNoSubgroup n e d t v r s = .ok) : NoSubgroupValid n d t := by
  simp only [checkNoSubgroup, ensure_ok, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨hs, hl⟩, ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, hc⟩ := hc
  obtain ⟨hg, hc⟩ := withGroup_ok hs (allLt_iff.1 h1 e (.head _)) h2 h3 hc
  simp only [look_eq h2, ensure_ok, allB_iff, beq_iff_eq, nodupB_iff, decide_eq_true_eq, and_true] at hc
  obtain ⟨h6, h7, h8, h9⟩ := hc
  letI := tableGroup hg
  refine ⟨_, realizes hg, ⟨2, by omega⟩, no_half_of_squares ((Elt.size_eq n).trans h6) ?_⟩
  refine Nat.lt_of_lt_of_le h9 ?_
  rw [← card_mem_eq h5 h8]
  refine card_mono fun x hx => ?_
  obtain ⟨i, hi, e⟩ := exists_at0 hx
  have hi' : i < r.length := hl ▸ hi
  exact ⟨.of (at0 r i) (at0_lt h4 hi'), Elt.ext ((h7 i hi').trans e)⟩

theorem powB_eq {n e : Nat} {t v : List Nat} (h : GroupOk n e t v) (x : Elt n) (k : Nat) :
    letI := tableGroup h; (x ^ k).val = powB n e t x.val k := by
  letI := tableGroup h
  induction k with
  | zero => rfl
  | succ k ih =>
    show entry n t (x ^ k).val x.val = look n t (powB n e t x.val k) x.val
    rw [ih, look_eq h.lt_t]

theorem count_order {n e : Nat} {t v : List Nat} (h : GroupOk n e t v) {k : Nat} (hk : 0 < k) :
    letI := tableGroup h; card (fun x : Elt n => orderOf x = k) = countB n (hasOrderB n e t k) := by
  letI := tableGroup h
  rw [countB_eq_card]
  refine card_congr fun x => ?_
  rw [orderOf_eq_iff hk]
  simp only [hasOrderB, Bool.and_eq_true, beq_iff_eq, allB_iff, Bool.or_eq_true, bne_iff_ne, ← powB_eq h,
    val_eq_one h, ne_eq]
  refine and_congr_right fun _ => forall_congr' fun j => ⟨fun h1 h2 => ?_, fun h1 h2 h3 => ?_⟩
  · exact (Nat.eq_zero_or_pos j).imp id (h1 h2)
  · exact (h1 h2).resolve_left (by omega)

theorem checkSpectrum_sound {n e d k a b : Nat} {t v t' v' : List Nat}
    (hc : checkSpectrum n e d k a b t v t' v' = .ok) : SpectrumValid n k a b t t' := by
  simp only [checkSpectrum, ensure_ok, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hs, hs'⟩, ⟨⟨⟨⟨⟨⟨h1, hk⟩, _⟩, h2⟩, h3⟩, h4⟩, h5⟩, hc⟩ := hc
  obtain ⟨hg, hc⟩ := withGroup_ok hs (allLt_iff.1 h1 e (.head _)) h2 h3 hc
  obtain ⟨hg', hc⟩ := withGroup_ok hs' (allLt_iff.1 h1 d (.tail _ (.head _))) h4 h5 hc
  simp only [ensure_ok, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, and_true] at hc
  obtain ⟨⟨h6, h7⟩, h8⟩ := hc
  have h6 := (count_order hg hk).trans h6
  have h7 := (count_order hg' hk).trans h7
  refine ⟨tableGroup hg, tableGroup hg', realizes hg, realizes hg', h6, h7, fun hi => h8 ?_⟩
  rw [← h6, ← h7]
  exact @Isomorphic.order_spectrum _ _ (tableGroup hg) _ (tableGroup hg') _ hi k

theorem checkTower_sound {n e k : Nat} {t v l : List Nat} (hc : checkTower n e k t v l = .ok) :
    TowerValid n k t := by
  simp only [checkTower, ensure_ok, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨hs, hl⟩, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hc⟩ := hc
  obtain ⟨hg, hc⟩ := withGroup_ok hs (allLt_iff.1 h1 e (.head _)) h2 h3 hc
  simp only [conjB, look_eq h2, ensure_ok, allB_iff, decide_eq_true_eq, and_true] at hc
  obtain ⟨h5, h6, h7⟩ := hc
  letI := tableGroup hg
  have h8 : ∀ x : Elt n, at0 l x.val = 0 ↔ x = 1 := fun x => by
    rw [val_eq_one hg, ← beq_iff_eq, beq_iff_eq.1 (h5 x.val x.lt), beq_iff_eq]
  have hpow : ∀ (x : Elt n) (m : Nat), at0 l (x ^ m).val ≤ at0 l x.val := by
    intro x m
    induction m with
    | zero => rw [pow_zero, (h8 1).2 rfl]; exact Nat.zero_le _
    | succ m ih =>
      have h9 : at0 l (x ^ m * x).val ≤ max (at0 l (x ^ m).val) (at0 l x.val) := h6 _ (x ^ m).lt _ x.lt
      rw [pow_succ]; omega
  let H : Nat → Subgroup (Elt n) := fun i =>
    { mem := fun x => at0 l x.val ≤ i
      one_mem := by rw [(h8 1).2 rfl]; exact Nat.zero_le _
      mul_mem := fun {x y} hx hy => Nat.le_trans (h6 _ x.lt _ y.lt) (Nat.max_le.2 ⟨hx, hy⟩)
      inv_mem := fun {x} hx => by
        have h9 : x⁻¹ = x ^ (orderOf x - 1) := inv_eq_of_mul (by
          have h10 := pow_orderOf x
          have h11 := orderOf_pos x
          rw [show orderOf x = 1 + (orderOf x - 1) by omega, pow_add, pow_one] at h10
          exact h10)
        rw [h9]; exact Nat.le_trans (hpow x _) hx }
  refine ⟨_, realizes hg, derivedSeries_eq_bot_of_tower H ?_ ?_ fun i _ x y hx hy => ?_⟩
  · exact Subgroup.ext fun x => Nat.le_zero.trans (h8 x)
  · exact Subgroup.ext fun x => ⟨fun _ => trivial, fun _ => Nat.le_of_lt_succ (at0_lt h4 (hl ▸ x.lt))⟩
  · have h9 : at0 l (commutator x y).val ≤ max (at0 l x.val) (at0 l y.val) - 1 := h7 _ x.lt _ y.lt
    have hx : at0 l x.val ≤ i + 1 := hx
    have hy : at0 l y.val ≤ i + 1 := hy
    show at0 l (commutator x y).val ≤ i
    omega

/-- The statement behind a certificate. For malformed certificates it is `False`. -/
def Valid (pkg : CertPkg) : Prop :=
  match pkg.kind, pkg.fields with
  | 1, [[n, _, ab], t, _] => GroupValid n ab t
  | 2, [[n, _, k], t, _, h, _] => LagrangeValid n k t h
  | 3, [[n, _, m, _], t, _, q, _, _, h] => QuotientValid n m t q h
  | 4, [[n, _, m, k, s], t, _, a, _] => BurnsideValid n m k s t a
  | 5, [[n, k, d, s], _] => NecklaceValid n k d s
  | 6, [[n, _, p, a, m, s, _], t, _, h, h', _] => SylowValid n p a m s t h h'
  | 7, [[n, _], t, _, h] => NormalValid n t h
  | 8, [[n, _, _, _, _]] => OrderValid n
  | 9, [[n, _, k], t, _, _, r, s] => ClassesValid n k t r s
  | 10, [[n], s] => SimpleValid n s
  | 11, [[n, _, d], t, _, _, _] => NoSubgroupValid n d t
  | 12, [[n, _, _, k, a, b], t, _, t', _] => SpectrumValid n k a b t t'
  | 13, [[n, _, k], t, _, _] => TowerValid n k t
  | _, _ => False

theorem sizes_ok {l : List Nat} {k : CheckResult} (h : sizes l k = .ok) : k = .ok := (ensure_ok.1 h).2

/-- **Soundness.** An accepted certificate states a true theorem. -/
theorem check_sound (pkg : CertPkg) (h : check pkg = .ok) : Valid pkg := by
  obtain ⟨kind, fields⟩ := pkg
  unfold check at h
  simp only at h
  split at h
  · split at h
    · split at h
      · exact checkGroup_sound (sizes_ok h)
      · cases h
    · cases h
  · split at h
    · split at h
      · exact checkLagrange_sound (sizes_ok h)
      · cases h
    · cases h
  · split at h
    · split at h
      · exact checkQuotient_sound (sizes_ok h)
      · cases h
    · cases h
  · split at h
    · split at h
      · exact checkBurnside_sound (sizes_ok h)
      · cases h
    · cases h
  · split at h
    · split at h
      · exact checkNecklace_sound h
      · cases h
    · cases h
  · split at h
    · split at h
      · exact checkSylow_sound (sizes_ok h)
      · cases h
    · cases h
  · split at h
    · split at h
      · exact checkNormal_sound (sizes_ok h)
      · cases h
    · cases h
  · split at h
    · split at h
      · exact checkOrder_sound h
      · cases h
    · cases h
  · split at h
    · split at h
      · exact checkClasses_sound (sizes_ok h)
      · cases h
    · cases h
  · split at h
    · split at h
      · exact checkSimple_sound h
      · cases h
    · cases h
  · split at h
    · split at h
      · exact checkNoSubgroup_sound (sizes_ok h)
      · cases h
    · cases h
  · split at h
    · split at h
      · exact checkSpectrum_sound (sizes_ok h)
      · cases h
    · cases h
  · split at h
    · split at h
      · exact checkTower_sound (sizes_ok h)
      · cases h
    · cases h
  · cases h

/-- The checker gives the recorded code. A row is a kind, the fields, and a code. -/
def rowOk (r : Nat × List (List Nat) × Nat) : Bool := (check ⟨r.1, r.2.1⟩).code == r.2.2

/-- The numeric verdict is zero exactly for accepted certificates. -/
theorem code_eq_zero {r : CheckResult} : r.code = 0 ↔ r = .ok := by
  cases r with
  | ok => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | fault c => exact ⟨fun h => (by cases c <;> cases h), fun h => (by cases h)⟩

/-- The list of faults is complete, and different faults have different codes. -/
theorem fault_codes : (∀ c, c ∈ allFaults) ∧ (allFaults.map FaultCode.code).Nodup :=
  ⟨fun c => by cases c <;> decide, by decide +kernel⟩

end FiniteGroupsSylow
