import FiniteGroupsSylow.Group

/-!
# Orders of elements, cyclic groups, groups of prime order

The order of an element divides the order of the group, `g ^ |G| = 1`, and a group of prime order is
isomorphic to the additive group of integers modulo that prime.
-/

namespace FiniteGroupsSylow

universe u v

/-- The integers modulo `n`, written multiplicatively: `a * b` is the residue of `a + b`. -/
structure Z (n : Nat) where
  /-- The residue. -/
  val : Fin n
  deriving DecidableEq

namespace Z

variable {n : Nat}

theorem ext {a b : Z n} (h : a.val.1 = b.val.1) : a = b := by
  cases a; cases b; exact congrArg _ (Fin.ext h)

instance : Fintype (Z n) where
  elems := (List.finRange n).map Z.mk
  nodup := nodup_map_of_inj (List.nodup_finRange n) fun _ _ _ _ h => Z.mk.inj h
  complete a := List.mem_map.2 ⟨a.val, List.mem_finRange _, rfl⟩

theorem size_eq (n : Nat) : size (Z n) = n := by simp [size, Fintype.elems]

variable [NeZero n]

/-- The class of a natural number. -/
def of (n : Nat) [NeZero n] (k : Nat) : Z n := ⟨⟨k % n, Nat.mod_lt _ (Nat.pos_of_neZero n)⟩⟩

instance : Group (Z n) where
  mul a b := of n (a.val + b.val)
  one := of n 0
  inv a := of n (n - a.val)
  mul_assoc a b c := ext (by
    show ((a.val.1 + b.val.1) % n + c.val.1) % n = (a.val.1 + (b.val.1 + c.val.1) % n) % n
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc])
  one_mul a := ext (by
    show (0 % n + a.val.1) % n = a.val.1
    rw [Nat.zero_mod, Nat.zero_add, Nat.mod_eq_of_lt a.val.2])
  inv_mul a := ext (by
    show ((n - a.val.1) % n + a.val.1) % n = 0 % n
    have := a.val.2
    rw [Nat.mod_add_mod, Nat.sub_add_cancel (by omega), Nat.mod_self, Nat.zero_mod])

theorem mul_val (a b : Z n) : (a * b).val.1 = (a.val.1 + b.val.1) % n := rfl

theorem of_mul (a b : Nat) : of n a * of n b = of n (a + b) :=
  ext (by show (a % n + b % n) % n = (a + b) % n; rw [← Nat.add_mod])

theorem abelian : IsAbelian (Z n) := fun a b => ext (by rw [mul_val, mul_val, Nat.add_comm])

end Z

/-- A group is cyclic when the powers of one element are all elements. -/
def IsCyclic (G : Type u) [Group G] : Prop := ∃ g : G, ∀ x, ∃ n : Nat, x = g ^ n

theorem IsCyclic.abelian {G : Type u} [Group G] (h : IsCyclic G) : IsAbelian G := by
  obtain ⟨g, hg⟩ := h
  intro a b
  obtain ⟨m, rfl⟩ := hg a
  obtain ⟨n, rfl⟩ := hg b
  exact pow_comm g m n

section Order

variable {G : Type u} [Group G] [Fintype G]

/-- The order of an element: the least `k > 0` with `g ^ k = 1`. -/
noncomputable def orderOf (g : G) : Nat := least fun k => 0 < k ∧ g ^ k = 1

theorem exists_pow_eq_one (g : G) : ∃ k, 0 < k ∧ g ^ k = 1 := by
  refine Classical.byContradiction fun h => ?_
  have hle : ∀ i j : Fin (size G + 1), g ^ i.1 = g ^ j.1 → i.1 ≤ j.1 := by
    intro i j e
    refine Nat.not_lt.1 fun hlt => h ⟨i.1 - j.1, by omega, ?_⟩
    refine mul_left_cancel (a := g ^ j.1) ?_
    rw [← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hlt), e, mul_one]
  have := size_le_of_inj (fun i : Fin (size G + 1) => g ^ i.1)
    fun i j e => Fin.ext (Nat.le_antisymm (hle i j e) (hle j i e.symm))
  rw [size_fin] at this
  omega

theorem orderOf_spec (g : G) : IsLeast (fun k => 0 < k ∧ g ^ k = 1) (orderOf g) :=
  isLeast_least (exists_pow_eq_one g).choose_spec

theorem orderOf_pos (g : G) : 0 < orderOf g := (orderOf_spec g).1.1
theorem pow_orderOf (g : G) : g ^ orderOf g = 1 := (orderOf_spec g).1.2

omit [Fintype G] in
theorem orderOf_eq {g : G} {k : Nat} (hk : 0 < k) (h : g ^ k = 1)
    (hm : ∀ j, 0 < j → j < k → g ^ j ≠ 1) : orderOf g = k :=
  least_eq ⟨⟨hk, h⟩, fun j hj => Nat.not_lt.1 fun hlt => hm j hj.1 hlt hj.2⟩

theorem pow_mod_orderOf (g : G) (k : Nat) : g ^ (k % orderOf g) = g ^ k := by
  conv => rhs; rw [← Nat.div_add_mod k (orderOf g), pow_add, pow_mul, pow_orderOf, one_pow, one_mul]

theorem pow_eq_one_iff {g : G} {k : Nat} : g ^ k = 1 ↔ orderOf g ∣ k := by
  constructor
  · intro h
    refine Nat.dvd_of_mod_eq_zero (Classical.byContradiction fun h0 => ?_)
    have h1 := (orderOf_spec g).2 (k % orderOf g) ⟨by omega, by rw [pow_mod_orderOf, h]⟩
    exact absurd (Nat.mod_lt k (orderOf_pos g)) (Nat.not_lt.2 h1)
  · rintro ⟨j, rfl⟩
    rw [pow_mul, pow_orderOf, one_pow]

theorem orderOf_eq_one {g : G} : orderOf g = 1 ↔ g = 1 := by
  constructor
  · intro h; have := pow_orderOf g; rwa [h, pow_one] at this
  · rintro rfl; exact orderOf_eq Nat.one_pos (one_pow 1) fun j _ _ => by omega

theorem pow_inj_of_lt {g : G} {i j : Nat} (hi : i < orderOf g) (hj : j < orderOf g)
    (h : g ^ i = g ^ j) : i = j := by
  have hle : ∀ {i j : Nat}, i < orderOf g → g ^ i = g ^ j → i ≤ j := by
    intro i j hi e
    refine Nat.not_lt.1 fun hlt => ?_
    have h1 := (orderOf_spec g).2 (i - j) ⟨by omega, mul_left_cancel (a := g ^ j) (by
      rw [← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hlt), e, mul_one])⟩
    have := orderOf_pos g
    exact absurd (show orderOf g ≤ i - j from h1) (by omega)
  exact Nat.le_antisymm (hle hi h) (hle hj h.symm)

/-- The subgroup of powers of `g`. -/
def powers (g : G) : Subgroup G where
  mem x := ∃ n : Nat, x = g ^ n
  one_mem := ⟨0, rfl⟩
  mul_mem := by rintro _ _ ⟨m, rfl⟩ ⟨n, rfl⟩; exact ⟨m + n, (pow_add g m n).symm⟩
  inv_mem := by
    rintro _ ⟨m, rfl⟩
    refine ⟨m * (orderOf g - 1), inv_eq_of_mul ?_⟩
    have := orderOf_pos g
    rw [← pow_add, pow_eq_one_iff]
    exact ⟨m, by rw [Nat.mul_comm (orderOf g) m, show orderOf g = orderOf g - 1 + 1 by omega,
      Nat.mul_succ, Nat.add_comm]; simp⟩

theorem mem_powers (g : G) : (powers g).mem g := ⟨1, (pow_one g).symm⟩

theorem powers_le {g : G} {H : Subgroup G} (h : H.mem g) : powers g ≤ H := by
  rintro _ ⟨n, rfl⟩; exact H.pow_mem h n

/-- The powers of `g` form a subgroup whose order is the order of `g`. -/
theorem order_powers (g : G) : (powers g).order = orderOf g := by
  have h : (powers g).order = card fun _ : Fin (orderOf g) => True := by
    refine (card_eq_of_bij (fun i : Fin (orderOf g) => g ^ i.1) (fun i _ => ⟨i.1, rfl⟩)
      (fun i j _ _ e => Fin.ext (pow_inj_of_lt i.2 j.2 e)) ?_).symm
    rintro _ ⟨n, rfl⟩
    exact ⟨⟨n % orderOf g, Nat.mod_lt _ (orderOf_pos g)⟩, trivial, pow_mod_orderOf g n⟩
  rw [h, card_univ, size_fin]

/-- The order of an element divides the order of the group. -/
theorem orderOf_dvd_size (g : G) : orderOf g ∣ size G := order_powers g ▸ (powers g).order_dvd

/-- `g ^ |G| = 1`. -/
theorem pow_size (g : G) : g ^ size G = 1 := pow_eq_one_iff.2 (orderOf_dvd_size g)

theorem orderOf_dvd_order {H : Subgroup G} {g : G} (h : H.mem g) : orderOf g ∣ H.order :=
  order_powers g ▸ Subgroup.order_dvd_of_le (powers_le h)

theorem orderOf_of_prime {p : Nat} (hp : IsPrime p) {g : G} (h : g ^ p = 1) (h1 : g ≠ 1) :
    orderOf g = p :=
  (hp.2 _ (pow_eq_one_iff.1 h)).resolve_left fun h => h1 (orderOf_eq_one.1 h)

/-- An element of full order generates the group. -/
theorem isCyclic_of_orderOf {g : G} (h : orderOf g = size G) : IsCyclic G := by
  have := Subgroup.eq_top_of_order ((order_powers g).trans h)
  exact ⟨g, fun x => by have hx : (powers g).mem x := this ▸ trivial; exact hx⟩

/-- A cyclic group with `n` elements is isomorphic to the integers modulo `n`. -/
theorem IsCyclic.iso (h : IsCyclic G) [NeZero (size G)] : Isomorphic G (Z (size G)) := by
  obtain ⟨g, hg⟩ := h
  have ho : orderOf g = size G := by
    rw [← order_powers, ← Subgroup.order_top]
    exact congrArg _ (Subgroup.ext fun x => ⟨fun _ => trivial, fun _ => hg x⟩)
  refine ⟨(Iso.ofBijective (G := Z (size G)) ⟨fun i => g ^ i.val.1, fun a b => ?_⟩ ?_ ?_).symm⟩
  · rw [Z.mul_val, ← pow_add]
    have := pow_mod_orderOf g (a.val.1 + b.val.1)
    rwa [ho] at this
  · intro a b e
    exact Z.ext (pow_inj_of_lt (by rw [ho]; exact a.val.2) (by rw [ho]; exact b.val.2) e)
  · intro y
    obtain ⟨n, rfl⟩ := hg y
    refine ⟨Z.of _ n, ?_⟩
    have := pow_mod_orderOf g n
    rwa [ho] at this

theorem exists_ne_one (h : 1 < size G) : ∃ g : G, g ≠ 1 := by
  refine Classical.byContradiction fun hn => ?_
  have := (size_eq_one_iff (1 : G)).2 fun x => Classical.byContradiction fun hx => hn ⟨x, hx⟩
  omega

/-- A group of prime order is cyclic, generated by every element other than `1`. -/
theorem isCyclic_of_prime (hp : IsPrime (size G)) : IsCyclic G := by
  obtain ⟨g, hg⟩ := exists_ne_one hp.1
  exact isCyclic_of_orderOf (orderOf_of_prime hp (pow_size g) hg)

/-- **Groups of prime order.** Such a group is isomorphic to the integers modulo `p`. -/
theorem prime_order_iso {p : Nat} [NeZero p] (hp : IsPrime p) (h : size G = p) :
    Isomorphic G (Z p) := by
  subst h; exact (isCyclic_of_prime hp).iso

end Order

theorem orderOf_map_of_inj {G : Type u} {H : Type v} [Group G] [Fintype G] [Group H] [Fintype H]
    (f : Hom G H) (hf : ∀ a b, f a = f b → a = b) (g : G) : orderOf (f g) = orderOf g := by
  refine orderOf_eq (orderOf_pos g) (by rw [← f.map_pow, pow_orderOf, f.map_one]) fun j h0 hj h => ?_
  rw [← f.map_pow, ← f.map_one] at h
  exact absurd (Nat.le_of_dvd h0 (pow_eq_one_iff.1 (hf _ _ h))) (Nat.not_le.2 hj)

/-- Isomorphic groups have the same number of elements of each order. -/
theorem Isomorphic.order_spectrum {G : Type u} {H : Type v} [Group G] [Fintype G] [Group H]
    [Fintype H] (h : Isomorphic G H) (k : Nat) :
    card (fun g : G => orderOf g = k) = card fun g : H => orderOf g = k := by
  obtain ⟨e⟩ := h
  have ho := orderOf_map_of_inj e.toHom fun _ _ => e.injective
  refine card_eq_of_bij e.toFun (fun g hg => (ho g).trans hg) (fun _ _ _ _ => e.injective)
    fun y hy => ⟨e.invFun y, ?_, e.right_inv y⟩
  rw [← ho]; exact (congrArg orderOf (e.right_inv y)).trans hy

end FiniteGroupsSylow
