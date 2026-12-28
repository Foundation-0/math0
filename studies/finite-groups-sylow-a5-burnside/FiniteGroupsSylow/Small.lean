import FiniteGroupsSylow.Alternating

/-!
# Small groups

The converse of Lagrange's theorem and its smallest failure, the smallest group that is not abelian,
dihedral groups, and the two groups of order eight that are not abelian.
-/

namespace FiniteGroupsSylow

universe u

open Subgroup

/-! ## The converse of Lagrange's theorem -/

/-- Every divisor of the order is the order of a subgroup. -/
def LagrangeConverse (G : Type u) [Group G] [Fintype G] : Prop :=
  ∀ d, d ∣ size G → ∃ H : Subgroup G, H.order = d

/-- Below 12, a divisor of `n` other than `n` itself is a prime power. -/
theorem divisors_below_12 : ∀ n, n < 12 → ∀ d, d < n → d ∣ n →
    ∃ p, p < 8 ∧ IsPrime p ∧ ∃ a, a < 4 ∧ d = p ^ a := by decide +kernel

/-- Every group with fewer than 12 elements satisfies the converse of Lagrange's theorem. -/
theorem lagrangeConverse_below_12 {G : Type u} [Group G] [Fintype G] (h : size G < 12) :
    LagrangeConverse G := by
  intro d hd
  rcases Nat.lt_or_eq_of_le (Nat.le_of_dvd (size_pos (1 : G)) hd) with hlt | rfl
  · obtain ⟨p, _, hp, a, _, rfl⟩ := divisors_below_12 _ h d hlt hd
    exact sylow_one hp hd
  · exact ⟨top G, order_top⟩

theorem not_lagrangeConverse_A4 : ¬ LagrangeConverse (Alt 4) := fun h =>
  (h 6 (by rw [size_A4]; decide)).elim no_order_six_A4

/-- **12 is the smallest order at which the converse of Lagrange's theorem fails.** -/
theorem minimal_lagrangeConverse_failure :
    (∀ (G : Type u) [Group G] [Fintype G], size G < 12 → LagrangeConverse G) ∧
    size (Alt 4) = 12 ∧ 6 ∣ size (Alt 4) ∧ ∀ H : Subgroup (Alt 4), H.order ≠ 6 :=
  ⟨fun _ _ _ => lagrangeConverse_below_12, size_A4, by rw [size_A4]; decide, no_order_six_A4⟩

/-! ## The smallest group that is not abelian -/

theorem abelian_of_size_one {G : Type u} [Group G] [Fintype G] (h : size G = 1) : IsAbelian G := by
  intro a b
  have h1 := (size_eq_one_iff (1 : G)).1 h
  rw [h1 a, h1 b]

/-- Every group with at most five elements is abelian. -/
theorem abelian_of_size_le_five {G : Type u} [Group G] [Fintype G] (h : size G ≤ 5) : IsAbelian G := by
  have key : ∀ n, n < 6 → n = 0 ∨ n = 1 ∨ n = 2 ^ 2 ∨ IsPrime n := by decide +kernel
  rcases key _ (Nat.lt_succ_of_le h) with h1 | h1 | h1 | h1
  · exact absurd (size_pos (1 : G)) (by omega)
  · exact abelian_of_size_one h1
  · exact abelian_of_prime_sq (by decide) h1
  · exact (isCyclic_of_prime h1).abelian

theorem not_abelian_S3 : ¬ IsAbelian (Perm (Fin 3)) := fun h => by
  have := congrArg (fun s : Perm (Fin 3) => s 0) (h (Perm.swap 0 1) (Perm.swap 1 2))
  exact absurd this (by decide +kernel)

/-- **6 is the smallest order of a group that is not abelian**, attained by `S_3`. -/
theorem minimal_nonabelian :
    (∀ (G : Type u) [Group G] [Fintype G], size G < 6 → IsAbelian G) ∧
    size (Perm (Fin 3)) = 6 ∧ ¬ IsAbelian (Perm (Fin 3)) :=
  ⟨fun _ _ _ h => abelian_of_size_le_five (by omega), size_perm_fin 3, not_abelian_S3⟩

/-! ## Dihedral groups -/

/-- The dihedral group with `2 n` elements: `x ↦ rot + x` and `x ↦ rot - x` on the integers
modulo `n`. -/
structure Dih (n : Nat) where
  /-- The rotation part. -/
  rot : Z n
  /-- Whether the element is a reflection. -/
  flip : Bool
  deriving DecidableEq

namespace Dih

variable {n : Nat}

instance : Fintype (Dih n) where
  elems := (Fintype.elems (α := Z n)).map (⟨·, false⟩) ++ (Fintype.elems (α := Z n)).map (⟨·, true⟩)
  nodup := by
    refine List.nodup_append.2 ⟨nodup_map_of_inj Fintype.nodup fun _ _ _ _ h => (Dih.mk.inj h).1,
      nodup_map_of_inj Fintype.nodup fun _ _ _ _ h => (Dih.mk.inj h).1, ?_⟩
    intro a ha b hb e
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 ha
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hb
    cases e
  complete := fun
    | ⟨a, false⟩ => List.mem_append.2 (.inl (List.mem_map.2 ⟨a, Fintype.complete a, rfl⟩))
    | ⟨a, true⟩ => List.mem_append.2 (.inr (List.mem_map.2 ⟨a, Fintype.complete a, rfl⟩))

/-- A sum over the dihedral group splits into rotations and reflections. -/
theorem sum_eq (f : Dih n → Nat) : sum f = (sum fun a : Z n => f ⟨a, false⟩) + sum fun a => f ⟨a, true⟩ := by
  simp only [sum, Fintype.elems, List.map_append, List.map_map, List.sum_append]
  rfl

theorem size_eq (n : Nat) : size (Dih n) = 2 * n := by
  have := Z.size_eq n
  simp only [size] at this ⊢
  simp only [show Fintype.elems (α := Dih n) = (Fintype.elems (α := Z n)).map (⟨·, false⟩) ++
    (Fintype.elems (α := Z n)).map (⟨·, true⟩) from rfl, List.length_append, List.length_map, this]
  omega

variable [NeZero n]

/-- Inverts when the flag is set. -/
def twist (s : Bool) (a : Z n) : Z n := if s then a⁻¹ else a

theorem twist_mul (s : Bool) (a b : Z n) : twist s (a * b) = twist s a * twist s b := by
  cases s with
  | false => rfl
  | true => exact (mul_inv_rev a b).trans (Z.abelian _ _)

theorem twist_twist (s t : Bool) (a : Z n) : twist s (twist t a) = twist (s ^^ t) a := by
  cases s <;> cases t <;> simp [twist]

instance : Group (Dih n) where
  mul a b := ⟨a.rot * twist a.flip b.rot, a.flip ^^ b.flip⟩
  one := ⟨1, false⟩
  inv a := ⟨twist (!a.flip) a.rot, a.flip⟩
  mul_assoc a b c := by
    show Dih.mk _ _ = Dih.mk _ _
    rw [Dih.mk.injEq]
    refine ⟨?_, Bool.xor_assoc ..⟩
    show a.rot * twist a.flip b.rot * twist (a.flip ^^ b.flip) c.rot =
      a.rot * twist a.flip (b.rot * twist b.flip c.rot)
    rw [twist_mul, twist_twist, mul_assoc]
  one_mul a := by
    show Dih.mk (1 * twist false a.rot) (false ^^ a.flip) = a
    rw [one_mul, Bool.false_xor]; rfl
  inv_mul a := by
    show Dih.mk (twist (!a.flip) a.rot * twist a.flip a.rot) (a.flip ^^ a.flip) = Dih.mk 1 false
    rw [Bool.xor_self]
    cases h : a.flip <;> simp [twist]

theorem mul_rot (a b : Dih n) : (a * b).rot = a.rot * twist a.flip b.rot := rfl
theorem mul_flip (a b : Dih n) : (a * b).flip = (a.flip ^^ b.flip) := rfl

/-- The dihedral group acts on the integers modulo `n`. -/
def action (n : Nat) [NeZero n] : GroupAction (Dih n) (Z n) where
  smul g x := g.rot * twist g.flip x
  one_smul x := one_mul x
  mul_smul a b x := by rw [mul_rot, mul_flip, twist_mul, twist_twist, mul_assoc]

end Dih

/-! ## The two groups of order eight that are not abelian -/

/-- The quaternion group: `(a, b)` stands for `i ^ a * j ^ b`, with `i⁴ = 1`, `j² = i²` and
`j i = i⁻¹ j`. -/
structure Q8 where
  /-- The exponent of `i`. -/
  i : Fin 4
  /-- The exponent of `j`. -/
  j : Bool
  deriving DecidableEq

namespace Q8

instance : Fintype Q8 where
  elems := (List.finRange 4).flatMap fun a => [⟨a, false⟩, ⟨a, true⟩]
  nodup := by decide +kernel
  complete := by rintro ⟨a, b⟩; revert a b; decide +kernel

theorem size_eq : size Q8 = 8 := rfl

/-- The product. -/
def mul (a b : Q8) : Q8 :=
  ⟨a.i + (if a.j then -b.i else b.i) + (if a.j && b.j then 2 else 0), a.j ^^ b.j⟩

/-- The inverse. -/
def inv (a : Q8) : Q8 := if a.j then ⟨a.i + 2, true⟩ else ⟨-a.i, false⟩

/-- A decidable statement about all elements. -/
theorem forall_iff {p : Q8 → Prop} : (∀ a, p a) ↔ ∀ a, a ∈ Fintype.elems (α := Q8) → p a :=
  ⟨fun h a _ => h a, fun h a => h a (Fintype.complete a)⟩

instance {p : Q8 → Prop} [DecidablePred p] : Decidable (∀ a, p a) := decidable_of_iff _ forall_iff.symm

instance : Group Q8 where
  mul := mul
  one := ⟨0, false⟩
  inv := inv
  mul_assoc := by
    show ∀ a b c : Q8, mul (mul a b) c = mul a (mul b c)
    decide +kernel
  one_mul := by
    show ∀ a : Q8, mul ⟨0, false⟩ a = a
    decide +kernel
  inv_mul := by
    show ∀ a : Q8, mul (inv a) a = ⟨0, false⟩
    decide +kernel

end Q8

/-- The dihedral group of order eight. -/
abbrev D4 : Type := Dih 4

theorem size_D4 : size D4 = 8 := Dih.size_eq 4

/-- A decidable form of `orderOf g = k`. -/
theorem orderOf_eq_iff {G : Type u} [Group G] [Fintype G] {g : G} {k : Nat} (hk : 0 < k) :
    orderOf g = k ↔ g ^ k = 1 ∧ ∀ j, j < k → 0 < j → g ^ j ≠ 1 := by
  constructor
  · rintro rfl
    refine ⟨pow_orderOf g, fun j h1 h2 h3 => ?_⟩
    exact absurd (Nat.le_of_dvd h2 (pow_eq_one_iff.1 h3)) (Nat.not_le.2 h1)
  · rintro ⟨h1, h2⟩
    exact orderOf_eq hk h1 fun j h3 h4 => h2 j h4 h3

theorem card_orderOf {G : Type u} [Group G] [Fintype G] [DecidableEq G] {k : Nat} (hk : 0 < k) :
    card (fun g : G => orderOf g = k) = count fun g : G => g ^ k = 1 ∧ ∀ j, j < k → 0 < j → g ^ j ≠ 1 :=
  (card_congr fun _ => orderOf_eq_iff hk).trans (card_eq_count _)

/-- **`Q_8`** has one element of order `1`, one of order `2` and six of order `4`. -/
theorem spectrum_Q8 : card (fun g : Q8 => orderOf g = 1) = 1 ∧ card (fun g : Q8 => orderOf g = 2) = 1 ∧
    card (fun g : Q8 => orderOf g = 4) = 6 := by
  rw [card_orderOf (by decide), card_orderOf (by decide), card_orderOf (by decide)]
  decide +kernel

/-- **`D_4`** has one element of order `1`, five of order `2` and two of order `4`. -/
theorem spectrum_D4 : card (fun g : D4 => orderOf g = 1) = 1 ∧ card (fun g : D4 => orderOf g = 2) = 5 ∧
    card (fun g : D4 => orderOf g = 4) = 2 := by
  rw [card_orderOf (by decide), card_orderOf (by decide), card_orderOf (by decide)]
  decide +kernel

theorem not_abelian_Q8 : ¬ IsAbelian Q8 := fun h =>
  absurd (h ⟨1, false⟩ ⟨0, true⟩) (by decide +kernel)

theorem not_abelian_D4 : ¬ IsAbelian D4 := fun h =>
  absurd (h ⟨Z.of 4 1, false⟩ ⟨Z.of 4 0, true⟩) (by decide +kernel)

/-- **`Q_8` and `D_4` are not isomorphic**, although both have order `8` and neither is abelian. -/
theorem not_isomorphic_Q8_D4 : ¬ Isomorphic Q8 D4 := fun h => by
  have := h.order_spectrum 2
  rw [spectrum_Q8.2.1, spectrum_D4.2.1] at this
  exact absurd this (by decide)

end FiniteGroupsSylow
