import FiniteGroupsSylow.Solvable

/-!
# Simplicity from class sizes, `A_5`, and `A_4`

A normal subgroup is a union of conjugacy classes, so its order is a sum of class sizes that
contains the class of `1`. For `A_5` the class sizes are `1, 15, 20, 12, 12`, and no such sum is a
divisor of 60 other than `1` and `60`. The classes are computed by the kernel from a list of all
permutations. `A_4` has a normal subgroup of order 4 and no subgroup of order 6.
-/

namespace FiniteGroupsSylow

universe u

open Subgroup

/-! ## Sums of class sizes -/

/-- All sums of sublists. -/
def subsums : List Nat → List Nat
  | [] => [0]
  | a :: l => subsums l ++ (subsums l).map (a + ·)

/-- No sum of `1` and some of the numbers divides `n`, except `1` and `n` itself. -/
def NoDivisorSum (n : Nat) (l : List Nat) : Prop := ∀ t, t ∈ subsums l → 1 + t ∣ n → 1 + t = 1 ∨ 1 + t = n

instance (n : Nat) (l : List Nat) : Decidable (NoDivisorSum n l) :=
  inferInstanceAs (Decidable (∀ t, t ∈ subsums l → 1 + t ∣ n → 1 + t = 1 ∨ 1 + t = n))

section Classes

variable {G : Type u} [Group G]

/-- The list `r` meets every conjugacy class other than the class of `1` exactly once, and `l` lists
the sizes of these classes. -/
def HasClassSizes (G : Type u) [Group G] [Fintype G] (l : List Nat) : Prop :=
  ∃ r : List G, r.map (fun x => card (conjClass x)) = l ∧ (∀ x, x = 1 ∨ ∃ y, y ∈ r ∧ conjClass y x) ∧
    (∀ y, y ∈ r → y ≠ 1) ∧ r.Pairwise fun x y => ¬ conjClass x y

theorem conjClass_trans {x y z : G} (h : conjClass x y) (h' : conjClass y z) : conjClass x z := by
  obtain ⟨g, rfl⟩ := h
  obtain ⟨k, rfl⟩ := h'
  exact ⟨k * g, (conjAction G).mul_smul k g x⟩

theorem conjClass_symm {x y : G} (h : conjClass x y) : conjClass y x := by
  obtain ⟨g, rfl⟩ := h
  exact ⟨g⁻¹, by rw [← (conjAction G).mul_smul, inv_mul, (conjAction G).one_smul]⟩

theorem conjClass_refl (x : G) : conjClass x x := ⟨1, (conjAction G).one_smul x⟩

theorem normal_mem_conj {N : Subgroup G} (hN : N.Normal) {x y : G} (h : conjClass x y) :
    N.mem y ↔ N.mem x := by
  have : ∀ {x y}, conjClass x y → N.mem x → N.mem y := by
    rintro x _ ⟨g, rfl⟩ hx; exact hN.conj_mem x hx g
  exact ⟨this (conjClass_symm h), this h⟩

variable [Fintype G]

/-- A normal subgroup meets the listed classes in a sum of some of their sizes. -/
theorem card_normal_classes {N : Subgroup G} (hN : N.Normal) (r : List G)
    (hr : r.Pairwise fun x y => ¬ conjClass x y) :
    card (fun x => N.mem x ∧ ∃ y, y ∈ r ∧ conjClass y x) ∈ subsums (r.map fun x => card (conjClass x)) := by
  induction r with
  | nil => rw [card_empty (by simp)]; exact .head _
  | cons a r ih =>
    rw [List.pairwise_cons] at hr
    have h1 : card (fun x => N.mem x ∧ ∃ y, y ∈ a :: r ∧ conjClass y x) =
        card (fun x => N.mem x ∧ conjClass a x) + card (fun x => N.mem x ∧ ∃ y, y ∈ r ∧ conjClass y x) := by
      rw [← card_or_disjoint]
      · refine card_congr fun x => ?_
        rw [← and_or_left]
        refine and_congr_right fun _ => ⟨?_, ?_⟩
        · rintro ⟨y, hy, h⟩
          cases hy with
          | head => exact .inl h
          | tail _ hy => exact .inr ⟨y, hy, h⟩
        · rintro (h | ⟨y, hy, h⟩)
          · exact ⟨a, .head _, h⟩
          · exact ⟨y, .tail _ hy, h⟩
      · rintro x ⟨_, h⟩ ⟨_, y, hy, h'⟩
        exact hr.1 y hy (conjClass_trans h (conjClass_symm h'))
    rw [h1, List.map_cons, subsums, List.mem_append]
    by_cases ha : N.mem a
    · refine .inr (List.mem_map.2 ⟨_, ih hr.2, congrArg (· + _) ?_⟩)
      exact card_congr fun x => ⟨fun h => ⟨(normal_mem_conj hN h).2 ha, h⟩, And.right⟩
    · refine .inl ?_
      rw [card_empty (s := fun x => N.mem x ∧ conjClass a x)
        fun x hx => ha ((normal_mem_conj hN hx.2).1 hx.1), Nat.zero_add]
      exact ih hr.2

/-- The order of a normal subgroup is `1` plus a sum of class sizes. -/
theorem order_normal_mem_subsums {l : List Nat} (h : HasClassSizes G l) {N : Subgroup G}
    (hN : N.Normal) : ∃ t, t ∈ subsums l ∧ N.order = 1 + t := by
  obtain ⟨r, rfl, hc, h1, hp⟩ := h
  refine ⟨_, card_normal_classes hN r hp, ?_⟩
  rw [← card_eq_one (1 : G), ← card_or_disjoint]
  · refine card_congr fun x => ⟨fun hx => (hc x).imp id fun h => ⟨hx, h⟩, ?_⟩
    rintro (rfl | h)
    · exact N.one_mem
    · exact h.1
  · rintro x rfl ⟨_, y, hy, h'⟩
    obtain ⟨g, e⟩ := conjClass_symm h'
    refine h1 y hy ?_
    rw [← e]; show g * 1 * g⁻¹ = 1; simp

/-- **Simplicity from class sizes.** -/
theorem simple_of_class_sizes {l : List Nat} (h : HasClassSizes G l) (h1 : 1 < size G)
    (hl : NoDivisorSum (size G) l) : IsSimple G := by
  refine ⟨exists_ne_one h1, fun N hN => ?_⟩
  obtain ⟨t, ht, e⟩ := order_normal_mem_subsums h hN
  exact (hl t ht (e ▸ N.order_dvd)).imp (fun h => eq_bot_of_order (e.trans h))
    fun h => eq_top_of_order (e.trans h)

/-- The class sizes and the class of `1` add up to the order of the group. -/
theorem HasClassSizes.sum_eq {l : List Nat} (h : HasClassSizes G l) : 1 + l.sum = size G := by
  obtain ⟨r, rfl, hc, h1, hp⟩ := h
  have key : ∀ r : List G, r.Pairwise (fun x y => ¬ conjClass x y) →
      card (fun x => ∃ y, y ∈ r ∧ conjClass y x) = (r.map fun x => card (conjClass x)).sum := by
    intro r
    induction r with
    | nil => intro _; exact card_empty (by simp)
    | cons a r ih =>
      intro hr
      rw [List.pairwise_cons] at hr
      rw [List.map_cons, List.sum_cons, ← ih hr.2, ← card_or_disjoint]
      · exact card_congr fun x => by simp [List.mem_cons, exists_eq_or_imp]
      · rintro x h ⟨y, hy, h'⟩
        exact hr.1 y hy (conjClass_trans h (conjClass_symm h'))
  rw [← key r hp, ← card_univ, ← card_eq_one (1 : G), ← card_or_disjoint]
  · exact card_congr fun x => ⟨fun _ => trivial, fun _ => hc x⟩
  · rintro x rfl ⟨y, hy, h'⟩
    obtain ⟨g, e⟩ := conjClass_symm h'
    refine h1 y hy ?_
    rw [← e]; show g * 1 * g⁻¹ = 1; simp

end Classes

/-! ## A computable list of all permutations -/

/-- All permutations of `n` points: a permutation of the first points followed by a transposition
that moves the last point to its place. -/
def permList : (n : Nat) → List (Perm (Fin n))
  | 0 => [1]
  | n + 1 => (List.finRange (n + 1)).flatMap fun i =>
      (permList n).map fun t => Perm.swap (Fin.last n) i * extend t

theorem mem_permList {n : Nat} (s : Perm (Fin n)) : s ∈ permList n := by
  induction n with
  | zero => exact List.mem_singleton.2 (Perm.ext fun i => i.elim0)
  | succ n ih =>
    let w := Perm.swap (Fin.last n) (s (Fin.last n))
    have hw : w * w = 1 := Perm.ext (Perm.swapFun_swapFun _ _)
    obtain ⟨t, ht⟩ := (mem_stabilizer_last (w * s)).1 (by
      show w (s (Fin.last n)) = Fin.last n
      simp only [w, Perm.swap_apply]; grind)
    refine List.mem_flatMap.2 ⟨s (Fin.last n), List.mem_finRange _, List.mem_map.2 ⟨t, ih t, ?_⟩⟩
    show w * extend t = s
    rw [ht, ← mul_assoc, hw, one_mul]

/-- The images of the points as digits of one number. Different permutations have different codes. -/
def code {n : Nat} (s : Perm (Fin n)) : Nat :=
  (List.finRange n).foldl (fun c i => c * n + (s i).1) 0

theorem code_injective {n : Nat} {s t : Perm (Fin n)} (h : code s = code t) : s = t := by
  have key : ∀ (l : List (Fin n)) (c d : Nat),
      l.foldl (fun c i => c * n + (s i).1) c = l.foldl (fun c i => c * n + (t i).1) d →
      c = d ∧ ∀ i, i ∈ l → s i = t i := by
    intro l
    induction l with
    | nil => intro c d h; exact ⟨h, by simp⟩
    | cons a l ih =>
      intro c d h
      obtain ⟨h1, h2⟩ := ih _ _ h
      have h3 := congrArg (· % n) h1
      have h4 := congrArg (· / n) h1
      simp only [Nat.mul_add_mod_of_lt (s a).2, Nat.mul_add_mod_of_lt (t a).2] at h3
      have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) a.2
      simp only [Nat.mul_comm _ n, Nat.mul_add_div hn, Nat.div_eq_of_lt (s a).2,
        Nat.div_eq_of_lt (t a).2, Nat.add_zero] at h4
      refine ⟨h4, fun i hi => ?_⟩
      cases hi with
      | head => exact Fin.ext h3
      | tail _ hi => exact h2 i hi
  exact Perm.ext fun i => (key _ _ _ h).2 i (List.mem_finRange i)

/-- Removes repeated entries. -/
def dedup : List Nat → List Nat
  | [] => []
  | a :: l => if l.contains a then dedup l else a :: dedup l

theorem mem_dedup {l : List Nat} {x : Nat} : x ∈ dedup l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedup]
  | cons a l ih =>
    by_cases h : a ∈ l
    · simp only [dedup, List.contains_iff_mem, h, ↓reduceIte, ih, List.mem_cons]
      exact ⟨.inr, by rintro (rfl | h'); exact h; exact h'⟩
    · simp [dedup, h, ih]

theorem nodup_dedup (l : List Nat) : (dedup l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    by_cases h : a ∈ l
    · simpa [dedup, h] using ih
    · simpa [dedup, h, mem_dedup] using ih

/-- Counting the image of a map through codes: `L` lists the source, and `c` is injective. -/
theorem card_image_codes {α β : Type u} [Fintype β] (L : List α) (hL : ∀ a, a ∈ L) (f : α → β)
    (c : β → Nat) (hc : ∀ x y, c x = c y → x = y) :
    card (fun y => ∃ a, f a = y) = (dedup (L.map fun a => c (f a))).length := by
  obtain ⟨m, hn, hl, hm⟩ := exists_list fun y => ∃ a, f a = y
  rw [← hl, ← List.length_map (f := c)]
  have h1 : (m.map c).Nodup := nodup_map_of_inj hn fun x y _ _ => hc x y
  have h2 : ∀ k, k ∈ m.map c ↔ k ∈ dedup (L.map fun a => c (f a)) := by
    intro k
    rw [mem_dedup]
    constructor
    · intro hk
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hk
      obtain ⟨a, rfl⟩ := (hm y).1 hy
      exact List.mem_map.2 ⟨a, hL a, rfl⟩
    · intro hk
      obtain ⟨a, _, rfl⟩ := List.mem_map.1 hk
      exact List.mem_map_of_mem ((hm _).2 ⟨a, rfl⟩)
  exact Nat.le_antisymm (h1.length_le_of_subset fun k => (h2 k).1)
    ((nodup_dedup _).length_le_of_subset fun k => (h2 k).2)

instance {n : Nat} (s : Perm (Fin n)) : Decidable ((alternating n).mem s) :=
  inferInstanceAs (Decidable (sgn s = false))

/-- All even permutations of `n` points. -/
def altList (n : Nat) : List (Alt n) :=
  (permList n).filterMap fun s => if h : sgn s = false then some ⟨s, h⟩ else none

theorem mem_altList {n : Nat} (s : Alt n) : s ∈ altList n :=
  List.mem_filterMap.2 ⟨s.1, mem_permList _, by simp [show sgn s.1 = false from s.2]⟩

/-- The code of an even permutation. -/
def altCode {n : Nat} (s : Alt n) : Nat := code s.1

theorem altCode_injective {n : Nat} (s t : Alt n) (h : altCode s = altCode t) : s = t :=
  Subtype.ext (code_injective h)

/-- The codes of the conjugates of `x`. -/
def classCodes {n : Nat} (x : Alt n) : List Nat := (altList n).map fun g => altCode (g * x * g⁻¹)

theorem card_conjClass_alt {n : Nat} (x : Alt n) : card (conjClass x) = (dedup (classCodes x)).length :=
  card_image_codes (altList n) mem_altList (fun g => g * x * g⁻¹) altCode altCode_injective

theorem conjClass_alt {n : Nat} {x y : Alt n} : conjClass x y ↔ altCode y ∈ classCodes x := by
  constructor
  · rintro ⟨g, rfl⟩; exact List.mem_map.2 ⟨g, mem_altList g, rfl⟩
  · intro h
    obtain ⟨g, _, e⟩ := List.mem_map.1 h
    exact ⟨g, altCode_injective _ _ e⟩

/-- A computable test for the class sizes of an alternating group. The list `r` holds one
representative of each class other than the class of `1`. -/
def classTest {n : Nat} (r : List (Alt n)) (l : List Nat) : Bool :=
  let c := r.map classCodes
  c.map (fun x => (dedup x).length) == l &&
  (altList n).all (fun x => altCode x == altCode (1 : Alt n) || c.any (·.contains (altCode x))) &&
  r.all (fun y => altCode y != altCode (1 : Alt n)) &&
  decide (r.Pairwise fun x y => (classCodes x).contains (altCode y) = false)

theorem hasClassSizes_of_test {n : Nat} {r : List (Alt n)} {l : List Nat} (h : classTest r l = true) :
    HasClassSizes (Alt n) l := by
  simp only [classTest, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true, List.any_eq_true,
    List.contains_iff_mem, bne_iff_ne, decide_eq_true_eq, List.map_map] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨r, ?_, fun x => ?_, fun y hy e => h3 y hy (congrArg altCode e), ?_⟩
  · rw [← h1]; exact List.map_congr_left fun x _ => card_conjClass_alt x
  · refine (h2 x (mem_altList x)).imp (altCode_injective _ _) fun ⟨c, hc, hx⟩ => ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hc
    exact ⟨y, hy, conjClass_alt.2 hx⟩
  · refine h4.imp fun {x y} h' hxy => ?_
    have := List.contains_iff_mem.2 (conjClass_alt.1 hxy)
    rw [h'] at this; cases this

/-! ## Three-cycles -/

section ThreeCycles

variable {n : Nat}

/-- The cycle `a → b → c → a`. -/
def threeCycle (a b c : Fin n) : Perm (Fin n) := Perm.swap a b * Perm.swap b c

theorem threeCycle_apply {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    threeCycle a b c a = b ∧ threeCycle a b c b = c ∧ threeCycle a b c c = a := by
  simp only [threeCycle, Perm.mul_apply, Perm.swap_apply]; grind

theorem conj_swap (g : Perm (Fin n)) (a b : Fin n) :
    g * Perm.swap a b * g⁻¹ = Perm.swap (g a) (g b) := by
  refine Perm.ext fun x => ?_
  show g (Perm.swap a b (g⁻¹ x)) = _
  have h1 : ∀ y, g⁻¹ x = y ↔ x = g y := fun y =>
    ⟨fun h => by rw [← h, Perm.apply_inv_self], fun h => by rw [h, Perm.inv_apply_self]⟩
  simp only [Perm.swap_apply, h1]
  split
  · rfl
  · split
    · rfl
    · exact Perm.apply_inv_self g x

theorem conj_threeCycle (g : Perm (Fin n)) (a b c : Fin n) :
    g * threeCycle a b c * g⁻¹ = threeCycle (g a) (g b) (g c) := by
  rw [threeCycle, threeCycle, ← conj_swap, ← conj_swap]; simp [mul_assoc]

/-- A cycle of length three. -/
def IsThreeCycle (s : Perm (Fin n)) : Prop := ∃ a b c, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ s = threeCycle a b c

/-- Cycles of length three are even: the sign of `s` is the sign of `s³ = 1`. -/
theorem IsThreeCycle.mem_alternating {s : Perm (Fin n)} (h : IsThreeCycle s) : (alternating n).mem s := by
  obtain ⟨a, b, c, h1, h2, h3, rfl⟩ := h
  have h4 : threeCycle a b c * (threeCycle a b c * threeCycle a b c) = 1 := by
    refine Perm.ext fun x => ?_
    simp only [threeCycle, Perm.mul_apply, Perm.swap_apply, Perm.one_apply]; grind
  have h5 := congrArg sgn h4
  rw [sgn_mul, sgn_mul, show sgn (1 : Perm (Fin n)) = false from (sgnHom n).map_one] at h5
  show sgn _ = false
  cases h6 : sgn (threeCycle a b c) with
  | false => rfl
  | true => rw [h6] at h5; exact absurd h5 (by decide)

/-- The subgroup of `A_n` generated by the cycles of length three is normal. -/
theorem normal_closure_threeCycles (n : Nat) :
    (closure fun s : Alt n => IsThreeCycle s.1).Normal := by
  refine normal_iff_conj.2 fun g => ?_
  have key : ∀ g : Alt n, (closure fun s : Alt n => IsThreeCycle s.1) ≤
      (closure fun s : Alt n => IsThreeCycle s.1).conj g := by
    intro g
    refine closure_le ?_
    rintro s ⟨a, b, c, h1, h2, h3, e⟩
    refine mem_closure ⟨g⁻¹.1 a, g⁻¹.1 b, g⁻¹.1 c, fun h => h1 (Perm.inj _ h),
      fun h => h2 (Perm.inj _ h), fun h => h3 (Perm.inj _ h), ?_⟩
    rw [← conj_threeCycle, ← e]
    show g.1⁻¹ * s.1 * g.1 = g.1⁻¹ * s.1 * g.1⁻¹⁻¹
    rw [inv_inv]
  refine Subgroup.le_antisymm (fun x hx => ?_) (key g)
  have := key g⁻¹ _ hx
  simpa [conj, mul_assoc] using this

end ThreeCycles

/-! ## The alternating group on five points -/

/-- `|A_5| = 60`. -/
theorem size_A5 : size (Alt 5) = 60 := size_alt (by decide)

/-- Representatives of the classes of `A_5` other than the class of `1`: a product of two disjoint
transpositions, a cycle of length three, a cycle of length five and its square. -/
def repsA5 : List (Alt 5) :=
  let c : Perm (Fin 5) := threeCycle 0 1 2 * threeCycle 2 3 4
  [⟨Perm.swap 0 1 * Perm.swap 2 3, by decide +kernel⟩, ⟨threeCycle 0 1 2, by decide +kernel⟩,
    ⟨c, by decide +kernel⟩, ⟨c * c, by decide +kernel⟩]

/-- **The class sizes of `A_5` are `1, 15, 20, 12, 12`.** The class of `1` is not in the list. -/
theorem classSizes_A5 : HasClassSizes (Alt 5) [15, 20, 12, 12] :=
  hasClassSizes_of_test (r := repsA5) (by decide +kernel)

/-- No sum of `1` with some of `15, 20, 12, 12` divides `60`, except `1` and `60`. -/
theorem noDivisorSum_A5 : NoDivisorSum 60 [15, 20, 12, 12] := by decide +kernel

/-- **`A_5` is simple.** -/
theorem simple_A5 : IsSimple (Alt 5) :=
  simple_of_class_sizes classSizes_A5 (by rw [size_A5]; decide) (size_A5 ▸ noDivisorSum_A5)

theorem not_abelian_A5 : ¬ IsAbelian (Alt 5) := fun h => by
  have := simple_A5.prime_of_abelian h
  rw [size_A5] at this
  exact absurd this (by decide +kernel)

/-- `A_5` is its own derived subgroup. -/
theorem derived_A5 : derived (Alt 5) = top (Alt 5) := simple_A5.derived_eq_top not_abelian_A5

/-- **`A_5` is not solvable.** -/
theorem not_solvable_A5 : ¬ IsSolvable (Alt 5) := simple_A5.not_solvable not_abelian_A5

/-- **`A_5` is generated by its cycles of length three.** -/
theorem generated_A5 : closure (fun s : Alt 5 => IsThreeCycle s.1) = top (Alt 5) := by
  refine (simple_A5.2 _ (normal_closure_threeCycles 5)).resolve_left fun e => ?_
  have h : IsThreeCycle (threeCycle (0 : Fin 5) 1 2) := ⟨0, 1, 2, by decide, by decide, by decide, rfl⟩
  have h1 : (bot (Alt 5)).mem ⟨_, h.mem_alternating⟩ := e ▸ mem_closure h
  have h2 : threeCycle (0 : Fin 5) 1 2 = 1 := congrArg Subtype.val h1
  have h3 := congrArg (fun s : Perm (Fin 5) => s 0) h2
  exact absurd h3 (by decide +kernel)

/-- **60 is the smallest order of a group that is not solvable.** -/
theorem minimal_nonsolvable : (∀ (G : Type u) [Group G] [Fintype G], size G < 60 → IsSolvable G) ∧
    size (Alt 5) = 60 ∧ ¬ IsSolvable (Alt 5) :=
  ⟨fun _ _ _ => solvable_below_60, size_A5, not_solvable_A5⟩

/-- **60 is the smallest order of a simple group that is not abelian.** -/
theorem minimal_simple_nonabelian :
    (∀ (G : Type u) [Group G] [Fintype G], IsSimple G → ¬ IsAbelian G → 60 ≤ size G) ∧
    size (Alt 5) = 60 ∧ IsSimple (Alt 5) ∧ ¬ IsAbelian (Alt 5) :=
  ⟨fun _ _ _ => sixty_le_of_simple_nonabelian, size_A5, simple_A5, not_abelian_A5⟩

/-! ## The alternating group on four points -/

theorem size_A4 : size (Alt 4) = 12 := size_alt (by decide)

/-- The class sizes of `A_4` are `1, 3, 4, 4`. -/
theorem classSizes_A4 : HasClassSizes (Alt 4) [3, 4, 4] :=
  hasClassSizes_of_test (r := [⟨Perm.swap 0 1 * Perm.swap 2 3, by decide +kernel⟩,
    ⟨threeCycle 0 1 2, by decide +kernel⟩, ⟨threeCycle 0 2 1, by decide +kernel⟩]) (by decide +kernel)

/-- The elements of `A_4` whose square is `1`. They form the four-group `V_4`. -/
def V4 : Subgroup (Alt 4) where
  mem s := s * s = 1
  one_mem := one_mul 1
  mul_mem := by
    have h : (altList 4).all (fun a => (altList 4).all fun b => altCode (a * a) != altCode (1 : Alt 4) ||
        altCode (b * b) != altCode (1 : Alt 4) || altCode (a * b * (a * b)) == altCode (1 : Alt 4)) = true := by
      decide +kernel
    intro a b ha hb
    have h1 := List.all_eq_true.1 (List.all_eq_true.1 h a (mem_altList a)) b (mem_altList b)
    rw [ha, hb] at h1
    simp only [bne_self_eq_false, Bool.false_or, beq_iff_eq] at h1
    exact altCode_injective _ _ h1
  inv_mem {a} ha := by rw [← mul_inv_rev, ha, inv_one]

theorem normal_V4 : V4.Normal := ⟨fun a ha g => by
  show g * a * g⁻¹ * (g * a * g⁻¹) = 1
  have : g * a * g⁻¹ * (g * a * g⁻¹) = g * (a * a) * g⁻¹ := by simp [mul_assoc]
  rw [this, show a * a = 1 from ha]; simp⟩

/-- `V_4` has four elements. -/
theorem order_V4 : V4.order = 4 := by
  have h : (((altList 4).filter fun a => altCode (a * a) == altCode (1 : Alt 4)).map altCode).length = 4 := by
    decide +kernel
  have hn : (((altList 4).filter fun a => altCode (a * a) == altCode (1 : Alt 4)).map altCode).Nodup := by
    decide +kernel
  refine Eq.trans ?_ h
  rw [List.length_map]
  refine card_eq_length (nodup_of_map hn) fun x => ?_
  rw [List.mem_filter, beq_iff_eq]
  exact ⟨fun hx => altCode_injective _ _ hx.2, fun hx => ⟨mem_altList x, congrArg altCode hx⟩⟩

/-- **`A_4` is not simple**, because `V_4` is normal. -/
theorem not_simple_A4 : ¬ IsSimple (Alt 4) :=
  not_simple_of_normal normal_V4 (by rw [order_V4]; decide) (by rw [order_V4, size_A4]; decide)

/-- `A_4` has nine squares. -/
theorem card_squares_A4 : card (fun y : Alt 4 => ∃ g, g * g = y) = 9 := by
  rw [card_image_codes (altList 4) mem_altList (fun g => g * g) altCode altCode_injective]
  decide +kernel

/-- A group of order `2 d` with more than `d` squares has no subgroup of order `d`. -/
theorem no_half_of_squares {G : Type u} [Group G] [Fintype G] {d : Nat} (h : size G = 2 * d)
    (hs : d < card fun y : G => ∃ g, g * g = y) (H : Subgroup G) : H.order ≠ d := by
  intro ho
  have h1 := H.lagrange
  rw [ho, h, Nat.mul_comm 2 d] at h1
  have hd : 0 < d := ho ▸ H.order_pos
  have h2 := Nat.eq_of_mul_eq_mul_left hd h1
  have h3 : card (fun y : G => ∃ g, g * g = y) ≤ H.order :=
    card_mono (by rintro _ ⟨g, rfl⟩; exact sq_mem_of_index_two h2 g)
  omega

/-- **`A_4` has no subgroup of order 6**, although `6` divides `12`. -/
theorem no_order_six_A4 (H : Subgroup (Alt 4)) : H.order ≠ 6 :=
  no_half_of_squares size_A4 (by rw [card_squares_A4]; decide) H

end FiniteGroupsSylow
