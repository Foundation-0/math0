import FiniteGroupsSylow.Sylow

/-!
# Permutation groups

The symmetric group on a type, Cayley's theorem, `|S_n| = n!`, the sign homomorphism computed from
inversions, the alternating group with `2 * |A_n| = n!`, and the kernel of the action on cosets.
-/

namespace FiniteGroupsSylow

universe u v

/-- A permutation of a type, stored with its inverse. -/
structure Perm (α : Type u) where
  /-- The map. -/
  toFun : α → α
  /-- The inverse map. -/
  invFun : α → α
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ x, toFun (invFun x) = x

namespace Perm

variable {α : Type u}

instance : CoeFun (Perm α) fun _ => α → α := ⟨toFun⟩

theorem ext {s t : Perm α} (h : ∀ x, s x = t x) : s = t := by
  have h1 : s.toFun = t.toFun := funext h
  have h2 : s.invFun = t.invFun := funext fun x => by
    rw [← t.left_inv (s.invFun x), ← h, s.right_inv]
  cases s; cases t
  cases h1; cases h2; rfl

theorem inj (s : Perm α) {x y : α} (h : s x = s y) : x = y := by rw [← s.left_inv x, h, s.left_inv]

/-- The symmetric group. The product `s * t` applies `t` first. -/
instance : Group (Perm α) where
  mul s t := ⟨fun x => s (t x), fun x => t.invFun (s.invFun x), fun x => by rw [s.left_inv, t.left_inv],
    fun x => by rw [t.right_inv, s.right_inv]⟩
  one := ⟨id, id, fun _ => rfl, fun _ => rfl⟩
  inv s := ⟨s.invFun, s.toFun, s.right_inv, s.left_inv⟩
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  inv_mul s := ext s.left_inv

theorem mul_apply (s t : Perm α) (x : α) : (s * t) x = s (t x) := rfl
theorem one_apply (x : α) : (1 : Perm α) x = x := rfl
theorem inv_apply_self (s : Perm α) (x : α) : s⁻¹ (s x) = x := s.left_inv x
theorem apply_inv_self (s : Perm α) (x : α) : s (s⁻¹ x) = x := s.right_inv x

noncomputable instance [Fintype α] : Fintype (Perm α) :=
  .ofInjective toFun fun _ _ h => ext fun x => congrFun h x

/-- The symmetric group acts on the points. -/
def action (α : Type u) : GroupAction (Perm α) α := ⟨fun s x => s x, fun _ => rfl, fun _ _ _ => rfl⟩

/-- An injective map of a finite type to itself is a permutation. -/
noncomputable def ofInjective [Fintype α] (f : α → α) (h : ∀ x y, f x = f y → x = y) : Perm α where
  toFun := f
  invFun y := (surj_of_inj f h (Nat.le_refl _) y).choose
  left_inv x := h _ _ (surj_of_inj f h (Nat.le_refl _) (f x)).choose_spec
  right_inv y := (surj_of_inj f h (Nat.le_refl _) y).choose_spec

/-- The map that exchanges `a` and `b`. -/
def swapFun [DecidableEq α] (a b x : α) : α := if x = a then b else if x = b then a else x

theorem swapFun_swapFun [DecidableEq α] (a b x : α) : swapFun a b (swapFun a b x) = x := by
  unfold swapFun; grind

/-- The transposition of `a` and `b`. -/
def swap [DecidableEq α] (a b : α) : Perm α :=
  ⟨swapFun a b, swapFun a b, swapFun_swapFun a b, swapFun_swapFun a b⟩

theorem swap_apply [DecidableEq α] (a b x : α) :
    swap a b x = if x = a then b else if x = b then a else x := rfl

end Perm

/-- An action is a homomorphism to the symmetric group. -/
def GroupAction.toHom {G : Type u} {X : Type v} [Group G] (A : GroupAction G X) : Hom G (Perm X) where
  toFun g := ⟨A.smul g, A.smul g⁻¹, fun x => by rw [← A.mul_smul, inv_mul, A.one_smul],
    fun x => by rw [← A.mul_smul, mul_inv, A.one_smul]⟩
  map_mul a b := Perm.ext (A.mul_smul a b)

/-- **Cayley's theorem**: a group embeds into the symmetric group on its elements. -/
theorem cayley (G : Type u) [Group G] : ∃ f : Hom G (Perm G), ∀ a b, f a = f b → a = b := by
  refine ⟨GroupAction.toHom ⟨(· * ·), one_mul, mul_assoc⟩, fun a b h => ?_⟩
  have h1 : a * 1 = b * 1 := congrArg (fun s : Perm G => s 1) h
  rwa [mul_one, mul_one] at h1

/-! ## The order of the symmetric group -/

/-- `n!`. -/
def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorial n

theorem factorial_pos (n : Nat) : 0 < factorial n := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

/-- Extends a permutation of `n` points to `n + 1` points by fixing the last one. -/
def extend {n : Nat} (s : Perm (Fin n)) : Perm (Fin (n + 1)) where
  toFun i := if h : i.1 < n then (s ⟨i, h⟩).castSucc else i
  invFun i := if h : i.1 < n then (s.invFun ⟨i, h⟩).castSucc else i
  left_inv i := by by_cases h : i.1 < n <;> simp [h, s.left_inv]
  right_inv i := by by_cases h : i.1 < n <;> simp [h, s.right_inv]

theorem extend_injective {n : Nat} {s t : Perm (Fin n)} (h : extend s = extend t) : s = t := by
  refine Perm.ext fun i => ?_
  have h1 := congrArg (fun f : Perm (Fin (n + 1)) => (f i.castSucc).1) h
  simp only [extend, Fin.val_castSucc, i.2, ↓reduceDIte] at h1
  exact Fin.ext h1

theorem mem_stabilizer_last {n : Nat} (s : Perm (Fin (n + 1))) :
    ((Perm.action _).stabilizer (Fin.last n)).mem s ↔ ∃ t, extend t = s := by
  constructor
  · intro (h : s (Fin.last n) = Fin.last n)
    have h' : s.invFun (Fin.last n) = Fin.last n := by
      have := s.left_inv (Fin.last n)
      rwa [h] at this
    have key : ∀ i : Fin (n + 1), i.1 < n → (s i).1 < n := fun i hi => by
      refine Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (s i).2) fun e => ?_
      have h1 : s i = s (Fin.last n) := by rw [h]; exact Fin.ext e
      have h2 := congrArg Fin.val (s.inj h1)
      simp at h2; omega
    have key' : ∀ i : Fin (n + 1), i.1 < n → (s.invFun i).1 < n := fun i hi => by
      refine Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (s.invFun i).2) fun e => ?_
      have h1 : s.invFun i = Fin.last n := Fin.ext e
      have h2 := s.right_inv i
      rw [h1, h] at h2
      rw [← h2] at hi; simp at hi
    refine ⟨⟨fun i => ⟨(s i.castSucc).1, key _ i.2⟩, fun i => ⟨(s.invFun i.castSucc).1, key' _ i.2⟩,
      fun i => Fin.ext ?_, fun i => Fin.ext ?_⟩, Perm.ext fun i => ?_⟩
    · show (s.invFun (s i.castSucc)).1 = i.1
      rw [s.left_inv]; rfl
    · show (s (s.invFun i.castSucc)).1 = i.1
      rw [s.right_inv]; rfl
    by_cases hi : i.1 < n
    · simp only [extend, hi, ↓reduceDIte]; rfl
    · obtain rfl : i = Fin.last n := Fin.ext (by simp; omega)
      simp only [extend, hi, ↓reduceDIte]; exact h.symm
  · rintro ⟨t, rfl⟩
    show extend t (Fin.last n) = _
    simp [extend]

/-- **`|S_n| = n!`.** The induction step is the orbit-stabilizer theorem for the last point. -/
theorem size_perm_fin (n : Nat) : size (Perm (Fin n)) = factorial n := by
  induction n with
  | zero =>
    exact (size_eq_one_iff (1 : Perm (Fin 0))).2 fun s => Perm.ext fun i => i.elim0
  | succ n ih =>
    rw [← (Perm.action (Fin (n + 1))).orbit_stabilizer (Fin.last n), factorial, ← ih]
    congr 1
    · conv => rhs; rw [← size_fin (n + 1), ← card_univ]
      exact card_congr fun i => ⟨fun _ => trivial, fun _ => ⟨Perm.swap (Fin.last n) i, by
        show Perm.swap (Fin.last n) i (Fin.last n) = i
        simp [Perm.swap_apply]⟩⟩
    · exact card_image_eq_size extend (fun _ _ => extend_injective) mem_stabilizer_last

/-- `|Sym(X)| = |X|!` for every finite type. -/
theorem size_perm (α : Type u) [Fintype α] : size (Perm α) = factorial (size α) := by
  rw [← size_perm_fin]
  obtain ⟨f, hi, hs⟩ := exists_fin_bij α
  let g := fun y => (hs y).choose
  have hg : ∀ y, f (g y) = y := fun y => (hs y).choose_spec
  have hg' : ∀ x, g (f x) = x := fun x => hi _ _ (hg (f x))
  refine size_eq_of_bij (fun s => ⟨fun i => f (s (g i)), fun i => f (s.invFun (g i)),
    fun i => by rw [hg', s.left_inv, hg], fun i => by rw [hg', s.right_inv, hg]⟩) ?_ ?_
  · intro s t h
    refine Perm.ext fun x => hi _ _ ?_
    have := congrArg (fun p : Perm (Fin (size α)) => p (f x)) h
    simpa only [hg'] using this
  · intro t
    refine ⟨⟨fun x => g (t (f x)), fun x => g (t.invFun (f x)), fun x => by rw [hg, t.left_inv, hg'],
      fun x => by rw [hg, t.right_inv, hg']⟩, Perm.ext fun i => ?_⟩
    show f (g (t (f (g i)))) = t i
    rw [hg, hg]

/-! ## The sign -/

/-- Truth values form a group of order two under exclusive or. The unit is `false`. -/
instance : Group Bool where
  mul := xor
  one := false
  inv := id
  mul_assoc := by decide
  one_mul := by decide
  inv_mul := by decide

theorem bool_mul (a b : Bool) : a * b = xor a b := rfl
theorem bool_one : (1 : Bool) = false := rfl
theorem size_bool : size Bool = 2 := rfl

/-- The pairs `i < j` whose order is reversed by a permutation. -/
def inversions {n : Nat} (s : Perm (Fin n)) : Nat :=
  count fun p : Fin n × Fin n => p.1 < p.2 ∧ s p.2 < s p.1

/-- The sign: `true` for odd permutations. -/
def sgn {n : Nat} (s : Perm (Fin n)) : Bool := inversions s % 2 == 1

/-- A symmetric set of pairs without diagonal pairs has twice as many members as its half `i < j`. -/
theorem card_symmetric {n : Nat} (s : Fin n × Fin n → Prop) (hs : ∀ i j, s (i, j) → s (j, i))
    (hd : ∀ i, ¬ s (i, i)) : card s = 2 * card fun p => s p ∧ p.1 < p.2 := by
  rw [card_split s fun p => p.1 < p.2, Nat.two_mul]
  congr 1
  refine card_eq_of_bij (fun p => (p.2, p.1)) ?_ ?_ ?_
  · rintro ⟨i, j⟩ ⟨h, h'⟩
    refine ⟨hs _ _ h, ?_⟩
    have : i ≠ j := fun e => hd i (by subst e; exact h)
    simp only at h' ⊢
    omega
  · rintro ⟨i, j⟩ ⟨k, l⟩ _ _ h
    simp only [Prod.mk.injEq] at h
    rw [h.1, h.2]
  · rintro ⟨i, j⟩ ⟨h, h'⟩
    exact ⟨(j, i), ⟨hs _ _ h, by simp only at h' ⊢; omega⟩, rfl⟩

/-- The pair `(i, j)` changes its order under `s`. -/
def Flips {n : Nat} (s : Perm (Fin n)) (p : Fin n × Fin n) : Prop := ¬ (p.1 < p.2 ↔ s p.1 < s p.2)

theorem flips_symm {n : Nat} (s : Perm (Fin n)) (i j : Fin n) (h : Flips s (i, j)) : Flips s (j, i) := by
  have h1 : i ≠ j := by rintro rfl; exact h (by simp)
  have h2 : s i ≠ s j := fun e => h1 (s.inj e)
  unfold Flips at h ⊢
  simp only at h ⊢
  omega

theorem card_flips {n : Nat} (s : Perm (Fin n)) : card (Flips s) = 2 * inversions s := by
  rw [card_symmetric _ (flips_symm s) fun i h => h (by simp), inversions, ← card_eq_count]
  congr 1
  refine card_congr fun ⟨i, j⟩ => ?_
  constructor
  · rintro ⟨h, h'⟩
    have h2 : s i ≠ s j := fun e => by have := s.inj e; simp only at h'; omega
    unfold Flips at h
    simp only at h h' ⊢
    omega
  · rintro ⟨h, h'⟩
    unfold Flips
    simp only at h h' ⊢
    omega

/-- **The sign is a homomorphism**: inversions add up modulo two. -/
theorem sgn_mul {n : Nat} (s t : Perm (Fin n)) : sgn (s * t) = xor (sgn s) (sgn t) := by
  have h1 : card (fun p : Fin n × Fin n => Flips s (t p.1, t p.2)) = card (Flips s) := by
    refine card_eq_of_bij (fun p => (t p.1, t p.2)) (fun _ h => h) ?_ ?_
    · rintro ⟨i, j⟩ ⟨k, l⟩ _ _ h
      simp only [Prod.mk.injEq] at h
      rw [t.inj h.1, t.inj h.2]
    · rintro ⟨i, j⟩ h
      have e : (t (t.invFun i), t (t.invFun j)) = (i, j) := by rw [t.right_inv, t.right_inv]
      exact ⟨(t.invFun i, t.invFun j), by simp only [e]; exact h, e⟩
  have h2 := card_split (Flips (s * t)) (Flips t)
  have h3 := card_split (fun p : Fin n × Fin n => Flips s (t p.1, t p.2)) (Flips t)
  have h4 := card_split (Flips t) fun p => Flips s (t p.1, t p.2)
  have e1 : card (fun p => Flips (s * t) p ∧ Flips t p) =
      card (fun p => Flips t p ∧ ¬ Flips s (t p.1, t p.2)) := by
    refine card_congr fun p => ?_
    simp only [Flips, Perm.mul_apply]; grind
  have e2 : card (fun p => Flips (s * t) p ∧ ¬ Flips t p) =
      card (fun p : Fin n × Fin n => Flips s (t p.1, t p.2) ∧ ¬ Flips t p) := by
    refine card_congr fun p => ?_
    simp only [Flips, Perm.mul_apply]; grind
  have e3 : card (fun p : Fin n × Fin n => Flips s (t p.1, t p.2) ∧ Flips t p) =
      card (fun p => Flips t p ∧ Flips s (t p.1, t p.2)) := card_congr fun p => And.comm
  have h5 := card_symmetric (fun p => Flips t p ∧ Flips s (t p.1, t p.2))
    (fun i j h => ⟨flips_symm t i j h.1, flips_symm s _ _ h.2⟩) fun i h => h.1 (by simp)
  rw [card_flips] at h1 h2 h4
  have h6 : (inversions (s * t) + 2 * card fun p => (Flips t p ∧ Flips s (t p.1, t p.2)) ∧ p.1 < p.2) =
      inversions s + inversions t := by omega
  unfold sgn
  have h7 : inversions (s * t) % 2 = (inversions s + inversions t) % 2 := by omega
  rw [h7]
  rcases Nat.mod_two_eq_zero_or_one (inversions s) with h | h <;>
    rcases Nat.mod_two_eq_zero_or_one (inversions t) with h' | h' <;>
    simp [Nat.add_mod, h, h']

/-- The sign as a homomorphism to the group with two elements. -/
def sgnHom (n : Nat) : Hom (Perm (Fin n)) Bool := ⟨sgn, sgn_mul⟩

/-- The alternating group: the kernel of the sign. -/
def alternating (n : Nat) : Subgroup (Perm (Fin n)) := (sgnHom n).ker

/-- The alternating group as a type. -/
abbrev Alt (n : Nat) : Type := {s : Perm (Fin n) // (alternating n).mem s}

theorem mem_alternating {n : Nat} {s : Perm (Fin n)} : (alternating n).mem s ↔ sgn s = false := Iff.rfl

/-- Exchanging the first two points is odd. -/
theorem sgn_swap (n : Nat) : sgn (Perm.swap (0 : Fin (n + 2)) 1) = true := by
  have h : inversions (Perm.swap (0 : Fin (n + 2)) 1) = 1 := by
    rw [inversions, ← card_eq_count]
    refine Eq.trans (card_congr fun ⟨i, j⟩ => ?_) (card_eq_one ((0, 1) : Fin (n + 2) × Fin (n + 2)))
    simp only [Perm.swap_apply, Prod.mk.injEq, Fin.ext_iff, Fin.lt_def]
    have h0 : (0 : Fin (n + 2)).1 = 0 := rfl
    have h1 : (1 : Fin (n + 2)).1 = 1 := rfl
    constructor
    · rintro ⟨h, h'⟩
      split at h' <;> split at h' <;> (try split at h') <;> (try split at h') <;> simp only [h0, h1] at * <;> omega
    · rintro ⟨hi, hj⟩
      simp [hi, hj]
  rw [sgn, h]; rfl

/-- **`2 * |A_n| = n!`** for `n ≥ 2`. -/
theorem order_alternating {n : Nat} (hn : 2 ≤ n) : 2 * (alternating n).order = factorial n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h1 := (sgnHom (m + 2)).order_ker_mul_image
  have h2 : (sgnHom (m + 2)).image = Subgroup.top Bool := by
    refine Subgroup.ext fun b => ⟨fun _ => trivial, fun _ => Hom.mem_image.2 ?_⟩
    cases b with
    | false => exact ⟨1, (sgnHom (m + 2)).map_one⟩
    | true => exact ⟨_, sgn_swap m⟩
  rw [h2, Subgroup.order_top, size_bool, size_perm_fin] at h1
  rw [Nat.mul_comm]; exact h1

/-- `|A_n| = n! / 2` for `n ≥ 2`. -/
theorem size_alt {n : Nat} (hn : 2 ≤ n) : size (Alt n) = factorial n / 2 := by
  have := order_alternating hn
  rw [Subgroup.size_eq_order]; omega

/-- For `n ≤ 1` every permutation is even, so `|A_n| = 1` and the formula `n! / 2` fails. -/
theorem size_alt_small {n : Nat} (hn : n ≤ 1) : size (Alt n) = 1 :=
  (size_eq_one_iff 1).2 fun _ => Subtype.ext (Perm.ext fun i => Fin.ext (by omega))

/-! ## The core of a subgroup -/

section Core

variable {G : Type u} [Group G]

/-- The kernel of the action on the cosets of `H`. -/
def core (H : Subgroup G) : Subgroup G := (cosetAction H).toHom.ker

theorem normal_core (H : Subgroup G) : (core H).Normal := Hom.normal_ker _

theorem core_le (H : Subgroup G) : core H ≤ H := by
  intro g hg
  have h1 : H.cos (g * 1) = H.cos 1 := congrArg (fun s : Perm H.Cosets => s (H.cos 1)) hg
  have h2 := Subgroup.cos_eq.1 h1.symm
  simpa using h2

/-- The core contains every normal subgroup that lies in `H`. -/
theorem le_core {H N : Subgroup G} (hN : N.Normal) (h : N ≤ H) : N ≤ core H := by
  intro g hg
  refine Perm.ext fun c => ?_
  obtain ⟨a, rfl⟩ := H.cos_surj c
  refine (Subgroup.cos_eq.2 ?_ : H.cos a = H.cos (g * a)).symm
  rw [← mul_assoc]; exact h _ (hN.conj_mem' hg a)

/-- **Coset-action kernel theorem.** The index of the core divides `[G : H]!`. -/
theorem index_core_dvd [Fintype G] (H : Subgroup G) : (core H).index ∣ factorial H.index := by
  have h1 := (cosetAction H).toHom.order_ker_mul_image
  have h2 := (core H).lagrange
  rw [← h1] at h2
  have h3 := Nat.eq_of_mul_eq_mul_left (core H).order_pos h2
  rw [h3]
  exact size_perm H.Cosets ▸ Subgroup.order_dvd _

/-- When `|G|` does not divide `[G : H]!`, the subgroup `H` contains a nontrivial normal subgroup
of `G`. -/
theorem exists_normal_of_not_dvd [Fintype G] (H : Subgroup G) (h : ¬ size G ∣ factorial H.index) :
    ∃ N : Subgroup G, N.Normal ∧ N ≤ H ∧ N ≠ Subgroup.bot G := by
  refine ⟨core H, normal_core H, core_le H, fun e => h ?_⟩
  have h1 := (core H).lagrange
  rw [e, Subgroup.order_bot, Nat.one_mul] at h1
  rw [← h1, ← e]; exact index_core_dvd H

end Core

end FiniteGroupsSylow
