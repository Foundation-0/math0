import FiniteGroupsSylow.Action

/-!
# Cauchy's theorem and groups of prime power order

Cauchy's theorem is proved with McKay's argument: the integers modulo `p` rotate the lists of length
`p` whose product is `1`. The fixed lists are the constant ones.
-/

namespace FiniteGroupsSylow

universe u v

/-! ## Actions of cyclic groups -/

/-- Repeated application of a map. -/
def iter {X : Type v} (f : X → X) : Nat → X → X
  | 0, x => x
  | n + 1, x => f (iter f n x)

theorem iter_add {X : Type v} (f : X → X) (m n : Nat) (x : X) : iter f (m + n) x = iter f m (iter f n x) := by
  induction m with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih => rw [Nat.succ_add]; exact congrArg f ih

theorem iter_mod {X : Type v} {f : X → X} {n : Nat} (h : ∀ x, iter f n x = x) (m : Nat) (x : X) :
    iter f (m % n) x = iter f m x := by
  have hk : ∀ k x, iter f (n * k) x = x := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih => intro x; rw [Nat.mul_succ, iter_add, h, ih]
  conv => rhs; rw [← Nat.mod_add_div m n, iter_add, hk]

theorem iter_fixed {X : Type v} {f : X → X} {x : X} (h : f x = x) (n : Nat) : iter f n x = x := by
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg f ih).trans h

/-- A map whose `n`-th iterate is the identity gives an action of the integers modulo `n`. -/
def cyclicAction {X : Type v} {n : Nat} [NeZero n] (f : X → X) (h : ∀ x, iter f n x = x) :
    GroupAction (Z n) X where
  smul i := iter f i.val.1
  one_smul x := by
    show iter f (0 % n) x = x
    rw [Nat.zero_mod]; rfl
  mul_smul a b x := by rw [Z.mul_val, iter_mod h, iter_add]

theorem fixed_cyclicAction {X : Type v} {n : Nat} [NeZero n] {f : X → X} {h : ∀ x, iter f n x = x}
    (x : X) : (cyclicAction f h).Fixed x ↔ f x = x := by
  constructor
  · intro hx
    have h1 : iter f (1 % n) x = x := hx (Z.of n 1)
    rwa [iter_mod h] at h1
  · intro hx a; exact iter_fixed hx _

/-! ## Rotation of lists -/

/-- Moves the first entry to the end. -/
def rot {α : Type u} : List α → List α
  | [] => []
  | a :: l => l ++ [a]

theorem rot_length {α : Type u} (l : List α) : (rot l).length = l.length := by
  cases l <;> simp [rot]

theorem iter_rot_append {α : Type u} (l m : List α) : iter rot l.length (l ++ m) = m ++ l := by
  induction l generalizing m with
  | nil => simp [iter]
  | cons a l ih =>
    rw [List.length_cons, iter_add]
    show iter rot l.length (l ++ m ++ [a]) = _
    rw [List.append_assoc, ih]; simp

theorem iter_rot_length {α : Type u} (l : List α) : iter rot l.length l = l := by
  have := iter_rot_append l []
  simpa using this

theorem eq_replicate_of_append {α : Type u} {a : α} {l : List α} (h : l ++ [a] = a :: l) :
    l = List.replicate l.length a := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    obtain ⟨rfl, h⟩ := List.cons.inj h
    rw [List.length_cons, List.replicate_succ, ← ih h]

theorem rot_eq_self {α : Type u} {a : α} {l : List α} (h : rot (a :: l) = a :: l) :
    a :: l = List.replicate (l.length + 1) a := by
  rw [List.replicate_succ, ← eq_replicate_of_append h]

theorem rot_replicate {α : Type u} (n : Nat) (a : α) : rot (List.replicate n a) = List.replicate n a := by
  cases n with
  | zero => rfl
  | succ n => rw [List.replicate_succ, rot, ← List.replicate_succ', List.replicate_succ]

/-! ## Cauchy's theorem -/

section Cauchy

variable {G : Type u} [Group G]

/-- The product of a list. -/
def prod : List G → G
  | [] => 1
  | a :: l => a * prod l

theorem prod_append (l m : List G) : prod (l ++ m) = prod l * prod m := by
  induction l with
  | nil => simp [prod]
  | cons a l ih => simp only [List.cons_append, prod, ih, mul_assoc]

theorem prod_replicate (n : Nat) (a : G) : prod (List.replicate n a) = a ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, prod, ih, Nat.add_comm, pow_add, pow_one]

theorem prod_rot {l : List G} (h : prod l = 1) : prod (rot l) = 1 := by
  cases l with
  | nil => rfl
  | cons a l => rw [rot, prod_append]; simpa [prod] using mul_eq_one_comm h

/-- Lists of length `n` with product `1`. -/
abbrev UnitTuple (G : Type u) [Group G] (n : Nat) : Type u := {v : Tuple G n // prod v.1 = 1}

/-- Rotation of such lists. -/
def UnitTuple.rotate {n : Nat} (v : UnitTuple G n) : UnitTuple G n :=
  ⟨⟨rot v.1.1, (rot_length _).trans v.1.2⟩, prod_rot v.2⟩

theorem UnitTuple.iter_val {n : Nat} (k : Nat) (v : UnitTuple G n) :
    (iter rotate k v).1.1 = iter rot k v.1.1 := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg rot ih

theorem UnitTuple.iter_rotate {n : Nat} (v : UnitTuple G n) : iter rotate n v = v := by
  refine Subtype.ext (Subtype.ext ?_)
  rw [iter_val]
  have := iter_rot_length v.1.1
  rwa [v.1.2] at this

variable [Fintype G]

/-- There are `|G| ^ n` lists of length `n + 1` with product `1`. -/
theorem size_unitTuple (n : Nat) : size (UnitTuple G (n + 1)) = size G ^ n := by
  rw [← size_tuple]
  refine (size_eq_of_bij (fun l : Tuple G n =>
    (⟨⟨(prod l.1)⁻¹ :: l.1, by simp [l.2]⟩, by simp [prod]⟩ : UnitTuple G (n + 1))) ?_ ?_).symm
  · intro l m h
    exact Subtype.ext (List.cons.inj (congrArg (fun v => v.1.1) h)).2
  · rintro ⟨⟨l, hl⟩, hp⟩
    cases l with
    | nil => simp at hl
    | cons a l =>
      refine ⟨⟨l, by simpa using hl⟩, Subtype.ext (Subtype.ext ?_)⟩
      exact congrArg (· :: l) (inv_eq_of_mul (mul_eq_one_comm hp))

/-- **Cauchy's theorem**: when a prime `p` divides `|G|`, there is an element of order `p`. -/
theorem cauchy {p : Nat} (hp : IsPrime p) (h : p ∣ size G) : ∃ g : G, orderOf g = p := by
  haveI : NeZero p := ⟨by have := hp.1; omega⟩
  let A := cyclicAction (n := p) (UnitTuple.rotate (G := G)) UnitTuple.iter_rotate
  have h1 := A.card_fixed_mod (k := 1) hp (by rw [Z.size_eq, Nat.pow_one])
  obtain ⟨n, hn⟩ : ∃ n, p = n + 1 := ⟨p - 1, by have := hp.1; omega⟩
  have h2 : size (UnitTuple G p) % p = 0 := by
    have : size (UnitTuple G p) = size G ^ (p - 1) := by
      subst hn; exact size_unitTuple n
    rw [this]
    obtain ⟨m, hm⟩ : ∃ m, p - 1 = m + 1 := ⟨p - 2, by have := hp.1; omega⟩
    rw [hm, Nat.pow_succ]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans h (Nat.dvd_mul_left _ _))
  rw [h2] at h1
  let e : UnitTuple G p := ⟨⟨List.replicate p 1, List.length_replicate⟩, by rw [prod_replicate, one_pow]⟩
  have he : A.Fixed e := (fixed_cyclicAction e).2 (Subtype.ext (Subtype.ext (rot_replicate p 1)))
  have h3 : 0 < card A.Fixed := card_pos.2 ⟨e, he⟩
  have h4 : p ≤ card A.Fixed := Nat.le_of_dvd h3 (Nat.dvd_of_mod_eq_zero h1.symm)
  obtain ⟨v, hv, hne⟩ : ∃ v, A.Fixed v ∧ v ≠ e := by
    refine Classical.byContradiction fun hno => ?_
    have := card_le_one (s := A.Fixed) fun x y hx hy => by
      rw [Classical.byContradiction fun h => hno ⟨x, hx, h⟩,
        Classical.byContradiction fun h => hno ⟨y, hy, h⟩]
    have := hp.1
    omega
  have hr : rot v.1.1 = v.1.1 := congrArg (fun v => v.1.1) ((fixed_cyclicAction v).1 hv)
  obtain ⟨⟨l, hl⟩, hprod⟩ := v
  cases l with
  | nil => subst hn; simp at hl
  | cons a l =>
    have h5 := rot_eq_self hr
    rw [show l.length + 1 = p from hl] at h5
    refine ⟨a, orderOf_of_prime hp ?_ ?_⟩
    · rw [← prod_replicate, ← h5]; exact hprod
    · rintro rfl
      exact hne (Subtype.ext (Subtype.ext h5))

/-- A group in which every order of an element is a power of `p` has order a power of `p`. -/
theorem size_eq_pow_of_orders {p : Nat} (hp : IsPrime p) (h : ∀ g : G, ∃ k, orderOf g = p ^ k) :
    ∃ k, size G = p ^ k := by
  obtain ⟨v, m, e, hm⟩ := hp.exists_split (size_pos (1 : G))
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => hm (h0 ▸ Nat.dvd_zero p)
  by_cases h1 : m = 1
  · exact ⟨v, by rw [e, h1, Nat.mul_one]⟩
  · obtain ⟨q, hq, hd⟩ := exists_prime_dvd (n := m) (by omega)
    obtain ⟨g, hg⟩ := cauchy (G := G) hq (e ▸ Nat.dvd_trans hd (Nat.dvd_mul_left _ _))
    obtain ⟨k, hk⟩ := h g
    have h2 : q ∣ p := hq.dvd_of_dvd_pow (k := k) (by rw [← hk, hg]; exact Nat.dvd_refl q)
    rcases hp.2 q h2 with h3 | h3
    · exact absurd hq.1 (by omega)
    · exact absurd (h3 ▸ hd) hm

/-! ## Groups of prime power order -/

/-- **Center of a `p`-group.** A group of order `p ^ (k + 1)` has a center whose order is a multiple
of `p`. -/
theorem dvd_order_center {p k : Nat} (hp : IsPrime p) (h : size G = p ^ (k + 1)) :
    p ∣ (Subgroup.center G).order := by
  have h1 := (conjAction G).card_fixed_mod hp h
  rw [h, Nat.pow_succ, Nat.mul_mod_left, card_congr fixed_conjAction] at h1
  exact Nat.dvd_of_mod_eq_zero h1.symm

/-- The center of a nontrivial `p`-group is nontrivial. -/
theorem one_lt_order_center {p k : Nat} (hp : IsPrime p) (h : size G = p ^ (k + 1)) :
    1 < (Subgroup.center G).order :=
  Nat.lt_of_lt_of_le hp.1 (Nat.le_of_dvd (Subgroup.order_pos _) (dvd_order_center hp h))

omit [Fintype G] in
/-- When the quotient by the center is cyclic, the group is abelian. -/
theorem abelian_of_cyclic_quotient [(Subgroup.center G).Normal]
    (h : IsCyclic (Subgroup.center G).Cosets) : IsAbelian G := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨g, rfl⟩ := (Subgroup.center G).proj_surj c
  have hx : ∀ x, ∃ (n : Nat) (z : G), (Subgroup.center G).mem z ∧ x = g ^ n * z := by
    intro x
    obtain ⟨n, hn⟩ := hc ((Subgroup.center G).proj x)
    rw [← Hom.map_pow] at hn
    exact ⟨n, (g ^ n)⁻¹ * x, Subgroup.cos_eq.1 hn.symm, by simp⟩
  intro a b
  obtain ⟨m, z, hz, rfl⟩ := hx a
  obtain ⟨n, w, hw, rfl⟩ := hx b
  calc g ^ m * z * (g ^ n * w) = g ^ m * (z * (g ^ n * w)) := mul_assoc ..
    _ = g ^ m * g ^ n * (w * z) := by rw [hz (g ^ n * w)]; simp only [mul_assoc]
    _ = g ^ n * (g ^ m * w) * z := by rw [pow_comm]; simp only [mul_assoc]
    _ = g ^ n * w * (g ^ m * z) := by rw [← hw (g ^ m)]; simp only [mul_assoc]

/-- **Groups of order `p²` are abelian.** -/
theorem abelian_of_prime_sq {p : Nat} (hp : IsPrime p) (h : size G = p ^ 2) : IsAbelian G := by
  haveI := Subgroup.normal_center (G := G)
  have h1 := dvd_order_center (k := 1) hp h
  have h2 := (Subgroup.center G).lagrange
  obtain ⟨j, hj, e⟩ := hp.dvd_pow (h ▸ (Subgroup.center G).order_dvd)
  have hc : IsCyclic (Subgroup.center G).Cosets := by
    match j, hj with
    | 0, _ => rw [e] at h1; exact absurd (Nat.le_of_dvd Nat.one_pos h1) (Nat.not_le.2 hp.1)
    | 1, _ =>
      rw [e, h, Nat.pow_one, Nat.pow_two] at h2
      refine isCyclic_of_prime ?_
      rw [show size (Subgroup.center G).Cosets = p from Nat.eq_of_mul_eq_mul_left hp.pos h2]
      exact hp
    | 2, _ =>
      rw [e, h] at h2
      have h3 : size (Subgroup.center G).Cosets = 1 :=
        Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (n := 2) hp.pos) (h2.trans (Nat.mul_one _).symm)
      exact ⟨1, fun x => ⟨0, (size_eq_one_iff 1).1 h3 x⟩⟩
  exact abelian_of_cyclic_quotient hc

end Cauchy

end FiniteGroupsSylow
