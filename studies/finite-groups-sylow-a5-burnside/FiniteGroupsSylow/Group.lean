import FiniteGroupsSylow.Finite

/-!
# Groups, subgroups, quotients, Lagrange's theorem

The group axioms, subgroups as predicates, homomorphisms, cosets, normal subgroups, quotient groups,
the order of an element, and cyclic groups. Finiteness is a separate instance `[Fintype G]`, so the
algebra holds for all groups.
-/

namespace FiniteGroupsSylow

universe u v w

/-- A group. -/
class Group (G : Type u) extends Mul G, One G, Inv G where
  mul_assoc : ∀ a b c : G, a * b * c = a * (b * c)
  one_mul : ∀ a : G, 1 * a = a
  inv_mul : ∀ a : G, a⁻¹ * a = 1

section Algebra

variable {G : Type u} [Group G]

theorem mul_assoc (a b c : G) : a * b * c = a * (b * c) := Group.mul_assoc a b c
@[simp] theorem one_mul (a : G) : 1 * a = a := Group.one_mul a
@[simp] theorem inv_mul (a : G) : a⁻¹ * a = 1 := Group.inv_mul a

@[simp] theorem inv_mul_cancel_left (a b : G) : a⁻¹ * (a * b) = b := by
  rw [← mul_assoc, inv_mul, one_mul]

theorem mul_left_cancel {a b c : G} (h : a * b = a * c) : b = c := by
  rw [← inv_mul_cancel_left a b, h, inv_mul_cancel_left]

@[simp] theorem mul_one (a : G) : a * 1 = a :=
  mul_left_cancel (a := a⁻¹) (by rw [← mul_assoc, inv_mul, one_mul])

@[simp] theorem mul_inv (a : G) : a * a⁻¹ = 1 :=
  mul_left_cancel (a := a⁻¹) (by rw [inv_mul_cancel_left, mul_one])

@[simp] theorem mul_inv_cancel_left (a b : G) : a * (a⁻¹ * b) = b := by
  rw [← mul_assoc, mul_inv, one_mul]

theorem mul_right_cancel {a b c : G} (h : b * a = c * a) : b = c := by
  have := congrArg (· * a⁻¹) h
  simpa [mul_assoc] using this

theorem inv_eq_of_mul {a b : G} (h : a * b = 1) : a⁻¹ = b :=
  mul_left_cancel (a := a) (by rw [mul_inv, h])

@[simp] theorem inv_inv (a : G) : a⁻¹⁻¹ = a := inv_eq_of_mul (inv_mul a)
@[simp] theorem inv_one : (1 : G)⁻¹ = 1 := inv_eq_of_mul (one_mul 1)
@[simp] theorem mul_inv_rev (a b : G) : (a * b)⁻¹ = b⁻¹ * a⁻¹ :=
  inv_eq_of_mul (by simp [mul_assoc])

theorem inv_injective {a b : G} (h : a⁻¹ = b⁻¹) : a = b := by rw [← inv_inv a, h, inv_inv]

theorem mul_eq_one_comm {a b : G} (h : a * b = 1) : b * a = 1 := by
  rw [← inv_eq_of_mul h, inv_mul]

/-- Powers with a natural exponent. -/
def npow (a : G) : Nat → G
  | 0 => 1
  | n + 1 => npow a n * a

instance : Pow G Nat := ⟨npow⟩

@[simp] theorem pow_zero (a : G) : a ^ 0 = 1 := rfl
theorem pow_succ (a : G) (n : Nat) : a ^ (n + 1) = a ^ n * a := rfl
@[simp] theorem pow_one (a : G) : a ^ 1 = a := one_mul a
theorem pow_two (a : G) : a ^ 2 = a * a := by rw [pow_succ, pow_one]

theorem pow_add (a : G) (m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [← Nat.add_assoc, pow_succ, ih, pow_succ, mul_assoc]

theorem pow_mul (a : G) (m n : Nat) : a ^ (m * n) = (a ^ m) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, pow_add, ih, pow_succ]

@[simp] theorem one_pow (n : Nat) : (1 : G) ^ n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ih, one_mul]

theorem pow_comm (a : G) (m n : Nat) : a ^ m * a ^ n = a ^ n * a ^ m := by
  rw [← pow_add, Nat.add_comm, pow_add]

/-- The commutator `a b a⁻¹ b⁻¹`. -/
def commutator (a b : G) : G := a * b * a⁻¹ * b⁻¹

theorem commutator_eq_one {a b : G} : commutator a b = 1 ↔ a * b = b * a := by
  constructor
  · intro h
    have := congrArg (· * (b * a)) h
    simpa [commutator, mul_assoc] using this
  · intro h
    rw [commutator, h]; simp [mul_assoc]

end Algebra

/-- All elements commute. -/
def IsAbelian (G : Type u) [Group G] : Prop := ∀ a b : G, a * b = b * a

/-! ## Homomorphisms and isomorphisms -/

/-- A group homomorphism. -/
structure Hom (G : Type u) (H : Type v) [Group G] [Group H] where
  /-- The map. -/
  toFun : G → H
  map_mul : ∀ a b, toFun (a * b) = toFun a * toFun b

instance {G : Type u} {H : Type v} [Group G] [Group H] : CoeFun (Hom G H) fun _ => G → H :=
  ⟨Hom.toFun⟩

/-- A group isomorphism with its inverse. -/
structure Iso (G : Type u) (H : Type v) [Group G] [Group H] where
  /-- The map. -/
  toFun : G → H
  /-- The inverse map. -/
  invFun : H → G
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b
  map_mul : ∀ a b, toFun (a * b) = toFun a * toFun b

/-- Two groups are isomorphic. -/
def Isomorphic (G : Type u) (H : Type v) [Group G] [Group H] : Prop := Nonempty (Iso G H)

section Hom

variable {G : Type u} {H : Type v} {K : Type w} [Group G] [Group H] [Group K]

@[simp] theorem Hom.map_one (f : Hom G H) : f 1 = 1 :=
  mul_left_cancel (a := f 1) (by rw [← f.map_mul, mul_one, mul_one])

@[simp] theorem Hom.map_inv (f : Hom G H) (a : G) : f a⁻¹ = (f a)⁻¹ :=
  (inv_eq_of_mul (by rw [← f.map_mul, mul_inv, f.map_one])).symm

theorem Hom.map_pow (f : Hom G H) (a : G) (n : Nat) : f (a ^ n) = f a ^ n := by
  induction n with
  | zero => exact f.map_one
  | succ n ih => rw [pow_succ, f.map_mul, ih, pow_succ]

/-- The homomorphism of an isomorphism. -/
def Iso.toHom (e : Iso G H) : Hom G H := ⟨e.toFun, e.map_mul⟩

/-- The inverse isomorphism. -/
def Iso.symm (e : Iso G H) : Iso H G where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv
  map_mul a b := by
    rw [← e.left_inv (e.invFun a * e.invFun b), e.map_mul, e.right_inv, e.right_inv]

/-- Composition of isomorphisms. -/
def Iso.trans (e : Iso G H) (f : Iso H K) : Iso G K where
  toFun a := f.toFun (e.toFun a)
  invFun c := e.invFun (f.invFun c)
  left_inv a := by rw [f.left_inv, e.left_inv]
  right_inv c := by rw [e.right_inv, f.right_inv]
  map_mul a b := by rw [e.map_mul, f.map_mul]

theorem Iso.injective (e : Iso G H) {a b : G} (h : e.toFun a = e.toFun b) : a = b := by
  rw [← e.left_inv a, h, e.left_inv]

/-- A bijective homomorphism is an isomorphism. -/
noncomputable def Iso.ofBijective (f : Hom G H) (hi : ∀ a b, f a = f b → a = b)
    (hs : ∀ y, ∃ x, f x = y) : Iso G H where
  toFun := f
  invFun y := (hs y).choose
  left_inv a := hi _ _ (hs (f a)).choose_spec
  right_inv y := (hs y).choose_spec
  map_mul := f.map_mul

theorem Iso.size_eq [Fintype G] [Fintype H] (e : Iso G H) : size G = size H :=
  size_eq_of_bij e.toFun (fun _ _ => e.injective) fun y => ⟨_, e.right_inv y⟩

end Hom

/-! ## Subgroups -/

/-- A subgroup, given by its membership predicate. -/
structure Subgroup (G : Type u) [Group G] where
  /-- Membership. -/
  mem : G → Prop
  one_mem : mem 1
  mul_mem : ∀ {a b}, mem a → mem b → mem (a * b)
  inv_mem : ∀ {a}, mem a → mem a⁻¹

namespace Subgroup

variable {G : Type u} {G' : Type v} [Group G] [Group G']

theorem ext {H K : Subgroup G} (h : ∀ x, H.mem x ↔ K.mem x) : H = K := by
  cases H; cases K
  congr
  exact funext fun x => propext (h x)

/-- Inclusion of subgroups. -/
instance : LE (Subgroup G) := ⟨fun H K => ∀ x, H.mem x → K.mem x⟩

theorem le_antisymm {H K : Subgroup G} (h : H ≤ K) (h' : K ≤ H) : H = K :=
  ext fun x => ⟨h x, h' x⟩

/-- The whole group. -/
def top (G : Type u) [Group G] : Subgroup G := ⟨fun _ => True, trivial, fun _ _ => trivial, fun _ => trivial⟩

/-- The trivial subgroup. -/
def bot (G : Type u) [Group G] : Subgroup G where
  mem x := x = 1
  one_mem := rfl
  mul_mem := by rintro _ _ rfl rfl; exact mul_one 1
  inv_mem := by rintro _ rfl; exact inv_one

theorem mul_mem_iff (H : Subgroup G) {a b : G} (ha : H.mem a) : H.mem (a * b) ↔ H.mem b :=
  ⟨fun h => inv_mul_cancel_left a b ▸ H.mul_mem (H.inv_mem ha) h, H.mul_mem ha⟩

theorem mul_mem_iff_left (H : Subgroup G) {a b : G} (hb : H.mem b) : H.mem (a * b) ↔ H.mem a :=
  ⟨fun h => by simpa [mul_assoc] using H.mul_mem h (H.inv_mem hb), fun h => H.mul_mem h hb⟩

theorem inv_mem_iff (H : Subgroup G) {a : G} : H.mem a⁻¹ ↔ H.mem a :=
  ⟨fun h => inv_inv a ▸ H.inv_mem h, H.inv_mem⟩

theorem pow_mem (H : Subgroup G) {a : G} (h : H.mem a) (n : Nat) : H.mem (a ^ n) := by
  induction n with
  | zero => exact H.one_mem
  | succ n ih => exact H.mul_mem ih h

/-- A subgroup is a group. -/
instance (H : Subgroup G) : Group {x // H.mem x} where
  mul a b := ⟨a.1 * b.1, H.mul_mem a.2 b.2⟩
  one := ⟨1, H.one_mem⟩
  inv a := ⟨a.1⁻¹, H.inv_mem a.2⟩
  mul_assoc a b c := Subtype.ext (mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (one_mul a.1)
  inv_mul a := Subtype.ext (inv_mul a.1)

/-- The inclusion of a subgroup. -/
def incl (H : Subgroup G) : Hom {x // H.mem x} G := ⟨Subtype.val, fun _ _ => rfl⟩

/-- The intersection of two subgroups. -/
def inf (H K : Subgroup G) : Subgroup G where
  mem x := H.mem x ∧ K.mem x
  one_mem := ⟨H.one_mem, K.one_mem⟩
  mul_mem ha hb := ⟨H.mul_mem ha.1 hb.1, K.mul_mem ha.2 hb.2⟩
  inv_mem ha := ⟨H.inv_mem ha.1, K.inv_mem ha.2⟩

/-- The subgroup generated by a set. -/
def closure (s : G → Prop) : Subgroup G where
  mem x := ∀ K : Subgroup G, (∀ y, s y → K.mem y) → K.mem x
  one_mem K _ := K.one_mem
  mul_mem ha hb K hK := K.mul_mem (ha K hK) (hb K hK)
  inv_mem ha K hK := K.inv_mem (ha K hK)

theorem mem_closure {s : G → Prop} {x : G} (h : s x) : (closure s).mem x := fun _ hK => hK x h

theorem closure_le {s : G → Prop} {K : Subgroup G} (h : ∀ x, s x → K.mem x) : closure s ≤ K :=
  fun _ hx => hx K h

/-- The preimage of a subgroup. -/
def comap (f : Hom G G') (K : Subgroup G') : Subgroup G where
  mem x := K.mem (f x)
  one_mem := by rw [f.map_one]; exact K.one_mem
  mul_mem ha hb := by rw [f.map_mul]; exact K.mul_mem ha hb
  inv_mem ha := by rw [f.map_inv]; exact K.inv_mem ha

/-- The image of a subgroup. -/
def map (f : Hom G G') (H : Subgroup G) : Subgroup G' where
  mem y := ∃ x, H.mem x ∧ f x = y
  one_mem := ⟨1, H.one_mem, f.map_one⟩
  mul_mem := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, H.mul_mem ha hb, f.map_mul a b⟩
  inv_mem := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a⁻¹, H.inv_mem ha, f.map_inv a⟩

theorem map_le_iff {f : Hom G G'} {H : Subgroup G} {K : Subgroup G'} : map f H ≤ K ↔ H ≤ comap f K :=
  ⟨fun h x hx => h _ ⟨x, hx, rfl⟩, by rintro h _ ⟨x, hx, rfl⟩; exact h x hx⟩

theorem map_mono {f : Hom G G'} {H K : Subgroup G} (h : H ≤ K) : map f H ≤ map f K := by
  rintro _ ⟨x, hx, rfl⟩; exact ⟨x, h x hx, rfl⟩

/-- The conjugate `g H g⁻¹`. -/
def conj (g : G) (H : Subgroup G) : Subgroup G where
  mem x := H.mem (g⁻¹ * x * g)
  one_mem := by simpa using H.one_mem
  mul_mem ha hb := by simpa [mul_assoc] using H.mul_mem ha hb
  inv_mem ha := by simpa [mul_assoc] using H.inv_mem ha

/-- A normal subgroup is closed under conjugation. -/
class Normal (H : Subgroup G) : Prop where
  conj_mem : ∀ a, H.mem a → ∀ g, H.mem (g * a * g⁻¹)

theorem Normal.conj_mem' {H : Subgroup G} (h : H.Normal) {a : G} (ha : H.mem a) (g : G) :
    H.mem (g⁻¹ * a * g) := by simpa using h.conj_mem a ha g⁻¹

theorem normal_bot : (bot G).Normal := ⟨by rintro _ rfl g; exact (by simp : g * 1 * g⁻¹ = 1)⟩
theorem normal_top : (top G).Normal := ⟨fun _ _ _ => trivial⟩

theorem Normal.comap {f : Hom G G'} {K : Subgroup G'} (h : K.Normal) : (K.comap f).Normal :=
  ⟨fun a ha g => by
    show K.mem (f _)
    rw [f.map_mul, f.map_mul, f.map_inv]; exact h.conj_mem _ ha _⟩

theorem Normal.map {f : Hom G G'} {H : Subgroup G} (h : H.Normal) (hf : ∀ y, ∃ x, f x = y) :
    (H.map f).Normal := by
  constructor
  rintro _ ⟨a, ha, rfl⟩ y
  obtain ⟨g, rfl⟩ := hf y
  exact ⟨g * a * g⁻¹, h.conj_mem a ha g, by simp [f.map_mul]⟩

/-- The normalizer. -/
def normalizer (H : Subgroup G) : Subgroup G where
  mem g := ∀ x, H.mem x ↔ H.mem (g * x * g⁻¹)
  one_mem x := by simp
  mul_mem ha hb x := by rw [hb x, ha]; simp [mul_assoc]
  inv_mem ha x := by rw [ha (_ * _ * _)]; simp [mul_assoc]

theorem le_normalizer (H : Subgroup G) : H ≤ H.normalizer := fun g hg x => by
  rw [H.mul_mem_iff_left (H.inv_mem hg), H.mul_mem_iff hg]

/-- The centralizer of an element. -/
def centralizer (a : G) : Subgroup G where
  mem g := g * a = a * g
  one_mem := by simp
  mul_mem {g h} hg hh := by rw [mul_assoc, hh, ← mul_assoc, hg, mul_assoc]
  inv_mem {g} hg := mul_left_cancel (a := g) (by
    rw [mul_inv_cancel_left, ← mul_assoc, hg, mul_assoc, mul_inv, mul_one])

/-- The center. -/
def center (G : Type u) [Group G] : Subgroup G where
  mem g := ∀ a, g * a = a * g
  one_mem a := by simp
  mul_mem hg hh a := (centralizer a).mul_mem (hg a) (hh a)
  inv_mem hg a := (centralizer a).inv_mem (hg a)

theorem normal_center : (center G).Normal := ⟨fun a ha g => by
  rw [← ha g, mul_assoc, mul_inv, mul_one]; exact ha⟩

theorem normal_of_le_center {H : Subgroup G} (h : H ≤ center G) : H.Normal := ⟨fun a ha g => by
  rw [← h a ha g, mul_assoc, mul_inv, mul_one]; exact ha⟩

theorem normal_of_abelian (h : IsAbelian G) (H : Subgroup G) : H.Normal :=
  normal_of_le_center fun a _ b => h a b

/-! ## Orders and cosets -/

/-- The left cosets `a H`: `a` and `b` are equivalent when `a⁻¹ b` is in `H`. -/
def cosetSetoid (H : Subgroup G) : Setoid G where
  r a b := H.mem (a⁻¹ * b)
  iseqv := {
    refl := fun a => by simpa using H.one_mem
    symm := fun {a b} h => by simpa using H.inv_mem h
    trans := fun {a b c} h h' => by simpa [mul_assoc] using H.mul_mem h h' }

/-- The type of left cosets. -/
abbrev Cosets (H : Subgroup G) : Type u := Quotient H.cosetSetoid

/-- The coset of an element. -/
def cos (H : Subgroup G) (a : G) : H.Cosets := Quotient.mk _ a

theorem cos_eq {H : Subgroup G} {a b : G} : H.cos a = H.cos b ↔ H.mem (a⁻¹ * b) :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem cos_surj (H : Subgroup G) (c : H.Cosets) : ∃ a, H.cos a = c := Quotient.exists_rep c

section Finite

variable [Fintype G] [Fintype G']

/-- The order of a subgroup. -/
noncomputable def order (H : Subgroup G) : Nat := card H.mem

/-- The index of a subgroup: the number of left cosets. -/
noncomputable def index (H : Subgroup G) : Nat := size H.Cosets

theorem order_pos (H : Subgroup G) : 0 < H.order := card_pos.2 ⟨1, H.one_mem⟩

theorem index_pos (H : Subgroup G) : 0 < H.index := size_pos (H.cos 1)

theorem size_eq_order (H : Subgroup G) : size {x // H.mem x} = H.order := size_subtype _

theorem order_mono {H K : Subgroup G} (h : H ≤ K) : H.order ≤ K.order := card_mono h

theorem order_top : (top G).order = size G := card_univ

theorem order_bot : (bot G).order = 1 := card_eq_one 1

theorem eq_of_order_le {H K : Subgroup G} (h : H ≤ K) (hc : K.order ≤ H.order) : H = K :=
  le_antisymm h (eq_of_card_le h hc)

theorem eq_top_of_order {H : Subgroup G} (h : H.order = size G) : H = top G :=
  eq_of_order_le (fun _ _ => trivial) (by rw [order_top, h]; exact Nat.le_refl _)

theorem eq_bot_of_order {H : Subgroup G} (h : H.order = 1) : H = bot G :=
  (eq_of_order_le (H := bot G) (fun x (hx : x = 1) => hx ▸ H.one_mem)
    (by rw [order_bot, h]; exact Nat.le_refl _)).symm

/-- Every coset has as many elements as the subgroup. -/
theorem card_coset (H : Subgroup G) (c : H.Cosets) : card (fun g => H.cos g = c) = H.order := by
  obtain ⟨a, rfl⟩ := H.cos_surj c
  refine (card_eq_of_bij (fun x => a * x) (fun x hx => ?_) (fun x y _ _ => mul_left_cancel)
    fun y hy => ?_).symm
  · exact (cos_eq.2 (by simpa using hx)).symm
  · exact ⟨a⁻¹ * y, cos_eq.1 hy.symm, by simp⟩

/-- Counting the elements whose coset lies in a set of cosets. -/
theorem card_union_cosets (H : Subgroup G) (s : H.Cosets → Prop) :
    card (fun g => s (H.cos g)) = H.order * card s :=
  card_preimage H.cos s _ fun c _ => H.card_coset c

/-- **Lagrange's theorem**: `|H| * [G : H] = |G|` for every subgroup of every finite group. -/
theorem lagrange (H : Subgroup G) : H.order * H.index = size G := by
  have h := H.card_union_cosets fun _ => True
  rw [card_univ, card_univ] at h
  exact h.symm

theorem order_dvd (H : Subgroup G) : H.order ∣ size G := ⟨_, H.lagrange.symm⟩
theorem index_dvd (H : Subgroup G) : H.index ∣ size G := ⟨_, (Nat.mul_comm _ _ ▸ H.lagrange).symm⟩

theorem index_eq_one {H : Subgroup G} (h : H.index = 1) : H = top G :=
  eq_top_of_order (by rw [← H.lagrange, h, Nat.mul_one])

/-- The order of a subgroup of a subgroup divides the larger order. -/
theorem order_dvd_of_le {H K : Subgroup G} (h : H ≤ K) : H.order ∣ K.order := by
  have h1 := (H.comap K.incl).order_dvd
  rw [size_eq_order] at h1
  rwa [show (H.comap K.incl).order = H.order from
    card_eq_of_bij Subtype.val (fun _ hx => hx) (fun _ _ _ _ => Subtype.ext)
      fun y hy => ⟨⟨y, h y hy⟩, hy, rfl⟩] at h1

theorem order_conj (g : G) (H : Subgroup G) : (H.conj g).order = H.order :=
  card_eq_of_bij (fun x => g⁻¹ * x * g) (fun _ hx => hx)
    (fun _ _ _ _ h => mul_left_cancel (mul_right_cancel h))
    fun y hy => ⟨g * y * g⁻¹, by simpa [conj, mul_assoc] using hy, by simp [mul_assoc]⟩

theorem order_map_of_inj {f : Hom G G'} (hf : ∀ a b, f a = f b → a = b) (H : Subgroup G) :
    (H.map f).order = H.order :=
  (card_eq_of_bij f (fun x hx => ⟨x, hx, rfl⟩) (fun a b _ _ => hf a b) fun _ hy => hy).symm

end Finite

end Subgroup

/-! ## Kernel, image, quotient group -/

section Quotient

variable {G : Type u} {G' : Type v} [Group G] [Group G']

/-- The kernel of a homomorphism. -/
def Hom.ker (f : Hom G G') : Subgroup G := (Subgroup.bot G').comap f

/-- The image of a homomorphism. -/
def Hom.image (f : Hom G G') : Subgroup G' := (Subgroup.top G).map f

theorem Hom.mem_ker {f : Hom G G'} {a : G} : f.ker.mem a ↔ f a = 1 := Iff.rfl

theorem Hom.mem_image {f : Hom G G'} {y : G'} : f.image.mem y ↔ ∃ x, f x = y :=
  ⟨fun ⟨x, _, h⟩ => ⟨x, h⟩, fun ⟨x, h⟩ => ⟨x, trivial, h⟩⟩

theorem Hom.normal_ker (f : Hom G G') : f.ker.Normal := Subgroup.normal_bot.comap

instance (f : Hom G G') : f.ker.Normal := f.normal_ker

theorem Hom.eq_iff (f : Hom G G') {a b : G} : f a = f b ↔ f.ker.mem (a⁻¹ * b) := by
  rw [Hom.mem_ker, f.map_mul, f.map_inv]
  exact ⟨fun h => by rw [h, inv_mul], fun h => by simpa using (inv_eq_of_mul h : (f a)⁻¹⁻¹ = f b)⟩

theorem Hom.injective_of_ker {f : Hom G G'} (h : ∀ a, f a = 1 → a = 1) (a b : G) (e : f a = f b) :
    a = b := by
  have := h _ (f.eq_iff.1 e)
  exact mul_left_cancel (a := a⁻¹) (by rw [this, inv_mul])

/-- The quotient by a normal subgroup is a group. -/
instance (N : Subgroup G) [hN : N.Normal] : Group N.Cosets where
  mul := Quotient.lift₂ (fun a b => N.cos (a * b)) fun a c b d h h' => by
    refine Subgroup.cos_eq.2 ?_
    have h1 : (a * c)⁻¹ * (b * d) = c⁻¹ * (a⁻¹ * b) * c * (c⁻¹ * d) := by simp [mul_assoc]
    rw [h1]; exact N.mul_mem (hN.conj_mem' h c) h'
  one := N.cos 1
  inv := Quotient.lift (fun a => N.cos a⁻¹) fun a b h => by
    refine Subgroup.cos_eq.2 ?_
    have h1 : a⁻¹⁻¹ * b⁻¹ = b * (a⁻¹ * b)⁻¹ * b⁻¹ := by simp
    rw [h1]; exact hN.conj_mem _ (N.inv_mem h) b
  mul_assoc a b c := by
    induction a using Quotient.inductionOn with | _ a
    induction b using Quotient.inductionOn with | _ b
    induction c using Quotient.inductionOn with | _ c
    exact congrArg N.cos (mul_assoc a b c)
  one_mul a := by
    induction a using Quotient.inductionOn with | _ a
    exact congrArg N.cos (one_mul a)
  inv_mul a := by
    induction a using Quotient.inductionOn with | _ a
    exact congrArg N.cos (inv_mul a)

/-- The quotient map. -/
def Subgroup.proj (N : Subgroup G) [N.Normal] : Hom G N.Cosets := ⟨N.cos, fun _ _ => rfl⟩

theorem Subgroup.proj_surj (N : Subgroup G) [N.Normal] (c : N.Cosets) : ∃ a, N.proj a = c := N.cos_surj c

theorem Subgroup.proj_eq_one {N : Subgroup G} [N.Normal] {a : G} : N.proj a = 1 ↔ N.mem a := by
  refine Iff.trans ⟨Eq.symm, Eq.symm⟩ (Iff.trans (Subgroup.cos_eq (H := N) (a := 1) (b := a)) ?_)
  simp

theorem Subgroup.ker_proj (N : Subgroup G) [N.Normal] : N.proj.ker = N :=
  Subgroup.ext fun _ => proj_eq_one

/-- **First isomorphism theorem**: `G / ker f` is isomorphic to the image of `f`. -/
noncomputable def firstIso (f : Hom G G') : Iso f.ker.Cosets {y // f.image.mem y} := by
  refine Iso.ofBijective ⟨Quotient.lift (fun a => (⟨f a, a, trivial, rfl⟩ : {y // f.image.mem y})) ?_, ?_⟩
    ?_ ?_
  · intro a b h
    exact Subtype.ext (f.eq_iff.2 h)
  · intro a b
    induction a using Quotient.inductionOn with | _ a
    induction b using Quotient.inductionOn with | _ b
    exact Subtype.ext (f.map_mul a b)
  · intro a b h
    induction a using Quotient.inductionOn with | _ a
    induction b using Quotient.inductionOn with | _ b
    exact Quotient.sound (f.eq_iff.1 (congrArg Subtype.val h))
  · rintro ⟨_, a, _, rfl⟩
    exact ⟨f.ker.cos a, rfl⟩

/-- The isomorphism sends the coset of `a` to `f a`. -/
theorem firstIso_cos (f : Hom G G') (a : G) : ((firstIso f).toFun (f.ker.cos a)).1 = f a := rfl

theorem first_isomorphism (f : Hom G G') : Isomorphic f.ker.Cosets {y // f.image.mem y} := ⟨firstIso f⟩

/-- For an onto homomorphism the quotient by the kernel is the whole target. -/
theorem first_isomorphism_surjective (f : Hom G G') (hf : ∀ y, ∃ x, f x = y) :
    Isomorphic f.ker.Cosets G' :=
  ⟨(firstIso f).trans (Iso.ofBijective f.image.incl (fun _ _ => Subtype.ext)
    fun y => ⟨⟨y, Hom.mem_image.2 (hf y)⟩, rfl⟩)⟩

/-- The first isomorphism theorem for a subgroup that is known to be the kernel. -/
theorem first_isomorphism_of_ker (f : Hom G G') (hf : ∀ y, ∃ x, f x = y) (N : Subgroup G) [N.Normal]
    (h : f.ker = N) : Isomorphic N.Cosets G' := by
  subst h; exact first_isomorphism_surjective f hf

/-- **Second isomorphism theorem**: `H / (H ∩ N)` is isomorphic to `H N / N`, the image of `H` in
`G / N`. -/
theorem second_isomorphism (H N : Subgroup G) [N.Normal] :
    ∃ _ : (N.comap H.incl).Normal, Isomorphic (N.comap H.incl).Cosets {y // (H.map N.proj).mem y} := by
  haveI hN : (N.comap H.incl).Normal := ‹N.Normal›.comap
  refine ⟨hN, first_isomorphism_of_ker
    ⟨fun x => ⟨N.proj x.1, x.1, x.2, rfl⟩, fun a b => Subtype.ext (N.proj.map_mul a.1 b.1)⟩ ?_ _ ?_⟩
  · rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
  · exact Subgroup.ext fun x => ⟨fun h =>
      Subgroup.proj_eq_one (N := N).1 (congrArg Subtype.val h : N.proj x.1 = 1),
      fun h => Subtype.ext (Subgroup.proj_eq_one (N := N).2 h)⟩

/-- **Third isomorphism theorem**: for normal `N ≤ H` the quotient `(G/N) / (H/N)` is isomorphic to
`G / H`. -/
theorem third_isomorphism (N H : Subgroup G) [N.Normal] [H.Normal] (h : N ≤ H) :
    ∃ _ : (H.map N.proj).Normal, Isomorphic (H.map N.proj).Cosets H.Cosets := by
  haveI hN : (H.map N.proj).Normal := ‹H.Normal›.map N.proj_surj
  refine ⟨hN, first_isomorphism_of_ker ⟨Quotient.lift H.proj fun a b hab => ?_, fun a b => ?_⟩ ?_ _ ?_⟩
  · exact Subgroup.cos_eq.2 (h _ hab)
  · induction a using Quotient.inductionOn with | _ a
    induction b using Quotient.inductionOn with | _ b
    exact H.proj.map_mul a b
  · intro y
    obtain ⟨x, rfl⟩ := H.proj_surj y
    exact ⟨N.proj x, rfl⟩
  · refine Subgroup.ext fun y => ?_
    obtain ⟨x, rfl⟩ := N.proj_surj y
    constructor
    · intro hx; exact ⟨x, Subgroup.proj_eq_one.1 hx, rfl⟩
    · rintro ⟨z, hz, e⟩
      have h1 := h _ (Subgroup.cos_eq.1 e)
      exact Subgroup.proj_eq_one.2 ((H.mul_mem_iff (H.inv_mem hz)).1 h1)

section Finite

variable [Fintype G] [Fintype G']

theorem Hom.order_ker_mul_image (f : Hom G G') : f.ker.order * f.image.order = size G := by
  rw [← f.ker.lagrange, ← f.image.size_eq_order]
  exact congrArg _ (firstIso f).size_eq.symm

/-- The preimage of `K` under an onto map has `|ker f| * |K|` elements. -/
theorem Subgroup.order_comap {f : Hom G G'} (hf : ∀ y, ∃ x, f x = y) (K : Subgroup G') :
    (K.comap f).order = f.ker.order * K.order := by
  refine card_preimage f K.mem _ fun y _ => ?_
  obtain ⟨a, rfl⟩ := hf y
  rw [← f.ker.card_coset (f.ker.cos a)]
  refine card_congr fun x => ?_
  rw [cos_eq, f.eq_iff]

end Finite

/-! ## The correspondence theorem -/

namespace Subgroup

theorem le_comap_proj (N : Subgroup G) [N.Normal] (K : Subgroup N.Cosets) : N ≤ K.comap N.proj :=
  fun x hx => by show K.mem (N.proj x); rw [proj_eq_one.2 hx]; exact K.one_mem

theorem comap_map_proj {N H : Subgroup G} [N.Normal] (h : N ≤ H) : (H.map N.proj).comap N.proj = H := by
  refine ext fun x => ⟨?_, fun hx => ⟨x, hx, rfl⟩⟩
  rintro ⟨y, hy, e⟩
  have := h _ (cos_eq.1 e)
  exact (H.mul_mem_iff (H.inv_mem hy)).1 this

theorem map_comap_of_surj {f : Hom G G'} (hf : ∀ y, ∃ x, f x = y) (K : Subgroup G') :
    (K.comap f).map f = K := by
  refine ext fun y => ⟨by rintro ⟨x, hx, rfl⟩; exact hx, fun hy => ?_⟩
  obtain ⟨x, rfl⟩ := hf y
  exact ⟨x, hy, rfl⟩

/-- **Correspondence theorem.** Preimage under `G → G/N` and image are inverse to each other between
the subgroups of `G/N` and the subgroups of `G` that contain `N`, and both preserve inclusion. -/
theorem correspondence (N : Subgroup G) [N.Normal] :
    (∀ K : Subgroup N.Cosets, N ≤ K.comap N.proj ∧ (K.comap N.proj).map N.proj = K) ∧
    (∀ H : Subgroup G, N ≤ H → (H.map N.proj).comap N.proj = H) ∧
    (∀ K L : Subgroup N.Cosets, K ≤ L ↔ K.comap N.proj ≤ L.comap N.proj) := by
  refine ⟨fun K => ⟨N.le_comap_proj K, map_comap_of_surj N.proj_surj K⟩, fun H => comap_map_proj,
    fun K L => ⟨fun h x => h _, fun h y hy => ?_⟩⟩
  obtain ⟨x, rfl⟩ := N.proj_surj y
  exact h x hy

/-- Every subgroup of `G/N` comes from exactly one subgroup of `G` that contains `N`. -/
theorem correspondence_unique (N : Subgroup G) [N.Normal] (K : Subgroup N.Cosets) :
    ∃ H, (N ≤ H ∧ H.map N.proj = K) ∧ ∀ H', N ≤ H' ∧ H'.map N.proj = K → H' = H :=
  ⟨K.comap N.proj, (N.correspondence.1 K), fun H' h => by rw [← h.2, comap_map_proj h.1]⟩

/-- The correspondence preserves normality in both directions. -/
theorem correspondence_normal (N : Subgroup G) [N.Normal] (K : Subgroup N.Cosets) :
    K.Normal ↔ (K.comap N.proj).Normal :=
  ⟨Normal.comap, fun h => map_comap_of_surj N.proj_surj K ▸ h.map N.proj_surj⟩

/-- The correspondence preserves the index. -/
theorem correspondence_index [Fintype G] (N : Subgroup G) [N.Normal] (K : Subgroup N.Cosets) :
    (K.comap N.proj).index = K.index := by
  have h1 := (K.comap N.proj).lagrange
  rw [order_comap N.proj_surj, ker_proj, ← N.lagrange, Nat.mul_assoc] at h1
  exact Nat.eq_of_mul_eq_mul_left K.order_pos
    ((Nat.eq_of_mul_eq_mul_left N.order_pos h1).trans K.lagrange.symm)

/-! ## Subgroups of index two -/

theorem index_two_inv_mul [Fintype G] {H : Subgroup G} (h : H.index = 2) {a b : G} (ha : ¬ H.mem a)
    (hb : ¬ H.mem b) : H.mem (a⁻¹ * b) := by
  refine Classical.byContradiction fun hab => ?_
  have h1 : [H.cos 1, H.cos a, H.cos b].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, cos_eq,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨by simpa using ha, by simpa using hb⟩, hab⟩
  have h2 := length_le_card (s := fun _ => True) h1 fun _ _ => trivial
  rw [card_univ] at h2
  have h3 : size H.Cosets = 2 := h
  simp only [List.length_cons, List.length_nil] at h2
  omega

/-- **Index two implies normal.** -/
theorem normal_of_index_two [Fintype G] {H : Subgroup G} (h : H.index = 2) : H.Normal := by
  refine ⟨fun a ha g => ?_⟩
  by_cases hg : H.mem g
  · exact H.mul_mem (H.mul_mem hg ha) (H.inv_mem hg)
  · refine Classical.byContradiction fun hx => hg ?_
    have h1 := index_two_inv_mul h hx hg
    have h2 : (g * a * g⁻¹)⁻¹ * g = g * a⁻¹ := by simp [mul_assoc]
    rw [h2] at h1
    exact (H.mul_mem_iff_left (H.inv_mem ha)).1 h1

/-- A subgroup of index two contains every square. -/
theorem sq_mem_of_index_two [Fintype G] {H : Subgroup G} (h : H.index = 2) (g : G) : H.mem (g * g) := by
  by_cases hg : H.mem g
  · exact H.mul_mem hg hg
  · have := index_two_inv_mul h (a := g⁻¹) (b := g) (fun h' => hg (H.inv_mem_iff.1 h')) hg
    rwa [inv_inv] at this

end Subgroup

end Quotient

end FiniteGroupsSylow
