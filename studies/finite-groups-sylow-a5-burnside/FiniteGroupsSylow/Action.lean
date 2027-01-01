import FiniteGroupsSylow.Cyclic

/-!
# Group actions

Orbits, stabilizers and fixed points; the orbit-stabilizer theorem, Burnside's lemma, the class
equation, and the fixed-point congruence for groups of prime power order.
-/

namespace FiniteGroupsSylow

universe u v w

/-- An action of a group on a type. It is a structure, since one group acts in many ways. -/
structure GroupAction (G : Type u) (X : Type v) [Group G] where
  /-- The action map. -/
  smul : G → X → X
  one_smul : ∀ x, smul 1 x = x
  mul_smul : ∀ a b x, smul (a * b) x = smul a (smul b x)

namespace GroupAction

variable {G : Type u} {X : Type v} [Group G] (A : GroupAction G X)

/-- Two points are equivalent when one is moved to the other. -/
def orbitSetoid : Setoid X where
  r x y := ∃ g, A.smul g x = y
  iseqv := {
    refl := fun x => ⟨1, A.one_smul x⟩
    symm := by
      rintro x _ ⟨g, rfl⟩
      exact ⟨g⁻¹, by rw [← A.mul_smul, inv_mul, A.one_smul]⟩
    trans := by
      rintro x _ _ ⟨g, rfl⟩ ⟨h, rfl⟩
      exact ⟨h * g, A.mul_smul h g x⟩ }

/-- The set of orbits. -/
abbrev Orbits : Type v := Quotient A.orbitSetoid

/-- The orbit of a point, as an element of the set of orbits. -/
def cls (x : X) : A.Orbits := Quotient.mk _ x

/-- The orbit of a point, as a subset. -/
def orbit (x : X) : X → Prop := fun y => ∃ g, A.smul g x = y

theorem cls_eq {x y : X} : A.cls x = A.cls y ↔ A.orbit x y :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- The stabilizer of a point. -/
def stabilizer (x : X) : Subgroup G where
  mem g := A.smul g x = x
  one_mem := A.one_smul x
  mul_mem {a b} ha hb := by rw [A.mul_smul, hb, ha]
  inv_mem {a} ha := by
    have := congrArg (A.smul a⁻¹) ha
    rw [← A.mul_smul, inv_mul, A.one_smul] at this
    exact this.symm

/-- The points fixed by one element. -/
def fixedBy (g : G) : X → Prop := fun x => A.smul g x = x

/-- The points fixed by the whole group. -/
def Fixed : X → Prop := fun x => ∀ g, A.smul g x = x

/-- Restricting an action along a homomorphism. -/
def comp {H : Type w} [Group H] (f : Hom H G) : GroupAction H X where
  smul h := A.smul (f h)
  one_smul x := by rw [f.map_one, A.one_smul]
  mul_smul a b x := by rw [f.map_mul, A.mul_smul]

theorem smul_inj {g : G} {x y : X} (h : A.smul g x = A.smul g y) : x = y := by
  have := congrArg (A.smul g⁻¹) h
  rwa [← A.mul_smul, ← A.mul_smul, inv_mul, A.one_smul, A.one_smul] at this

section Finite

variable [Fintype G] [Fintype X]

/-- **Orbit-stabilizer theorem**: `|Orb x| * |Stab x| = |G|`. -/
theorem orbit_stabilizer (x : X) : card (A.orbit x) * (A.stabilizer x).order = size G := by
  have h := card_preimage (fun g => A.smul g x) (A.orbit x) (A.stabilizer x).order ?_
  · rw [Nat.mul_comm, ← h, ← card_univ]
    exact card_congr fun g => ⟨fun _ => trivial, fun _ => ⟨g, rfl⟩⟩
  · rintro _ ⟨a, rfl⟩
    refine (card_eq_of_bij (fun g => a * g) (fun g hg => ?_) (fun _ _ _ _ => mul_left_cancel)
      fun g hg => ⟨a⁻¹ * g, ?_, by simp⟩).symm
    · show A.smul (a * g) x = _
      rw [A.mul_smul]; exact congrArg _ hg
    · show A.smul (a⁻¹ * g) x = x
      rw [A.mul_smul]
      exact (congrArg (A.smul a⁻¹) hg).trans (by rw [← A.mul_smul, inv_mul, A.one_smul])

theorem card_orbit_dvd (x : X) : card (A.orbit x) ∣ size G := ⟨_, (A.orbit_stabilizer x).symm⟩

/-- The size of an orbit is the index of the stabilizer. -/
theorem card_orbit (x : X) : card (A.orbit x) = (A.stabilizer x).index :=
  Nat.eq_of_mul_eq_mul_right (A.stabilizer x).order_pos
    ((A.orbit_stabilizer x).trans (((A.stabilizer x).lagrange).symm.trans (Nat.mul_comm _ _)))

omit [Fintype G] in
theorem card_cls (x : X) : card (fun y => A.cls y = A.cls x) = card (A.orbit x) :=
  card_congr fun _ => Eq.comm.trans A.cls_eq

omit [Fintype G] in
/-- The points are counted orbit by orbit. -/
theorem size_eq_sum_orbits : size X = sum fun c : A.Orbits => card fun y => A.cls y = c := by
  rw [← card_univ, card_fibres A.cls]
  exact sum_congr fun c => card_congr fun x => ⟨And.right, fun h => ⟨trivial, h⟩⟩

open Classical in
/-- **Burnside's orbit-counting lemma**, in integers: `|X/G| * |G| = ∑ g, |Fix g|`. -/
theorem burnside : size A.Orbits * size G = sum fun g => card (A.fixedBy g) := by
  have h1 : (sum fun g => card (A.fixedBy g)) = sum fun x => (A.stabilizer x).order :=
    double_count fun g x => A.smul g x = x
  rw [h1, sum_fibres A.cls, ← sum_const]
  refine sum_congr fun c => ?_
  obtain ⟨x, hx⟩ := Quotient.exists_rep c
  have hx : A.cls x = c := hx
  subst hx
  rw [sum_one_eq_card (fun y => A.cls y = A.cls x) _ (A.stabilizer x).order]
  · rw [card_cls, Nat.mul_comm, orbit_stabilizer]
  · intro y hy
    have e : card (A.orbit y) = card (A.orbit x) := by rw [← card_cls, ← card_cls, hy]
    have h2 := A.orbit_stabilizer y
    rw [e, ← A.orbit_stabilizer x] at h2
    simp only [hy, ↓reduceIte]
    exact Nat.eq_of_mul_eq_mul_left (card_pos.2 (⟨x, 1, A.one_smul x⟩ : ∃ y, A.orbit x y)) h2
  · intro y hy
    simp [hy]

omit [Fintype G] in
/-- A point is fixed exactly when its orbit has one element. -/
theorem fixed_iff_card {x : X} : A.Fixed x ↔ card (A.orbit x) = 1 := by
  constructor
  · intro h
    rw [← card_eq_one x]
    exact card_congr fun y => ⟨by rintro ⟨g, rfl⟩; exact h g, by rintro rfl; exact ⟨1, A.one_smul _⟩⟩
  · intro h g
    exact eq_of_card_le (s := fun y => y = x) (t := A.orbit x)
      (by rintro _ rfl; exact ⟨1, A.one_smul _⟩) (by rw [h, card_eq_one]; exact Nat.le_refl _)
      _ ⟨g, rfl⟩

/-- **Fixed-point congruence.** A group of order `p ^ k` that acts on a finite set `X` satisfies
`|X| ≡ |Fix| mod p`. -/
theorem card_fixed_mod {p k : Nat} (hp : IsPrime p) (hG : size G = p ^ k) :
    size X % p = card A.Fixed % p := by
  rw [size_eq_sum_orbits A, card_fibres A.cls]
  refine sum_mod_congr fun c => ?_
  obtain ⟨x, rfl⟩ := Quotient.exists_rep c
  by_cases h : A.Fixed x
  · refine congrArg (· % p) (card_congr fun y => ⟨fun hy => ⟨?_, hy⟩, And.right⟩)
    obtain ⟨g, rfl⟩ := A.cls_eq.1 (Eq.symm hy)
    intro a; rw [h g, h a]
  · have h1 : card (fun y => A.Fixed y ∧ A.cls y = Quotient.mk _ x) = 0 := by
      refine card_empty fun y hy => h ?_
      obtain ⟨g, rfl⟩ := A.cls_eq.1 hy.2
      rw [hy.1 g]; exact hy.1
    have h2 := (hp.eq_one_or_dvd (hG ▸ A.card_orbit_dvd x)).resolve_left fun h' => h (A.fixed_iff_card.2 h')
    rw [h1, show (card fun y => A.cls y = Quotient.mk _ x) = card (A.orbit x) from A.card_cls x,
      Nat.mod_eq_zero_of_dvd h2, Nat.zero_mod]

end Finite

end GroupAction

/-! ## Standard actions -/

section Standard

variable {G : Type u} [Group G]

/-- A group acts on the left cosets of a subgroup by left multiplication. -/
def cosetAction (H : Subgroup G) : GroupAction G H.Cosets where
  smul g := Quotient.lift (fun a => H.cos (g * a)) fun a b (h : H.mem (a⁻¹ * b)) =>
    Subgroup.cos_eq.2 (by simpa [mul_assoc] using h)
  one_smul c := by
    induction c using Quotient.inductionOn with | _ a
    exact congrArg H.cos (one_mul a)
  mul_smul g h c := by
    induction c using Quotient.inductionOn with | _ a
    exact congrArg H.cos (mul_assoc g h a)

theorem cosetAction_cos (H : Subgroup G) (g a : G) : (cosetAction H).smul g (H.cos a) = H.cos (g * a) := rfl

/-- A group acts on itself by conjugation. -/
def conjAction (G : Type u) [Group G] : GroupAction G G where
  smul g x := g * x * g⁻¹
  one_smul x := by simp
  mul_smul a b x := by simp [mul_assoc]

/-- The conjugacy classes. -/
abbrev ConjClasses (G : Type u) [Group G] : Type u := (conjAction G).Orbits

/-- The conjugacy class of an element, as a subset. -/
def conjClass (x : G) : G → Prop := (conjAction G).orbit x

theorem stabilizer_conjAction (x : G) : (conjAction G).stabilizer x = Subgroup.centralizer x := by
  refine Subgroup.ext fun g => ?_
  show g * x * g⁻¹ = x ↔ g * x = x * g
  constructor
  · intro h
    have := congrArg (· * g) h
    simpa [mul_assoc] using this
  · intro h
    rw [h]; simp [mul_assoc]

theorem fixed_conjAction (x : G) : (conjAction G).Fixed x ↔ (Subgroup.center G).mem x := by
  show (∀ g, g * x * g⁻¹ = x) ↔ ∀ g, x * g = g * x
  refine forall_congr' fun g => ?_
  have : g * x * g⁻¹ = x ↔ g * x = x * g := by
    show ((conjAction G).stabilizer x).mem g ↔ _
    rw [stabilizer_conjAction]; exact Iff.rfl
  exact this.trans Eq.comm

section Finite

variable [Fintype G]

/-- The size of a conjugacy class is the index of the centralizer. -/
theorem card_conjClass (x : G) : card (conjClass x) = (Subgroup.centralizer x).index := by
  rw [← stabilizer_conjAction]; exact (conjAction G).card_orbit x

theorem card_conjClass_dvd (x : G) : card (conjClass x) ∣ size G := (conjAction G).card_orbit_dvd x

open Classical in
/-- **Class equation**: `|G| = |Z(G)| + ∑ [G : C(x)]`, where the sum runs over the conjugacy classes
that are not in the center and `x` is any chosen representative. -/
theorem class_equation (rep : ConjClasses G → G) (hrep : ∀ c, (conjAction G).cls (rep c) = c) :
    size G = (Subgroup.center G).order +
      sum fun c : ConjClasses G =>
        if (Subgroup.center G).mem (rep c) then 0 else (Subgroup.centralizer (rep c)).index := by
  rw [Subgroup.order, card_fibres (conjAction G).cls, ← sum_add, (conjAction G).size_eq_sum_orbits]
  refine sum_congr fun c => ?_
  have hc : card (fun y => (conjAction G).cls y = c) = card (conjClass (rep c)) := by
    rw [conjClass, ← (conjAction G).card_cls, hrep]
  by_cases h : (Subgroup.center G).mem (rep c)
  · have hf := (fixed_conjAction _).2 h
    have : card (fun a => (Subgroup.center G).mem a ∧ (conjAction G).cls a = c) = 1 := by
      rw [← card_eq_one (rep c)]
      refine card_congr fun a => ⟨fun ha => ?_, by rintro rfl; exact ⟨h, hrep c⟩⟩
      obtain ⟨g, rfl⟩ := (conjAction G).cls_eq.1 ((hrep c).trans ha.2.symm)
      exact hf g
    rw [hc, this, show card (conjClass (rep c)) = 1 from (conjAction G).fixed_iff_card.1 hf]
    simp [h]
  · have : card (fun a => (Subgroup.center G).mem a ∧ (conjAction G).cls a = c) = 0 := by
      refine card_empty fun a ha => h ?_
      obtain ⟨g, e⟩ := (conjAction G).cls_eq.1 (ha.2.trans (hrep c).symm)
      have := (fixed_conjAction a).2 ha.1 g
      rw [← e, this]; exact ha.1
    rw [hc, this, card_conjClass]
    simp [h]

/-- Representatives of the conjugacy classes exist, so the class equation applies to every group. -/
theorem exists_class_representatives (G : Type u) [Group G] :
    ∃ rep : ConjClasses G → G, ∀ c, (conjAction G).cls (rep c) = c :=
  ⟨fun c => (Quotient.exists_rep c).choose, fun c => (Quotient.exists_rep c).choose_spec⟩

end Finite

end Standard

end FiniteGroupsSylow
