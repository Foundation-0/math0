import Init

/-!
# Directed interconnects

The transitivity results use arbitrary groups. Finite enumerations enter only for
counting. Right cosets Hx carry a right action. For left cosets xH the action is
on the left. The two conventions are interchanged by reversing multiplication.

The strict Moore inequality at the end uses integer walk matrices. A finite sum
of Gram matrices allows a trace comparison without spectral assumptions.
-/

namespace Interconnects

universe u v

def Transitive {V : Type v} (edge : V → V → Prop) : Prop :=
  ∀ x y, ∃ f g : V → V, f x = y ∧ (∀ z, g (f z) = z) ∧
    (∀ z, f (g z) = z) ∧ (∀ z w, edge (f z) (f w) ↔ edge z w)

structure Group (G : Type u) where
  mul : G → G → G
  one : G
  inv : G → G
  assoc (x y z : G) : mul (mul x y) z = mul x (mul y z)
  unitL (x : G) : mul one x = x
  unitR (x : G) : mul x one = x
  invL (x : G) : mul (inv x) x = one
  invR (x : G) : mul x (inv x) = one

namespace Group

variable {G : Type u} (M : Group G)
local infixl:70 " ⋆ " => M.mul
local prefix:75 "⁻" => M.inv

theorem cancelR (x y : G) : x ⋆ ⁻y ⋆ y = x := by
  rw [M.assoc, M.invL, M.unitR]

theorem cancelL (x y : G) : ⁻x ⋆ (x ⋆ y) = y := by
  rw [← M.assoc, M.invL, M.unitL]

theorem invMul (x y : G) : ⁻(x ⋆ y) = ⁻y ⋆ ⁻x := by
  calc
    _ = ⁻(x ⋆ y) ⋆ ((x ⋆ y) ⋆ (⁻y ⋆ ⁻x)) := by
      rw [M.assoc x y (⁻y ⋆ ⁻x), ← M.assoc y, M.invR, M.unitL, M.invR, M.unitR]
    _ = _ := M.cancelL _ _

def Cayley (S : G → Prop) (x y : G) : Prop := ∃ s, S s ∧ y = x ⋆ s

theorem leftTranslation (S : G → Prop) (a x y : G) :
    M.Cayley S (a ⋆ x) (a ⋆ y) ↔ M.Cayley S x y := by
  constructor
  · rintro ⟨s, hs, e⟩
    refine ⟨s, hs, ?_⟩
    rw [M.assoc] at e
    simpa only [M.cancelL] using congrArg (M.mul (⁻a)) e
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, hs, (M.assoc _ _ _).symm⟩

theorem cayleyTransitive (S : G → Prop) : Transitive (M.Cayley S) := by
  intro x y
  let a := y ⋆ ⁻x
  exact ⟨M.mul a, M.mul (⁻a), M.cancelR y x, M.cancelL a,
    fun z => by rw [← M.assoc, M.invR, M.unitL], M.leftTranslation S a⟩

structure Subgroup where
  has : G → Prop
  unit : has M.one
  prod {x y} : has x → has y → has (x ⋆ y)
  inverse {x} : has x → has (⁻x)

variable {M} (H : M.Subgroup) (S : G → Prop)

def Double (z : G) : Prop :=
  ∃ a s b, H.has a ∧ S s ∧ H.has b ∧ z = a ⋆ s ⋆ b

theorem doubleClosed {a b z : G} (ha : H.has a) (hb : H.has b) (hz : Double H S z) :
    Double H S (a ⋆ z ⋆ b) := by
  rcases hz with ⟨u, s, v, hu, hs, hv, rfl⟩
  exact ⟨a ⋆ u, s, v ⋆ b, H.prod ha hu, hs, H.prod hv hb, by simp only [M.assoc]⟩

def RightArc (x y : G) : Prop := Double H S (y ⋆ ⁻x)

theorem changeReps {x y x' y' : G} (hx : H.has (x' ⋆ ⁻x)) (hy : H.has (y' ⋆ ⁻y))
    (h : RightArc H S x y) : RightArc H S x' y' := by
  have t := doubleClosed H S hy (H.inverse hx) h
  rw [M.invMul, ← M.assoc (y' ⋆ ⁻y) y, M.cancelR, M.assoc y', ← M.assoc (⁻x), M.invR, M.unitL] at t
  exact t

theorem rightArc_translate (a x y : G) :
    RightArc H S (x ⋆ a) (y ⋆ a) ↔ RightArc H S x y := by
  unfold RightArc
  rw [M.invMul, ← M.assoc, M.assoc y a, M.invR, M.unitR]

/-- A presentation of the quotient by a projection and one representative per vertex. -/
structure RightCosets (V : Type v) where
  proj : G → V
  rep : V → G
  section_eq (x : V) : proj (rep x) = x
  same (x y : G) : proj y = proj x ↔ H.has (y ⋆ ⁻x)

/-- The right-coset equivalence relation and its canonical projection. -/
def rightClasses : Setoid G where
  r y x := H.has (y ⋆ ⁻x)
  iseqv := by
    constructor
    · intro x
      rw [M.invR]
      exact H.unit
    · intro x y h
      have k := H.inverse h
      have e : ⁻(⁻y) = y := by
        calc
          _ = ⁻(⁻y) ⋆ (⁻y ⋆ y) := by rw [M.invL, M.unitR]
          _ = y := M.cancelL _ _
      rw [M.invMul, e] at k
      exact k
    · intro x y z h k
      have t := H.prod h k
      rw [← M.assoc, M.cancelR] at t
      exact t

noncomputable def quotientAction : RightCosets H (Quotient (rightClasses H)) where
  proj := Quotient.mk (rightClasses H)
  rep x := Classical.choose (Quotient.exists_rep x)
  section_eq x := Classical.choose_spec (Quotient.exists_rep x)
  same _ _ := ⟨Quotient.exact, Quotient.sound (s := rightClasses H)⟩

namespace RightCosets

variable {V : Type v} {H} (Q : RightCosets H V)

def edge (x y : V) : Prop := RightArc H S (Q.rep x) (Q.rep y)

theorem wellDefined (x y : G) : Q.edge S (Q.proj x) (Q.proj y) ↔ RightArc H S x y := by
  constructor
  · exact changeReps H S ((Q.same _ _).mp (Q.section_eq _).symm)
      ((Q.same _ _).mp (Q.section_eq _).symm)
  · exact changeReps H S ((Q.same _ _).mp (Q.section_eq _))
      ((Q.same _ _).mp (Q.section_eq _))

def translate (a : G) (x : V) := Q.proj (Q.rep x ⋆ a)

theorem translate_proj (a x : G) : Q.translate a (Q.proj x) = Q.proj (x ⋆ a) := by
  apply (Q.same _ _).mpr
  rw [M.invMul, ← M.assoc, M.assoc _ a, M.invR, M.unitR]
  exact (Q.same _ _).mp (Q.section_eq _)

theorem preserves (a : G) (x y : V) :
    Q.edge S (Q.translate a x) (Q.translate a y) ↔ Q.edge S x y :=
  (Q.wellDefined S _ _).trans (rightArc_translate H S a _ _)

theorem transitive : Transitive (Q.edge S) := by
  intro x y
  let a := ⁻(Q.rep x) ⋆ Q.rep y
  refine ⟨Q.translate a, Q.translate (⁻a), ?_, ?_, ?_, Q.preserves S a⟩
  · unfold translate
    dsimp [a]
    rw [← M.assoc, M.invR, M.unitL, Q.section_eq]
  · intro z
    exact (Q.translate_proj (⁻a) (Q.rep z ⋆ a)).trans
      (by rw [M.assoc, M.invR, M.unitR, Q.section_eq])
  · intro z
    exact (Q.translate_proj a (Q.rep z ⋆ ⁻a)).trans (by rw [M.cancelR, Q.section_eq])

end RightCosets

/-- Passing to the opposite group gives left cosets and left translations. -/
def op (M : Group G) : Group G where
  mul x y := M.mul y x
  one := M.one
  inv := M.inv
  assoc x y z := (M.assoc z y x).symm
  unitL := M.unitR
  unitR := M.unitL
  invL := M.invR
  invR := M.invL

def Subgroup.op : M.op.Subgroup where
  has := H.has
  unit := H.unit
  prod a b := H.prod b a
  inverse := H.inverse

theorem double_op (z : G) : Double H.op S z ↔ Double H S z := by
  constructor <;> rintro ⟨a, s, b, ha, hs, hb, rfl⟩
  · exact ⟨b, s, a, hb, hs, ha, (M.assoc b s a).symm⟩
  · exact ⟨b, s, a, hb, hs, ha, M.assoc a s b⟩

variable {V : Type v}

theorem leftCosetTransitive (Q : RightCosets H.op V) :
    Transitive (fun x y => Double H S (⁻(Q.rep x) ⋆ Q.rep y)) := by
  have eq : (fun x y => Double H S (⁻(Q.rep x) ⋆ Q.rep y)) = Q.edge S :=
    funext fun _ => funext fun _ => propext (double_op H S _).symm
  rw [eq]
  exact Q.transitive S

theorem leftCosetPreserves (Q : RightCosets H.op V) (a : G) (x y : V) :
    Q.edge S (Q.proj (a ⋆ Q.rep x)) (Q.proj (a ⋆ Q.rep y)) ↔ Q.edge S x y :=
  Q.preserves S a x y

/-- A finite set represented by an enumeration with no repetitions. -/
structure Enumerates {α : Type u} (P : α → Prop) (l : List α) : Prop where
  unique : l.Nodup
  exact_mem (x : α) : x ∈ l ↔ P x

private theorem blockNodup (l : List V) (h : List G) (f : V → G → G)
    (hl : l.Nodup) (hh : h.Nodup)
    (inj : ∀ x a y b, a ∈ h → b ∈ h → f x a = f y b → x = y ∧ a = b) :
    (l.flatMap fun x => h.map (f x)).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hl
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨?_, ih hxs, ?_⟩
    · clear ih
      have same : ∀ a b, a ∈ h → b ∈ h → f x a = f x b → a = b :=
        fun a b ha hb he => (inj x a x b ha hb he).2
      clear inj
      induction h with
      | nil => exact List.nodup_nil
      | cons a as ih =>
        obtain ⟨ha, has⟩ := List.nodup_cons.mp hh
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih has (fun a b u v => same a b (by simp [u]) (by simp [v]))⟩
        intro e
        obtain ⟨b, hb, he⟩ := List.mem_map.mp e
        exact ha ((same b a (by simp [hb]) (by simp) he) ▸ hb)
    · intro a ha b hb he
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
      obtain ⟨y, hy, hm⟩ := List.mem_flatMap.mp hb
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hm
      exact hx ((inj x u y v hu hv he).1.symm ▸ hy)

/-- The out-neighbor cosets give a disjoint decomposition of H S H into blocks
of size |H|. The first conclusion records exact divisibility. -/
theorem uniformDegree (Q : RightCosets H V) (x : V) {hs ds : List G} {ns : List V}
    (hh : Enumerates H.has hs) (hd : Enumerates (Double H S) ds)
    (hn : Enumerates (Q.edge S x) ns) :
    ds.length = ns.length * hs.length ∧ ns.length = ds.length / hs.length := by
  let f := fun y a => a ⋆ Q.rep y ⋆ ⁻(Q.rep x)
  let l := ns.flatMap fun y => hs.map (f y)
  have proj : ∀ y a, a ∈ hs → Q.proj (f y a ⋆ Q.rep x) = y := by
    intro y a ha
    dsimp [f]
    rw [M.cancelR]
    apply Eq.trans _ (Q.section_eq y)
    apply (Q.same _ _).mpr
    rw [M.assoc, M.invR, M.unitR]
    exact (hh.exact_mem _).mp ha
  have nod : l.Nodup := by
    apply blockNodup ns hs f hn.unique hh.unique
    intro y a z b ha hb he
    have yz := (proj y a ha).symm.trans (by rw [he, proj z b hb])
    subst z
    have ea := congrArg (fun i => (i ⋆ Q.rep x) ⋆ ⁻(Q.rep y)) he
    simp only [f, M.cancelR, M.assoc, M.invR, M.unitR] at ea
    exact ⟨rfl, ea⟩
  have same (z : G) : z ∈ l ↔ z ∈ ds := by
    rw [hd.exact_mem]
    constructor
    · intro hz
      obtain ⟨y, hy, hm⟩ := List.mem_flatMap.mp hz
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
      have h := doubleClosed H S ((hh.exact_mem _).mp ha) H.unit ((hn.exact_mem _).mp hy)
      rw [M.unitR, ← M.assoc] at h
      exact h
    · intro hz
      let y := Q.proj (z ⋆ Q.rep x)
      have hy : Q.edge S x y := by
        have t := (Q.wellDefined S (Q.rep x) (z ⋆ Q.rep x)).mpr
          (by unfold RightArc; rw [M.assoc, M.invR, M.unitR]; exact hz)
        rw [Q.section_eq] at t
        exact t
      let a := z ⋆ Q.rep x ⋆ ⁻(Q.rep y)
      have ha : H.has a := (Q.same _ _).mp (Q.section_eq y).symm
      apply List.mem_flatMap.mpr
      refine ⟨y, (hn.exact_mem _).mpr hy, List.mem_map.mpr ⟨a, (hh.exact_mem _).mpr ha, ?_⟩⟩
      dsimp [f, a]
      rw [M.cancelR, M.assoc, M.invR, M.unitR]
  have e : ds.length = ns.length * hs.length := by
    have p := (List.perm_ext_iff_of_nodup nod hd.unique).mpr same
    rw [← p.length_eq]
    simp [l, List.length_flatMap, List.map_const', List.sum_replicate_nat]
  have pos := List.length_pos_of_mem ((hh.exact_mem _).mpr H.unit)
  exact ⟨e, by rw [e, Nat.mul_div_cancel _ pos]⟩

/-- A list covering the universe suffices to enumerate each predicate. -/
theorem enumerate {α : Type u} (l : List α) (all : ∀ x, x ∈ l) (P : α → Prop) :
    ∃ s, Enumerates P s := by
  classical
  have aux (t : List α) : ∃ s, Enumerates (fun x => P x ∧ x ∈ t) s := by
    induction t with
    | nil => exact ⟨[], List.nodup_nil, fun x => by simp⟩
    | cons a t ih =>
      obtain ⟨s, hs⟩ := ih
      by_cases add : P a ∧ a ∉ t
      · refine ⟨a :: s, List.nodup_cons.mpr ⟨?_, hs.unique⟩, ?_⟩
        · intro ha
          exact add.2 ((hs.exact_mem a).mp ha).2
        · intro x
          rw [List.mem_cons, hs.exact_mem, List.mem_cons]
          by_cases h : x = a
          · simp [h, add.1]
          · simp [h]
      · refine ⟨s, hs.unique, ?_⟩
        intro x
        rw [hs.exact_mem, List.mem_cons]
        by_cases h : x = a
        · subst x
          by_cases p : P a
          · have ha : a ∈ t := by
              by_cases e : a ∈ t
              · exact e
              · exact False.elim (add ⟨p, e⟩)
            simp [ha]
          · simp [p]
        · simp [h]
  obtain ⟨s, hs⟩ := aux l
  exact ⟨s, hs.unique, fun x => (hs.exact_mem x).trans (by simp [all])⟩

/-- The degree counts exist whenever G is finite. The projection may be any
presentation of H∖G, in particular the quotient constructed above. -/
theorem finiteCosetDigraph (Q : RightCosets H V) (l : List G) (all : ∀ x, x ∈ l) :
    Transitive (Q.edge S) ∧ ∃ hs ds, Enumerates H.has hs ∧ Enumerates (Double H S) ds ∧
      ∀ x, ∃ ns, Enumerates (Q.edge S x) ns ∧
        ds.length = ns.length * hs.length ∧ ns.length = ds.length / hs.length := by
  obtain ⟨hs, hh⟩ := enumerate l all H.has
  obtain ⟨ds, hd⟩ := enumerate l all (Double H S)
  refine ⟨Q.transitive S, hs, ds, hh, hd, ?_⟩
  intro x
  have cover (y : V) : y ∈ l.map Q.proj :=
    List.mem_map.mpr ⟨Q.rep y, all _, Q.section_eq y⟩
  obtain ⟨ns, hn⟩ := enumerate _ cover (Q.edge S x)
  exact ⟨ns, hn, uniformDegree H S Q x hh hd hn⟩

end Group

namespace Moore

variable {V : Type v}

/- Finite integer sums. -/

def total (l : List V) (f : V → Int) : Int := (l.map f).sum

@[simp] theorem total_nil (f : V → Int) : total [] f = 0 := rfl

@[simp] theorem total_cons (a : V) (l : List V) (f : V → Int) :
    total (a :: l) f = f a + total l f := rfl

theorem congrTotal {l : List V} {f g : V → Int}
    (h : ∀ x, x ∈ l → f x = g x) : total l f = total l g :=
  congrArg List.sum (List.map_congr_left h)

theorem constant (l : List V) (a : Int) : total l (fun _ => a) = l.length * a := by
  induction l with
  | nil => simp
  | cons x xs ih => rw [total_cons, ih, List.length_cons, Int.natCast_add]; grind

theorem addTotal (l : List V) (f g : V → Int) :
    total l (fun x => f x + g x) = total l f + total l g := by
  induction l with
  | nil => simp
  | cons a l ih => rw [total_cons, ih, total_cons, total_cons]; grind

theorem subTotal (l : List V) (f g : V → Int) :
    total l (fun x => f x - g x) = total l f - total l g := by
  induction l with
  | nil => simp
  | cons a l ih => rw [total_cons, ih, total_cons, total_cons]; grind

theorem mulTotal (l : List V) (a : Int) (f : V → Int) :
    total l (fun x => a * f x) = a * total l f := by
  induction l with
  | nil => simp
  | cons x l ih => rw [total_cons, ih, total_cons]; grind

theorem totalMul (l : List V) (f : V → Int) (a : Int) :
    total l (fun x => f x * a) = total l f * a := by
  induction l with
  | nil => simp
  | cons x l ih => rw [total_cons, ih, total_cons]; grind

theorem swap {W : Type u} (l : List V) (m : List W) (f : V → W → Int) :
    total l (fun i => total m (f i)) = total m (fun j => total l (fun i => f i j)) := by
  induction l with
  | nil => simp [constant]
  | cons x l ih => simp only [total_cons, addTotal, ih]

theorem leTotal {l : List V} {f g : V → Int} (h : ∀ x, x ∈ l → f x ≤ g x) :
    total l f ≤ total l g := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [total_cons, total_cons]
    exact Int.add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem nonnegTotal {l : List V} {f : V → Int} (h : ∀ x, x ∈ l → 0 ≤ f x) :
    0 ≤ total l f := by
  simpa [constant] using leTotal (f := fun _ => 0) h

theorem partTotal {l : List V} {f : V → Int} (h : ∀ x, x ∈ l → 0 ≤ f x)
    {i : V} (hi : i ∈ l) : f i ≤ total l f := by
  induction l with
  | nil => simp at hi
  | cons a l ih =>
    rw [total_cons]
    have ha := h a (by simp)
    have ht : ∀ x, x ∈ l → 0 ≤ f x := fun x hx => h x (by simp [hx])
    rcases List.mem_cons.mp hi with e | hi
    · have := nonnegTotal ht
      rw [e]
      omega
    · have := ih ht hi
      omega

theorem square (a : Int) : 0 ≤ a*a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have := Int.mul_pos_of_neg_of_neg (show a < 0 by omega) (show a < 0 by omega)
    omega

theorem squarePos {a : Int} (h : a ≠ 0) : 0 < a*a := by
  have := square a
  have hz : a*a ≠ 0 := fun he => (Int.mul_eq_zero.mp he).elim h h
  omega

abbrev Mat (V : Type v) := V → V → Int

/-- The quadratic form must be positive whenever the vector is nonzero on
the selected coordinates. This condition is stable under the scaled Schur
complement used below. -/
def PD (l : List V) (K : Mat V) : Prop :=
  ∀ (v : V → Int) i, i ∈ l → v i ≠ 0 →
    0 < total l fun x => v x * total l (fun y => K x y * v y)

def Intertwines (l : List V) (K X Y : Mat V) : Prop :=
  ∀ i, i ∈ l → ∀ j, j ∈ l →
    total l (fun x => X i x * K x j) = total l (fun x => Y j x * K i x)

def schur (K : Mat V) (r : V) : Mat V := fun i j => K r r * K i j - K i r * K r j

variable [DecidableEq V]

theorem pivot {r : V} {l : List V} (hr : r ∉ l) {K : Mat V} (p : PD (r :: l) K) :
    0 < K r r := by
  let v : V → Int := fun x => if x = r then 1 else 0
  have vr : v r = 1 := by simp [v]
  have vl : ∀ i, i ∈ l → v i = 0 := by
    intro i hi
    have ne : i ≠ r := fun e => hr (e ▸ hi)
    simp [v, ne]
  have h := p v r (by simp) (by simp [v])
  rw [total_cons, total_cons, vr] at h
  have a : total l (fun y => K r y * v y) = 0 := by
    refine Eq.trans (b := total l (fun _ => 0)) ?_ ?_
    · exact congrTotal fun y hy => by simp [vl y hy]
    · simp [constant]
  have b : total l (fun x => v x * total (r :: l) (fun y => K x y * v y)) = 0 := by
    refine Eq.trans (b := total l (fun _ => 0)) ?_ ?_
    · exact congrTotal fun x hx => by simp [vl x hx]
    · simp [constant]
  rw [a, b] at h
  simpa using h

/-- Extend v by a coordinate cancelling the pivot row and scale the other
coordinates by the pivot. The new quadratic form is the old form on this
extension divided by a strictly positive integer. -/
theorem schurPD {r : V} {l : List V} (hr : r ∉ l) {K : Mat V} (p : PD (r :: l) K) :
    PD l (schur K r) := by
  intro v i hi vi
  let a := K r r
  let b := total l (fun y => K r y * v y)
  let w := fun x => if x = r then -b else a * v x
  have pos : 0 < a := pivot hr p
  have wr : w r = -b := by simp [w]
  have wl : ∀ x, x ∈ l → w x = a * v x := by
    intro x hx
    have ne : x ≠ r := fun e => hr (e ▸ hx)
    simp [w, ne]
  have h := p w i (by simp [hi]) (by rw [wl i hi, Ne, Int.mul_eq_zero]; omega)
  have row (x : V) : total (r :: l) (fun y => K x y * w y) =
      a * total l (fun y => K x y * v y) - K x r * b := by
    rw [total_cons, wr, ← mulTotal]
    have t : total l (fun y => K x y * w y) = total l (fun y => a * (K x y * v y)) :=
      congrTotal fun y hy => by rw [wl y hy]; grind
    rw [t]
    grind
  rw [total_cons, row r, show a * total l (fun y => K r y * v y) - K r r * b = 0
    from Int.sub_self (a*b), Int.mul_zero, Int.zero_add] at h
  have t : total l (fun x => w x * total (r :: l) (fun y => K x y * w y)) =
      a * total l (fun x => v x * total l (fun y => schur K r x y * v y)) := by
    rw [← mulTotal]
    apply congrTotal
    intro x hx
    rw [wl x hx, row x, Int.mul_assoc]
    congr 2
    dsimp only [b]
    rw [← mulTotal, ← mulTotal, ← subTotal]
    apply congrTotal
    intro y _
    unfold schur a
    grind
  rw [t] at h
  apply Classical.byContradiction
  intro hn
  have := Int.mul_le_mul_of_nonneg_left (show total l
    (fun x => v x * total l (fun y => schur K r x y * v y)) ≤ 0 by omega) (show 0 ≤ a by omega)
  rw [Int.mul_zero] at this
  omega

omit [DecidableEq V] in
private theorem expanded (l : List V) (a b c : Int) (X U K W : V → Int) :
    total l (fun i => (a*X i - b*U i) * (a*K i - W i*c)) =
      a*a * total l (fun i => X i*K i) - a*c * total l (fun i => X i*W i) -
        b*a * total l (fun i => U i*K i) + b*c * total l (fun i => U i*W i) := by
  rw [← mulTotal, ← mulTotal, ← mulTotal, ← mulTotal, ← subTotal, ← subTotal, ← addTotal]
  exact congrTotal fun i _ => by grind

omit [DecidableEq V] in
private theorem reduced (r : V) (l : List V) {K X Y : Mat V}
    (e : Intertwines (r :: l) K X Y) :
    Intertwines l (schur K r)
      (fun i j => K r r * X i j - K i r * X r j)
      (fun i j => K r r * Y i j - K r i * Y r j) := by
  intro i hi j hj
  have hr : r ∈ r :: l := by simp
  have hi' : i ∈ r :: l := by simp [hi]
  have hj' : j ∈ r :: l := by simp [hj]
  have e₁ := e i hi' j hj'
  have e₂ := e i hi' r hr
  have e₃ := e r hr j hj'
  have e₄ := e r hr r hr
  unfold schur
  have a := expanded (r :: l) (K r r) (K i r) (K r j)
    (X i) (X r) (fun x => K x j) (fun x => K x r)
  have b := expanded (r :: l) (K r r) (K r j) (K i r)
    (Y j) (Y r) (K i) (K r)
  rw [e₁, e₂, e₃, e₄] at a
  rw [total_cons] at a b
  rw [Int.sub_self, Int.mul_zero, Int.zero_add] at a b
  rw [a]
  have c : total l (fun x => (K r r * Y j x - K r j * Y r x) *
        (K r r * K i x - K i r * K r x)) =
      total l (fun x => (K r r * Y j x - K r j * Y r x) *
        (K r r * K i x - K r x * K i r)) :=
    congrTotal fun x _ => by rw [Int.mul_comm (K i r)]
  rw [c, b]
  grind

/-- Trace equality for X K = K Yᵀ, using fraction-free elimination. -/
theorem traceEq {l : List V} (nd : l.Nodup) {K X Y : Mat V}
    (p : PD l K) (e : Intertwines l K X Y) :
    total l (fun i => X i i) = total l (fun i => Y i i) := by
  induction l generalizing K X Y with
  | nil => rfl
  | cons r l ih =>
    obtain ⟨hr, nd⟩ := List.nodup_cons.mp nd
    have pos := pivot hr p
    have t := ih nd (schurPD hr p) (reduced r l e)
    rw [subTotal, subTotal, mulTotal, mulTotal] at t
    have u := e r (by simp) r (by simp)
    rw [total_cons, total_cons] at u
    have eq₁ : total l (fun x => X r x * K x r) = total l (fun x => K x r * X r x) :=
      congrTotal fun x _ => Int.mul_comm _ _
    have eq₂ : total l (fun x => Y r x * K r x) = total l (fun x => K r x * Y r x) :=
      congrTotal fun x _ => Int.mul_comm _ _
    rw [eq₁, eq₂] at u
    rw [total_cons, total_cons]
    apply Int.eq_of_mul_eq_mul_left (show K r r ≠ 0 by omega)
    grind

end Moore
end Interconnects

namespace Interconnects.Moore
universe v
variable {V : Type v}

structure Enumeration (V : Type v) where
  vertices : List V
  distinct : vertices.Nodup
  all (x : V) : x ∈ vertices

namespace Enumeration

variable (U : Enumeration V)

def product (A B : Mat V) : Mat V := fun x y =>
  total U.vertices fun z => A x z * B z y

local infixl:70 " ⬝ " => product U

theorem associativity (A B C : Mat V) : (A ⬝ B) ⬝ C = A ⬝ (B ⬝ C) := by
  funext i j
  unfold product
  simp only [← totalMul, ← mulTotal, Int.mul_assoc]
  exact swap U.vertices U.vertices _

theorem rowProduct (A B : Mat V) (x : V) :
    total U.vertices ((A ⬝ B) x) =
    total U.vertices (fun y => A x y * total U.vertices (B y)) := by
  unfold product
  rw [swap]
  simp only [mulTotal]

variable [DecidableEq V]

def diag (x y : V) : Int := if x = y then 1 else 0

theorem deltaSum (x : V) (f : V → Int) :
    total U.vertices (fun y => diag x y * f y) = f x := by
  have nd := U.distinct
  have hx := U.all x
  generalize U.vertices = l at *
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    obtain ⟨ha, nd⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp hx with rfl | h
    · have t : total l (fun y => diag x y * f y) = total l (fun _ => 0) := by
        apply congrTotal
        intro i hi
        have n : x ≠ i := fun e => ha (e.symm ▸ hi)
        simp [diag, n]
      rw [total_cons, t]
      simp [constant, diag]
    · have n : x ≠ a := fun e => ha (e ▸ h)
      rw [total_cons, ih nd h]
      simp [diag, n]

theorem diagRow (x : V) : total U.vertices (diag x) = 1 := by
  simpa using U.deltaSum x (fun _ => 1)

theorem diagLeft (A : Mat V) : diag ⬝ A = A := by
  funext x y
  exact U.deltaSum x (fun z => A z y)

theorem diagRight (A : Mat V) : A ⬝ diag = A := by
  funext x y
  refine Eq.trans ?_ (U.deltaSum y (A x))
  apply congrTotal
  intro z _
  rw [Int.mul_comm, show diag z y = diag y z by simp [diag, eq_comm]]

/-- For an adjacency matrix, each entry counts walks of exactly i steps. -/
def power (A : Mat V) : Nat → Mat V
  | 0 => diag
  | i+1 => A ⬝ power A i

/-- Sum of walk matrices through radius i, including the empty walk. -/
def ball (A : Mat V) : Nat → Mat V
  | 0 => diag
  | i+1 => fun x y => diag x y + (A ⬝ ball A i) x y

theorem commute (A : Mat V) (i : Nat) : U.power A i ⬝ A = U.power A (i+1) := by
  induction i with
  | zero => simp only [power, U.diagLeft, U.diagRight]
  | succ i ih =>
    rw [power, U.associativity, ih]; rfl

theorem powerAdd (A : Mat V) (i j : Nat) :
    U.power A i ⬝ U.power A j = U.power A (i+j) := by
  induction i with
  | zero => rw [power, U.diagLeft, Nat.zero_add]
  | succ i ih => rw [power, U.associativity, ih, Nat.succ_add]; rfl

theorem lastLayer (A : Mat V) (i : Nat) (x y : V) :
    U.ball A (i+1) x y = U.ball A i x y + U.power A (i+1) x y := by
  induction i generalizing x y with
  | zero => rfl
  | succ i ih =>
    have split : U.ball A (i+1) = (fun u v => U.ball A i u v + U.power A (i+1) u v) := by
      funext u v
      exact ih u v
    rw [ball, split]
    dsimp only
    rw [← ih x y]
    simp only [product, Int.mul_add, addTotal]
    rw [← Int.add_assoc]
    rfl

theorem ballCommute (A : Mat V) (i : Nat) : U.ball A i ⬝ A = A ⬝ U.ball A i := by
  induction i with
  | zero => simp only [ball, U.diagLeft, U.diagRight]
  | succ i ih =>
    funext x y
    simp only [product, U.lastLayer, Int.add_mul, Int.mul_add, addTotal]
    congr 1
    · exact congrFun (congrFun ih x) y
    · exact (congrFun (congrFun (U.commute A (i+1)) x) y)

omit [DecidableEq V] in
theorem regularRow {A : Mat V} {d : Int}
    (h : ∀ x, total U.vertices (A x) = d) (B : Mat V) (b : Int)
    (hb : ∀ x, total U.vertices (B x) = b) (x : V) :
    total U.vertices ((A ⬝ B) x) = d*b := by
  rw [U.rowProduct]
  simp only [hb, totalMul, h]

theorem rowPower {A : Mat V} {d : Nat}
    (h : ∀ x, total U.vertices (A x) = d) (i : Nat) (x : V) :
    total U.vertices (U.power A i x) = (d : Int)^i := by
  induction i generalizing x with
  | zero => rw [power, U.diagRow, Int.pow_zero]
  | succ i ih => rw [power, U.regularRow h _ _ ih, Int.pow_succ, Int.mul_comm]

theorem colPower {A : Mat V} {d : Nat}
    (h : ∀ y, total U.vertices (fun x => A x y) = d) (i : Nat) (y : V) :
    total U.vertices (fun x => U.power A i x y) = (d : Int)^i := by
  induction i generalizing y with
  | zero =>
    simp only [power, Int.pow_zero]
    refine Eq.trans ?_ (U.diagRow y)
    exact congrTotal fun x _ => by simp [diag, eq_comm]
  | succ i ih =>
    simp only [power, product]
    rw [swap]
    simp only [totalMul, h, mulTotal, ih]
    rw [Int.pow_succ, Int.mul_comm]

end Enumeration
end Interconnects.Moore

namespace Interconnects.Moore.Enumeration
universe v
variable {V : Type v} (U : Enumeration V)
local infixl:70 " ⬝ " => product U

def kernel (W : Mat V) : Mat V :=
  fun x y => total U.vertices fun z => W x z * W y z

theorem kernelSym (W : Mat V) (x y : V) : U.kernel W x y = U.kernel W y x :=
  congrTotal fun _ _ => Int.mul_comm _ _

theorem kernelProduct (X W : Mat V) (x y : V) : (X ⬝ U.kernel W) x y =
    total U.vertices (fun z => (X ⬝ W) x z * W y z) := by
  unfold product kernel
  simp only [← mulTotal, ← totalMul, Int.mul_assoc]
  exact swap U.vertices U.vertices _

theorem kernelNonneg (W : Mat V) (v : V → Int) :
    0 ≤ total U.vertices (fun x => v x * total U.vertices
      (fun y => U.kernel W x y * v y)) := by
  let s := fun z => total U.vertices (fun y => W y z * v y)
  have eq : ∀ x, total U.vertices (fun y => U.kernel W x y * v y) =
      total U.vertices (fun z => W x z * s z) := by
    intro x
    unfold kernel s
    simp only [← totalMul, ← mulTotal, Int.mul_assoc]
    exact swap U.vertices U.vertices _
  simp only [eq, ← mulTotal]
  rw [swap]
  apply nonnegTotal
  intro z _
  have e : total U.vertices (fun x => v x * (W x z * s z)) = s z * s z := by
    apply Eq.trans _ (totalMul U.vertices (fun x => W x z * v x) (s z))
    exact congrTotal fun x _ => by grind
  rw [e]
  exact square _

variable [DecidableEq V]

/-- The sum of A^i (A^i)ᵀ over i = 0,...,D. Its i = 0 summand is the identity. -/
def gram (A : Mat V) (D : Nat) : Mat V :=
  fun x y => total (List.range (D+1)) fun i => U.kernel (U.power A i) x y

theorem gramPD (A : Mat V) (D : Nat) : PD U.vertices (U.gram A D) := by
  intro v i hi ne
  have k0 (x y : V) : U.kernel (U.power A 0) x y = diag x y := by
    rw [power]
    exact (U.deltaSum x (diag y)).trans (by simp [diag, eq_comm])
  have p : 0 < total U.vertices (fun x => v x * v x) := by
    have t := partTotal (f := fun x => v x * v x) (fun _ _ => square _) hi
    have := squarePos ne
    omega
  unfold gram
  simp only [← totalMul]
  have t (x : V) : total U.vertices (fun y => total (List.range (D+1))
      (fun k => U.kernel (U.power A k) x y * v y)) =
      total (List.range (D+1)) (fun k => total U.vertices
      (fun y => U.kernel (U.power A k) x y * v y)) := swap _ _ _
  simp only [t, ← mulTotal]
  rw [swap]
  have s := partTotal (l := List.range (D+1))
    (f := fun k => total U.vertices (fun x => v x * total U.vertices
      (fun y => U.kernel (U.power A k) x y * v y)))
    (fun k _ => U.kernelNonneg (U.power A k) v)
    (i := 0) (by simp)
  simp only [k0, U.deltaSum] at s
  simp only [mulTotal]
  exact Int.lt_of_lt_of_le p s

theorem gramSym (A : Mat V) (D : Nat) (x y : V) :
    U.gram A D x y = U.gram A D y x :=
  congrTotal fun _ _ => U.kernelSym _ x y

theorem gramProduct (X A : Mat V) (D : Nat) (x y : V) :
    (X ⬝ U.gram A D) x y =
      total (List.range (D+1)) fun i => (X ⬝ U.kernel (U.power A i)) x y := by
  unfold product gram
  simp only [← mulTotal]
  exact swap U.vertices (List.range (D+1)) _

omit [DecidableEq V] in
theorem rotate (D : Nat) (f g : Nat → Int) (h : ∀ i, f i = g (i+1)) (endpt : f D = g 0) :
    total (List.range (D+1)) f = total (List.range (D+1)) g := by
  have t (n : Nat) : total (List.range (n+1)) g = g 0 + total (List.range n) f := by
    induction n with
    | zero => simp [List.range_succ]
    | succ n ih =>
      have a (k : Nat) (s : Nat → Int) :
          total (List.range (k+1)) s = total (List.range k) s + s k := by
        simp [List.range_succ, total, List.sum_append]
      rw [a, ih, a n f, h, Int.add_assoc]
  rw [t, List.range_succ]
  simp [total, List.sum_append, endpt, Int.add_comm]

omit [DecidableEq V] in
theorem pairStep (X Y W Z : Mat V) (a b : Int)
    (hw : ∀ x, total U.vertices (W x) = a) (hz : ∀ x, total U.vertices (Z x) = b)
    (fx : ∀ x y, (X ⬝ W) x y = U.vertices.length * Z x y - b)
    (fy : ∀ x y, (Y ⬝ Z) x y = U.vertices.length * W x y - a) (x y : V) :
    (X ⬝ U.kernel W) x y = (Y ⬝ U.kernel Z) y x := by
  rw [U.kernelProduct, U.kernelProduct]
  simp only [fx, fy, Int.sub_mul, subTotal, mulTotal, hw, hz]
  have t : total U.vertices (fun z => U.vertices.length * Z x z * W y z) =
      total U.vertices (fun z => U.vertices.length * W y z * Z x z) :=
    congrTotal fun _ _ => by grind
  rw [t, Int.mul_comm b]

/-- C_i = n A^i - d^i J, annihilating constant vectors in the regular case. -/
def centered (A : Mat V) (d i : Nat) : Mat V :=
  fun x y => U.vertices.length * U.power A i x y - (d : Int)^i

variable {A : Mat V} {d D : Nat}

theorem centeredProduct (col : ∀ y, total U.vertices (fun x => A x y) = d)
    (i j : Nat) :
    U.centered A d i ⬝ U.power A j = U.centered A d (i+j) := by
  funext x y
  unfold centered
  rw [← U.powerAdd, Int.pow_add]
  simp only [product, Int.sub_mul, subTotal, Int.mul_assoc, mulTotal, U.colPower col]

/-- Moore equality yields A^(D+1) = I + (d-1) J, hence C_(D+1) = C_0. -/
theorem periodic (h : ∀ x y, U.ball A D x y = 1)
    (row : ∀ x, total U.vertices (A x) = d) :
    U.centered A d (D+1) = U.centered A d 0 := by
  have shift (x y : V) : U.power A (D+1) x y = diag x y + ((d : Int) - 1) := by
    have t := U.lastLayer A D x y
    rw [ball, h x y] at t
    simp only [product, h, Int.mul_one, row] at t
    omega
  funext x y
  have t := U.rowPower row (D+1) x
  change total U.vertices (fun z => U.power A (D+1) x z) = _ at t
  simp only [shift, addTotal, U.diagRow, constant] at t
  simp only [centered, shift, show U.power A 0 = diag by rfl, Int.pow_zero]
  grind

/-- With K the sum of Gram matrices, C_1 K = K C_Dᵀ. The forward
multiplication shifts one index up and the backward multiplication shifts
one down. Periodicity supplies the term at the end of the sum. -/
theorem adjoint (h : ∀ x y, U.ball A D x y = 1)
    (row : ∀ x, total U.vertices (A x) = d)
    (col : ∀ y, total U.vertices (fun x => A x y) = d) :
    Intertwines U.vertices (U.gram A D) (U.centered A d 1) (U.centered A d D) := by
  intro x _ y _
  have wrap := U.periodic h row
  have step (i : Nat) :
      U.centered A d 1 ⬝ U.power A i = U.centered A d (i+1) := by
    rw [U.centeredProduct col, Nat.add_comm]
  have back (i : Nat) :
      U.centered A d D ⬝ U.power A (i+1) = U.centered A d i := by
    rw [U.centeredProduct col, Nat.add_comm i 1, ← Nat.add_assoc, ← U.centeredProduct col,
      wrap, U.centeredProduct col, Nat.zero_add]
  have changeOrder : total U.vertices
      (fun z => U.centered A d D y z * U.gram A D x z) =
      (U.centered A d D ⬝ U.gram A D) y x := by
    apply congrTotal
    intro z _
    rw [U.gramSym A D x z]
  rw [changeOrder]
  change (U.centered A d 1 ⬝ U.gram A D) x y = _
  rw [U.gramProduct, U.gramProduct]
  apply rotate
  · intro i
    exact U.pairStep _ _ _ _ _ _ (U.rowPower row i) (U.rowPower row (i+1))
      (fun u v => congrFun (congrFun (step i) u) v)
      (fun u v => congrFun (congrFun (back i) u) v) x y
  · have t : U.centered A d D ⬝ U.power A 0 = U.centered A d D := by
      rw [U.centeredProduct col, Nat.add_zero]
    exact U.pairStep _ _ _ _ _ _ (U.rowPower row D) (U.rowPower row 0)
      (fun u v => congrFun (congrFun ((step D).trans wrap) u) v)
      (fun u v => congrFun (congrFun t u) v) x y

end Interconnects.Moore.Enumeration

namespace Interconnects.Moore
universe v
variable {V : Type v}

/-- The sum from exponent zero through D. -/
def bound (d D : Nat) := ((List.range (D+1)).map (fun i => d^i)).sum

theorem expansion (d D : Nat) : bound d (D+1) = bound d D + d^(D+1) := by
  unfold bound
  rw [List.range_succ]
  simp

theorem recurrence (d D : Nat) : bound d (D+1) = 1 + d * bound d D := by
  induction D with
  | zero =>
    rw [expansion, show bound d 0 = 1 by simp [bound, List.range_succ]]
    simp
  | succ D ih =>
    rw [expansion]
    conv => lhs; lhs; rw [ih]
    rw [expansion d D, Nat.pow_succ d (D+1), Nat.mul_add,
      Nat.mul_comm (d^(D+1)), Nat.add_assoc]

theorem boundPositive (d D : Nat) : 0 < bound d D := by
  cases D with
  | zero => simp [bound, List.range_succ]
  | succ D => rw [recurrence]; omega

/-- Existence of a directed walk of length at most the given bound. -/
def Within (E : V → V → Prop) : Nat → V → V → Prop
  | 0, x, y => x = y
  | D+1, x, y => x = y ∨ ∃ z, E x z ∧ Within E D z y

def DiameterAtMost (E : V → V → Prop) (D : Nat) : Prop := ∀ x y, Within E D x y

namespace Enumeration

variable (U : Enumeration V)
local infixl:70 " ⬝ " => product U

def MaxOutDegree (E : V → V → Prop) [∀ x y, Decidable (E x y)] (d : Nat) :=
  ∀ x, (U.vertices.filter (fun y => decide (E x y))).length ≤ d

def adj (E : V → V → Prop) [∀ x y, Decidable (E x y)] : Mat V :=
  fun x y => if E x y then 1 else 0

variable {E : V → V → Prop} [∀ x y, Decidable (E x y)]
variable {d D : Nat}

theorem adjNonneg (x y : V) : 0 ≤ adj E x y := by unfold adj; split <;> decide

theorem degreeBound (deg : U.MaxOutDegree E d) (x : V) :
    total U.vertices (adj E x) ≤ d := by
  have count (l : List V) : total l (adj E x) =
      (l.filter (fun y => decide (E x y))).length := by
    induction l with
    | nil => simp
    | cons y l ih =>
      rw [total_cons, ih]
      by_cases h : E x y <;> simp [adj, h] <;> omega
  rw [count]
  exact Int.ofNat_le.mpr (deg x)

variable [DecidableEq V] {A : Mat V}

theorem powerNonneg (pos : ∀ x y, 0 ≤ A x y) (i : Nat) (x y : V) :
    0 ≤ U.power A i x y := by
  induction i generalizing x with
  | zero => rw [power]; unfold diag; split <;> decide
  | succ i ih =>
    rw [power]
    exact nonnegTotal fun z _ => Int.mul_nonneg (pos x z) (ih z)

theorem ballNonneg (pos : ∀ x y, 0 ≤ A x y) (i : Nat) (x y : V) :
    0 ≤ U.ball A i x y := by
  induction i with
  | zero => rw [ball]; unfold diag; split <;> decide
  | succ i ih =>
    rw [U.lastLayer]
    exact Int.add_nonneg ih (U.powerNonneg pos _ _ _)

theorem covered (x y : V) (reach : Within E D x y) : 1 ≤ U.ball (adj E) D x y := by
  induction D generalizing x with
  | zero =>
    rw [Within] at reach
    simp [ball, diag, reach]
  | succ D ih =>
    have nn : ∀ z, z ∈ U.vertices → 0 ≤ adj E x z * U.ball (adj E) D z y :=
      fun z _ => Int.mul_nonneg (adjNonneg _ _) (U.ballNonneg adjNonneg D z y)
    rw [Within] at reach
    rw [ball]
    rcases reach with rfl | ⟨z, e, h⟩
    · have t := nonnegTotal nn
      simp [diag, product]
      omega
    · have t := partTotal nn (U.all z)
      rw [show adj E x z = 1 by simp [adj, e], Int.one_mul] at t
      have u := ih z h
      simp only [diag, product]
      split <;> omega

theorem rowEstimate (_deg : U.MaxOutDegree E d) (D : Nat) (x : V)
    (prev : ∀ y, total U.vertices (U.ball (adj E) D y) ≤ bound d D) :
    total U.vertices (U.ball (adj E) (D+1) x) ≤
      1 + total U.vertices (adj E x) * bound d D := by
  rw [ball, addTotal, U.diagRow, U.rowProduct, ← totalMul]
  apply Int.add_le_add_left
  exact leTotal fun z _ => Int.mul_le_mul_of_nonneg_left (prev z) (adjNonneg _ _)

theorem rowBound (deg : U.MaxOutDegree E d) (D : Nat) (x : V) :
    total U.vertices (U.ball (adj E) D x) ≤ bound d D := by
  induction D generalizing x with
  | zero => rw [ball, U.diagRow]; simp [bound, List.range_succ]
  | succ D ih =>
    have a := U.rowEstimate deg D x ih
    have b := Int.mul_le_mul_of_nonneg_right (U.degreeBound deg x)
      (Int.natCast_nonneg (bound d D))
    rw [recurrence, Int.natCast_add, Int.natCast_mul]
    omega

theorem rowLower (diam : DiameterAtMost E D) (x : V) :
    (U.vertices.length : Int) ≤ total U.vertices (U.ball (adj E) D x) := by
  have t := leTotal (l := U.vertices) (f := fun _ => 1) (g := U.ball (adj E) D x)
    (fun y _ => U.covered x y (diam x y))
  simpa [constant] using t

/-- Every target contributes at least one walk to each row of the ball
matrix. The degree bound limits each row sum by the geometric sum. -/
theorem directedMoore (deg : U.MaxOutDegree E d) (diam : DiameterAtMost E D) :
    U.vertices.length ≤ bound d D := by
  by_cases h : U.vertices = []
  · simp [h]
  · obtain ⟨x, _⟩ := List.exists_mem_of_ne_nil U.vertices h
    have a := U.rowLower diam x
    have b := U.rowBound deg D x
    omega

theorem equalityBall (deg : U.MaxOutDegree E d) (diam : DiameterAtMost E D)
    (eq : U.vertices.length = bound d D) (x y : V) : U.ball (adj E) D x y = 1 := by
  have a := U.rowBound deg D x
  have b := partTotal (l := U.vertices) (f := fun z => U.ball (adj E) D x z - 1)
    (fun z _ => by have := U.covered x z (diam x z); omega) (U.all y)
  have c := U.covered x y (diam x y)
  rw [subTotal, constant, Int.mul_one] at b
  omega

theorem equalityDegree (deg : U.MaxOutDegree E d) (diam : DiameterAtMost E (D+1))
    (eq : U.vertices.length = bound d (D+1)) (x : V) : total U.vertices (adj E x) = d := by
  have le := U.degreeBound deg x
  have p := U.rowLower diam x
  have q := U.rowEstimate deg D x (U.rowBound deg D)
  rw [recurrence] at eq
  by_cases lt : total U.vertices (adj E x) < d
  · have t := Int.mul_lt_mul_of_pos_right lt (show (0 : Int) < bound d D by have := boundPositive d D; omega)
    omega
  · omega

theorem equalityColumn (h : ∀ x y, U.ball A D x y = 1)
    (row : ∀ x, total U.vertices (A x) = d) (y : V) :
    total U.vertices (fun x => A x y) = d := by
  have t := congrFun (congrFun (U.ballCommute A D) y) y
  simpa only [product, h, Int.one_mul, Int.mul_one, row] using t

theorem zeroDiagonal (pos : ∀ x y, 0 ≤ A x y) (x : V)
    (eq : U.ball A D x x = 1) (i : Nat) (hi : 0 < i) (le : i ≤ D) :
    U.power A i x x = 0 := by
  have base (k : Nat) : 1 ≤ U.ball A k x x := by
    induction k with
    | zero => simp [ball, diag]
    | succ k ih =>
      rw [U.lastLayer]
      have := U.powerNonneg pos (k+1) x x
      omega
  induction D with
  | zero => omega
  | succ D ih =>
    rw [U.lastLayer] at eq
    have := U.powerNonneg pos (D+1) x x
    have := base D
    by_cases e : i = D+1
    · rw [e]; omega
    · exact ih (by omega) (by omega)

/-- If every vertex pair has a unique walk of length at most D, all
nonconstant powers through D have zero diagonal. Comparing the traces of
C_1 and C_D forces d = d^D. -/
theorem traceObstruction (h : ∀ x y, U.ball A D x y = 1)
    (row : ∀ x, total U.vertices (A x) = d)
    (pos : ∀ x y, 0 ≤ A x y) (hd : 2 ≤ d) (hD : 2 ≤ D)
    (n : 0 < U.vertices.length) : False := by
  have t := traceEq U.distinct (U.gramPD A D) (U.adjoint h row (U.equalityColumn h row))
  have eq₁ (x : V) : U.centered A d 1 x x = -(d : Int) := by
    rw [centered, U.zeroDiagonal pos x (h x x) 1 (by decide) (by omega)]
    simp [Int.pow_succ]
  have eq₂ (x : V) : U.centered A d D x x = -((d : Int)^D) := by
    rw [centered, U.zeroDiagonal pos x (h x x) D (by omega) (by omega)]
    simp
  simp only [eq₁, eq₂, constant] at t
  have e := Int.eq_of_mul_eq_mul_left (show (U.vertices.length : Int) ≠ 0 by omega) t
  have gt := Nat.pow_lt_pow_right (a := d) (m := 1) (n := D) (by omega) (by omega)
  rw [Nat.pow_one] at gt
  rw [← Int.natCast_pow] at e
  omega

/-- No digraph of maximum out-degree d and diameter at most D reaches
the directed Moore bound when d and D are both at least two. -/
theorem strictDirectedMoore (deg : U.MaxOutDegree E d) (diam : DiameterAtMost E D)
    (hd : 2 ≤ d) (hD : 2 ≤ D) : U.vertices.length < bound d D := by
  have le := U.directedMoore deg diam
  by_cases eq : U.vertices.length = bound d D
  · have n := boundPositive d D
    cases D with
    | zero => omega
    | succ D =>
      exact False.elim (U.traceObstruction (U.equalityBall deg diam eq)
        (U.equalityDegree deg diam eq) adjNonneg hd hD (by omega))
  · omega

end Enumeration
end Interconnects.Moore
