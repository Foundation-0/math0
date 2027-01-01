import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Setoid.Basic
import Mathlib.Order.Hom.Basic

namespace OAI

namespace FiniteCongruence

structure Algebra (Carrier : Type) where
  numOps : ℕ
  arity : Fin numOps → ℕ
  op : (index : Fin numOps) → (Fin (arity index) → Carrier) → Carrier

def Compatible {Carrier : Type} (alg : Algebra Carrier) (rel : Setoid Carrier) : Prop :=
  ∀ (index : Fin alg.numOps) (left right : Fin (alg.arity index) → Carrier),
    (∀ coord, rel (left coord) (right coord)) → rel (alg.op index left) (alg.op index right)

def Congruence {Carrier : Type} (alg : Algebra Carrier) :=
  {rel : Setoid Carrier // Compatible alg rel}

instance {Carrier : Type} (alg : Algebra Carrier) : PartialOrder (Congruence alg) :=
  inferInstanceAs (PartialOrder {rel : Setoid Carrier // Compatible alg rel})

def Representable (Lat : Type) [PartialOrder Lat] : Prop :=
  ∃ size : ℕ, 0 < size ∧ ∃ alg : Algebra (Fin size), Nonempty (Lat ≃o Congruence alg)

def Admissible {Lat Carrier : Type} [LE Lat] (color : Carrier → Carrier → Lat)
    (placement : Carrier → Carrier) : Prop :=
  ∀ left right, color (placement left) (placement right) ≤ color left right

def Marked {Lat Carrier : Type} [LE Lat] (color : Carrier → Carrier → Lat)
    (seeds : Finset (Carrier × Carrier)) (left right : Carrier) : Prop :=
  ∃ placement : Carrier → Carrier, Admissible color placement ∧
    ∃ edge ∈ seeds, placement edge.1 = left ∧ placement edge.2 = right

def Connected {Lat Carrier : Type} [LE Lat] (color : Carrier → Carrier → Lat)
    (seeds : Finset (Carrier × Carrier)) (left right : Carrier) : Prop :=
  Relation.EqvGen (Marked color seeds) left right

def IsGraphWitness {Lat Carrier : Type} [Lattice Lat] [OrderBot Lat]
    (color : Carrier → Carrier → Lat) : Prop :=
  (∀ left right, color left right = color right left) ∧
  (∀ left right, color left right = ⊥ ↔ left = right) ∧
  (∀ left right middle, color left right ≤ color left middle ⊔ color middle right) ∧
  (∀ lower upper : Lat, ¬ lower ≤ upper →
    ∃ left right, color left right ≤ lower ∧ ¬ color left right ≤ upper) ∧
  (∀ seeds : Finset (Carrier × Carrier), seeds.Nonempty → ∀ left right,
    color left right ≤ seeds.sup (fun edge => color edge.1 edge.2) →
      Connected color seeds left right)

def HasGraphWitness (Lat : Type) [Lattice Lat] [OrderBot Lat] : Prop :=
  ∃ size : ℕ, 0 < size ∧ ∃ color : Fin size → Fin size → Lat, IsGraphWitness color

-- The order on congruences is inclusion of the underlying relations.
section
variable {C L : Type} [Lattice L] [OrderBot L]

private theorem incl {A : Algebra C} {R T : Congruence A} :
    R ≤ T ↔ ∀ {x y : C}, R.1 x y → T.1 x y :=
  Setoid.le_def (r := R.1) (s := T.1)

-- Intersect all congruences containing the chosen pair.
private def generated (A : Algebra C) (x y : C) : Congruence A :=
  let E : Setoid C :=
    { r := fun a b => ∀ T : Congruence A, T.1 x y → T.1 a b
      iseqv :=
        ⟨fun a T _ => T.1.refl' a,
         fun h T ht => T.1.symm' (h T ht),
         fun h k T ht => T.1.trans' (h T ht) (k T ht)⟩ }
  ⟨E, fun i u v h T ht => T.2 i u v (fun j => h j T ht)⟩

private theorem generated_le (A : Algebra C) (x y : C) (T : Congruence A) :
    generated A x y ≤ T ↔ T.1 x y := by
  rw [incl]
  constructor
  · intro h
    exact h (x := x) (y := y) (fun _ ht => ht)
  · intro h a b hab
    exact hab T h

private theorem map_path {c : C → C → L} {S : Finset (C × C)}
    {g : C → C} (hg : Admissible c g) {x y : C} (h : Connected c S x y) :
    Connected c S (g x) (g y) := by
  unfold Connected at *
  induction h with
  | rel a b hab =>
    obtain ⟨f, hf, e, he, ha, hb⟩ := hab
    exact Relation.EqvGen.rel _ _
      ⟨g ∘ f, fun u v => le_trans (hg (f u) (f v)) (hf u v),
        e, he, congrArg g ha, congrArg g hb⟩
  | refl a => exact Relation.EqvGen.refl _
  | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans a b d _ _ ih ik => exact Relation.EqvGen.trans _ _ _ ih ik

-- Change one coordinate at a time. At each stage the list covers
-- all remaining disagreements. The empty case handles nullary operations.
private theorem path_compatible (A : Algebra C) (φ : L ≃o Congruence A)
    (c : C → C → L) (hc : ∀ x y l, c x y ≤ l ↔ (φ l).1 x y)
    (S : Finset (C × C)) :
    Compatible A (Relation.EqvGen.setoid (Marked c S)) := by
  intro i u v huv
  let E := Relation.EqvGen.setoid (Marked c S)
  have step : ∀ s : List (Fin (A.arity i)), ∀ a : Fin (A.arity i) → C,
      (∀ j, E (a j) (v j)) → (∀ j, j ∉ s → a j = v j) →
      E (A.op i a) (A.op i v) := by
    intro s
    induction s with
    | nil =>
      intro a _ ha
      have h : a = v := funext (fun j => ha j List.not_mem_nil)
      rw [h]
      exact E.refl' _
    | cons k s ih =>
      intro a ha hrest
      let t : C → Fin (A.arity i) → C := fun x j => if j = k then x else a j
      let g : C → C := fun x => A.op i (t x)
      have hg : Admissible c g := by
        intro x y
        apply (hc _ _ _).mpr
        change (φ (c x y)).1 (A.op i (t x)) (A.op i (t y))
        apply (φ (c x y)).2
        intro j
        by_cases hj : j = k
        · simpa only [t, if_pos hj] using (hc x y (c x y)).mp le_rfl
        · simpa only [t, if_neg hj] using (φ (c x y)).1.refl' (a j)
      have ha' : t (a k) = a := by
        funext j
        by_cases hj : j = k
        · subst j
          exact if_pos rfl
        · exact if_neg hj
      have hstep : E (A.op i (t (a k))) (A.op i (t (v k))) :=
        map_path (S := S) (x := a k) (y := v k) hg (ha k)
      rw [ha'] at hstep
      refine E.trans' hstep (ih (t (v k)) ?_ ?_)
      · intro j
        by_cases hj : j = k
        · subst j
          simpa only [t, if_pos rfl] using E.refl' (v k)
        · simpa only [t, if_neg hj] using ha j
      · intro j hj
        by_cases hjk : j = k
        · subst j
          exact if_pos rfl
        · have hnot : j ∉ k :: s := fun h => (List.mem_cons.mp h).elim hjk hj
          simpa only [t, if_neg hjk] using hrest j hnot
  exact step (List.finRange (A.arity i)) u huv
    (fun j hj => False.elim (hj (List.mem_finRange j)))

private theorem forward (A : Algebra C) (φ : L ≃o Congruence A) :
    ∃ c : C → C → L, IsGraphWitness c := by
  let c : C → C → L := fun x y => φ.symm (generated A x y)
  have hc : ∀ x y l, c x y ≤ l ↔ (φ l).1 x y := by
    intro x y l
    exact φ.symm_apply_le.trans (generated_le A x y (φ l))
  have mem : ∀ x y, (φ (c x y)).1 x y := fun x y => (hc x y _).mp le_rfl
  refine ⟨c, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    exact le_antisymm
      ((hc x y _).mpr ((φ (c y x)).1.symm' (mem y x)))
      ((hc y x _).mpr ((φ (c x y)).1.symm' (mem x y)))
  · intro x y
    constructor
    · intro h
      let D : Congruence A :=
        ⟨⟨Eq, eq_equivalence⟩, fun i a b hab => congrArg (A.op i) (funext hab)⟩
      have hd : φ ⊥ ≤ D := φ.le_symm_apply.mp bot_le
      exact incl.mp hd (x := x) (y := y) ((hc x y ⊥).mp (le_of_eq h))
    · intro h
      subst y
      exact le_antisymm ((hc x x ⊥).mpr ((φ ⊥).1.refl' x)) bot_le
  · intro x y z
    apply (hc x y _).mpr
    exact (φ (c x z ⊔ c z y)).1.trans' ((hc x z _).mp le_sup_left)
      ((hc z y _).mp le_sup_right)
  · intro l u hlu
    by_contra hn
    apply hlu
    apply φ.le_iff_le.mp
    apply incl.mpr
    intro x y hxy
    apply (hc x y u).mp
    by_contra hnot
    exact hn ⟨x, y, (hc x y l).mpr hxy, hnot⟩
  · intro S _ x y hxy
    let R : Congruence A :=
      ⟨Relation.EqvGen.setoid (Marked c S), path_compatible A φ c hc S⟩
    have cut : ∀ a b, c a b ≤ φ.symm R ↔ R.1 a b := by
      intro a b
      rw [hc, φ.apply_symm_apply]
    apply (cut x y).mp
    refine le_trans hxy (Finset.sup_le_iff.mpr ?_)
    intro e he
    apply (cut e.1 e.2).mpr
    exact Relation.EqvGen.rel _ _
      ⟨id, fun _ _ => le_rfl, e, he, rfl, rfl⟩

-- Build a covering list by choosing a head and recursively enumerating
-- the tail. No function-space cardinality instances are needed.
private theorem enumerate (n m : ℕ) :
    ∃ xs : List (Fin n → Fin m), ∀ f, f ∈ xs := by
  induction n with
  | zero =>
    refine ⟨[fun i => Fin.elim0 i], ?_⟩
    intro f
    apply List.mem_singleton.mpr
    exact funext (fun i => Fin.elim0 i)
  | succ n ih =>
    obtain ⟨xs, hx⟩ := ih
    let cons : Fin m → (Fin n → Fin m) → Fin (n + 1) → Fin m :=
      fun y g i => Fin.cases (motive := fun _ => Fin m) y g i
    refine ⟨(List.finRange m).flatMap (fun y => xs.map (cons y)), ?_⟩
    intro f
    refine List.mem_flatMap.mpr ⟨f 0, List.mem_finRange _, ?_⟩
    refine List.mem_map.mpr ⟨fun i => f i.succ, hx _, ?_⟩
    funext i
    exact Fin.cases (motive := fun j => cons (f 0) (fun k => f k.succ) j = f j)
      rfl (fun _ => rfl) i

private theorem unary {n : ℕ} (c : Fin n → Fin n → L) :
    ∃ A : Algebra (Fin n), ∀ R : Setoid (Fin n), Compatible A R ↔
      ∀ g : Fin n → Fin n, Admissible c g → ∀ x y, R x y → R (g x) (g y) := by
  classical
  obtain ⟨xs, hx⟩ := enumerate n n
  let p : Fin xs.length → Fin n → Fin n :=
    fun i => if Admissible c (xs.get i) then xs.get i else id
  have hp : ∀ i, Admissible c (p i) := by
    intro i
    unfold p
    split
    · assumption
    · exact fun _ _ => le_rfl
  let A : Algebra (Fin n) :=
    { numOps := xs.length
      arity := fun _ => 1
      op := fun i t => p i (t 0) }
  refine ⟨A, ?_⟩
  intro R
  constructor
  · intro h g hg x y hxy
    obtain ⟨i, hi⟩ := List.get_of_mem (hx g)
    have he : p i = g := by
      unfold p
      rw [hi, if_pos hg]
    have h' : R (p i x) (p i y) :=
      h i (fun _ => x) (fun _ => y) (fun _ => hxy)
    rw [he] at h'
    exact h'
  · intro h i u v huv
    exact h (p i) (hp i) (u (0 : Fin 1)) (v (0 : Fin 1)) (huv (0 : Fin 1))

private theorem backward {n : ℕ} (hn : 0 < n) (c : Fin n → Fin n → L)
    (hc : IsGraphWitness c) :
    ∃ A : Algebra (Fin n), Nonempty (L ≃o Congruence A) := by
  classical
  obtain ⟨sym, diag, tri, sep, conn⟩ := hc
  obtain ⟨A, hA⟩ := unary c
  let cut : L → Setoid (Fin n) := fun l =>
    { r := fun x y => c x y ≤ l
      iseqv := by
        constructor
        · intro x
          exact le_trans (le_of_eq ((diag x x).mpr rfl)) bot_le
        · intro x y h
          rw [sym y x]
          exact h
        · intro x y z h k
          exact le_trans (tri x z y) (sup_le h k) }
  have compat : ∀ l, Compatible A (cut l) := by
    intro l
    exact (hA _).mpr (fun g hg x y h => le_trans (hg x y) h)
  let F : L → Congruence A := fun l => ⟨cut l, compat l⟩
  have iff_le : ∀ l u, F l ≤ F u ↔ l ≤ u := by
    intro l u
    constructor
    · intro h
      by_contra hnot
      obtain ⟨x, y, hl, hu⟩ := sep l u hnot
      exact hu (incl.mp h (x := x) (y := y) hl)
    · intro h
      apply incl.mpr
      intro x y hxy
      exact le_trans hxy h
  have inj : Function.Injective F := by
    intro l u h
    exact le_antisymm ((iff_le l u).mp (le_of_eq h)) ((iff_le u l).mp (le_of_eq h.symm))
  have surj : Function.Surjective F := by
    intro T
    let allPairs := (List.finRange n).flatMap
      (fun x => (List.finRange n).map (fun y => (x, y)))
    let S := allPairs.toFinset.filter (fun e => T.1 e.1 e.2)
    have seed : ∀ x y, T.1 x y → (x, y) ∈ S := by
      intro x y h
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
        (List.mem_flatMap.mpr ⟨x, List.mem_finRange x,
          List.mem_map.mpr ⟨y, List.mem_finRange y, rfl⟩⟩), h⟩
    let v : Fin n := ⟨0, hn⟩
    have hS : S.Nonempty := ⟨(v, v), seed v v (T.1.refl' v)⟩
    have sub : Relation.EqvGen.setoid (Marked c S) ≤ T.1 := by
      apply Setoid.eqvGen_le
      intro x y h
      obtain ⟨g, hg, e, he, hx, hy⟩ := h
      rw [← hx, ← hy]
      exact (hA T.1).mp T.2 g hg e.1 e.2 (Finset.mem_filter.mp he).2
    refine ⟨S.sup (fun e => c e.1 e.2), le_antisymm (incl.mpr ?_) (incl.mpr ?_)⟩
    · intro x y h
      exact Setoid.le_def.mp sub (conn S hS x y h)
    · intro x y h
      exact Finset.le_sup (f := fun e : Fin n × Fin n => c e.1 e.2) (seed x y h)
  refine ⟨A, ⟨{ toEquiv := Equiv.ofBijective F ⟨inj, surj⟩, map_rel_iff' := ?_ }⟩⟩
  intro l u
  exact iff_le l u

end

/-- A finite lattice is representable as the full congruence lattice of a nonempty finite
algebra exactly when it has a finite nonempty colored-graph witness. -/
theorem graph_criterion (Lat : Type) [Fintype Lat] [Lattice Lat] [OrderBot Lat] :
    Representable Lat ↔ HasGraphWitness Lat := by
  constructor
  · rintro ⟨n, hn, A, ⟨φ⟩⟩
    exact ⟨n, hn, forward A φ⟩
  · rintro ⟨n, hn, c, hc⟩
    exact ⟨n, hn, backward hn c hc⟩

end FiniteCongruence

end OAI
