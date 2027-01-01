import Init

/-!
Binary two-block checks, prismatic routing and finite-time detector algebra.
All sums run over explicit lists. Matrices use the row index first.
-/

namespace BilayerCircuitCoDesign

variable {I J K : Type}

def bits (l : List I) (f : I → Bool) : Bool :=
  match l with
  | [] => false
  | x :: xs => f x ^^ bits xs f

theorem bits_xor (l : List I) (f g : I → Bool) :
    bits l (fun i => f i ^^ g i) = (bits l f ^^ bits l g) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [bits, ih, Bool.xor_assoc, Bool.xor_left_comm]

theorem bits_false (l : List I) (f : I → Bool) (h : ∀ i ∈ l, f i = false) :
    bits l f = false := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [bits, h x (by simp), ih (fun i hi => h i (by simp [hi])), Bool.false_xor]

theorem bits_append (l r : List I) (f : I → Bool) :
    bits (l ++ r) f = (bits l f ^^ bits r f) := by
  induction l with
  | nil => simp [bits]
  | cons x xs ih => simp [bits, ih]

theorem bits_map (l : List I) (f : I → J) (g : J → Bool) :
    bits (l.map f) g = bits l (fun i => g (f i)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [bits, ih]

theorem bits_swap (l : List I) (r : List J) (f : I → J → Bool) :
    bits l (fun i => bits r (f i)) = bits r (fun j => bits l (fun i => f i j)) := by
  induction l with
  | nil => exact (bits_false r _ (fun _ _ => rfl)).symm
  | cons x xs ih => simp only [bits, ih, bits_xor]

theorem bits_select [DecidableEq I] (l : List I) (x : I) (f : I → Bool)
    (h : l.Nodup) (hx : x ∈ l) :
    bits l (fun i => decide (i = x) && f i) = f x := by
  induction l with
  | nil => simp at hx
  | cons i l ih =>
    obtain ⟨hne, hl⟩ := List.nodup_cons.mp h
    rw [bits]
    by_cases he : i = x
    · subst i
      have hz : bits l (fun j => decide (j = x) && f j) = false :=
        bits_false l _ (by
          intro j hj
          have hne' : j ≠ x := by intro hjx; subst j; contradiction
          simp [hne'])
      simp [hz]
    · have hx' : x ∈ l := (List.mem_cons.mp hx).resolve_left (Ne.symm he)
      simp [he, ih hl hx']

abbrev Matrix (I J : Type) := I → J → Bool

def transpose (A : Matrix I J) : Matrix J I := fun j i => A i j

def multiply (s : List J) (A : Matrix I J) (B : Matrix J K) : Matrix I K :=
  fun i k => bits s (fun j => A i j && B j k)

def columns (s : List I) : List (Bool × I) :=
  s.map (fun i => (false, i)) ++ s.map (fun i => (true, i))

def horiz (A B : Matrix I I) : Matrix I (Bool × I) :=
  fun i j => if j.1 then B i j.2 else A i j.2

def CSS (s : List I) (A B : Matrix I I) : Prop :=
  multiply (columns s) (horiz A B) (transpose (horiz (transpose B) (transpose A))) =
    fun _ _ => false

/-- The full row-pair inner product is AB + BA in characteristic two. -/
theorem twoBlockCSS (s : List I) (A B : Matrix I I) :
    CSS s A B ↔ multiply s A B = multiply s B A := by
  have eqn (i k : I) :
      multiply (columns s) (horiz A B)
        (transpose (horiz (transpose B) (transpose A))) i k =
        (multiply s A B i k ^^ multiply s B A i k) := by
    simp only [columns, multiply, bits_append, bits_map, horiz, transpose,
      Bool.false_eq_true, ↓reduceIte]
  have cancel (x y : Bool) : (x ^^ y) = false ↔ x = y := by
    cases x <;> cases y <;> decide
  unfold CSS
  constructor
  · intro h
    funext i k
    apply (cancel _ _).mp
    rw [← eqn, h]
  · intro h
    funext i k
    rw [eqn, h, Bool.xor_self]

structure Enumeration (I : Type) where
  items : List I
  once : items.Nodup
  covers : ∀ i, i ∈ items

section Actions
variable [DecidableEq I] {U V : Type}

/-- A list is a binary polynomial. A repeated term cancels modulo two. -/
def actionSum (act : U → I → I) (terms : List U) : Matrix I I :=
  fun i j => bits terms (fun u => decide (j = act u i))

theorem actionProduct (s : Enumeration I) (act : U → I → I)
    (terms : List U) (N : Matrix I I) (i k : I) :
    multiply s.items (actionSum act terms) N i k =
      bits terms (fun u => N (act u i) k) := by
  induction terms with
  | nil =>
    apply bits_false
    intro j _
    simp [actionSum, bits]
  | cons u us ih =>
    change bits s.items (fun j => (decide (j = act u i) ^^ actionSum act us i j) &&
      N j k) = (N (act u i) k ^^ bits us (fun v => N (act v i) k))
    simp only [Bool.and_xor_distrib_right, bits_xor]
    rw [bits_select s.items (act u i) (fun j => N j k) s.once (s.covers _)]
    rw [← ih]
    rfl

/-- Includes left and right actions on a noncommutative finite group. -/
theorem commutingActionsCSS (s : Enumeration I) (a : U → I → I) (b : V → I → I)
    (h : ∀ u v i, b v (a u i) = a u (b v i)) (us : List U) (vs : List V) :
    CSS s.items (actionSum a us) (actionSum b vs) := by
  apply (twoBlockCSS _ _ _).mpr
  funext i k
  rw [actionProduct, actionProduct]
  simp only [actionSum, h]
  exact bits_swap us vs (fun u v => decide (k = a u (b v i)))

theorem leftRightCSS (s : Enumeration I) (op : I → I → I)
    (assoc : ∀ u i v, op (op u i) v = op u (op i v)) (us vs : List I) :
    CSS s.items (actionSum op us) (actionSum (fun v i => op i v) vs) :=
  commutingActionsCSS s op (fun v i => op i v) (fun u v i => assoc u i v) us vs

end Actions

namespace Twist

variable {l m : Nat} (hl : 0 < l) (hm : 0 < m) (t : Nat)

abbrev Site (l m : Nat) := Fin l × Fin m

/-- Normal form of multiplying by x^a y^b, with x^l = y^t and y^m = 1. -/
def shift (hl : 0 < l) (hm : 0 < m) (t : Nat)
    (p : Nat × Nat) (i : Site l m) : Site l m :=
  (⟨(i.1.val + p.1) % l, Nat.mod_lt _ hl⟩,
   ⟨(i.2.val + p.2 + ((i.1.val + p.1) / l) * t) % m, Nat.mod_lt _ hm⟩)

theorem carry (x y : Nat) (hl : 0 < l) :
    (x + y) / l = (x % l + y) / l + x / l := by
  have e := Nat.mod_add_div x l
  have e' : x + y = x % l + y + l * (x / l) := by omega
  conv => lhs; rw [e']
  exact Nat.add_mul_div_left _ _ hl

theorem compose (p q : Nat × Nat) (i : Site l m) :
    shift hl hm t q (shift hl hm t p i) =
      shift hl hm t (p.1 + q.1, p.2 + q.2) i := by
  apply Prod.ext <;> apply Fin.ext
  · simp only [shift, Nat.mod_add_mod, Nat.add_assoc]
  · simp only [shift, Nat.add_assoc, Nat.mod_add_mod]
    rw [← Nat.add_assoc i.1.val p.1, carry (i.1.val + p.1) q.1 hl, Nat.add_mul]
    congr 1
    omega

theorem commute (p q : Nat × Nat) (i : Site l m) :
    shift hl hm t q (shift hl hm t p i) = shift hl hm t p (shift hl hm t q i) := by
  rw [compose, compose, Nat.add_comm p.1, Nat.add_comm p.2]

theorem xRelation : shift hl hm t (l, 0) = shift hl hm t (0, t) := by
  funext i
  have e : (i.1.val + l) / l = 1 := by
    simpa [Nat.div_eq_of_lt i.1.isLt] using Nat.add_mul_div_left i.1.val 1 hl
  apply Prod.ext <;> apply Fin.ext <;>
    simp [shift, e, Nat.div_eq_of_lt i.1.isLt]

theorem yRelation : shift hl hm t (0, m) = id := by
  funext i
  apply Prod.ext <;> apply Fin.ext <;>
    simp [shift, Nat.div_eq_of_lt i.1.isLt, Nat.mod_eq_of_lt i.1.isLt, Nat.mod_eq_of_lt i.2.isLt]

theorem twistedCSS (s : Enumeration (Site l m)) (ps qs : List (Nat × Nat)) :
    CSS s.items (actionSum (shift hl hm t) ps) (actionSum (shift hl hm t) qs) :=
  commutingActionsCSS s _ _ (commute hl hm t) ps qs

end Twist

/-! A planar certificate for a prism over any union of cycles.
Connected components, edges and faces are genuine quotients of vertices
or darts. Each is put in bijection with an explicitly countable index type. -/

structure Iso (I J : Type) where
  f : I → J
  g : J → I
  back : ∀ i, g (f i) = i
  forth : ∀ j, f (g j) = j

abbrev Perm (I : Type) := Iso I I

@[simp] theorem Iso.undo (a : Iso I J) (i : I) : a.g (a.f i) = i := a.back i
@[simp] theorem Iso.redo (a : Iso I J) (j : J) : a.f (a.g j) = j := a.forth j

theorem Iso.injective (a : Iso I J) : Function.Injective a.f := by
  intro i j e
  simpa using congrArg a.g e

theorem Iso.equal (a : Iso I J) (i j : I) : a.f i = a.f j ↔ i = j :=
  ⟨fun h => a.injective h, congrArg a.f⟩

theorem Iso.invEq (a : Iso I J) (i : I) (j : J) : a.g j = i ↔ j = a.f i := by
  rw [← a.equal (a.g j) i, Iso.redo]

namespace Prism

inductive Port where
  | forward
  | backward
  | rung

abbrev Vertex (I : Type) := Bool × I
abbrev Dart (I : Type) := Bool × I × Port

def endpoint (p : Perm I) : Dart I → Vertex I
  | (b, i, .forward) => (b, p.f i)
  | (b, i, .backward) => (b, p.g i)
  | (b, i, .rung) => (!b, i)

def adjacent (p : Perm I) (u v : Vertex I) : Prop :=
  (u.1 = v.1 ∧ (v.2 = p.f u.2 ∨ v.2 = p.g u.2)) ∨
  (v.1 = !u.1 ∧ v.2 = u.2)

theorem incidence (p : Perm I) (u v : Vertex I) :
    adjacent p u v ↔ ∃ e, endpoint p (u.1, u.2, e) = v := by
  obtain ⟨b, i⟩ := u
  obtain ⟨c, j⟩ := v
  constructor
  · simp only [adjacent]
    rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨.forward, rfl⟩
    · exact ⟨.backward, rfl⟩
    · exact ⟨.rung, rfl⟩
  · rintro ⟨e, h⟩
    cases e <;> cases h <;> simp [adjacent]

def flip (p : Perm I) : Dart I → Dart I
  | (b, i, .forward) => (b, p.f i, .backward)
  | (b, i, .backward) => (b, p.g i, .forward)
  | (b, i, .rung) => (!b, i, .rung)

def rotate : Dart I → Dart I
  | (false, i, .backward) => (false, i, .forward)
  | (false, i, .forward) => (false, i, .rung)
  | (false, i, .rung) => (false, i, .backward)
  | (true, i, .forward) => (true, i, .backward)
  | (true, i, .backward) => (true, i, .rung)
  | (true, i, .rung) => (true, i, .forward)

theorem flipProperties (p : Perm I) (d : Dart I) :
    flip p (flip p d) = d ∧ flip p d ≠ d ∧
      ((flip p d).1, (flip p d).2.1) = endpoint p d := by
  obtain ⟨b, i, e⟩ := d
  cases b <;> cases e <;> simp [flip, endpoint]

theorem rotationProperties (d : Dart I) :
    rotate (rotate (rotate d)) = d ∧ rotate d ≠ d ∧
      ((rotate d).1, (rotate d).2.1) = (d.1, d.2.1) := by
  obtain ⟨b, i, e⟩ := d
  cases b <;> cases e <;> simp [rotate]

def step (p : Perm I) (d : Dart I) : Dart I := rotate (flip p d)

abbrev Orbits (f : I → I) := Quot (fun i j => j = f i)
abbrev Components (p : Perm I) := Quot (adjacent p)
abbrev Edges (p : Perm I) := Orbits (flip p)
abbrev Faces (p : Perm I) := Orbits (step p)

def orbit (f : I → I) (i : I) : Orbits f := Quot.mk _ i

theorem next (f : I → I) (i : I) : orbit f i = orbit f (f i) :=
  Quot.sound (r := fun x y => y = f x) rfl

theorem prev (p : Perm I) (i : I) : orbit p.f (p.g i) = orbit p.f i := by
  simpa using next p.f (p.g i)

def component (p : Perm I) (v : Vertex I) : Components p := Quot.mk _ v

def componentIso (p : Perm I) : Iso (Components p) (Orbits p.f) where
  f := Quot.lift (fun v => orbit p.f v.2) (by
    intro u v h
    rcases h with ⟨_, e | e⟩ | ⟨_, e⟩
    · rw [e, ← next]
    · rw [e, prev]
    · rw [e])
  g := Quot.lift (fun i => component p (false, i)) (by
    intro i j h
    exact Quot.sound (r := adjacent p) (Or.inl ⟨rfl, Or.inl h⟩))
  back := by
    intro c
    induction c using Quot.ind with | mk v =>
    obtain ⟨b, i⟩ := v
    cases b
    · rfl
    · exact Quot.sound (r := adjacent p) (a := (false, i)) (b := (true, i)) (Or.inr ⟨rfl, rfl⟩)
  forth := by
    intro o
    induction o using Quot.ind
    rfl

def edgeIndex (p : Perm I) : Dart I → (Bool × I) ⊕ I
  | (b, i, .forward) => .inl (b, i)
  | (b, i, .backward) => .inl (b, p.g i)
  | (_, i, .rung) => .inr i

def edgeIso (p : Perm I) : Iso (Edges p) ((Bool × I) ⊕ I) where
  f := Quot.lift (edgeIndex p) (by
    rintro ⟨b, i, e⟩ _ rfl
    cases e <;> simp [flip, edgeIndex])
  g := fun
    | .inl (b, i) => orbit (flip p) (b, i, .forward)
    | .inr i => orbit (flip p) (false, i, .rung)
  back := by
    intro e
    induction e using Quot.ind with | mk d =>
    obtain ⟨b, i, a⟩ := d
    cases a with
    | forward => rfl
    | backward => exact (next (flip p) (b, i, .backward)).symm
    | rung =>
      cases b
      · rfl
      · exact next (flip p) (false, i, .rung)
  forth := by
    rintro (⟨b, i⟩ | i) <;> rfl

/-- Two cap faces per rim orbit and one rectangular face per rim edge. -/
def faceIndex (p : Perm I) : Dart I → (Bool × Orbits p.f) ⊕ I
  | (false, i, .forward) => .inl (false, orbit p.f i)
  | (true, i, .backward) => .inl (true, orbit p.f i)
  | (false, i, .backward) => .inr (p.g i)
  | (false, i, .rung) => .inr i
  | (true, i, .forward) => .inr i
  | (true, i, .rung) => .inr (p.g i)

def cap (p : Perm I) (b : Bool) : Orbits p.f → Faces p :=
  Quot.lift (fun i => orbit (step p) (b, i, if b then .backward else .forward)) (by
    intro i j h
    subst j
    cases b
    · exact next (step p) (false, i, .forward)
    · simpa [step, rotate, flip] using (next (step p) (true, p.f i, .backward)).symm)

def faceIso (p : Perm I) : Iso (Faces p) ((Bool × Orbits p.f) ⊕ I) where
  f := Quot.lift (faceIndex p) (by
    rintro ⟨b, i, a⟩ _ rfl
    cases b <;> cases a <;> simp [faceIndex, step, flip, rotate, prev, ← next p.f i])
  g := fun
    | .inl (b, c) => cap p b c
    | .inr i => orbit (step p) (false, i, .rung)
  back := by
    intro c
    induction c using Quot.ind with | mk d =>
    obtain ⟨b, i, e⟩ := d
    cases b <;> cases e
    · rfl
    · exact (next (step p) (false, i, .backward)).symm
    · rfl
    · exact next (step p) (false, i, .rung)
    · rfl
    · have a := next (step p) (false, p.g i, .rung)
      have b := next (step p) (true, p.g i, .forward)
      rw [show step p (true, p.g i, .forward) = (true, i, .rung) by
        simp [step, flip, rotate]] at b
      exact a.trans b
  forth := by
    rintro (⟨b, c⟩ | i)
    · induction c using Quot.ind
      cases b <;> rfl
    · rfl

end Prism

namespace Enumeration

theorem mappedOnce {xs : List I} {f : I → J}
    (h : xs.Nodup) (hf : Function.Injective f) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp h
    apply List.nodup_cons.mpr
    refine ⟨?_, ih ht⟩
    intro he
    obtain ⟨j, hj, hj'⟩ := List.mem_map.mp he
    exact hn (hf hj' ▸ hj)

def size (s : Enumeration I) := s.items.length

def transport (h : Iso J I) (s : Enumeration I) : Enumeration J where
  items := s.items.map h.g
  once := mappedOnce s.once (by
    intro i j e
    simpa using congrArg h.f e)
  covers := fun j => List.mem_map.mpr ⟨h.f j, s.covers _, h.back _⟩

def sum (a : Enumeration I) (b : Enumeration J) : Enumeration (I ⊕ J) where
  items := a.items.map Sum.inl ++ b.items.map Sum.inr
  once := List.nodup_append.mpr
    ⟨mappedOnce a.once (fun _ _ h => Sum.inl.inj h),
     mappedOnce b.once (fun _ _ h => Sum.inr.inj h), by
       intro x hx y hy
       obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
       obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
       simp⟩
  covers := by
    rintro (i | j)
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨i, a.covers _, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨j, b.covers _, rfl⟩)

def doubled (s : Enumeration I) : Enumeration (Bool × I) :=
  transport ⟨(fun (b, i) => if b then .inr i else .inl i),
    (fun | .inl i => (false, i) | .inr i => (true, i)),
    (by rintro ⟨_ | _, i⟩ <;> rfl), (by rintro (_ | _) <;> rfl)⟩ (sum s s)

@[simp] theorem transportSize (h : Iso J I) (s : Enumeration I) :
    (transport h s).size = s.size := List.length_map h.g

@[simp] theorem sumSize (a : Enumeration I) (b : Enumeration J) :
    (sum a b).size = a.size + b.size := by simp [size, sum]

@[simp] theorem doubledSize (s : Enumeration I) :
    (doubled s).size = s.size + s.size := by simp [doubled]

end Enumeration

namespace Prism

open Enumeration

/-- Euler characteristic two per connected component, in aggregate. -/
theorem euler (p : Perm I) (s : Enumeration I) (o : Enumeration (Orbits p.f)) :
    let vertices := s.doubled
    let edges := transport (edgeIso p) (sum s.doubled s)
    let faces := transport (faceIso p) (sum o.doubled s)
    let components := transport (componentIso p) o
    vertices.size + faces.size = edges.size + 2 * components.size := by
  simp
  omega

end Prism

namespace Routing

/-!
The four vertex types in this order are X check, left data, right data,
Z check. Direct each physical incidence X to data or data to Z. Using
this orientation accounts for the two transposes in the Z checks.
-/

abbrev Node (I : Type) := Prism.Vertex (Bool × I)
abbrev Rel (I : Type) := I → I → Prop

def directed (A B : Rel I) : Rel (Node I)
  | (false, false, i), (false, true, j)
  | (true, false, i), (true, true, j) => A i j
  | (false, false, i), (true, false, j)
  | (false, true, i), (true, true, j) => B i j
  | _, _ => False

def graph (A B : Rel I) : Rel (Node I) :=
  fun u v => directed A B u v ∨ directed A B v u

def single (b : Perm I) : Rel I := fun i j => j = b.f i
def pair (a c : Perm I) : Rel I := fun i j => j = a.f i ∨ j = c.f i
def triple (a c d : Perm I) : Rel I := fun i j => pair a c i j ∨ single d i j

def commutes (a b : Perm I) : Prop := ∀ i, b.f (a.f i) = a.f (b.f i)

def rim (a c : Perm I) : Perm (Bool × I) where
  f := fun | (false, i) => (true, a.f i) | (true, i) => (false, c.g i)
  g := fun | (false, i) => (true, c.f i) | (true, i) => (false, a.g i)
  back := by rintro ⟨_ | _, i⟩ <;> simp
  forth := by rintro ⟨_ | _, i⟩ <;> simp

def label (b : Perm I) : Perm (Node I) where
  f := fun (s, r, i) => (s, r, if s then b.f i else i)
  g := fun (s, r, i) => (s, r, if s then b.g i else i)
  back := by rintro ⟨_ | _, r, i⟩ <;> simp
  forth := by rintro ⟨_ | _, r, i⟩ <;> simp

def Prismatic (G : Rel (Node I)) : Prop :=
  ∃ (p : Perm (Bool × I)) (π : Perm (Node I)),
    ∀ u v, Prism.adjacent p u v ↔ G (π.f u) (π.f v)

theorem prismLayer (a c b : Perm I) (ha : commutes a b) (hc : commutes c b) :
    Prismatic (graph (pair a c) (single b)) := by
  refine ⟨rim a c, label b, ?_⟩
  unfold commutes at ha hc
  have inv (p : Perm I) (i j : I) : j = p.g i ↔ i = p.f j := by
    rw [eq_comm, Iso.invEq]
  rintro ⟨_ | _, _ | _, i⟩ ⟨_ | _, _ | _, j⟩ <;>
    simp [Prism.adjacent, rim, label, graph, directed, pair, single,
      inv, ← ha, ← hc, Iso.equal, or_comm] <;> exact eq_comm

def exchange (π : Perm (Node I)) : Perm (Node I) where
  f := fun u => ((π.f u).2.1, (π.f u).1, (π.f u).2.2)
  g := fun u => π.g (u.2.1, u.1, u.2.2)
  back := by intro i; exact π.back i
  forth := by intro i; simp

theorem swapped (A B : Rel I) (h : Prismatic (graph A B)) :
    Prismatic (graph B A) := by
  obtain ⟨p, π, hu⟩ := h
  refine ⟨p, exchange π, ?_⟩
  intro u v
  rw [hu]
  simp only [exchange]
  generalize π.f u = x
  generalize π.f v = y
  obtain ⟨_ | _, _ | _, i⟩ := x <;> obtain ⟨_ | _, _ | _, j⟩ := y <;>
    simp [graph, directed]

def separate (a c d : Perm I) : Prop :=
  ∀ i, a.f i ≠ c.f i ∧ a.f i ≠ d.f i ∧ c.f i ≠ d.f i

structure Bilayer (full L R : Rel (Node I)) : Prop where
  left : Prismatic L
  right : Prismatic R
  cover : ∀ u v, full u v ↔ L u v ∨ R u v
  disjoint : ∀ u v, L u v → R u v → False

/-- The two strips use respectively (a,c,b) and (e,f,d). Cross-commutation
identifies the cycles on opposite sides of each matching. -/
theorem splitSix (a c d e f b : Perm I)
    (hA : separate a c d) (hB : separate e f b)
    (ha : commutes a b) (hc : commutes c b)
    (he : commutes e d) (hf : commutes f d) :
    Bilayer (graph (triple a c d) (triple e f b))
      (graph (pair a c) (single b)) (graph (single d) (pair e f)) where
  left := prismLayer a c b ha hc
  right := swapped _ _ (prismLayer e f d he hf)
  cover := by
    rintro ⟨_ | _, _ | _, i⟩ ⟨_ | _, _ | _, j⟩ <;>
      simp [graph, directed, triple, or_comm]
  disjoint := by
    have sep (u v w : Perm I) (h : separate u v w) (i j : I) :
        pair u v i j → single w i j → False := by
      rintro (rfl | rfl) h'
      · exact (h i).2.1 h'
      · exact (h i).2.2 h'
    rintro ⟨_ | _, _ | _, i⟩ ⟨_ | _, _ | _, j⟩ <;>
      simp [graph, directed] <;>
      first | exact sep _ _ _ hA _ _ | exact fun h k => sep _ _ _ hB _ _ k h

/-- A closed facial boundary in a simple bipartite graph of minimum degree
two has no immediate reversal and alternates colors at every step. -/
structure FaceWalk (D V : Type) where
  step : D → D
  origin : D → V
  color : V → Bool
  alternating : ∀ d, color (origin (step d)) = !color (origin d)
  noReverse : ∀ d, origin (step (step d)) ≠ origin d

def advance {D : Type} (f : D → D) : Nat → D → D
  | 0, d => d
  | n + 1, d => f (advance f n d)

variable {D V : Type}

def Returns (w : FaceWalk D V) (n : Nat) : Prop :=
  0 < n ∧ ∃ d, advance w.step n d = d

theorem minFace (w : FaceWalk D V) (n : Nat) (h : Returns w n) : 4 ≤ n := by
  obtain ⟨hn, d, hd⟩ := h
  have hw : w.color (w.origin (advance w.step n d)) = w.color (w.origin d) := by rw [hd]
  by_cases h4 : n ≥ 4
  · exact h4
  have poss : n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases poss with rfl | rfl | rfl
  · simp [advance, w.alternating] at hw
  · exact False.elim (w.noReverse d (congrArg w.origin hd))
  · simp [advance, w.alternating] at hw

theorem faceBudget (w : FaceWalk D V) (ns : List Nat) (h : ∀ n ∈ ns, Returns w n) :
    4 * ns.length ≤ ns.sum := by
  induction ns with
  | nil => simp
  | cons n ns ih =>
    have a := minFace w n (h n (by simp))
    have b := ih (fun a ha => h a (by simp [ha]))
    simp only [List.length_cons, List.sum_cons]
    omega

theorem planarBudget (w : FaceWalk D V) (ns : List Nat) (v e c : Nat)
    (h : ∀ n ∈ ns, Returns w n) (twice : ns.sum = 2 * e)
    (sphere : v + ns.length = e + 2 * c) : e + 4 * c ≤ 2 * v := by
  have k := faceBudget w ns h
  omega

/-- Four blocks of m vertices, six incidences at each of 2m checks.
No such rotation satisfies the spherical Euler equation. -/
theorem noOneLayerSix (w : FaceWalk D V) (ns : List Nat) (m c : Nat)
    (hm : 0 < m) (h : ∀ n ∈ ns, Returns w n)
    (twice : ns.sum = 2 * (6 * (2 * m))) :
    4 * m + ns.length ≠ 6 * (2 * m) + 2 * c := by
  intro he
  have k := planarBudget w ns (4 * m) (6 * (2 * m)) c h twice he
  omega


/-- Every orbit type used below has a finite enumeration, obtained by
discarding duplicates from the finite vertex list. -/
theorem finiteImage (xs : List I) :
    ∃ ys : List I, ys.Nodup ∧ ∀ x, x ∈ xs → x ∈ ys := by
  induction xs with
  | nil => exact ⟨[], by simp⟩
  | cons i xs ih =>
    obtain ⟨ys, hy, cover⟩ := ih
    by_cases h : i ∈ ys
    · refine ⟨ys, hy, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | h'
      · exact h
      · exact cover x h'
    · refine ⟨i :: ys, List.nodup_cons.mpr ⟨h, hy⟩, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | h'
      · simp
      · exact List.mem_cons_of_mem _ (cover x h')

theorem finiteOrbits (s : Enumeration I) (p : Perm I) :
    Nonempty (Enumeration (Prism.Orbits p.f)) := by
  obtain ⟨ys, once, cover⟩ := finiteImage (s.items.map (Prism.orbit p.f))
  refine ⟨ys, once, ?_⟩
  intro x
  obtain ⟨i, rfl⟩ := Quot.exists_rep x
  exact cover _ (List.mem_map.mpr ⟨i, s.covers _, rfl⟩)

open Enumeration

def Spherical (s : Enumeration I) (G : Rel (Node I)) : Prop :=
  ∃ (p : Perm (Bool × I)) (π : Perm (Node I)),
    (∀ u v, Prism.adjacent p u v ↔ G (π.f u) (π.f v)) ∧
    ∃ (e : Enumeration (Prism.Edges p)) (f : Enumeration (Prism.Faces p))
      (c : Enumeration (Prism.Components p)),
      s.doubled.doubled.size + f.size = e.size + 2 * c.size ∧ e.size = 6 * s.size

theorem spherical (s : Enumeration I) (G : Rel (Node I)) (h : Prismatic G) :
    Spherical s G := by
  obtain ⟨p, π, iso⟩ := h
  obtain ⟨o⟩ := finiteOrbits s.doubled p
  refine ⟨p, π, iso,
    transport (Prism.edgeIso p) (sum s.doubled.doubled s.doubled),
    transport (Prism.faceIso p) (sum o.doubled s.doubled),
    transport (Prism.componentIso p) o, Prism.euler p s.doubled o, ?_⟩
  simp
  omega

/-- A disjoint, exhaustive partition with Euler certificates for both layers. -/
theorem Bilayer.certified (s : Enumeration I) (G L R : Rel (Node I))
    (h : Bilayer G L R) :
    Spherical s L ∧ Spherical s R ∧
    ∀ u v, (G u v ↔ L u v ∨ R u v) ∧ ¬ (L u v ∧ R u v) :=
  ⟨spherical s L h.left, spherical s R h.right,
   fun u v => ⟨h.cover u v, fun p => h.disjoint u v p.1 p.2⟩⟩

end Routing

namespace Twist

variable {l m : Nat} (hl : 0 < l) (hm : 0 < m) (t : Nat)

def inverse (l m t : Nat) (p : Nat × Nat) : Nat × Nat :=
  (l - p.1 % l, m - (p.2 + (p.1 / l + 1) * t) % m)

theorem complement (a k : Nat) (hk : 0 < k) :
    a + (k - a % k) = k * (a / k + 1) := by
  have e := Nat.mod_add_div a k
  have h := Nat.mod_lt a hk
  rw [Nat.mul_succ]
  omega

theorem shiftInverse (p : Nat × Nat) (i : Site l m) :
    shift hl hm t (inverse l m t p) (shift hl hm t p i) = i := by
  rw [compose]
  apply Prod.ext <;> apply Fin.ext
  · simp only [shift, inverse, complement _ _ hl, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt i.1.isLt]
  · simp only [shift, inverse, complement _ _ hl, Nat.add_mul_div_left _ _ hl,
      Nat.div_eq_of_lt i.1.isLt, Nat.zero_add]
    have e : i.2.val + (p.2 + (m - (p.2 + (p.1 / l + 1) * t) % m)) +
        (p.1 / l + 1) * t = i.2.val + m * ((p.2 + (p.1 / l + 1) * t) / m + 1) := by
      rw [← complement _ _ hm]
      omega
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.2.isLt]

def permutation (hl : 0 < l) (hm : 0 < m) (t : Nat) (p : Nat × Nat) :
    Perm (Site l m) where
  f := shift hl hm t p
  g := shift hl hm t (inverse l m t p)
  back := shiftInverse hl hm t p
  forth := by
    intro i
    rw [commute]
    exact shiftInverse hl hm t p i

open Routing

/-- Any pair of triples of distinct twisted shifts has a prismatic split. -/
theorem routed (a c d e f b : Nat × Nat)
    (hA : separate (permutation hl hm t a) (permutation hl hm t c) (permutation hl hm t d))
    (hB : separate (permutation hl hm t e) (permutation hl hm t f) (permutation hl hm t b)) :
    let p := permutation hl hm t
    Bilayer (graph (triple (p a) (p c) (p d)) (triple (p e) (p f) (p b)))
      (graph (pair (p a) (p c)) (single (p b))) (graph (single (p d)) (pair (p e) (p f))) :=
  splitSix _ _ _ _ _ _ hA hB (commute hl hm t a b) (commute hl hm t c b)
    (commute hl hm t e d) (commute hl hm t f d)

end Twist

namespace Memory

/-! One CSS sector from a clean start through an ideal closing syndrome.
The readout of a round is its incoming syndrome plus the XOR of the
relative readout contributions from faults in that round. -/

abbrev Word (Q : Type) := Q → Bool
variable {Q R E : Type}

def zero : Word Q := fun _ => false
def plus (x y : Word Q) : Word Q := fun i => x i ^^ y i

@[simp] theorem addZero (x : Word Q) : plus x zero = x := by funext i; simp [plus, zero]
@[simp] theorem zeroAdd (x : Word Q) : plus zero x = x := by funext i; simp [plus, zero]
@[simp] theorem cancel (x y : Word Q) : plus x (plus x y) = y := by
  funext i
  simp only [plus, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

theorem assoc (x y z : Word Q) : plus (plus x y) z = plus x (plus y z) := by
  funext i
  exact Bool.xor_assoc _ _ _

def total (effect : E → Word Q) (events : List E) : Word Q :=
  fun i => bits events (fun e => effect e i)

@[simp] theorem totalNil (f : E → Word Q) : total f [] = zero := rfl

theorem totalCons (f : E → Word Q) (e : E) (es : List E) :
    total f (e :: es) = plus (f e) (total f es) := rfl

theorem totalAppend (f : E → Word Q) (xs ys : List E) :
    total f (xs ++ ys) = plus (total f xs) (total f ys) := by
  funext i
  exact bits_append _ _ _

theorem totalPlus (f g : E → Word Q) (xs : List E) :
    total (fun e => plus (f e) (g e)) xs = plus (total f xs) (total g xs) := by
  funext i
  exact bits_xor xs (fun e => f e i) (fun e => g e i)

/-- First differences over the binary field. Include the ideal close in xs. -/
def delta (prev : Word R) (xs : List (Word R)) : List (Word R) :=
  match xs with
  | [] => []
  | x :: more => plus prev x :: delta x more

def restore (prev : Word R) (ds : List (Word R)) : List (Word R) :=
  match ds with
  | [] => []
  | d :: more => plus prev d :: restore (plus prev d) more

theorem detectorInverse (prev : Word R) (xs : List (Word R)) :
    restore prev (delta prev xs) = xs := by
  induction xs generalizing prev with
  | nil => rfl
  | cons x xs ih => simp [delta, restore, ih]

theorem detectorSurjective (prev : Word R) (ds : List (Word R)) :
    delta prev (restore prev ds) = ds := by
  induction ds generalizing prev with
  | nil => rfl
  | cons d ds ih => simp [restore, delta, ih]

theorem detectorIndependent (prev : Word R) :
    Function.Injective (delta prev) := by
  intro a b h
  simpa [detectorInverse] using congrArg (restore prev) h

def silent (xs : List (Word R)) : Prop := ∀ x ∈ xs, x = zero

@[simp] theorem silentCons (x : Word R) (xs : List (Word R)) :
    silent (x :: xs) ↔ x = zero ∧ silent xs := by simp [silent]

@[simp] theorem silentNil : silent ([] : List (Word R)) := by simp [silent]

theorem silence (xs : List (Word R)) : silent (delta zero xs) ↔ silent xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [delta, silentCons, zeroAdd, silentCons]
    by_cases e : x = zero
    · simp [e, ih]
    · simp [e]

structure Experiment (Q R E : Type) where
  check : Word Q → Word R
  clean : check zero = zero
  stabilizer : Word Q → Prop
  data : E → Word Q
  readout : E → Word R

abbrev History (E : Type) := List (List E)

variable (C : Experiment Q R E)

def record (p : Word Q) : History E → List (Word R)
  | [] => [C.check p]
  | r :: rs => plus (C.check p) (total C.readout r) ::
      record (plus p (total C.data r)) rs

def detectors (rs : History E) := delta zero (record C zero rs)

def fail (rs : History E) : Prop :=
  silent (detectors C rs) ∧ ¬ C.stabilizer (total C.data rs.flatten)

theorem closeMember (p : Word Q) (rs : History E) :
    C.check (plus p (total C.data rs.flatten)) ∈ record C p rs := by
  induction rs generalizing p with
  | nil => simp [record]
  | cons r rs ih =>
    rw [record, List.flatten_cons, totalAppend, ← assoc]
    exact List.mem_cons_of_mem _ (ih _)

theorem silentClosing (rs : History E) (h : silent (detectors C rs)) :
    C.check (total C.data rs.flatten) = zero := by
  have k := (silence _).mp h
  simpa using k _ (closeMember C zero rs)

/-- Readout history without the ideal closing syndrome. -/
def openRecord (p : Word Q) : History E → List (Word R)
  | [] => []
  | r :: rs => plus (C.check p) (total C.readout r) ::
      openRecord (plus p (total C.data r)) rs

theorem recordClosing (p : Word Q) (rs : History E) :
    record C p rs = openRecord C p rs ++ [C.check (plus p (total C.data rs.flatten))] := by
  induction rs generalizing p with
  | nil => simp [record, openRecord]
  | cons r rs ih =>
    rw [record, openRecord, List.flatten_cons, totalAppend, ← assoc, ih]
    rfl

theorem lastReadout (p : Word Q) (rs : History E) (r : List E) :
    openRecord C p (rs ++ [r]) = openRecord C p rs ++
      [plus (C.check (plus p (total C.data rs.flatten))) (total C.readout r)] := by
  induction rs generalizing p with
  | nil => simp [openRecord]
  | cons x rs ih =>
    rw [List.cons_append, openRecord, openRecord, List.flatten_cons,
      totalAppend, ← assoc, ih]
    rfl

def LinearCheck : Prop :=
  ∀ x y, C.check (plus x y) = plus (C.check x) (C.check y)

theorem plusZeroIff (x y : Word Q) : plus x y = zero ↔ x = y := by
  constructor
  · intro h
    simpa using (congrArg (plus x) h).symm
  · intro h
    subst y
    funext i
    simp [plus, zero]

/-- Backward transition of the arbitrary-horizon support test. Removing a
last round r leaves an open history. Its delayed detector contribution
must equal the syndrome of the full history before removal. -/
theorem peelLast (h : LinearCheck C) (rs : History E) (r : List E) :
    silent (openRecord C zero (rs ++ [r])) ↔
      silent (openRecord C zero rs) ∧
      plus (total C.readout r) (C.check (total C.data r)) =
        C.check (total C.data (rs ++ [r]).flatten) := by
  have cancelRight (x y z : Word R) : plus x z = plus y z ↔ y = x := by
    constructor
    · intro e
      funext i
      have ee := congrFun e i
      unfold plus at ee
      cases h' : z i <;> simp [h'] at ee <;> exact ee.symm
    · intro e
      rw [e]
  have app (xs : List (Word R)) (a : Word R) :
      silent (xs ++ [a]) ↔ silent xs ∧ a = zero := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [ih, and_assoc]
  rw [lastReadout, app, zeroAdd, plusZeroIff, List.flatten_append, totalAppend, h,
    List.flatten_cons, List.flatten_nil, List.append_nil, cancelRight]

/-- Retain one parity of detector slices. Each round contributes either
its readout or its delayed detector word. -/
def folded (early : Bool) (rs : History E) : Word R :=
  match rs with
  | [] => zero
  | r :: rest =>
    plus (if early then total C.readout r
          else plus (total C.readout r) (C.check (total C.data r)))
         (folded (!early) rest)

theorem foldNecessary (h : LinearCheck C) (rs : History E) (p : Word Q)
    (early : Bool) (s : silent (record C p rs)) :
    folded C early rs = if early then C.check p else zero := by
  induction rs generalizing p early with
  | nil =>
    have e : C.check p = zero := by simpa [record] using s
    simp [folded, e]
  | cons r rs ih =>
    rw [record, silentCons, plusZeroIff] at s
    rw [folded, ih _ _ s.2, h, s.1]
    cases early
    · exact (plusZeroIff _ _).mpr rfl
    · simp

theorem parityFold (h : LinearCheck C) (rs : History E) (early : Bool)
    (s : silent (detectors C rs)) : folded C early rs = zero := by
  rw [foldNecessary C h rs zero early ((silence _).mp s), C.clean]
  simp

def ProjectedBound (d : Nat) : Prop :=
  ∀ xs : List E, C.check (total C.data xs) = zero →
    ¬ C.stabilizer (total C.data xs) → d ≤ xs.length

theorem repeatedLower (d : Nat) (h : ProjectedBound C d) (rs : History E)
    (bad : fail C rs) : d ≤ rs.flatten.length :=
  h _ (silentClosing C rs bad.1) bad.2

theorem padFront (xs : History E) (k : Nat) :
    fail C (List.replicate k [] ++ xs) ↔ fail C xs := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← ih, List.replicate_succ, List.cons_append]
    simp [fail, detectors, silence, record, C.clean]

/-- Exact for every positive number of rounds if the projected lower bound
and an attained single-round witness coincide. -/
theorem repeatedExact (d : Nat) (h : ProjectedBound C d) (r : List E)
    (hw : fail C [r]) (cost : r.length = d) (k : Nat) :
    (∀ rs : History E, rs.length = k + 1 → fail C rs → d ≤ rs.flatten.length) ∧
    ∃ rs : History E, rs.length = k + 1 ∧ fail C rs ∧ rs.flatten.length = d := by
  refine ⟨fun rs _ bad => repeatedLower C d h rs bad,
    List.replicate k [] ++ [r], by simp, (padFront C [r] k).mpr hw, ?_⟩
  have e : (List.replicate k ([] : List E)).flatten = [] := by
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, ih]
  simp [e, cost]

def weight (sites : List Q) (x : Word Q) : Nat :=
  match sites with
  | [] => 0
  | i :: more => (if x i then 1 else 0) + weight more x

theorem weightZero (sites : List Q) : weight sites zero = 0 := by
  induction sites with
  | nil => rfl
  | cons i more ih => simp [weight, zero, ih]

theorem triangle (sites : List Q) (x y : Word Q) :
    weight sites (plus x y) ≤ weight sites x + weight sites y := by
  induction sites with
  | nil => simp [weight]
  | cons i more ih =>
    simp only [weight]
    have b : (if plus x y i then 1 else 0) ≤
        (if x i then 1 else 0) + (if y i then 1 else 0) := by
      cases hx : x i <;> cases hy : y i <;> simp [plus, hx, hy]
    omega

theorem costBound (sites : List Q) (f : E → Word Q)
    (h : ∀ e, weight sites (f e) ≤ 1) (es : List E) :
    weight sites (total f es) ≤ es.length := by
  induction es with
  | nil => simp [weightZero]
  | cons e es ih =>
    rw [totalCons, List.length_cons]
    have t := triangle sites (f e) (total f es)
    have he := h e
    omega

def CodeBound (sites : List Q) (d : Nat) : Prop :=
  ∀ x : Word Q, C.check x = zero → ¬ C.stabilizer x → d ≤ weight sites x

/-- A detector-derived correction can remove the excess support of a hook.
It may depend on the entire detector record. The decomposition into local
terms must hold on the admitted histories. -/
structure Correction (C : Experiment Q R E) (sites : List Q) (k : Nat) where
  localPart : E → Word Q
  fromDetectors : List (Word R) → Word Q
  vanishes : ∀ ds, silent ds → fromDetectors ds = zero
  factors : ∀ rs : History E, rs.length = k →
    fromDetectors (detectors C rs) = total localPart rs.flatten
  small : ∀ e, weight sites (plus (C.data e) (localPart e)) ≤ 1

theorem preservedLower (sites : List Q) (d k : Nat) (code : CodeBound C sites d)
    (fix : Correction C sites k) (rs : History E) (len : rs.length = k)
    (bad : fail C rs) : d ≤ rs.flatten.length := by
  have hz : total fix.localPart rs.flatten = zero := by
    rw [← fix.factors rs len]
    exact fix.vanishes _ bad.1
  have b := costBound sites (fun e => plus (C.data e) (fix.localPart e)) fix.small rs.flatten
  rw [totalPlus, hz, addZero] at b
  exact Nat.le_trans (code _ (silentClosing C rs bad.1) bad.2) b

/-- For weight-two hooks it is enough to detect the parity of all hooks
assigned to each chosen excess site, with no contamination by other events. -/
structure HookFlags (C : Experiment Q R E) (sites : List Q) (k : Nat) where
  excess : E → Word Q
  flag : Q → List (Word R) → Bool
  quiet : ∀ i ds, silent ds → flag i ds = false
  parity : ∀ i (rs : History E), rs.length = k →
    flag i (detectors C rs) = bits rs.flatten (fun e => excess e i)
  short : ∀ e, weight sites (C.data e) ≤ 1 ∨
    (weight sites (C.data e) = 2 ∧ weight sites (excess e) = 1 ∧
      weight sites (plus (C.data e) (excess e)) = 1)
  cleanShort : ∀ e, weight sites (C.data e) ≤ 1 → excess e = zero

def byFlags (sites : List Q) (k : Nat) (h : HookFlags C sites k) :
    Correction C sites k where
  localPart := h.excess
  fromDetectors := fun ds i => h.flag i ds
  vanishes := fun ds hd => funext (fun i => h.quiet i ds hd)
  factors := fun rs len => funext (fun i => h.parity i rs len)
  small := by
    intro e
    rcases h.short e with a | a
    · rw [h.cleanShort e a, addZero]
      exact a
    · exact Nat.le_of_eq a.2.2

theorem independentHooks (sites : List Q) (d k : Nat) (code : CodeBound C sites d)
    (h : HookFlags C sites k) (rs : History E) (len : rs.length = k)
    (bad : fail C rs) : d ≤ rs.flatten.length :=
  preservedLower C sites d k code (byFlags C sites k h) rs len bad

namespace Example

/-! Four data positions, with one logical word 1111. The two events
are complementary pairs. Both single events change both detector slices,
yet together they evade every detector. -/

abbrev Site := Bool × Bool

def sites : List Site := [(false,false), (false,true), (true,false), (true,true)]
def syndrome (x : Word Site) : Word Site := fun i => x i ^^ x (false,false)
def ones : Word Site := fun _ => true

def model : Experiment Site Site Bool where
  check := syndrome
  clean := rfl
  stabilizer := fun x => x = zero
  data := fun e i => e == i.1
  readout := fun _ => ones

theorem codeFour : CodeBound model sites 4 := by
  intro x hx hne
  have h (i : Site) : x i = x (false, false) := by
    have he : (x i ^^ x (false,false)) = false := congrFun hx i
    cases e : x i <;> cases f : x (false,false) <;> simp_all only [
      Bool.xor_true, Bool.xor_false, Bool.not_false, Bool.true_eq_false]
  cases e : x (false,false) with
  | false =>
    exact False.elim (hne (funext fun i => (h i).trans e))
  | true =>
    have eq : x = ones := funext fun i => (h i).trans e
    rw [eq]
    decide

theorem bothSlices (e : Bool) : weight sites (model.data e) = 2 ∧
    ∃ a b, detectors model [[e]] = [a,b] ∧ a ≠ zero ∧ b ≠ zero := by
  refine ⟨by cases e <;> decide, ones, plus ones (syndrome (model.data e)), ?_, ?_, ?_⟩
  · simp [detectors, delta, record, model, totalCons, show syndrome zero = zero from rfl]
  · intro h
    have k : true = false := congrFun h (false,false)
    contradiction
  · intro h
    have k := congrFun h (false,false)
    cases e <;> simp [plus, ones, syndrome, zero] at k

theorem masked : fail model [[false,true]] := by
  have a : total model.data [false,true] = ones := by
    funext i
    obtain ⟨_ | _, _⟩ := i <;> rfl
  have b : total model.readout [false,true] = zero := rfl
  have z : model.check ones = zero := rfl
  have ne : ¬model.stabilizer ones := by
    intro h
    have k : true = false := congrFun h (false,false)
    contradiction
  simp [fail, detectors, silence, record, model.clean, a, b, z, ne]

end Example

end Memory

end BilayerCircuitCoDesign
