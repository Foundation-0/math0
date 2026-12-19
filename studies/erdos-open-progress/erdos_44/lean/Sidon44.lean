import Init

/-!
Partial results for Erdős 44. The sets are predicates on the naturals.
All sums include doubles. The results require no finiteness assumptions.
-/

namespace Sidon44

def Sidon (S : Nat → Prop) : Prop :=
  ∀ ⦃x y z w⦄, S x → S y → S z → S w → x + y = z + w →
    (x = z ∧ y = w) ∨ (x = w ∧ y = z)

def Separated (A B : Nat → Prop) : Prop := ∀ ⦃a b⦄, A a → B b → a < b

def NoThreeOld (A B : Nat → Prop) : Prop :=
  ∀ ⦃x y a b⦄, A x → A y → A a → B b → x + y ≠ a + b

def NoThreeNew (A B : Nat → Prop) : Prop :=
  ∀ ⦃a b x y⦄, A a → B b → B x → B y → a + b ≠ x + y

def MixedUnique (A B : Nat → Prop) : Prop :=
  ∀ ⦃a b c d⦄, A a → B b → A c → B d → a + b = c + d → a = c ∧ b = d

variable {A B : Nat → Prop}

/-- No further collision types need to be checked for two separated Sidon sets. -/
theorem union_iff (sA : Sidon A) (sB : Sidon B) (sep : Separated A B) :
    Sidon (fun t => A t ∨ B t) ↔
      NoThreeOld A B ∧ MixedUnique A B ∧ NoThreeNew A B := by
  constructor
  · intro s
    refine ⟨?_, ?_, ?_⟩
    · intro x y a b h k l m e
      have := s (.inl h) (.inl k) (.inl l) (.inr m) e
      have := sep h m
      have := sep k m
      omega
    · intro a b c d h k l m e
      have := s (.inl h) (.inr k) (.inl l) (.inr m) e
      have := sep h m
      omega
    · intro a b x y h k l m e
      have := s (.inl h) (.inr k) (.inr l) (.inr m) e
      have := sep h l
      have := sep h m
      omega
  · rintro ⟨old, mix, new⟩ x y z w (h|h) (k|k) (l|l) (m|m) e
    · exact sA h k l m e
    · exact False.elim (old h k l m e)
    · exact False.elim (old h k m l (by omega))
    · have := sep h l
      have := sep k m
      omega
    · exact False.elim (old l m h k e.symm)
    · exact .inl (mix h k l m e)
    · have := mix h k m l (by omega)
      omega
    · exact False.elim (new h k l m e)
    · exact False.elim (old l m k h (by omega))
    · have := mix k h l m (by omega)
      omega
    · have := mix k h m l (by omega)
      omega
    · exact False.elim (new k h l m (by omega))
    · have := sep l h
      have := sep m k
      omega
    · exact False.elim (new l m h k e.symm)
    · exact False.elim (new m l h k (by omega))
    · exact sB h k l m e

/-- Discarding new marks at most twice the cutoff removes all three-old collisions. -/
theorem far_union_iff {N : Nat} (sA : Sidon A) (sB : Sidon B)
    (low : ∀ ⦃a⦄, A a → a ≤ N) (high : ∀ ⦃b⦄, B b → 2 * N < b) :
    Sidon (fun t => A t ∨ B t) ↔ MixedUnique A B ∧ NoThreeNew A B := by
  have sep : Separated A B := by
    intro a b h k
    have := low h
    have := high k
    omega
  have old : NoThreeOld A B := by
    intro a c x b h k _ m
    have := low h
    have := low k
    have := high m
    omega
  rw [union_iff sA sB sep]
  exact ⟨And.right, fun h => ⟨old, h⟩⟩

/-- Two prescribed distinct old marks can fix at most one ordered new pair
in a mixed sum collision. -/
theorem mixed_pair_unique (sB : Sidon B) {a c b d b' d' : Nat} (ac : a ≠ c)
    (hb : B b) (hd : B d) (hb' : B b') (hd' : B d')
    (e : a + b = c + d) (e' : a + b' = c + d') : b = b' ∧ d = d' := by
  have := sB hb hd' hb' hd (by omega)
  omega

/-- Orient a triple from its two ordered-by-size addends to its output. -/
structure Conflict (B : Nat → Prop) (a t x y : Nat) : Prop where
  output : B t
  left : B x
  right : B y
  order : x ≤ y
  eqn : a + t = x + y

variable {a t x y t' x' y' : Nat}

/-- The two addends of a conflict are strictly smaller than the output. -/
theorem increasing (sep : Separated A B) (ha : A a) (e : Conflict B a t x y) :
    x < t ∧ y < t := by
  have := sep ha e.left
  have := sep ha e.right
  have := e.eqn
  omega

theorem output_unique (sB : Sidon B) (e : Conflict B a t x y)
    (f : Conflict B a t x' y') : x = x' ∧ y = y' := by
  have := sB e.left e.right f.left f.right (e.eqn.symm.trans f.eqn)
  have := e.order
  have := f.order
  omega

theorem input_unique (sB : Sidon B) (sep : Separated A B) (ha : A a)
    (e : Conflict B a t x y) (f : Conflict B a t' x' y')
    (common : x = x' ∨ x = y' ∨ y = x' ∨ y = y') :
    t = t' ∧ x = x' ∧ y = y' := by
  have := e.eqn
  have := f.eqn
  have := increasing sep ha e
  have ht : t = t' := by
    rcases common with h|h|h|h
    · have := sB e.output f.right f.output e.right (by omega)
      omega
    · have := sB e.output f.left f.output e.right (by omega)
      omega
    · have := sB e.output f.right f.output e.left (by omega)
      omega
    · have := sB e.output f.left f.output e.left (by omega)
      omega
  subst t'
  exact ⟨rfl, output_unique sB e f⟩

/-- Adjacency between conflicts, naming them by their unique outputs. -/
def Adjacent (B : Nat → Prop) (a t u : Nat) : Prop :=
  ∃ x y v w, Conflict B a t x y ∧ Conflict B a u v w ∧
    (t = u ∨ t = v ∨ t = w ∨ x = u ∨ x = v ∨ x = w ∨ y = u ∨ y = v ∨ y = w)

/-- If two conflicts meet, the larger one must use the smaller output as an addend. -/
theorem larger_uses_output (sB : Sidon B) (sep : Separated A B) (ha : A a)
    (adj : Adjacent B a t t') (lt : t < t') :
    ∃ v w, Conflict B a t' v w ∧ (t = v ∨ t = w) := by
  obtain ⟨x, y, v, w, e, f, meet⟩ := adj
  refine ⟨v, w, f, ?_⟩
  have := increasing sep ha e
  have no : ¬ (x = v ∨ x = w ∨ y = v ∨ y = w) := by
    intro eq
    exact Nat.ne_of_lt lt (input_unique sB sep ha e f eq).1
  omega

/-- Every conflict has at most one larger neighbor for a fixed old mark.
Consequently a simple cycle is impossible, by considering its smallest output. -/
theorem one_larger_neighbor (sB : Sidon B) (sep : Separated A B) (ha : A a)
    {u v : Nat} (adjU : Adjacent B a t u) (adjV : Adjacent B a t v)
    (hu : t < u) (hv : t < v) : u = v := by
  obtain ⟨x, y, e, he⟩ := larger_uses_output sB sep ha adjU hu
  obtain ⟨z, w, f, hf⟩ := larger_uses_output sB sep ha adjV hv
  exact (input_unique sB sep ha e f (by omega)).1

end Sidon44

#print axioms Sidon44.union_iff
#print axioms Sidon44.far_union_iff
#print axioms Sidon44.mixed_pair_unique
#print axioms Sidon44.increasing
#print axioms Sidon44.output_unique
#print axioms Sidon44.input_unique
#print axioms Sidon44.larger_uses_output
#print axioms Sidon44.one_larger_neighbor
