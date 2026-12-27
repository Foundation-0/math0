import Init

namespace Quadrilateral

inductive Colour where
  | red | green | blue | black
  deriving DecidableEq

abbrev Paint (n : Nat) := Fin n → Fin n → Colour

def Symmetric {n : Nat} (f : Paint n) := ∀ x y, f x y = f y x

def Distinct {n : Nat} (a b c d : Fin n) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

/-- The opposite vertices are a and c. The two diagonals are unrestricted. -/
def Square {n : Nat} (f : Paint n) (a b c d : Fin n) (k : Colour) : Prop :=
  f a b = k ∧ f a d = k ∧ f c b = k ∧ f c d = k

def Forbidden {n : Nat} (f : Paint n) : Prop :=
  ∃ a b c d, Distinct a b c d ∧
    ((∃ k, k ≠ .black ∧ Square f a b c d k) ∨
     (Square f a b c d .black ∧ f a c = .black ∧ f b d = .black))

def Forces (n : Nat) : Prop := ∀ f : Paint n, Symmetric f → Forbidden f

def size : Nat := 35

/-- Bit (size * i + j) records the ordered pair (i,j). -/
def board : Colour → Nat
  | .red => 0x100024500202a0008407001000608800804802002006002000c088c80000021210013800064000008c80000021050800300080406408040008020101810b0400000a4060800a804800000006500020608000001804600080600840000116020005408480800000a0200020608c000000d4500004a000820024882000082140050030142020000c05000042300000034800000212208000c48
  | .green => 0x40009840085080102888008009020020020310010088580000020250012300100060008580000020218806000320002c08040001020100a0180008040a40288006100900001582000010288000001100e00000032800000106420001c0848020220404000020441c0000005620000042108200248120000820710000580204200008818000422000c01808000002025080005484000001a4
  | .blue => 0x800122801085002090040040201500100060c00400042500121401000280c0c80000004218103000160000040c80001004020300a00080406440200025009000014a2000004240608001100a800000161000406080000018880901022008400008321000000001e1000000a100002220a84000104690000580041001240818000406000c00a01821000044880001c82000000a4800000212
  | .black => 0xfe3ffc002fc7007fc60703fe3fc0e07fc7f81c0ff8ff0380ffe1e0702ffc5c0e06ff8c7e3803efcfc70077f9f8e00f7fc0e3f1f8f81c7e3f1f038fc7e3c00e077ff801c0f7ff00381f7feec7007ffde8e00fffbe1c01fff7e07030fefc0e031fdf81c0a3f7ffdfa000fffdf8001fffdd80023dff803847dff00708effe00e1e38ff8e03c71ff1c078e3fe38077fffc000f7fff8001f7fff000

def row (k : Colour) (i : Nat) : Nat :=
  (board k >>> (size * i)) &&& ((1 <<< size) - 1)

def read (i j : Nat) : Colour :=
  if (row .red i).testBit j then .red
  else if (row .green i).testBit j then .green
  else if (row .blue i).testBit j then .blue
  else .black

def witness : Paint size := fun i j => read i.val j.val

def common (k : Colour) (i j : Nat) : Nat := row k i &&& row k j

def sparse (m : Nat) : Bool := m == 0 || m == 2 ^ m.log2

def independent (m : Nat) : Bool :=
  (List.range size).all fun z =>
    if m.testBit z then (m &&& row .black z) == 0 else true

def checkPair (i j : Nat) : Bool :=
  if i == j then true else
    decide (read i j = read j i) &&
    ((row (read i j) i).testBit j &&
    (sparse (common .red i j) &&
    (sparse (common .green i j) &&
    (sparse (common .blue i j) &&
    (if (row .black i).testBit j then independent (common .black i j) else true)))))

set_option maxHeartbeats 5000000 in
theorem checked :
    (List.range size).all (fun i => (List.range size).all (checkPair i)) = true := by
  decide +kernel

theorem pair {i j : Fin size} (hne : i ≠ j) :
    witness i j = witness j i ∧
    (row (witness i j) i.val).testBit j.val = true ∧
    sparse (common .red i.val j.val) = true ∧
    sparse (common .green i.val j.val) = true ∧
    sparse (common .blue i.val j.val) = true ∧
    ((row .black i.val).testBit j.val = true →
      independent (common .black i.val j.val) = true) := by
  have hi := List.all_eq_true.mp checked i.val (List.mem_range.mpr i.isLt)
  have h := List.all_eq_true.mp hi j.val (List.mem_range.mpr j.isLt)
  have ne : i.val ≠ j.val := fun e => hne (Fin.ext e)
  simp only [checkPair, Nat.beq_eq_true_eq, ne, ite_false, Bool.and_eq_true,
    decide_eq_true_eq] at h
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, ?_⟩
  intro hb
  have q := h.2.2.2.2.2
  rw [ite_eq_left hb] at q
  exact q

theorem symmetric : Symmetric witness := by
  intro i j
  by_cases h : i = j
  · rw [h]
  · exact (pair h).1

theorem member {i j : Fin size} {k : Colour} (ne : i ≠ j) (e : witness i j = k) :
    (row k i.val).testBit j.val = true := by
  rw [← e]
  exact (pair ne).2.1

theorem uniqueBit {m x y : Nat} (hs : sparse m = true)
    (hx : m.testBit x = true) (hy : m.testBit y = true) : x = y := by
  simp only [sparse, Bool.or_eq_true, Nat.beq_eq_true_eq] at hs
  cases hs with
  | inl h =>
    rw [h, Nat.zero_testBit] at hx
    contradiction
  | inr h =>
    rw [h, Nat.testBit_two_pow] at hx hy
    exact (of_decide_eq_true hx).symm.trans (of_decide_eq_true hy)

theorem noBlackEdge {m : Nat} {x y : Fin size} (h : independent m = true)
    (hx : m.testBit x.val = true) (hy : m.testBit y.val = true) (ne : x ≠ y) :
    witness x y ≠ .black := by
  intro e
  have hz := List.all_eq_true.mp h x.val (List.mem_range.mpr x.isLt)
  rw [ite_eq_left hx, Nat.beq_eq_true_eq] at hz
  have hb := congrArg (fun u : Nat => u.testBit y.val) hz
  change (m &&& row .black x.val).testBit y.val = (0 : Nat).testBit y.val at hb
  rw [Nat.testBit_and, hy, member ne e, Nat.zero_testBit] at hb
  contradiction

theorem opposite {a b c d : Fin size} {k : Colour} (h : Distinct a b c d)
    (s : Square witness a b c d k) :
    (common k a.val c.val).testBit b.val = true ∧
    (common k a.val c.val).testBit d.val = true := by
  obtain ⟨ab, _, ad, bc, _, cd⟩ := h
  obtain ⟨u, v, w, z⟩ := s
  simp only [common, Nat.testBit_and, member ab u, member ad v,
    member (Ne.symm bc) w, member cd z, Bool.and_self, and_self]

theorem avoids : ¬ Forbidden witness := by
  rintro ⟨a, b, c, d, distinct, bad⟩
  have ac := distinct.2.1
  have bd := distinct.2.2.2.2.1
  obtain ⟨_, _, hr, hg, hb, hk⟩ := pair ac
  cases bad with
  | inl cycle =>
    obtain ⟨k, nk, s⟩ := cycle
    obtain ⟨u, v⟩ := opposite distinct s
    have sp : sparse (common k a.val c.val) = true := by
      cases k with
      | red => exact hr
      | green => exact hg
      | blue => exact hb
      | black => exact False.elim (nk rfl)
    exact bd (Fin.ext (uniqueBit sp u v))
  | inr clique =>
    obtain ⟨s, e, f⟩ := clique
    obtain ⟨u, v⟩ := opposite distinct s
    exact noBlackEdge (hk (member ac e)) u v bd f

theorem counterexample : ∃ f : Paint 35, Symmetric f ∧ ¬ Forbidden f :=
  ⟨witness, symmetric, avoids⟩

/-- Restrict the colouring to the first n vertices. -/
theorem restriction {n : Nat} (h : n ≤ size) : ¬ Forces n := by
  intro force
  let up : Fin n → Fin size := Fin.castLE h
  have liftNe : ∀ {x y : Fin n}, x ≠ y → up x ≠ up y :=
    fun ne eq => ne (Fin.ext (congrArg (@Fin.val size) eq))
  obtain ⟨a, b, c, d, ⟨ab, ac, ad, bc, bd, cd⟩, bad⟩ :=
    force (fun x y => witness (up x) (up y)) (fun x y => symmetric (up x) (up y))
  exact avoids ⟨up a, up b, up c, up d,
    ⟨liftNe ab, liftNe ac, liftNe ad, liftNe bc, liftNe bd, liftNe cd⟩, bad⟩

/-- Every order forcing the required monochromatic subgraph is at least 36. -/
theorem ramsey_lower_bound {n : Nat} (h : Forces n) : 36 ≤ n :=
  Nat.le_of_not_lt (fun lt => restriction (Nat.lt_succ_iff.mp lt) h)

#print axioms checked
#print axioms counterexample
#print axioms ramsey_lower_bound

end Quadrilateral
