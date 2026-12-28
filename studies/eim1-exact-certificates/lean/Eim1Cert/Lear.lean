import Eim1Cert.Basic
/-!
# The 4 x 4 x 4 parity cube

Words are functions on three indices with values in the field of two elements. `Code` asks
every line of four to be even. `Dual` is the sum of the three tensor spaces that contain the
all-ones vector in one factor.
-/
namespace Eim1.Lear

abbrev Cube := Fin 4 → Fin 4 → Fin 4 → Bool

def par (f : Fin 4 → Bool) : Bool := (f 0 ^^ f 1) ^^ (f 2 ^^ f 3)

def Code (x : Cube) : Prop :=
  (∀ j k, par (fun i => x i j k) = false) ∧ (∀ i k, par (fun j => x i j k) = false) ∧
    (∀ i j, par (fun k => x i j k) = false)

/-- `<1> (x) V (x) V + V (x) <1> (x) V + V (x) V (x) <1>`. -/
def Dual (y : Cube) : Prop :=
  ∃ a b c : Fin 4 → Fin 4 → Bool, ∀ i j k, y i j k = ((a j k ^^ b i k) ^^ c i j)

def dot (x y : Cube) : Bool := par fun i => par fun j => par fun k => x i j k && y i j k

theorem fin4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3

theorem par_congr {f g : Fin 4 → Bool} (h : ∀ i, f i = g i) : par f = par g := by
  unfold par; rw [h 0, h 1, h 2, h 3]

theorem par_xor (f g : Fin 4 → Bool) : par (fun i => f i ^^ g i) = (par f ^^ par g) := by
  unfold par; dsimp only
  generalize f 0 = a, f 1 = b, f 2 = c, f 3 = d, g 0 = e, g 1 = p, g 2 = q, g 3 = r
  revert a b c d e p q r; decide +kernel

theorem par_and (f : Fin 4 → Bool) (b : Bool) : par (fun i => f i && b) = (par f && b) := by
  unfold par; dsimp only
  generalize f 0 = x, f 1 = y, f 2 = z, f 3 = w
  revert x y z w b; decide +kernel

theorem par_false : par (fun _ => false) = false := rfl

theorem par_comm (f : Fin 4 → Fin 4 → Bool) :
    par (fun i => par fun j => f i j) = par fun j => par fun i => f i j := by
  have e : (fun j => par fun i => f i j) = fun j => ((f 0 j ^^ f 1 j) ^^ (f 2 j ^^ f 3 j)) := rfl
  rw [e, par_xor, par_xor, par_xor]; rfl

/-! ### Dimension 27 -/

abbrev Free := Fin 3 → Fin 3 → Fin 3 → Bool

def ext (f : Fin 3 → Bool) : Fin 4 → Bool
  | ⟨0, _⟩ => f 0 | ⟨1, _⟩ => f 1 | ⟨2, _⟩ => f 2 | ⟨3, _⟩ => (f 0 ^^ f 1) ^^ f 2

def up (i : Fin 3) : Fin 4 := ⟨i.1, Nat.lt_succ_of_lt i.2⟩

theorem ext_up (f : Fin 3 → Bool) : ∀ i, ext f (up i) = f i
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl

theorem ext_even (f : Fin 3 → Bool) : par (ext f) = false := by
  show ((f 0 ^^ f 1) ^^ (f 2 ^^ ((f 0 ^^ f 1) ^^ f 2))) = false
  generalize f 0 = a, f 1 = b, f 2 = c
  revert a b c; decide +kernel

theorem ext_of_even {f : Fin 4 → Bool} (h : par f = false) : ∀ i, f i = ext (fun a => f (up a)) i := by
  refine fin4 rfl rfl rfl ?_
  show f 3 = ((f 0 ^^ f 1) ^^ f 2)
  unfold par at h
  revert h
  generalize f 0 = a, f 1 = b, f 2 = c, f 3 = d
  revert a b c d; decide +kernel

theorem ext_congr {f g : Fin 3 → Bool} (h : ∀ i, f i = g i) (i : Fin 4) : ext f i = ext g i := by
  have : f = g := funext h
  rw [this]

theorem ext_par (h : Fin 3 → Fin 4 → Bool) :
    ∀ i, par (fun k => ext (fun a => h a k) i) = ext (fun a => par (h a)) i := by
  refine fin4 rfl rfl rfl ?_
  show par (fun k => (h 0 k ^^ h 1 k) ^^ h 2 k) = ((par (h 0) ^^ par (h 1)) ^^ par (h 2))
  rw [par_xor, par_xor]

theorem ext_zero : ∀ i, ext (fun _ => false) i = false := fin4 rfl rfl rfl rfl

/-- Fill in the 37 forced places from the 27 free ones. -/
def encode (g : Free) : Cube := fun i j k =>
  ext (fun a => ext (fun b => ext (fun c => g a b c) k) j) i

def free (x : Cube) : Free := fun a b c => x (up a) (up b) (up c)

theorem encode_code (g : Free) : Code (encode g) := by
  refine ⟨fun j k => ext_even _, fun i k => ?_, fun i j => ?_⟩
  · show par (fun j => ext (fun a => ext (fun b => ext (fun c => g a b c) k) j) i) = false
    rw [ext_par (fun a j => ext (fun b => ext (fun c => g a b c) k) j)]
    rw [ext_congr (g := fun _ => false) fun a => ext_even _, ext_zero]
  · show par (fun k => ext (fun a => ext (fun b => ext (fun c => g a b c) k) j) i) = false
    rw [ext_par (fun a k => ext (fun b => ext (fun c => g a b c) k) j)]
    rw [ext_congr (g := fun _ => false), ext_zero]
    intro a
    show par (fun k => ext (fun b => ext (fun c => g a b c) k) j) = false
    rw [ext_par (fun b k => ext (fun c => g a b c) k), ext_congr (g := fun _ => false) fun b => ext_even _,
      ext_zero]

theorem free_encode (g : Free) : free (encode g) = g := by
  funext a b c
  show ext (fun a => ext (fun b => ext (fun c => g a b c) (up c)) (up b)) (up a) = _
  rw [ext_up, ext_up, ext_up]

theorem encode_free {x : Cube} (h : Code x) : encode (free x) = x := by
  funext i j k
  show ext (fun a => ext (fun b => ext (fun c => x (up a) (up b) (up c)) k) j) i = _
  rw [ext_of_even (h.1 j k) i]
  apply ext_congr; intro a
  rw [ext_of_even (h.2.1 (up a) k) j]
  apply ext_congr; intro b
  exact (ext_of_even (h.2.2 (up a) (up b)) k).symm

/-- **Dimension 27.** The code is in bijection with the 27 free bits. -/
theorem code_iff_free (x : Cube) : Code x ↔ ∃ g : Free, encode g = x ∧ ∀ g', encode g' = x → g' = g :=
  ⟨fun h => ⟨free x, encode_free h, fun g' e => by rw [← e, free_encode]⟩,
   fun ⟨g, e, _⟩ => e ▸ encode_code g⟩

theorem code_xor {x y : Cube} (hx : Code x) (hy : Code y) : Code (fun i j k => x i j k ^^ y i j k) :=
  ⟨fun j k => by rw [par_xor (fun i => x i j k), hx.1, hy.1]; rfl,
   fun i k => by rw [par_xor (fun j => x i j k), hx.2.1, hy.2.1]; rfl,
   fun i j => by rw [par_xor (fun k => x i j k), hx.2.2, hy.2.2]; rfl⟩

/-! ### Dimension 37 and duality -/

/-- Normal form for the dual: 16 + 12 + 9 = 37 free bits. -/
structure DualFree where
  a : Fin 4 → Fin 4 → Bool
  b : Fin 3 → Fin 4 → Bool
  c : Fin 3 → Fin 3 → Bool

def pad (f : Fin 3 → Bool) : Fin 4 → Bool
  | ⟨0, _⟩ => f 0 | ⟨1, _⟩ => f 1 | ⟨2, _⟩ => f 2 | ⟨3, _⟩ => false

theorem pad_up (f : Fin 3 → Bool) : ∀ i, pad f (up i) = f i
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl

theorem pad_of {f : Fin 4 → Bool} (h : f 3 = false) : ∀ i, pad (fun a => f (up a)) i = f i :=
  fin4 rfl rfl rfl h.symm

def dualEncode (d : DualFree) : Cube := fun i j k =>
  (d.a j k ^^ pad (fun p => d.b p k) i) ^^ pad (fun p => pad (d.c p) j) i

def dualFree (y : Cube) : DualFree where
  a j k := y 3 j k
  b p k := y (up p) 3 k ^^ y 3 3 k
  c p q := ((y (up p) (up q) 3 ^^ y 3 (up q) 3) ^^ (y (up p) 3 3 ^^ y 3 3 3))

theorem dualEncode_dual (d : DualFree) : Dual (dualEncode d) :=
  ⟨d.a, fun i k => pad (fun p => d.b p k) i, fun i j => pad (fun p => pad (d.c p) j) i, fun _ _ _ => rfl⟩

theorem pad_false : ∀ i, pad (fun _ => false) i = false := fin4 rfl rfl rfl rfl

theorem dualFree_encode (d : DualFree) : dualFree (dualEncode d) = d := by
  obtain ⟨a, b, c⟩ := d
  have h1 : (fun j k => dualEncode ⟨a, b, c⟩ 3 j k) = a := by
    funext j k; show ((a j k ^^ false) ^^ false) = a j k
    cases a j k <;> rfl
  have h2 : (fun p k => dualEncode ⟨a, b, c⟩ (up p) 3 k ^^ dualEncode ⟨a, b, c⟩ 3 3 k) = b := by
    funext p k
    show (((a 3 k ^^ pad (fun p => b p k) (up p)) ^^ pad (fun p => pad (c p) 3) (up p))
      ^^ ((a 3 k ^^ false) ^^ false)) = b p k
    rw [pad_up, pad_up]
    show (((a 3 k ^^ b p k) ^^ false) ^^ ((a 3 k ^^ false) ^^ false)) = b p k
    cases a 3 k <;> cases b p k <;> rfl
  have h3 : (fun p q => ((dualEncode ⟨a, b, c⟩ (up p) (up q) 3 ^^ dualEncode ⟨a, b, c⟩ 3 (up q) 3)
      ^^ (dualEncode ⟨a, b, c⟩ (up p) 3 3 ^^ dualEncode ⟨a, b, c⟩ 3 3 3))) = c := by
    funext p q
    show ((((a (up q) 3 ^^ pad (fun p => b p 3) (up p)) ^^ pad (fun p => pad (c p) (up q)) (up p))
        ^^ ((a (up q) 3 ^^ false) ^^ false))
      ^^ (((a 3 3 ^^ pad (fun p => b p 3) (up p)) ^^ pad (fun p => pad (c p) 3) (up p))
        ^^ ((a 3 3 ^^ false) ^^ false))) = c p q
    simp only [pad_up]
    show ((((a (up q) 3 ^^ b p 3) ^^ c p q) ^^ ((a (up q) 3 ^^ false) ^^ false))
      ^^ (((a 3 3 ^^ b p 3) ^^ false) ^^ ((a 3 3 ^^ false) ^^ false))) = c p q
    cases a (up q) 3 <;> cases b p 3 <;> cases c p q <;> cases a 3 3 <;> rfl
  show DualFree.mk _ _ _ = _
  rw [h1, h2, h3]

theorem up_or : ∀ i : Fin 4, i = 3 ∨ ∃ p, i = up p :=
  fin4 (.inr ⟨0, rfl⟩) (.inr ⟨1, rfl⟩) (.inr ⟨2, rfl⟩) (.inl rfl)

theorem dualEncode_free {y : Cube} (h : Dual y) : dualEncode (dualFree y) = y := by
  obtain ⟨a, b, c, h⟩ := h
  funext i j k
  show ((y 3 j k ^^ pad (fun p => y (up p) 3 k ^^ y 3 3 k) i)
    ^^ pad (fun p => pad (fun q => ((y (up p) (up q) 3 ^^ y 3 (up q) 3) ^^ (y (up p) 3 3 ^^ y 3 3 3))) j) i) = _
  cases up_or i with
  | inl e => rw [e]; show ((y 3 j k ^^ false) ^^ false) = _; cases y 3 j k <;> rfl
  | inr e =>
    obtain ⟨p, e⟩ := e
    rw [e, pad_up, pad_up]
    cases up_or j with
    | inl f =>
      rw [f]
      show ((y 3 3 k ^^ (y (up p) 3 k ^^ y 3 3 k)) ^^ false) = _
      cases y 3 3 k <;> cases y (up p) 3 k <;> rfl
    | inr f =>
      obtain ⟨q, f⟩ := f
      rw [f, pad_up]
      simp only [h]
      generalize a (up q) k = x1, b 3 k = x2, c 3 (up q) = x3, a 3 k = x4, b (up p) k = x5,
        c (up p) 3 = x6, c 3 3 = x7, a (up q) 3 = x8, b (up p) 3 = x9, c (up p) (up q) = y1,
        b 3 3 = y2, a 3 3 = y3
      revert x1 x2 x3 x4 x5 x6 x7 x8 x9 y1 y2 y3
      decide +kernel

/-- **Dimension 37.** The dual is in bijection with 16 + 12 + 9 free bits. -/
theorem dual_iff_free (y : Cube) :
    Dual y ↔ ∃ d : DualFree, dualEncode d = y ∧ ∀ d', dualEncode d' = y → d' = d :=
  ⟨fun h => ⟨dualFree y, dualEncode_free h, fun d' e => by rw [← e, dualFree_encode]⟩,
   fun ⟨d, e, _⟩ => e ▸ dualEncode_dual d⟩

theorem dims : 3 * 3 * 3 = 27 ∧ 4 * 4 + 3 * 4 + 3 * 3 = 37 ∧ 27 + 37 = 4 * 4 * 4 ∧ 48 - 37 = 11 := by decide

theorem and_xor (p a b c : Bool) : (p && ((a ^^ b) ^^ c)) = (((p && a) ^^ (p && b)) ^^ (p && c)) := by
  revert p a b c; decide +kernel

theorem dot_dual {x y : Cube} (hx : Code x) (hy : Dual y) : dot x y = false := by
  obtain ⟨a, b, c, h⟩ := hy
  have e : dot x y = ((dot x (fun _ j k => a j k) ^^ dot x (fun i _ k => b i k)) ^^ dot x (fun i j _ => c i j)) := by
    unfold dot
    rw [← par_xor, ← par_xor]
    apply par_congr; intro i
    rw [← par_xor, ← par_xor]
    apply par_congr; intro j
    rw [← par_xor, ← par_xor]
    apply par_congr; intro k
    rw [h, and_xor]
  have ea : dot x (fun _ j k => a j k) = false := by
    unfold dot
    rw [par_comm (fun i j => par fun k => x i j k && a j k)]
    rw [par_congr (g := fun _ => false), par_false]; intro j
    rw [par_comm (fun i k => x i j k && a j k)]
    rw [par_congr (g := fun _ => false), par_false]; intro k
    rw [par_and (fun i => x i j k), hx.1]; rfl
  have eb : dot x (fun i _ k => b i k) = false := by
    unfold dot
    rw [par_congr (g := fun _ => false), par_false]; intro i
    rw [par_comm (fun j k => x i j k && b i k)]
    rw [par_congr (g := fun _ => false), par_false]; intro k
    rw [par_and (fun j => x i j k), hx.2.1]; rfl
  have ec : dot x (fun i j _ => c i j) = false := by
    unfold dot
    rw [par_congr (g := fun _ => false), par_false]; intro i
    rw [par_congr (g := fun _ => false), par_false]; intro j
    rw [par_and (fun k => x i j k), hx.2.2]; rfl
  rw [e, ea, eb, ec]; rfl

def unit3 (p : Fin 3) : Fin 3 → Bool := fun a => decide (a = p)

/-- The smallest words: corners `p, 3` along each direction. -/
def corner (p q r : Fin 3) : Cube := encode fun a b c => (unit3 p a && unit3 q b) && unit3 r c

theorem dot_corner : ∀ (p q r : Fin 3) (y : Cube), dot (corner p q r) y =
    (((y (up p) (up q) (up r) ^^ y (up p) (up q) 3) ^^ (y (up p) 3 (up r) ^^ y (up p) 3 3))
      ^^ ((y 3 (up q) (up r) ^^ y 3 (up q) 3) ^^ (y 3 3 (up r) ^^ y 3 3 3))) := by
  have two : ∀ (p : Fin 3) (f : Fin 4 → Bool), par (fun k => ext (unit3 p) k && f k) = (f (up p) ^^ f 3) := by
    intro p f
    match p with
    | ⟨0, _⟩ => show ((f 0 ^^ false) ^^ (false ^^ f 3)) = (f 0 ^^ f 3); cases f 0 <;> cases f 3 <;> rfl
    | ⟨1, _⟩ => show ((false ^^ f 1) ^^ (false ^^ f 3)) = (f 1 ^^ f 3); cases f 1 <;> cases f 3 <;> rfl
    | ⟨2, _⟩ => show ((false ^^ false) ^^ (f 2 ^^ f 3)) = (f 2 ^^ f 3); cases f 2 <;> cases f 3 <;> rfl
  have fac : ∀ (b : Bool) (g : Fin 3 → Bool), ∀ i, ext (fun a => b && g a) i = (b && ext g i) := by
    intro b g
    cases b
    · exact fin4 rfl rfl rfl rfl
    · exact fun _ => rfl
  have facr : ∀ (b : Bool) (g : Fin 3 → Bool), ∀ i, ext (fun a => g a && b) i = (ext g i && b) := by
    intro b g i
    rw [ext_congr (g := fun a => b && g a) (fun a => Bool.and_comm _ _), fac, Bool.and_comm]
  intro p q r y
  have e : ∀ i j k, corner p q r i j k = ((ext (unit3 p) i && ext (unit3 q) j) && ext (unit3 r) k) := by
    intro i j k
    show ext (fun a => ext (fun b => ext (fun c => (unit3 p a && unit3 q b) && unit3 r c) k) j) i = _
    rw [ext_congr (g := fun a => unit3 p a && (ext (unit3 q) j && ext (unit3 r) k)), facr, Bool.and_assoc]
    intro a
    rw [ext_congr (g := fun b => (unit3 p a && unit3 q b) && ext (unit3 r) k) fun b => fac _ _ k, facr, fac,
      Bool.and_assoc]
  unfold dot
  rw [par_congr (g := fun i => ext (unit3 p) i &&
    ((y i (up q) (up r) ^^ y i (up q) 3) ^^ (y i 3 (up r) ^^ y i 3 3))), two]
  intro i
  rw [par_congr (g := fun j => ext (unit3 q) j && (ext (unit3 p) i && (y i j (up r) ^^ y i j 3))), two]
  · generalize ext (unit3 p) i = b, y i (up q) (up r) = c, y i (up q) 3 = d, y i 3 (up r) = e, y i 3 3 = f
    revert b c d e f; decide +kernel
  intro j
  rw [par_congr (g := fun k => ext (unit3 r) k && ((ext (unit3 p) i && ext (unit3 q) j) && y i j k)), two]
  · generalize ext (unit3 p) i = b, ext (unit3 q) j = c, y i j (up r) = d, y i j 3 = e
    revert b c d e; decide +kernel
  intro k
  rw [e]
  generalize ext (unit3 p) i = b, ext (unit3 q) j = c, ext (unit3 r) k = d, y i j k = e
  revert b c d e; decide +kernel

/-- **Exact dual.** The tensor sum is precisely the set of words orthogonal to the code. -/
theorem dual_iff (y : Cube) : Dual y ↔ ∀ x, Code x → dot x y = false := by
  constructor
  · exact fun h x hx => dot_dual hx h
  · intro h
    refine ⟨fun j k => y 3 j k, fun i k => y i 3 k ^^ y 3 3 k,
      fun i j => ((y i j 3 ^^ y 3 j 3) ^^ (y i 3 3 ^^ y 3 3 3)), fun i j k => ?_⟩
    cases up_or i with
    | inl e =>
      rw [e]; dsimp only; generalize y 3 j k = a, y 3 3 k = b, y 3 j 3 = c, y 3 3 3 = d
      revert a b c d; decide +kernel
    | inr e =>
      obtain ⟨p, e⟩ := e
      cases up_or j with
      | inl f =>
        rw [f]; dsimp only; generalize y i 3 k = a, y 3 3 k = b, y i 3 3 = c, y 3 3 3 = d
        revert a b c d; decide +kernel
      | inr f =>
        obtain ⟨q, f⟩ := f
        cases up_or k with
        | inl g =>
          rw [g]; dsimp only; generalize y i j 3 = a, y 3 j 3 = b, y i 3 3 = c, y 3 3 3 = d
          revert a b c d; decide +kernel
        | inr g =>
          obtain ⟨r, g⟩ := g
          have := h _ (encode_code fun a b c => (unit3 p a && unit3 q b) && unit3 r c)
          have t : dot (corner p q r) y = false := this
          rw [dot_corner] at t
          rw [e, f, g]; dsimp only
          revert t
          generalize y (up p) (up q) (up r) = a, y (up p) (up q) 3 = b, y (up p) 3 (up r) = c,
            y (up p) 3 3 = d, y 3 (up q) (up r) = e', y 3 (up q) 3 = f', y 3 3 (up r) = g', y 3 3 3 = h'
          revert a b c d e' f' g' h'; decide +kernel

theorem par_one (j : Fin 4) (f : Fin 4 → Bool) : par (fun i => f i && decide (i = j)) = f j := by
  have key : ∀ (a b c d : Bool), (((a && true) ^^ (b && false)) ^^ ((c && false) ^^ (d && false))) = a ∧
      (((a && false) ^^ (b && true)) ^^ ((c && false) ^^ (d && false))) = b ∧
      (((a && false) ^^ (b && false)) ^^ ((c && true) ^^ (d && false))) = c ∧
      (((a && false) ^^ (b && false)) ^^ ((c && false) ^^ (d && true))) = d := by decide +kernel
  have k := key (f 0) (f 1) (f 2) (f 3)
  exact fin4 (P := fun j => par (fun i => f i && decide (i = j)) = f j) k.1 k.2.1 k.2.2.1 k.2.2.2 j

/-- The code is the dual of its dual. -/
theorem code_iff (x : Cube) : Code x ↔ ∀ y, Dual y → dot x y = false := by
  constructor
  · exact fun h y hy => dot_dual h hy
  · intro h
    have z : ∀ b : Bool, (b ^^ false) = b := by decide
    have w : ∀ b : Bool, (false ^^ b) = b := by decide
    refine ⟨fun j k => ?_, fun i k => ?_, fun i j => ?_⟩
    · have := h (fun _ j' k' => decide (k' = k) && decide (j' = j))
        ⟨fun j' k' => decide (k' = k) && decide (j' = j), fun _ _ => false, fun _ _ => false,
          fun _ _ _ => by rw [z, z]⟩
      refine Eq.trans (Eq.symm ?_) this
      unfold dot
      apply par_congr; intro i
      rw [par_congr (g := fun j' => x i j' k && decide (j' = j)), par_one]
      intro j'
      rw [par_congr (g := fun k' => (x i j' k' && decide (k' = k)) && decide (j' = j)),
        par_and (fun k' => x i j' k' && decide (k' = k)), par_one]
      intro k'; rw [Bool.and_assoc]
    · have := h (fun i' _ k' => decide (k' = k) && decide (i' = i))
        ⟨fun _ _ => false, fun i' k' => decide (k' = k) && decide (i' = i), fun _ _ => false,
          fun _ _ _ => by rw [z, w]⟩
      refine Eq.trans (Eq.symm ?_) this
      unfold dot
      rw [par_congr (g := fun i' => par (fun j => x i' j k) && decide (i' = i)), par_one]
      intro i'
      rw [par_congr (g := fun j => x i' j k && decide (i' = i)), par_and (fun j => x i' j k)]
      intro j
      rw [par_congr (g := fun k' => (x i' j k' && decide (k' = k)) && decide (i' = i)),
        par_and (fun k' => x i' j k' && decide (k' = k)), par_one]
      intro k'; rw [Bool.and_assoc]
    · have := h (fun i' j' _ => decide (j' = j) && decide (i' = i))
        ⟨fun _ _ => false, fun _ _ => false, fun i' j' => decide (j' = j) && decide (i' = i),
          fun _ _ _ => by rw [w]; exact (w _).symm⟩
      refine Eq.trans (Eq.symm ?_) this
      unfold dot
      rw [par_congr (g := fun i' => par (fun k => x i' j k) && decide (i' = i)), par_one]
      intro i'
      rw [par_congr (g := fun j' => (par (fun k => x i' j' k) && decide (j' = j)) && decide (i' = i)),
        par_and (fun j' => par (fun k => x i' j' k) && decide (j' = j)), par_one (f := fun j' => par (fun k => x i' j' k))]
      intro j'
      rw [par_and (fun k => x i' j' k), Bool.and_assoc]

end Eim1.Lear
