import Lean
import AbelianWalsh

/-
Standalone audit of the compiled package.

1. Every definition a headline statement rests on, and every inductive type and structure of the package,
   is written out again in `AbelianWalsh.Reference`.  Each compiled constant is compared with its copy
   term by term, and the walk goes on through every constant the two sides use.
2. Every headline theorem is stated again in `AbelianWalsh.Signatures` and compared by strict equality of
   expressions, and its list of axioms must be exactly the pinned one.
3. The modules, the exact direct imports of each, and the module, full name and kind of every constant
   they declare are pinned and compared in both directions.  A fingerprint pins all types and all
   definition bodies, including those of helpers that only occur in proofs.
4. Every constructor list is pinned, and every field of every structure has its public projection.
5. The concrete instances are the intended ones by definitional unfolding.
6. Every instance the package registers is pinned with its priority and argument order.  Registrations are
   not constants, so the comparisons above do not see them.  No constant of the package is `extern` or
   irreducible, and a second fingerprint pins how each one unfolds and which compiled code stands for it.
7. The text of `AbelianWalsh/Check.lean` is read again.  Its imports and its `#print axioms` commands must be
   the pinned ones in the pinned order, with no other command, since these commands leave no constant either.

Ownership is decided by the module a constant comes from and never by its name.
-/

/-! ## Reference copies -/

namespace AbelianWalsh.Reference

-- The copies must not find operations on `Int` and `Fin 3` through the library's own instances.
attribute [-instance] AbelianWalsh.instCRingInt AbelianWalsh.instFldFinOfNatNat

/-! ### `Vec` -/

/-- `F_2^k`. -/
def V : Nat → Type
  | 0 => Unit
  | k + 1 => Bool × V k

/-- Coordinatewise addition modulo two. -/
def vadd : (k : Nat) → V k → V k → V k
  | 0, _, _ => ()
  | k + 1, x, y => (x.1 ^^ y.1, vadd k x.2 y.2)

/-- The zero vector. -/
def vzero : (k : Nat) → V k
  | 0 => ()
  | k + 1 => (false, vzero k)

instance (k : Nat) : Add (V k) := ⟨vadd k⟩

instance (k : Nat) : Zero (V k) := ⟨vzero k⟩

/-- Put a coordinate in front. -/
def cons {k : Nat} (b : Bool) (x : V k) : V (k + 1) := (b, x)

/-- First coordinate. -/
def head {k : Nat} (x : V (k + 1)) : Bool := x.1

/-- Remaining coordinates. -/
def tail {k : Nat} (x : V (k + 1)) : V k := x.2

theorem cons_head_tail {k : Nat} (x : V (k + 1)) : cons (head x) (tail x) = x := rfl

theorem forall_cons {k : Nat} {p : V (k + 1) → Prop} :
    (∀ x, p x) ↔ (∀ x, p (cons false x)) ∧ ∀ x, p (cons true x) :=
  ⟨fun h => ⟨fun _ => h _, fun _ => h _⟩, fun ⟨h0, h1⟩ x => by
    rw [← cons_head_tail x]
    cases head x
    · exact h0 _
    · exact h1 _⟩

/-- A subset of `F_2^k`, given by its indicator. -/
abbrev Subset (k : Nat) := V k → Bool

protected theorem add_comm {k : Nat} (x y : V k) : x + y = y + x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show cons (head x ^^ head y) (tail x + tail y) = cons (head y ^^ head x) (tail y + tail x)
    rw [ih, Bool.xor_comm]

protected theorem add_assoc {k : Nat} (x y z : V k) : x + y + z = x + (y + z) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show cons (head x ^^ head y ^^ head z) (tail x + tail y + tail z) =
      cons (head x ^^ (head y ^^ head z)) (tail x + (tail y + tail z))
    rw [ih, Bool.xor_assoc]

protected theorem add_self {k : Nat} (x : V k) : x + x = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show cons (head x ^^ head x) (tail x + tail x) = cons false 0
    rw [ih, Bool.xor_self]

protected theorem zero_add {k : Nat} (x : V k) : 0 + x = x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show cons (false ^^ head x) (0 + tail x) = x
    rw [ih, Bool.false_xor, cons_head_tail]

instance decEqV : (k : Nat) → DecidableEq (V k)
  | 0 => fun _ _ => isTrue rfl
  | k + 1 => fun x y =>
    have := decEqV k
    if h : x.1 = y.1 ∧ x.2 = y.2 then isTrue (Prod.ext h.1 h.2)
    else isFalse (fun e => h ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩)

/-- Test every vector. -/
def allV : (k : Nat) → (V k → Bool) → Bool
  | 0, p => p ()
  | k + 1, p => allV k (fun x => p (cons false x)) && allV k (fun x => p (cons true x))

theorem allV_iff {k : Nat} (p : V k → Bool) : allV k p = true ↔ ∀ x, p x = true := by
  induction k with
  | zero => exact ⟨fun h _ => h, fun h => h ()⟩
  | succ k ih =>
    unfold allV
    rw [Bool.and_eq_true, ih, ih, forall_cons (p := fun x => p x = true)]

instance decForall {k : Nat} (p : V k → Prop) [DecidablePred p] : Decidable (∀ x, p x) :=
  if h : allV k (fun x => decide (p x)) = true then
    isTrue (fun x => of_decide_eq_true ((allV_iff _).1 h x))
  else isFalse (fun h' => h ((allV_iff _).2 (fun x => decide_eq_true (h' x))))

theorem exists_of_not_forall {k : Nat} {p : V k → Prop} [DecidablePred p] (h : ¬ ∀ x, ¬ p x) :
    ∃ x, p x := by
  induction k with
  | zero =>
    exact match (inferInstance : DecidablePred p) (0 : V 0) with
    | isTrue h0 => ⟨0, h0⟩
    | isFalse h0 => absurd (fun _ => h0) h
  | succ k ih =>
    by_cases h0 : ∀ x : V k, ¬ p (cons false x)
    · by_cases h1 : ∀ x : V k, ¬ p (cons true x)
      · exact absurd (forall_cons.2 ⟨h0, h1⟩) h
      · obtain ⟨x, hx⟩ := ih h1; exact ⟨_, hx⟩
    · obtain ⟨x, hx⟩ := ih h0; exact ⟨_, hx⟩

instance decExists {k : Nat} (p : V k → Prop) [DecidablePred p] : Decidable (∃ x, p x) :=
  if h : ∀ x, ¬ p x then isFalse (fun ⟨x, hx⟩ => h x hx) else isTrue (exists_of_not_forall h)

/-- Number of points of a subset. -/
def card : {k : Nat} → Subset k → Nat
  | 0, S => (S ()).toNat
  | _ + 1, S => card (fun x => S (cons false x)) + card (fun x => S (cons true x))

/-! ### `Defs` -/

/-- The inner product `s . x` modulo two. -/
def dot : {k : Nat} → V k → V k → Bool
  | 0, _, _ => false
  | _ + 1, s, x => (head s && head x) ^^ dot (tail s) (tail x)

/-- The sign `(-1)^(s . x)`, an entry of the Walsh matrix. -/
def chi {k : Nat} (s x : V k) : Int := if dot s x then -1 else 1

/-- Sum of an integer function over `F_2^k`. -/
def isum : {k : Nat} → (V k → Int) → Int
  | 0, f => f ()
  | _ + 1, f => isum (fun x => f (cons false x)) + isum (fun x => f (cons true x))

/-- Reading of channel `s` on the weights `v`. -/
def walsh {k : Nat} (s : V k) (v : V k → Int) : Int := isum (fun x => chi s x * v x)

/-- The channels in `S` cannot see `d`. -/
def IsNull {k : Nat} (S : Subset k) (d : V k → Int) : Prop := ∀ s, S s = true → walsh s d = 0

/-- `z` rounds `v / q` down or up in every coordinate, and keeps the integers. -/
def InBox {k : Nat} (q : Int) (v z : V k → Int) : Prop := ∀ x, v x - q < q * z x ∧ q * z x < v x + q

/-- Zero-drift rounding.  For all integer weights `w0` and every rational edit `d / q` that the channels
in `S` cannot see, some choice of roundings of `w0 + d / q` leaves every channel in `S` unchanged. -/
def Safe (k : Nat) (S : Subset k) : Prop :=
  ∀ q : Int, 0 < q → ∀ w0 d : V k → Int, IsNull S d →
    ∃ z : V k → Int, InBox q (fun x => q * w0 x + d x) z ∧ ∀ s, S s = true → walsh s z = walsh s w0

/-- An invertible linear map of `F_2^k`. -/
structure LinIso (k : Nat) where
  to : V k → V k
  inv : V k → V k
  map_add : ∀ x y, to (x + y) = to x + to y
  inv_to : ∀ x, inv (to x) = x
  to_inv : ∀ x, to (inv x) = x

/-- A linear subspace. -/
structure IsSub {k : Nat} (A : Subset k) : Prop where
  zero : A 0 = true
  add : ∀ x y, A x = true → A y = true → A (x + y) = true

/-- Two linear subspaces with `A + B = F_2^k` and `A ∩ B = 0`. -/
structure Complementary {k : Nat} (A B : Subset k) : Prop where
  left : IsSub A
  right : IsSub B
  span : ∀ x, ∃ a b, A a = true ∧ B b = true ∧ x = a + b
  disj : ∀ x, A x = true → B x = true → x = 0

/-- Complement. -/
def comp {k : Nat} (S : Subset k) : Subset k := fun x => !S x

/-- `S` placed in a hyperplane of `F_2^(k+1)`. -/
def ghost {k : Nat} (S : Subset k) : Subset (k + 1) := fun x => !head x && S (tail x)

/-- Preimage of `S` under a projection of `F_2^(k+1)`. -/
def cone {k : Nat} (S : Subset k) : Subset (k + 1) := fun x => S (tail x)

/-- Union of two subsets. -/
def union {k : Nat} (A B : Subset k) : Subset k := fun x => A x || B x

/-- The five-rule family, generated from the empty subset of a point. -/
inductive U : (k : Nat) → Subset k → Prop
  | empty : U 0 (fun _ => false)
  | affine {k : Nat} {S : Subset k} (f : LinIso k) (b : V k) : U k S → U k (fun x => S (f.to x + b))
  | compl {k : Nat} {S : Subset k} : U k S → U k (comp S)
  | ghost {k : Nat} {S : Subset k} : U k S → U (k + 1) (ghost S)
  | cone {k : Nat} {S : Subset k} : U k S → U (k + 1) (cone S)
  | wedge {k : Nat} {A B : Subset k} : Complementary A B → U k (union A B)

/-- A section of the quotient map `F_2^(k+1) → F_2^(k+1) / a`.  The quotient has the coordinates left
after dropping the first coordinate where `a` is one. -/
def sec : {k : Nat} → V (k + 1) → V k → V (k + 1)
  | 0, _, _ => cons false ()
  | _ + 1, a, x => if head a then cons false x else cons (head x) (sec (tail a) (tail x))

/-- Image of `S` in the quotient by `a`. -/
def proj {k : Nat} (a : V (k + 1)) (S : Subset (k + 1)) : Subset k :=
  fun x => S (sec a x) || S (sec a x + a)

/-- The sets obtained from `S` by complements and projections along nonzero directions. -/
inductive Minor {k : Nat} (S : Subset k) : (m : Nat) → Subset m → Prop
  | refl : Minor S k S
  | comp {m : Nat} {T : Subset m} : Minor S m T → Minor S m (comp T)
  | proj {m : Nat} {T : Subset (m + 1)} (a : V (m + 1)) (ha : a ≠ 0) :
      Minor S (m + 1) T → Minor S m (proj a T)

/-- A vector as a number, first coordinate least significant. -/
def toNat : {k : Nat} → V k → Nat
  | 0, _ => 0
  | _ + 1, x => (head x).toNat + 2 * toNat (tail x)

/-- The subset with the listed elements. -/
def ofList (k : Nat) (l : List Nat) : Subset k := fun x => l.contains (toNat x)

/-- `O_(k+1)`: the hyperplane `head x = 0` with the origin exchanged for the point `(1, 0, ..., 0)`. -/
def exchange (k : Nat) : Subset (k + 1) :=
  fun x => if head x then decide (tail x = 0) else !decide (tail x = 0)

/-- Six points in dimension four. -/
def six : Subset 4 := ofList 4 [1, 2, 4, 6, 8, 9]

/-- Eight points in dimension four. -/
def eight : Subset 4 := ofList 4 [0, 1, 2, 3, 4, 6, 8, 9]

/-- Fifteen points in dimension five. -/
def fifteen : Subset 5 := ofList 5 [0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 13, 14, 16, 17, 18]

/-- The excluded sets: one infinite family and five sporadic types, up to affine equivalence. -/
inductive Forbidden : (k : Nat) → Subset k → Prop
  | exchange (k : Nat) (hk : 2 ≤ k) : Forbidden (k + 1) (exchange k)
  | six : Forbidden 4 six
  | ten : Forbidden 4 (comp six)
  | eight : Forbidden 4 eight
  | fifteen : Forbidden 5 fifteen
  | seventeen : Forbidden 5 (comp fifteen)
  | affine {k : Nat} {S : Subset k} (f : LinIso k) (b : V k) :
      Forbidden k S → Forbidden k (fun x => S (f.to x + b))

/-- No complement or iterated projection of `S` is an excluded set. -/
def NoForbiddenMinor (k : Nat) (S : Subset k) : Prop :=
  ∀ (m : Nat) (T : Subset m), Minor S m T → ¬ Forbidden m T

/-! ### `Linear` -/

/-- A linear functional. -/
def Lin {k : Nat} (l : V k → Bool) : Prop := ∀ x y, l (x + y) = (l x ^^ l y)

/-! ### `Transport` -/

/-- `sumN n f = f 0 + ... + f (n - 1)`. -/
def sumN : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumN n f + f n

/-! ### `Index` -/

/-- The vector with number `i`, inverse to `toNat` below `2^k`. -/
def vec : (k : Nat) → Nat → V k
  | 0, _ => ()
  | k + 1, i => cons (decide (i % 2 = 1)) (vec k (i / 2))

/-! ### `Wedge` -/

/-- The data of a complementary pair: the projections `P` onto `A` and `Q` onto `B`. -/
structure Split {k : Nat} (A B : Subset k) (P Q : V k → V k) : Prop where
  addP : ∀ x y, P (x + y) = P x + P y
  addQ : ∀ x y, Q (x + y) = Q x + Q y
  sum : ∀ x, Q x = x + P x
  idem : ∀ x, P (P x) = P x
  memA : ∀ x, A (P x) = true
  memB : ∀ x, B (Q x) = true
  fixA : ∀ x, A x = true → P x = x
  fixB : ∀ x, B x = true → Q x = x

/-! ### `Unsafe` -/

/-- A finitely checkable certificate: multipliers `lam` on the protected channels whose character
combination is `c` at `x0` and `0` elsewhere on the support of `g`, modulo `c * m`. -/
structure Cert {k : Nat} (S : Subset k) (g lam : V k → Int) (x0 : V k) (m c : Int) : Prop where
  null : ∀ s, S s = true → walsh s g = 0
  supp : ∀ s, S s = false → lam s = 0
  comb : ∀ x, g x = 0 ∨ c * m ∣ walsh x lam - (if x = x0 then c else 0)

/-! ### `Det` -/

/-- The sign `(-1)^j`. -/
def sgn (j : Nat) : Int := if j % 2 = 0 then 1 else -1

/-- The index `c`, skipping `j`. -/
def skip (j c : Nat) : Nat := if c < j then c else c + 1

/-- Determinant of the leading `n` by `n` block, rows first. -/
def det : Nat → (Nat → Nat → Int) → Int
  | 0, _ => 1
  | n + 1, M => sumN (n + 1) (fun j => sgn j * M 0 j * det n (fun r c => M (r + 1) (skip j c)))

/-! ### `DetRatio` -/

/-- The Walsh submatrix with the listed channels as rows and points as columns. -/
def walshMat {n : Nat} (rows cols : Nat → V n) : Nat → Nat → Int := fun i j => chi (rows i) (cols j)

/-- The channels of `exchange k` in order: the exchanged point first, then `(0, x)` by number. -/
def exRow (k i : Nat) : V (k + 1) := if i = 0 then cons true 0 else cons false (vec k i)

/-- The first choice of columns: the points `(0, y)`. -/
def colA (k j : Nat) : V (k + 1) := cons false (vec k j)

/-- The second choice of columns: `(0, 0)` replaced by `(1, 0)`. -/
def colB (k j : Nat) : V (k + 1) := if j = 0 then cons true 0 else cons false (vec k j)

/-! ### `Flats` -/

section

variable {k : Nat} {A B C : Subset k}

/-- Kernel of a functional. -/
def ker (l : V k → Bool) : Subset k := fun x => !l x

/-- Directions of a V-set. -/
structure VP (A B : Subset k) : Prop where
  sa : IsSub A
  sb : IsSub B
  ca : 4 * card A ≤ 2 ^ k
  cb : 4 * card B ≤ 2 ^ k
  span : ∀ x, ∃ a b, A a = true ∧ B b = true ∧ x = a + b

/-- The union of the flats `x + A` and `x + B`. -/
def vset (x : V k) (A B : Subset k) : Subset k := fun y => A (y + x) || B (y + x)

end

/-! ### `Shape` -/

/-- `Y` is constant on an affine hyperplane parallel to `c`, or it or its complement is a V-set whose
centre contains `c`. -/
inductive Shape {k : Nat} (c : V k) (Y : Subset k) : Prop
  | flat (l : V k → Bool) (v : V k) (e b : Bool) (hl : Lin l) (hv : l v = true) (hc : l c = false)
      (h : ∀ x, l x = e → Y x = b)
  | pos (x : V k) (A B : Subset k) (h : VP A B) (ha : A c = true) (hb : B c = true)
      (e : ∀ y, vset x A B y = Y y)
  | neg (x : V k) (A B : Subset k) (h : VP A B) (ha : A c = true) (hb : B c = true)
      (e : ∀ y, vset x A B y = !Y y)

/-- Pull back along a surjective linear map with fibres of size `2^j`. -/
structure Pull (m n : Nat) (q : V m → V n) (s : V n → V m) (d : Nat) : Prop where
  add : ∀ x y, q (x + y) = q x + q y
  sec : ∀ x, q (s x) = x
  card : ∀ S : Subset n, AbelianWalsh.Reference.card (fun x => S (q x)) = d * AbelianWalsh.Reference.card S

/-! ### `InVSet` -/

/-- Admissible shapes along every nonzero direction, no constant hyperplane and no period. -/
structure Good {k : Nat} (S : Subset k) : Prop where
  shape : ∀ c, c ≠ 0 → Shape c (fun y => S y || S (y + c))
  shape' : ∀ c, c ≠ 0 → Shape c (fun y => !S y || !S (y + c))
  hyp : ∀ l v e b, Lin l → l v = true → ∃ x, l x = e ∧ S x = b
  period : ∀ c, c ≠ 0 → ∃ x, S x ≠ S (x + c)

section

variable {k : Nat} {S A B : Subset k}

/-- `S` lies in `A ∪ B` and meets every pair `{y, y + c}` in it, `c` in the centre. -/
structure Full (S A B : Subset k) : Prop where
  vp : VP A B
  sub : ∀ y, S y = true → A y = true ∨ B y = true
  pair : ∀ c, c ≠ 0 → A c = true → B c = true → ∀ y, A y = true ∨ B y = true →
    S y = true ∨ S (y + c) = true

end

/-! ### `Quarter` -/

/-- `S ∩ (S + c)` lies in an affine hyperplane parallel to `c`, or is a V-set with `c` in its centre. -/
def Inter {k : Nat} (S : Subset k) (c : V k) : Prop :=
  (∃ l v e, Lin l ∧ l v = true ∧ l c = false ∧ ∀ x, S x = true → S (x + c) = true → l x = e) ∨
  ∃ x A B, VP A B ∧ A c = true ∧ B c = true ∧
    ∀ y, vset x A B y = true ↔ (S y = true ∧ S (y + c) = true)

/-- Nondegenerate, with neither colour inside a V-set. -/
structure Core {k : Nat} (S : Subset k) : Prop where
  hk : 6 ≤ k
  inter : ∀ c, c ≠ 0 → Inter S c
  inter' : ∀ c, c ≠ 0 → Inter (comp S) c
  hyp : ∀ l v e b, Lin l → l v = true → ∃ x, l x = e ∧ S x = b
  period : ∀ c, c ≠ 0 → ∃ x, S x ≠ S (x + c)

section

variable {k : Nat} {S J A B X Y Z : Subset k} {a b c : V k}

/-- `J ⊆ S` has codimension two and `a`, `b`, `c = a + b` represent its other cosets. -/
structure Quarter (S J : Subset k) (a b c : V k) : Prop where
  core : Core S
  sJ : IsSub J
  cJ : 4 * card J = 2 ^ k
  full : ∀ y, J y = true → S y = true
  ha : J a = false
  hb : J b = false
  hc : J c = false
  sum : a + b = c

/-- The piece of `S` in the coset `J + a`, moved into `J`. -/
def piece (S J : Subset k) (a : V k) : Subset k := fun y => J y && S (y + a)

end

/-! ### `Cross` -/

section

variable {k : Nat} {S J A B X Y Z : Subset k} {a b c : V k}

/-- Two subspaces with sum `J`. -/
structure Axes (J A B : Subset k) : Prop where
  sa : IsSub A
  sb : IsSub B
  la : ∀ y, A y = true → J y = true
  lb : ∀ y, B y = true → J y = true
  span : ∀ y, J y = true → ∃ p q, A p = true ∧ B q = true ∧ y = p + q

end

/-! ### `Trio` -/

section

variable {k : Nat} {S J A B X Y Z : Subset k} {a b c : V k}

/-- `J ⊆ S` and all three other cosets meet `S`. -/
structure Trio (S J : Subset k) (a b c : V k) : Prop extends Quarter S J a b c where
  na : ∃ y, piece S J a y = true
  nb : ∃ y, piece S J b y = true
  nc : ∃ y, piece S J c y = true

/-- What a bar gives. -/
structure IsBar (S J : Subset k) (a b c : V k) (A B : Subset k) (u q j : V k) : Prop where
  ax : Axes J A B
  cA : 2 * card A ≤ card J
  cB : 4 * card B ≤ card J
  hu : J u = true
  hq : J q = true
  hj : J j = true
  eX : ∀ y, piece S J a y = true ↔ (A (y + u) = true ∨ B (y + u) = true)
  eQ : ∀ y, (piece S J b y = true ∧ piece S J c (y + j) = true) ↔ B (y + q) = true
  h0 : ∀ x, A x = true → B x = true → x = 0
  pY : ∀ d, d ≠ 0 → B d = true → ∀ t, (piece S J b t = true ∧ piece S J b (t + d) = true) ↔ B (t + q) = true
  mul : card A * card B = card J

end

/-! ### `Flat` -/

/-- A shape whose hyperplane is parallel to both `a` and `v`, or whose centre contains both. -/
def Shape2 {k : Nat} (a v : V k) (Y : Subset k) : Prop :=
  (∃ l w e b, Lin l ∧ l w = true ∧ l a = false ∧ l v = false ∧ ∀ x, l x = e → Y x = b) ∨
  ∃ x A B b, VP A B ∧ A a = true ∧ B a = true ∧ A v = true ∧ B v = true ∧ ∀ y, vset x A B y = (Y y ^^ b)

section

variable {k : Nat} {S L A B : Subset k} {a : V k}

/-- No translate of a codimension-two subspace inside `S`. -/
def NoFlat (S : Subset k) : Prop :=
  ∀ (J : Subset k) (x : V k), IsSub J → 4 * card J = 2 ^ k → ∃ y, J y = true ∧ S (y + x) = false

/-- The pairs of `S` in direction `c`. -/
def pairsOf (S : Subset k) (c : V k) : Subset k := fun y => S y && S (y + c)

/-- The position reached by maximising the number of pairs. -/
structure Grid (S A B : Subset k) (l : V k → Bool) (a : V k) : Prop where
  core : Core S
  nS : NoFlat S
  nT : NoFlat (comp S)
  hl : Lin l
  hv : ∃ v, l v = true
  ax : Axes (ker l) A B
  cA : 4 * card A ≤ card (ker l)
  cB : 4 * card B ≤ card (ker l)
  ha0 : a ≠ 0
  haA : A a = true
  haB : B a = true
  pa : ∀ y, (S y = true ∧ S (y + a) = true) ↔ (l y = false ∧ A y = false ∧ B y = false)
  max : ∀ c, c ≠ 0 → card (pairsOf S c) ≤ card (pairsOf S a)

/-- The hypotheses of the classification in dimension at least six. -/
structure Core2 (S : Subset k) : Prop where
  core : Core S
  two : ∀ a v, a ≠ 0 → v ≠ 0 → v ≠ a →
    Shape2 a v (fun y => (S y && S (y + a)) || (S (y + v) && S (y + v + a)))

end

/-! ### `Large` -/

/-- The hypotheses: one and two projections of `S` lie in the family. -/
structure Closed {k : Nat} (S : Subset (k + 3)) : Prop where
  one : ∀ c, c ≠ 0 → U (k + 2) (proj c S)
  two : ∀ a, a ≠ 0 → ∀ w, w ≠ 0 → U (k + 1) (proj w (comp (proj a (comp S))))

/-! ### `Orbit` -/

/-- Representatives of one size: their number and the packed list of masks. -/
structure Level where
  count : Nat
  reps : Nat
  rows : List Nat

/-- A certificate of membership: a word, then a construction. -/
inductive InU
  | lift (w : Nat) (c g d : Bool) (r : Nat)
  | wedge (w : Nat) (l : List Bool) (d : Bool)

/-- A certificate that an excluded set is reached: a word to one, or a complement and a projection. -/
inductive InBad
  | here (w j : Nat)
  | proj (c d : Bool) (a t w r : Nat)

/-! ### `Quad` -/

/-- The laws of a commutative ring. -/
class CRing (R : Type) extends Add R, Mul R, Neg R, Zero R, One R where
  add_assoc : ∀ a b c : R, a + b + c = a + (b + c)
  add_comm : ∀ a b : R, a + b = b + a
  zero_add : ∀ a : R, 0 + a = a
  add_neg : ∀ a : R, a + -a = 0
  mul_assoc : ∀ a b c : R, a * b * c = a * (b * c)
  mul_comm : ∀ a b : R, a * b = b * a
  one_mul : ∀ a : R, 1 * a = a
  left_distrib : ∀ a b c : R, a * (b + c) = a * b + a * c

/-- A module over a commutative ring. -/
class CMod (R : Type) [CRing R] (E : Type) extends Add E, Zero E, Neg E where
  smul : R → E → E
  add_assoc : ∀ x y z : E, x + y + z = x + (y + z)
  add_comm : ∀ x y : E, x + y = y + x
  zero_add : ∀ x : E, 0 + x = x
  add_neg : ∀ x : E, x + -x = 0
  smul_add : ∀ (a : R) (x y : E), smul a (x + y) = smul a x + smul a y
  add_smul : ∀ (a b : R) (x : E), smul (a + b) x = smul a x + smul b x
  mul_smul : ∀ (a b : R) (x : E), smul (a * b) x = smul a (smul b x)
  one_smul : ∀ x : E, smul 1 x = x

/-- No zero divisors, and `2 ≠ 0`. Every field of characteristic not two qualifies. -/
structure OddDomain (R : Type) [CRing R] : Prop where
  two_ne_zero : (1 : R) + 1 ≠ 0
  no_zero_div : ∀ a b : R, a * b = 0 → a = 0 ∨ b = 0

section ring

variable {R : Type} [CRing R]

/-- The determinant of a three by three matrix, expanded along its first row. -/
def det3 (a b c d e f g h i : R) : R :=
  a * (e * i + -(f * h)) + -(b * (d * i + -(f * g))) + c * (d * h + -(e * g))

end ring

section module

variable {R E : Type} [CRing R] [CMod R E]

/-- Scalar multiplication. -/
def sm (a : R) (x : E) : E := CMod.smul a x

/-- A combination of three vectors. -/
def comb (x y z : R) (v1 v2 v3 : E) : E := sm x v1 + sm y v2 + sm z v3

/-- Linear independence of three vectors. -/
def Indep3 (R : Type) [CRing R] {E : Type} [CMod R E] (v1 v2 v3 : E) : Prop :=
  ∀ x y z : R, comb x y z v1 v2 v3 = 0 → x = 0 ∧ y = 0 ∧ z = 0

/-- `p`, `q`, `r` satisfy a nontrivial linear relation, that is, they lie in a plane. -/
def Coplanar (R : Type) [CRing R] {E : Type} [CMod R E] (p q r : E) : Prop :=
  ∃ l m n : R, ¬(l = 0 ∧ m = 0 ∧ n = 0) ∧ sm l p + sm m q + sm n r = 0

end module

/-- The integers satisfy the hypotheses, so they are not vacuous. -/
instance : CRing Int :=
  { add_assoc := Int.add_assoc, add_comm := Int.add_comm, zero_add := Int.zero_add,
    add_neg := Int.add_right_neg, mul_assoc := Int.mul_assoc, mul_comm := Int.mul_comm,
    one_mul := Int.one_mul, left_distrib := Int.mul_add }

/-! ### `Pairs` -/

/-- An elementary abelian 2-group, that is, a vector space over `GF(2)`. -/
class EA (E : Type) extends Add E, Zero E where
  add_assoc : ∀ x y z : E, x + y + z = x + (y + z)
  add_comm : ∀ x y : E, x + y = y + x
  zero_add : ∀ x : E, 0 + x = x
  add_self : ∀ x : E, x + x = 0

/-- `F_2^k` is an example. -/
instance (k : Nat) : EA (V k) :=
  { add_assoc := AbelianWalsh.Reference.add_assoc, add_comm := AbelianWalsh.Reference.add_comm,
    zero_add := AbelianWalsh.Reference.zero_add, add_self := AbelianWalsh.Reference.add_self }

/-- A linear functional on an elementary abelian 2-group. -/
def Additive {E : Type} [EA E] (l : E → Bool) : Prop := ∀ x y, l (x + y) = (l x ^^ l y)

/-- Sum of the vectors `c x` over the labels `x` in `S`. -/
def esum {E : Type} [EA E] : {k : Nat} → Subset k → (V k → E) → E
  | 0, S, c => if S () then c () else 0
  | _ + 1, S, c => esum (fun x => S (cons false x)) (fun x => c (cons false x)) +
      esum (fun x => S (cons true x)) (fun x => c (cons true x))

/-! ### `Blocks` -/

/-- A finite abelian group with decidable equality and a repetition-free list of all its elements. -/
class FinAbGroup (G : Type) extends Add G, Zero G, Neg G where
  add_assoc : ∀ a b c : G, a + b + c = a + (b + c)
  add_comm : ∀ a b : G, a + b = b + a
  zero_add : ∀ a : G, 0 + a = a
  add_neg : ∀ a : G, a + -a = 0
  decEq : DecidableEq G
  elems : List G
  nodup : elems.Nodup
  complete : ∀ a : G, a ∈ elems

namespace FinAb

variable {G : Type} [FinAbGroup G]

/-- `x` doubled `m` times, that is, `2^m x`. -/
def dpow : Nat → G → G
  | 0, x => x
  | m + 1, x => dpow m x + dpow m x

/-- Every element has order a power of two. -/
def TwoGroup (G : Type) [FinAbGroup G] : Prop := ∀ x : G, ∃ m, dpow m x = 0

/-- Number of elements of a subset. -/
def size (S : G → Bool) : Nat := (FinAbGroup.elems (G := G)).countP S

/-- Complement. -/
def cpl (S : G → Bool) : G → Bool := fun x => !S x

/-- Intersection. -/
def inter (S T : G → Bool) : G → Bool := fun x => S x && T x

/-- Union. -/
def uni (S T : G → Bool) : G → Bool := fun x => S x || T x

/-- Translate by `t`. -/
def tr (t : G) (S : G → Bool) : G → Bool := fun x => S (x + -t)

/-- A subgroup, given by its indicator. -/
structure IsSubgroup (W : G → Bool) : Prop where
  zero : W 0 = true
  add : ∀ x y, W x = true → W y = true → W (x + y) = true
  neg : ∀ x, W x = true → W (-x) = true

/-- A symmetric, translation-invariant, submodular function equal to the size on small sets. -/
structure Conn (l : (G → Bool) → Nat) : Prop where
  sub : ∀ X Y, l (inter X Y) + l (uni X Y) ≤ l X + l Y
  compl : ∀ X, l (cpl X) = l X
  inv : ∀ t X, l (tr t X) = l X
  small : ∀ X, size X ≤ 3 → l X = size X

end FinAb

/-- All vectors of `F_2^k`. -/
def allVectors : (k : Nat) → List (V k)
  | 0 => [()]
  | k + 1 => (allVectors k).map (cons false) ++ (allVectors k).map (cons true)

theorem mem_allVectors {k : Nat} (x : V k) : x ∈ allVectors k := by
  induction k with
  | zero => exact List.mem_cons_self
  | succ k ih =>
    rw [← cons_head_tail x]
    unfold allVectors
    rw [List.mem_append]
    cases head x
    · exact .inl (List.mem_map.2 ⟨_, ih _, rfl⟩)
    · exact .inr (List.mem_map.2 ⟨_, ih _, rfl⟩)

theorem nodup_allVectors (k : Nat) : (allVectors k).Nodup := by
  induction k with
  | zero => exact List.pairwise_singleton _ _
  | succ k ih =>
    have inj : ∀ b : Bool, ((allVectors k).map (cons b)).Nodup := fun b =>
      List.pairwise_map.2 (ih.imp (fun {x y} ne e => by
        have t : x = y := congrArg tail e
        exact ne t))
    refine List.nodup_append.2 ⟨inj _, inj _, fun a ha b hb e => ?_⟩
    obtain ⟨x, _, ex⟩ := List.mem_map.1 ha
    obtain ⟨y, _, ey⟩ := List.mem_map.1 hb
    rw [← ex, ← ey] at e
    exact Bool.noConfusion (congrArg head e : false = true)

/-- `F_2^k` as a finite abelian group. -/
instance (k : Nat) : FinAbGroup (V k) :=
  { neg := fun x => x, add_assoc := AbelianWalsh.Reference.add_assoc, add_comm := AbelianWalsh.Reference.add_comm,
    zero_add := AbelianWalsh.Reference.zero_add, add_neg := AbelianWalsh.Reference.add_self, decEq := decEqV k,
    elems := allVectors k, nodup := nodup_allVectors k, complete := mem_allVectors }

/-! ### `Marker` -/

/-- Entry of the matrix with row `s`. Columns are the characters `some y` and the marker `none`,
whose entry is `c` in row `0` and zero elsewhere. -/
def row {m : Nat} (c : Int) (s : V m) : Option (V m) → Int
  | none => if s = 0 then c else 0
  | some y => chi y s

/-- Inner product of two rows over all columns. -/
def pairing {m : Nat} (u v : Option (V m) → Int) : Int :=
  u none * v none + isum (fun y => u (some y) * v (some y))

/-- Some nontrivial character column equals the trivial one on the rows `{0} ∪ Q`. -/
def Repeated {m : Nat} (Q : Subset m) (c : Int) : Prop :=
  ∃ y : V m, y ≠ 0 ∧ ∀ s, (s = 0 ∨ Q s = true) → row c s (some y) = row c s (some 0)

/-- A field with decidable equality. -/
class Fld (K : Type) extends CRing K where
  inv : K → K
  mul_inv : ∀ a : K, a ≠ 0 → a * inv a = 1
  one_ne_zero : (1 : K) ≠ 0
  decEq : DecidableEq K

/-- A linear automorphism of a module. -/
structure LinEquiv (K : Type) [CRing K] (E : Type) [CMod K E] where
  to : E → E
  inv : E → E
  map_add : ∀ x y, to (x + y) = to x + to y
  map_smul : ∀ (c : K) x, to (sm c x) = sm c (to x)
  inv_to : ∀ x, inv (to x) = x
  to_inv : ∀ x, to (inv x) = x

/-- `T` sends the line of `v x` to the line of `v (x + a)`. -/
def Lifts (K : Type) [CRing K] {E G : Type} [CMod K E] [Add G] (v : G → E) (a : G)
    (T : LinEquiv K E) : Prop :=
  ∀ x, ∃ c : K, c ≠ 0 ∧ T.to (v x) = sm c (v (x + a))

/-- The field with three elements satisfies the hypotheses, so they are not vacuous. -/
instance : Fld (Fin 3) :=
  { add_assoc := by decide, add_comm := by decide, zero_add := by decide, add_neg := by decide,
    mul_assoc := by decide, mul_comm := by decide, one_mul := by decide, left_distrib := by decide,
    inv := fun a => a, mul_inv := by decide, one_ne_zero := by decide, decEq := inferInstance }

/-! ### `Guts` -/

/-- Whether column `i` belongs to `C`. -/
def bit : {n : Nat} → V n → Fin n → Bool
  | 0, _, i => i.elim0
  | _ + 1, x, i => Fin.cases (head x) (fun j => bit (tail x) j) i

/-- The set with the given indicator. -/
def mk : {n : Nat} → (Fin n → Bool) → V n
  | 0, _ => ()
  | _ + 1, f => cons (f 0) (mk (fun i => f i.succ))

/-- Intersection. -/
def meet {n : Nat} (C D : V n) : V n := mk (fun i => bit C i && bit D i)

/-- Inclusion of sets of columns. -/
def Sub {n : Nat} (C D : V n) : Prop := ∀ i, bit C i = true → bit D i = true

/-- Number of columns in a set. -/
def wt : {n : Nat} → V n → Nat
  | 0, _ => 0
  | _ + 1, x => (head x).toNat + wt (tail x)

variable {E : Type} [EA E]

/-- Sum of the columns in `C`. -/
def sig : {n : Nat} → (Fin n → E) → V n → E
  | 0, _, _ => 0
  | _ + 1, v, C => (if head C then v 0 else 0) + sig (fun i => v i.succ) (tail C)

variable [DecidableEq E] {n : Nat} (v : Fin n → E)

/-- `x` lies in the plane `{0, f, g, f + g}`. -/
def Plane (f g x : E) : Prop := x = 0 ∨ x = f ∨ x = g ∨ x = f + g

/-- The connectivity hypothesis: if all sums over `A` of dependencies modulo the plane lie in `{0, z}`,
then `A` has at most one column. -/
def CutBound (f g : E) : Prop :=
  ∀ (A : V n) (z : E),
    (∀ D, Plane f g (sig v D) → sig v (meet D A) = 0 ∨ sig v (meet D A) = z) → wt A ≤ 1

/-- No nonempty subset of `Y` has its sum in the plane. -/
def Skew (f g : E) (Y : V n) : Prop := ∀ J, Sub J Y → Plane f g (sig v J) → J = 0

/-! ### `Cyclic` -/

/-- Gaussian integers `a + b i`. -/
abbrev GI := Int × Int

/-- Product. -/
def gmul (z w : GI) : GI := (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

/-- Difference. -/
def gsub (z w : GI) : GI := (z.1 - w.1, z.2 - w.2)

/-- Squared modulus. -/
def gnorm (z : GI) : Int := z.1 * z.1 + z.2 * z.2

/-- `i^x`. -/
def ipow : Nat → GI
  | 0 => (1, 0)
  | x + 1 => gmul (0, 1) (ipow x)

/-- The column of label `x` in the rows `0` and `1` of the character table of `C_4`. -/
def col (x : Fin 4) : GI × GI := (ipow 0, ipow x.val)

/-- The `2 x 2` determinant of two columns. -/
def det2 (p q : GI × GI) : GI := gsub (gmul p.1 q.2) (gmul p.2 q.1)

/-- `T` is empty or full on the residues modulo `2^j`. -/
def isConst (j : Nat) (T : Nat → Bool) : Bool :=
  (List.range (2 ^ j)).all T || (List.range (2 ^ j)).all (fun y => !T y)

/-- The family on residues modulo `2^j`: one parity class is empty or full, and the other class, read
modulo `2^(j-1)`, is in the family. -/
def fam : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | j + 1, S =>
    (isConst j (fun y => S (2 * y)) && fam j (fun y => S (2 * y + 1))) ||
    (isConst j (fun y => S (2 * y + 1)) && fam j (fun y => S (2 * y)))

/-- Complement. -/
def cmp (S : Nat → Bool) : Nat → Bool := fun x => !S x

/-- Projection of a set of residues modulo `2^j` by the subgroup `{0, 2^(j-1)}`. -/
def cproj (j : Nat) (S : Nat → Bool) : Nat → Bool := fun y => S y || S (y + 2 ^ (j - 1))

/-- The points over which both lifts lie in `S`. -/
def cboth (j : Nat) (S : Nat → Bool) : Nat → Bool := fun y => S y && S (y + 2 ^ (j - 1))

/-- Not in the family, although both projections (of the set and of its complement) are. -/
def Excluded (j : Nat) (S : Nat → Bool) : Prop :=
  fam j S = false ∧ fam (j - 1) (cproj j S) = true ∧ fam (j - 1) (cproj j (cmp S)) = true

/-- Exactly one of `x` and `x + 2^(j-1)` for every `x` below `2^(j-1)`. -/
def Transversal (j : Nat) (S : Nat → Bool) : Prop := ∀ x, x < 2 ^ (j - 1) → S (x + 2 ^ (j - 1)) = !S x

/-- The set modulo `2^(m+1)` with both lifts over `B`, none outside `P`, and over a point of `P` outside
`B` the upper lift if `c` holds and the lower one otherwise. -/
def lift (m : Nat) (B P c : Nat → Bool) : Nat → Bool := fun x =>
  if x < 2 ^ m then B x || (P x && !c x) else B (x - 2 ^ m) || (P (x - 2 ^ m) && c (x - 2 ^ m))

instance (j : Nat) (S : Nat → Bool) : Decidable (Excluded j S) := by unfold Excluded; infer_instance

end AbelianWalsh.Reference

/-! ## Headline statements -/

namespace AbelianWalsh.Signatures

theorem safe_iff_U (k : Nat) (S : Subset k) :
    Safe k S ↔ U k S :=
  @AbelianWalsh.safe_iff_U k S

theorem excluded_minor_iff_U (k : Nat) (S : Subset k) :
    NoForbiddenMinor k S ↔ U k S :=
  @AbelianWalsh.excluded_minor_iff_U k S

theorem safe_iff_noForbiddenMinor (k : Nat) (S : Subset k) :
    Safe k S ↔ NoForbiddenMinor k S :=
  @AbelianWalsh.safe_iff_noForbiddenMinor k S

theorem lemmaA_projection_closure (k : Nat) :
    (∀ (S : Subset (k + 1)) (a : V (k + 1)), a ≠ 0 → Safe (k + 1) S → Safe k (proj a S)) ∧
    ∀ S : Subset k, Safe k S → Safe k (comp S) :=
  @AbelianWalsh.lemmaA_projection_closure k

theorem u_implies_safe {k} {S : Subset k} (h : U k S) :
    Safe k S :=
  @AbelianWalsh.u_implies_safe k S h

theorem u_safe_both {k} {S : Subset k} (h : U k S) :
    Safe k S ∧ Safe k (comp S) :=
  @AbelianWalsh.u_safe_both k S h

theorem not_safe_Ok_and_det_ratio (k : Nat) (hk : 2 ≤ k) :
    ¬ Safe (k + 1) (exchange k) ∧
    (∀ i, i < 2 ^ k → exchange k (exRow k i) = true) ∧
    (∀ s, exchange k s = true → ∃ i, i < 2 ^ k ∧ exRow k i = s) ∧
    det (2 ^ k) (walshMat (exRow k) (colA k)) ≠ 0 ∧
    det (2 ^ k) (walshMat (exRow k) (colB k)) ≠ 0 ∧
    2 ^ k * det (2 ^ k) (walshMat (exRow k) (colB k)) =
    (2 ^ k - 2) * det (2 ^ k) (walshMat (exRow k) (colA k)) :=
  @AbelianWalsh.not_safe_Ok_and_det_ratio k hk

theorem det_ratio_six :
    16 * det (2 ^ 5) (walshMat (exRow 5) (colB 5)) = 15 * det (2 ^ 5) (walshMat (exRow 5) (colA 5)) :=
  @AbelianWalsh.det_ratio_six

theorem not_safe_sporadics :
    ¬ Safe 4 six ∧ ¬ Safe 4 (comp six) ∧ ¬ Safe 4 eight ∧ ¬ Safe 5 fifteen ∧ ¬ Safe 5 (comp fifteen) :=
  @AbelianWalsh.not_safe_sporadics

theorem Forbidden.not_safe {k} {S : Subset k} (h : Forbidden k S) :
    ¬ Safe k S :=
  @AbelianWalsh.Forbidden.not_safe k S h

theorem Forbidden.compl {k : Nat} {S : Subset k} (h : Forbidden k S) :
    Forbidden k (AbelianWalsh.comp S) :=
  @AbelianWalsh.Forbidden.compl k S h

theorem large_dim {k : Nat} (hk : 6 ≤ k + 3) {S : Subset (k + 3)} (h1 : Closed S) (h2 : Closed (comp S))
    (n1 : ¬ Forbidden (k + 3) S) (n2 : ¬ Forbidden (k + 3) (comp S)) :
    U (k + 3) S :=
  @AbelianWalsh.large_dim k hk S h1 h2 n1 n2

theorem missing_point_U {k : Nat} (hk : 1 ≤ k) (Q R : Subset k) (q0 : Q 0 = false) (r0 : R 0 = false)
    (dj : ∀ x, Q x = true → R x = false) (cov : ∀ x, x ≠ 0 → Q x = true ∨ R x = true)
    (hQ : U k Q) (hR : U k R) :
    ∃ s : V k, s ≠ 0 ∧ ((∀ x, Q x = true → dot s x = false) ∨ ∀ x, R x = true → dot s x = false) :=
  @AbelianWalsh.missing_point_U k hk Q R q0 r0 dj cov hQ hR

theorem quad_det {R : Type} [CRing R] (a b c : R) :
    det3 a b 0 a 0 c 0 b c = -((1 + 1) * (a * (b * c))) :=
  @AbelianWalsh.quad_det R _ a b c

theorem quad_obstruction {R E : Type} [CRing R] [CMod R E] (d : OddDomain R) (v1 v2 v3 v4 : E) (li : Indep3 R v1 v2 v3) (a b c : R)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h4 : v4 = comb a b c v1 v2 v3)
    (p q r : E) (p0 : p ≠ 0) (q0 : q ≠ 0) (r0 : r ≠ 0) (plane : Coplanar R p q r)
    (p1 : ∃ s t : R, p = sm s v1 + sm t v2) (p2 : ∃ s t : R, p = sm s v3 + sm t v4)
    (q1 : ∃ s t : R, q = sm s v1 + sm t v3) (q2 : ∃ s t : R, q = sm s v2 + sm t v4)
    (r1 : ∃ s t : R, r = sm s v2 + sm t v3) (r2 : ∃ s t : R, r = sm s v1 + sm t v4) :
    False :=
  @AbelianWalsh.quad_obstruction R E _ _ d v1 v2 v3 v4 li a b c ha hb hc h4 p q r p0 q0 r0 plane p1 p2 q1 q2 r1 r2

theorem quad_obstruction_span {R E : Type} [CRing R] [CMod R E] [DecidableEq R] (d : OddDomain R) (v1 v2 v3 v4 : E)
    (li : Indep3 R v1 v2 v3) (a b c : R) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h4 : v4 = comb a b c v1 v2 v3) (u w p q r : E) (p0 : p ≠ 0) (q0 : q ≠ 0) (r0 : r ≠ 0)
    (pL : ∃ s t : R, p = sm s u + sm t w) (qL : ∃ s t : R, q = sm s u + sm t w)
    (rL : ∃ s t : R, r = sm s u + sm t w)
    (p1 : ∃ s t : R, p = sm s v1 + sm t v2) (p2 : ∃ s t : R, p = sm s v3 + sm t v4)
    (q1 : ∃ s t : R, q = sm s v1 + sm t v3) (q2 : ∃ s t : R, q = sm s v2 + sm t v4)
    (r1 : ∃ s t : R, r = sm s v2 + sm t v3) (r2 : ∃ s t : R, r = sm s v1 + sm t v4) :
    False :=
  @AbelianWalsh.quad_obstruction_span R E _ _ _ d v1 v2 v3 v4 li a b c ha hb hc h4 u w p q r p0 q0 r0 pL qL rL p1 p2 q1 q2 r1 r2

theorem int_oddDomain :
    OddDomain Int :=
  @AbelianWalsh.int_oddDomain

theorem quad_needs_domain :
    (1 : Fin 6) + 1 ≠ 0 ∧ (3 : Fin 6) ≠ 0 ∧
    (3 : Fin 6) * 1 = 3 * 1 + 3 * 0 ∧ (3 : Fin 6) * 1 = 3 * 0 + 3 * 1 ∧
    (3 : Fin 6) * 0 = 3 * 1 + 3 * 1 :=
  @AbelianWalsh.quad_needs_domain

theorem cyc4 {k : Nat} {E : Type} [EA E] (c : V k → E) (g : V k → E → E)
    (gadd : ∀ w x y, g w (x + y) = g w x + g w y) (hg : ∀ w x, g w (c x) = c (x + w))
    (e f : E) (ge : ∀ w, g w e = e) (big : 2 < 2 ^ k)
    (fact2 : ∀ l : E → Bool, Additive l → ∀ i j : V k, i ≠ j → l e = false → l f = false →
    ¬ ∀ x, l (c x) = true ↔ (x = i ∨ x = j))
    (ser : ∃ (l : E → Bool) (i j : V k), Additive l ∧ i ≠ j ∧ l e = false ∧
    ∀ x, l (c x) = true ↔ (x = i ∨ x = j))
    (par : ∃ u v : V k, u ≠ v ∧ c u + c v = e) :
    ∃ X : Subset k, card X = 4 ∧ esum X c = 0 ∧
    ∃ l : E → Bool, Additive l ∧ l e = false ∧ l f = false ∧ ∀ x, l (c x) = X x :=
  @AbelianWalsh.cyc4 k E _ c g gadd hg e f ge big fact2 ser par

open AbelianWalsh.FinAb in
theorem FinAb.two_sep {G : Type} [FinAbGroup G] {l : (G → Bool) → Nat} (h : Conn l)
    (conn : ∀ X : G → Bool, 1 ≤ size X → 1 ≤ size (cpl X) → 1 ≤ l X)
    (X0 : G → Bool) (h0 : l X0 = 1) (c0 : 2 ≤ size X0) (d0 : 2 ≤ size (cpl X0)) :
    ∃ W : G → Bool, IsSubgroup W ∧ l W = 1 ∧ 4 ≤ size W ∧ 4 ≤ size (cpl W) :=
  @AbelianWalsh.FinAb.two_sep G _ l h conn X0 h0 c0 d0

open AbelianWalsh.FinAb in
theorem FinAb.three_sep {G : Type} [FinAbGroup G] {l : (G → Bool) → Nat} (h : Conn l)
    (conn : ∀ X : G → Bool, 2 ≤ size X → 2 ≤ size (cpl X) → 2 ≤ l X)
    (noquad : ∀ X : G → Bool, size X = 4 → l X ≠ 2)
    (X0 : G → Bool) (h0 : l X0 = 2) (c0 : 4 ≤ size X0) (d0 : 4 ≤ size (cpl X0)) :
    ∃ W : G → Bool, IsSubgroup W ∧ l W = 2 ∧ 5 ≤ size W ∧ 5 ≤ size (cpl W) :=
  @AbelianWalsh.FinAb.three_sep G _ l h conn noquad X0 h0 c0 d0

open AbelianWalsh.FinAb in
theorem FinAb.three_sep_two {G : Type} [FinAbGroup G] {l : (G → Bool) → Nat} (two : TwoGroup G) (h : Conn l)
    (conn : ∀ X : G → Bool, 2 ≤ size X → 2 ≤ size (cpl X) → 2 ≤ l X)
    (noquad : ∀ X : G → Bool, size X = 4 → l X ≠ 2)
    (X0 : G → Bool) (h0 : l X0 = 2) (c0 : 4 ≤ size X0) (d0 : 4 ≤ size (cpl X0)) :
    ∃ W : G → Bool, IsSubgroup W ∧ l W = 2 ∧ 8 ≤ size W ∧ 8 ≤ size (cpl W) :=
  @AbelianWalsh.FinAb.three_sep_two G _ l two h conn noquad X0 h0 c0 d0

open AbelianWalsh.FinAb in
theorem FinAb.subgroup_size_pow {G : Type} [FinAbGroup G] (two : TwoGroup G) (W : G → Bool) (hW : IsSubgroup W) :
    ∃ m, size W = 2 ^ m :=
  @AbelianWalsh.FinAb.subgroup_size_pow G _ two W hW

theorem twoGroup_V (k : Nat) :
    FinAb.TwoGroup (V k) :=
  @AbelianWalsh.twoGroup_V k

theorem marker_orthogonal {m : Nat} {Q R : Subset m} (dj : ∀ x, Q x = true → R x = false)
    {s t : V m} (hs : s = 0 ∨ Q s = true) (ht : t = 0 ∨ R t = true) :
    pairing (row 1 s) (row (-((2 ^ m : Nat) : Int)) t) = 0 :=
  @AbelianWalsh.marker_orthogonal m Q R dj s t hs ht

theorem marker_pair {m : Nat} (hm : 1 ≤ m) (Q R : Subset m) (q0 : Q 0 = false) (r0 : R 0 = false)
    (dj : ∀ x, Q x = true → R x = false) (cov : ∀ x, x ≠ 0 → Q x = true ∨ R x = true)
    (hQ : U m Q) (hR : U m R) :
    Repeated Q 1 ∨ Repeated R (-((2 ^ m : Nat) : Int)) :=
  @AbelianWalsh.marker_pair m hm Q R q0 r0 dj cov hQ hR

theorem normalize {K E G : Type} [Fld K] [CMod K E] [Add G] [Zero G] [DecidableEq G]
    (gadd_zero : ∀ a : G, a + 0 = a) (gadd_assoc : ∀ a b c : G, a + b + c = a + (b + c))
    (elems : List G) (complete : ∀ a : G, a ∈ elems) (v : G → E) (e : E) (he : e ≠ 0)
    (existsLift : ∀ a, ∃ T : LinEquiv K E, Lifts K v a T ∧ ∃ c : K, c ≠ 0 ∧ T.to e = sm c e)
    (rigid : ∀ T : LinEquiv K E, Lifts K v 0 T → T.to e = e → ∃ c : K, ∀ w, T.to w = sm c w) :
    ∃ T : G → LinEquiv K E, (∀ a, Lifts K v a (T a) ∧ (T a).to e = e) ∧
    (∀ a b w, (T (a + b)).to w = (T b).to ((T a).to w)) ∧ (∀ w, (T 0).to w = w) :=
  @AbelianWalsh.normalize K E G _ _ _ _ _ gadd_zero gadd_assoc elems complete v e he existsLift rigid

theorem realize {E : Type} [EA E] [DecidableEq E] {n : Nat} (v : Fin n → E) {f g : E} (hf : ∃ C, sig v C = f) (big : 3 ≤ n) (conn : CutBound v f g) :
    ∃ S, sig v S = f + g ∧ ∀ H, Sub H S → sig v H ≠ f :=
  @AbelianWalsh.realize E _ _ n v f g hf big conn

theorem projection {E : Type} [EA E] [DecidableEq E] {n : Nat} (v : Fin n → E) {f g : E} (hne : f ≠ g) (hf : ∃ C, sig v C = f) (big : 3 ≤ n)
    (conn : CutBound v f g) :
    ∃ (Y : V n) (b : Fin n), Skew v f g Y ∧ (∀ Z, Sub Y Z → Skew v f g Z → Z = Y) ∧
    bit Y b = false ∧ ∃ J, Sub J Y ∧ v b + sig v J = f + g :=
  @AbelianWalsh.projection E _ _ n v f g hne hf big conn

theorem col_independent :
    ∀ x y : Fin 4, x ≠ y → det2 (col x) (col y) ≠ (0, 0) :=
  @AbelianWalsh.col_independent

theorem det_norms :
    gnorm (det2 (col 0) (col 1)) = 2 ∧ gnorm (det2 (col 0) (col 2)) = 4 :=
  @AbelianWalsh.det_norms

theorem no_four_in_plane (a b c d : V 2) (a0 : a ≠ 0) (b0 : b ≠ 0) (c0 : c ≠ 0) (d0 : d ≠ 0)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    False :=
  @AbelianWalsh.no_four_in_plane a b c d a0 b0 c0 d0 ab ac ad bc bd cd

theorem no_binary_U24 {n : Nat} (a b c d : V n) (c0 : c ≠ 0) (d0 : d ≠ 0) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) (sc : c = 0 ∨ c = a ∨ c = b ∨ c = a + b)
    (sd : d = 0 ∨ d = a ∨ d = b ∨ d = a + b) :
    False :=
  @AbelianWalsh.no_binary_U24 n a b c d c0 d0 ac ad bc bd cd sc sd

theorem transversal_excluded (j : Nat) (hj : 2 ≤ j) (S : Nat → Bool) (t : Transversal j S) :
    Excluded j S :=
  @AbelianWalsh.transversal_excluded j hj S t

theorem lift_decomp (m : Nat) (S : Nat → Bool) :
    (∀ y, cboth (m + 1) S y = true → cproj (m + 1) S y = true) ∧
    ∀ x, x < 2 ^ (m + 1) →
    S x = lift m (cboth (m + 1) S) (cproj (m + 1) S) (fun y => S (y + 2 ^ m)) x :=
  @AbelianWalsh.lift_decomp m S

theorem proj_lift (m : Nat) (B P c : Nat → Bool) (nest : ∀ y, y < 2 ^ m → B y = true → P y = true)
    (y : Nat) (hy : y < 2 ^ m) :
    cproj (m + 1) (lift m B P c) y = P y ∧ cboth (m + 1) (lift m B P c) y = B y :=
  @AbelianWalsh.proj_lift m B P c nest y hy

theorem lift_choice_unique (m : Nat) (B P c c' : Nat → Bool)
    (h : ∀ x, x < 2 ^ (m + 1) → lift m B P c x = lift m B P c' x) (y : Nat) (hy : y < 2 ^ m)
    (hP : P y = true) (hB : B y = false) :
    c y = c' y :=
  @AbelianWalsh.lift_choice_unique m B P c c' h y hy hP hB

theorem excluded_iff (m : Nat) (S : Nat → Bool) :
    Excluded (m + 1) S ↔
    fam (m + 1) S = false ∧ fam m (cproj (m + 1) S) = true ∧ fam m (cboth (m + 1) S) = true :=
  @AbelianWalsh.excluded_iff m S

theorem excluded_lift (m : Nat) (B P c : Nat → Bool)
    (nest : ∀ y, y < 2 ^ m → B y = true → P y = true) :
    Excluded (m + 1) (lift m B P c) ↔
    fam (m + 1) (lift m B P c) = false ∧ fam m P = true ∧ fam m B = true :=
  @AbelianWalsh.excluded_lift m B P c nest

theorem counts :
    (List.range 16).countP (fun s => fam 2 s.testBit) = 12 ∧
    (List.range 16).countP (fun s => decide (Excluded 2 s.testBit)) = 4 ∧
    (List.range 256).countP (fun s => fam 3 s.testBit) = 44 ∧
    (List.range 256).countP (fun s => decide (Excluded 3 s.testBit)) = 144 :=
  @AbelianWalsh.counts

end AbelianWalsh.Signatures

/-! ## Concrete instances -/

namespace AbelianWalsh.Locks

/-- Addition of vectors is coordinatewise exclusive or. -/
theorem add_eq (k : Nat) (a b : Bool) (x y : V k) :
    (cons a x + cons b y : V (k + 1)) = cons (a ^^ b) (x + y) := rfl
theorem zero_eq (k : Nat) : (0 : V (k + 1)) = cons false 0 := rfl

/-- The integers carry their own operations. -/
theorem int_add (a b : Int) : (instCRingInt.toAdd.add a b : Int) = Int.add a b := rfl
theorem int_mul (a b : Int) : (instCRingInt.toMul.mul a b : Int) = Int.mul a b := rfl
theorem int_neg (a : Int) : (instCRingInt.toNeg.neg a : Int) = Int.neg a := rfl
theorem int_zero : (instCRingInt.toZero.zero : Int) = 0 := rfl
theorem int_one : (instCRingInt.toOne.one : Int) = 1 := rfl

/-- The three-element field carries the operations of `Fin 3`. -/
theorem fin3_add (a b : Fin 3) : (instFldFinOfNatNat.toCRing.toAdd.add a b : Fin 3) = a + b := rfl
theorem fin3_mul (a b : Fin 3) : (instFldFinOfNatNat.toCRing.toMul.mul a b : Fin 3) = a * b := rfl
theorem fin3_neg (a : Fin 3) : (instFldFinOfNatNat.toCRing.toNeg.neg a : Fin 3) = -a := rfl
theorem fin3_zero : (instFldFinOfNatNat.toCRing.toZero.zero : Fin 3) = 0 := rfl
theorem fin3_one : (instFldFinOfNatNat.toCRing.toOne.one : Fin 3) = 1 := rfl

/-- `F_2^k` as an elementary abelian group and as a finite group uses the addition of vectors. -/
theorem ea_add (k : Nat) (x y : V k) : ((instEAV k).toAdd.add x y : V k) = x + y := rfl
theorem ea_zero (k : Nat) : ((instEAV k).toZero.zero : V k) = 0 := rfl
theorem group_add (k : Nat) (x y : V k) : ((instFinAbGroupV k).toAdd.add x y : V k) = x + y := rfl
theorem group_zero (k : Nat) : ((instFinAbGroupV k).toZero.zero : V k) = 0 := rfl
theorem group_neg (k : Nat) (x : V k) : ((instFinAbGroupV k).toNeg.neg x : V k) = x := rfl
theorem group_elems (k : Nat) : (instFinAbGroupV k).elems = allVectors k := rfl

/-- The sporadic sets have the stated numbers of points. -/
theorem six_card : card six = 6 := rfl
theorem ten_card : card (comp six) = 10 := rfl
theorem eight_card : card eight = 8 := rfl
theorem fifteen_card : card fifteen = 15 := rfl
theorem seventeen_card : card (comp fifteen) = 17 := rfl

end AbelianWalsh.Locks

namespace AbelianWalsh.Audit

open Lean Meta Elab Command

/-! ## Structural comparison -/

/-- Pairs of constants met at the same position: library side first, reference side second. -/
abbrev Pairs := Array (Name × Name)

/-- Binder names must agree.  Names invented by the elaborator carry a module stamp, which is dropped.
Only generated case splits are compared with `names := false`, because the compiler shares one case split
between definitions that name their variables differently. -/
def eqBinder (names : Bool) (m n : Name) : Bool := !names || m.eraseMacroScopes == n.eraseMacroScopes

/-- Strict structural equality of two expressions.  Nothing is unfolded or reduced.  Constants are
collected in pairs, and every pair is checked by the caller. -/
def eqExprStrict (names : Bool) : Expr → Expr → Pairs → Option Pairs
  | .bvar i, .bvar j, ps => if i == j then some ps else none
  | .sort u, .sort v, ps => if u == v then some ps else none
  | .lit a, .lit b, ps => if a == b then some ps else none
  | .const c us, .const d vs, ps => if us == vs then some (ps.push (c, d)) else none
  | .app f a, .app g b, ps => (eqExprStrict names f g ps).bind (eqExprStrict names a b)
  | .lam m s a i, .lam n t b j, ps =>
    if eqBinder names m n && i == j then
      (eqExprStrict names s t ps).bind (eqExprStrict names a b)
    else none
  | .forallE m s a i, .forallE n t b j, ps =>
    if eqBinder names m n && i == j then
      (eqExprStrict names s t ps).bind (eqExprStrict names a b)
    else none
  | .letE m s v a i, .letE n t w b j, ps =>
    if eqBinder names m n && i == j then
      ((eqExprStrict names s t ps).bind (eqExprStrict names v w)).bind (eqExprStrict names a b)
    else none
  | .proj S i a, .proj T j b, ps => if i == j then eqExprStrict names a b (ps.push (S, T)) else none
  | .mdata _ a, .mdata _ b, ps => eqExprStrict names a b ps
  | _, _, _ => none

/-- Pair up two lists of names of equal length. -/
def zipNames (l m : List Name) : Option Pairs :=
  if l.length == m.length then some (l.zip m).toArray else none

/-- Compare two declarations: kind, universe parameters, type, and everything the kind carries.  Two
proofs are compared by statement only. -/
def eqDecl (names : Bool) (a b : ConstantInfo) : Option Pairs := do
  guard (a.levelParams == b.levelParams)
  let ps ← eqExprStrict names a.type b.type #[]
  match a, b with
  | .thmInfo _, .thmInfo _ => some ps
  | .defnInfo d, .defnInfo e =>
    guard (d.safety == e.safety && d.hints == e.hints)
    eqExprStrict names d.value e.value ps
  | .inductInfo d, .inductInfo e =>
    guard (d.numParams == e.numParams && d.numIndices == e.numIndices && d.numNested == e.numNested)
    guard (d.isRec == e.isRec && d.isReflexive == e.isReflexive && d.isUnsafe == e.isUnsafe)
    return ps ++ (← zipNames d.all e.all) ++ (← zipNames d.ctors e.ctors)
  | .ctorInfo d, .ctorInfo e =>
    guard (d.cidx == e.cidx && d.numParams == e.numParams && d.numFields == e.numFields)
    guard (d.isUnsafe == e.isUnsafe)
    return ps.push (d.induct, e.induct)
  | .recInfo d, .recInfo e =>
    guard (d.numParams == e.numParams && d.numIndices == e.numIndices)
    guard (d.numMotives == e.numMotives && d.numMinors == e.numMinors && d.k == e.k)
    guard (d.isUnsafe == e.isUnsafe && d.rules.length == e.rules.length)
    let mut qs := ps ++ (← zipNames d.all e.all)
    for (r, s) in d.rules.zip e.rules do
      guard (r.nfields == s.nfields)
      qs ← eqExprStrict names r.rhs s.rhs (qs.push (r.ctor, s.ctor))
    return qs
  | _, _ => none

/-- Name of the reference copy of a library constant. -/
def refName (c : Name) : Name := c.replacePrefix `AbelianWalsh `AbelianWalsh.Reference

/-- Name of the library constant behind a reference copy. -/
def libName (d : Name) : Name := d.replacePrefix `AbelianWalsh.Reference `AbelianWalsh

/-! ## Pinned inventory -/

/-- Headline theorems with their exact axioms. -/
def headlines : List (Name × List Name) :=
  [`safe_iff_U, `excluded_minor_iff_U, `safe_iff_noForbiddenMinor, `lemmaA_projection_closure,
   `u_implies_safe, `u_safe_both, `not_safe_Ok_and_det_ratio, `det_ratio_six, `not_safe_sporadics,
   `Forbidden.not_safe, `Forbidden.compl, `large_dim, `missing_point_U, `cyc4, `FinAb.two_sep,
   `FinAb.three_sep, `FinAb.three_sep_two, `FinAb.subgroup_size_pow, `twoGroup_V, `marker_orthogonal,
   `marker_pair, `realize, `projection, `transversal_excluded, `lift_decomp, `proj_lift,
   `lift_choice_unique, `excluded_lift].map (·, [`propext, `Quot.sound]) ++
  [`quad_det, `quad_obstruction, `quad_obstruction_span, `col_independent, `no_binary_U24].map (·, []) ++
  [`int_oddDomain, `quad_needs_domain, `normalize, `det_norms, `no_four_in_plane, `counts].map (·, [`propext]) ++
  [`excluded_iff].map (·, [`Quot.sound])

/-- Modules of the package with their direct imports, in order.  `Init` comes on top of these. -/
def packageModules : List (Name × List Name) :=
  [(`AbelianWalsh.Vec, []),
   (`AbelianWalsh.Defs, [`AbelianWalsh.Vec]),
   (`AbelianWalsh.Linear, [`AbelianWalsh.Defs]),
   (`AbelianWalsh.Walsh, [`AbelianWalsh.Linear]),
   (`AbelianWalsh.Transport, []),
   (`AbelianWalsh.Index, [`AbelianWalsh.Walsh, `AbelianWalsh.Transport]),
   (`AbelianWalsh.Wedge, [`AbelianWalsh.Index]),
   (`AbelianWalsh.SafeRules, [`AbelianWalsh.Wedge]),
   (`AbelianWalsh.Unsafe, [`AbelianWalsh.SafeRules]),
   (`AbelianWalsh.Det, [`AbelianWalsh.Index]),
   (`AbelianWalsh.DetRatio, [`AbelianWalsh.Det]),
   (`AbelianWalsh.Flats, [`AbelianWalsh.Linear]),
   (`AbelianWalsh.Shape, [`AbelianWalsh.Flats]),
   (`AbelianWalsh.InVSet, [`AbelianWalsh.Shape]),
   (`AbelianWalsh.Quarter, [`AbelianWalsh.InVSet]),
   (`AbelianWalsh.Cross, [`AbelianWalsh.Quarter]),
   (`AbelianWalsh.Trio, [`AbelianWalsh.Cross]),
   (`AbelianWalsh.Skew, [`AbelianWalsh.Trio]),
   (`AbelianWalsh.Flat, [`AbelianWalsh.Skew]),
   (`AbelianWalsh.Large, [`AbelianWalsh.Flat]),
   (`AbelianWalsh.Transfer, [`AbelianWalsh.Large, `AbelianWalsh.Unsafe]),
   (`AbelianWalsh.Orbit, [`AbelianWalsh.Transfer]),
   (`AbelianWalsh.Data1, [`AbelianWalsh.Orbit]),
   (`AbelianWalsh.Data2, [`AbelianWalsh.Orbit]),
   (`AbelianWalsh.Data3, [`AbelianWalsh.Orbit]),
   (`AbelianWalsh.Data4, [`AbelianWalsh.Orbit]),
   (`AbelianWalsh.Data5, [`AbelianWalsh.Orbit]),
   (`AbelianWalsh.Small, [`AbelianWalsh.Data1, `AbelianWalsh.Data2, `AbelianWalsh.Data3, `AbelianWalsh.Data4, `AbelianWalsh.Data5]),
   (`AbelianWalsh.Main, [`AbelianWalsh.Small, `AbelianWalsh.DetRatio]),
   (`AbelianWalsh.Missing, [`AbelianWalsh.Linear]),
   (`AbelianWalsh.Quad, []),
   (`AbelianWalsh.Pairs, [`AbelianWalsh.Missing]),
   (`AbelianWalsh.Blocks, [`AbelianWalsh.Vec]),
   (`AbelianWalsh.Marker, [`AbelianWalsh.Quad, `AbelianWalsh.Missing]),
   (`AbelianWalsh.Guts, [`AbelianWalsh.Pairs]),
   (`AbelianWalsh.Cyclic, [`AbelianWalsh.Vec]),
   (`AbelianWalsh.Check, [`AbelianWalsh.Main, `AbelianWalsh.Missing, `AbelianWalsh.Quad, `AbelianWalsh.Pairs,
     `AbelianWalsh.Blocks, `AbelianWalsh.Marker, `AbelianWalsh.Guts, `AbelianWalsh.Cyclic]),
   (`AbelianWalsh, [`AbelianWalsh.Vec, `AbelianWalsh.Defs, `AbelianWalsh.Linear, `AbelianWalsh.Walsh,
     `AbelianWalsh.Transport, `AbelianWalsh.Index, `AbelianWalsh.Wedge, `AbelianWalsh.SafeRules,
     `AbelianWalsh.Unsafe, `AbelianWalsh.Det, `AbelianWalsh.DetRatio, `AbelianWalsh.Flats,
     `AbelianWalsh.Shape, `AbelianWalsh.InVSet, `AbelianWalsh.Quarter, `AbelianWalsh.Cross,
     `AbelianWalsh.Trio, `AbelianWalsh.Skew, `AbelianWalsh.Flat, `AbelianWalsh.Large,
     `AbelianWalsh.Transfer, `AbelianWalsh.Orbit, `AbelianWalsh.Data1, `AbelianWalsh.Data2,
     `AbelianWalsh.Data3, `AbelianWalsh.Data4, `AbelianWalsh.Data5, `AbelianWalsh.Small,
     `AbelianWalsh.Main, `AbelianWalsh.Missing, `AbelianWalsh.Quad, `AbelianWalsh.Pairs,
     `AbelianWalsh.Blocks, `AbelianWalsh.Marker, `AbelianWalsh.Guts, `AbelianWalsh.Cyclic,
     `AbelianWalsh.Check])]

/-- Structures of the package with their fields, in order. -/
def structures : List (Name × List Name) :=
  [(`Axes, [`sa, `sb, `la, `lb, `span]),
   (`CMod, [`toAdd, `toZero, `toNeg, `smul, `add_assoc, `add_comm, `zero_add, `add_neg, `smul_add, `add_smul, `mul_smul, `one_smul]),
   (`CRing, [`toAdd, `toMul, `toNeg, `toZero, `toOne, `add_assoc, `add_comm, `zero_add, `add_neg, `mul_assoc, `mul_comm, `one_mul, `left_distrib]),
   (`Cert, [`null, `supp, `comb]),
   (`Closed, [`one, `two]),
   (`Complementary, [`left, `right, `span, `disj]),
   (`Core, [`hk, `inter, `inter', `hyp, `period]),
   (`Core2, [`core, `two]),
   (`EA, [`toAdd, `toZero, `add_assoc, `add_comm, `zero_add, `add_self]),
   (`FinAb.Conn, [`sub, `compl, `inv, `small]),
   (`FinAb.IsSubgroup, [`zero, `add, `neg]),
   (`FinAbGroup, [`toAdd, `toZero, `toNeg, `add_assoc, `add_comm, `zero_add, `add_neg, `decEq, `elems, `nodup, `complete]),
   (`Fld, [`toCRing, `inv, `mul_inv, `one_ne_zero, `decEq]),
   (`Full, [`vp, `sub, `pair]),
   (`Good, [`shape, `shape', `hyp, `period]),
   (`Grid, [`core, `nS, `nT, `hl, `hv, `ax, `cA, `cB, `ha0, `haA, `haB, `pa, `max]),
   (`IsBar, [`ax, `cA, `cB, `hu, `hq, `hj, `eX, `eQ, `h0, `pY, `mul]),
   (`IsSub, [`zero, `add]),
   (`Level, [`count, `reps, `rows]),
   (`LinEquiv, [`to, `inv, `map_add, `map_smul, `inv_to, `to_inv]),
   (`LinIso, [`to, `inv, `map_add, `inv_to, `to_inv]),
   (`OddDomain, [`two_ne_zero, `no_zero_div]),
   (`Pull, [`add, `sec, `card]),
   (`Quarter, [`core, `sJ, `cJ, `full, `ha, `hb, `hc, `sum]),
   (`Split, [`addP, `addQ, `sum, `idem, `memA, `memB, `fixA, `fixB]),
   (`Trio, [`toQuarter, `na, `nb, `nc]),
   (`VP, [`sa, `sb, `ca, `cb, `span])]

/-- Inductive types of the package with their constructors, in order. -/
def inductives : List (Name × List Name) :=
  [(`Axes, [`mk]), (`CMod, [`mk]), (`CRing, [`mk]), (`Cert, [`mk]),
   (`Closed, [`mk]), (`Complementary, [`mk]), (`Core, [`mk]),
   (`Core2, [`mk]), (`EA, [`mk]), (`FinAb.Conn, [`mk]),
   (`FinAb.IsSubgroup, [`mk]), (`FinAbGroup, [`mk]), (`Fld, [`mk]),
   (`Forbidden, [`exchange, `six, `ten, `eight, `fifteen, `seventeen, `affine]),
   (`Full, [`mk]), (`Good, [`mk]), (`Grid, [`mk]),
   (`InBad, [`here, `proj]), (`InU, [`lift, `wedge]), (`IsBar, [`mk]),
   (`IsSub, [`mk]), (`Level, [`mk]), (`LinEquiv, [`mk]),
   (`LinIso, [`mk]), (`Minor, [`refl, `comp, `proj]),
   (`OddDomain, [`mk]), (`Pull, [`mk]), (`Quarter, [`mk]),
   (`Shape, [`flat, `pos, `neg]), (`Split, [`mk]), (`Trio, [`mk]),
   (`U, [`empty, `affine, `compl, `ghost, `cone, `wedge]),
   (`VP, [`mk])]

/-- Every constant of the package: module, kind, names.  `x` stands for `AbelianWalsh.x`, `~x` for the
private name `AbelianWalsh.x` of that module, and `/x` for `x` itself.  One line per module and kind. -/
def inventory : List (Name × String × String) :=
  [(`AbelianWalsh.Vec, "def", "Subset V V._f V._sunfold V._unsafe_rec V.match_1 allV allV._f allV._sunfold allV._unsafe_rec allV.match_1 card card._f card._sunfold card._unsafe_rec card.match_1 cons decEqV decEqV._f decEqV._sunfold decEqV._unsafe_rec decExists decExists.match_1 decForall exists_of_not_forall.match_1_1 find find._f find._sunfold find._unsafe_rec forall_cons.match_1_1 head instAddV instZeroV nsum nsum._f nsum._sunfold nsum._unsafe_rec nsum.match_1 tail vadd vadd._f vadd._sunfold vadd._unsafe_rec vadd.match_1 vzero vzero._f vzero._sunfold vzero._unsafe_rec ~allV.match_1.splitter"),
   (`AbelianWalsh.Vec, "thm", "add_assoc add_cancel add_comm add_eq_zero add_left_comm add_left_eq_self add_mk add_ne_zero add_right_cancel' add_self add_zero allV.eq_def allV_iff card.eq_1 card.eq_2 card_compl card_congr card_empty card_eq_nsum card_le card_le._proof_1_1 card_lt card_lt._proof_1_1 card_mono card_pos card_split card_succ card_translate card_union_disj card_union_inter card_union_inter._proof_1_1 card_univ card_univ._proof_1_1 cons_head_tail decEqV._proof_1 decEqV._proof_2 decEqV._proof_3 decExists._proof_1 decForall._proof_1 decForall._proof_2 exists_mem_not exists_mem_not._proof_1_1 exists_not_mem exists_of_not_forall find.eq_def find_spec forall_cons head_cons nsum.eq_1 nsum.eq_2 nsum_add nsum_add._proof_1_3 nsum_card_swap nsum_congr nsum_const nsum_const._proof_1_3 nsum_ite nsum_le nsum_mul nsum_swap tail_cons zero_add zero_mk ~allV.match_1.eq_1 ~allV.match_1.eq_2"),
   (`AbelianWalsh.Defs, "def", "Complementary.casesOn Complementary.mk._flat_ctor Complementary.recOn Forbidden.below.casesOn Forbidden.casesOn Forbidden.recOn InBox IsNull IsSub.casesOn IsSub.mk._flat_ctor IsSub.recOn LinIso._sizeOf_1 LinIso._sizeOf_inst LinIso.casesOn LinIso.ctorIdx LinIso.inv LinIso.mk._flat_ctor LinIso.mk.noConfusion LinIso.noConfusion LinIso.noConfusionType LinIso.recOn LinIso.to Minor.below.casesOn Minor.casesOn Minor.recOn NoForbiddenMinor Safe U.below.casesOn U.casesOn U.recOn chi comp cone dot dot._f dot._sunfold dot._unsafe_rec dot.match_1 eight exchange fifteen ghost isum isum._f isum._sunfold isum._unsafe_rec isum.match_1 ofList proj sec sec._f sec._sunfold sec._unsafe_rec sec.match_1 six toNat toNat._f toNat._sunfold toNat._unsafe_rec toNat.match_1 union walsh"),
   (`AbelianWalsh.Defs, "ind", "Complementary Forbidden Forbidden.below IsSub LinIso Minor Minor.below U U.below"),
   (`AbelianWalsh.Defs, "ctor", "Complementary.mk Forbidden.affine Forbidden.below.affine Forbidden.below.eight Forbidden.below.exchange Forbidden.below.fifteen Forbidden.below.seventeen Forbidden.below.six Forbidden.below.ten Forbidden.eight Forbidden.exchange Forbidden.fifteen Forbidden.seventeen Forbidden.six Forbidden.ten IsSub.mk LinIso.mk Minor.below.comp Minor.below.proj Minor.below.refl Minor.comp Minor.proj Minor.refl U.affine U.below.affine U.below.compl U.below.cone U.below.empty U.below.ghost U.below.wedge U.compl U.cone U.empty U.ghost U.wedge"),
   (`AbelianWalsh.Defs, "rec", "Complementary.rec Forbidden.below.rec Forbidden.rec IsSub.rec LinIso.rec Minor.below.rec Minor.rec U.below.rec U.rec"),
   (`AbelianWalsh.Defs, "thm", "Complementary.disj Complementary.left Complementary.right Complementary.span Forbidden.brecOn IsSub.add IsSub.zero LinIso.inv_to LinIso.map_add LinIso.mk.inj LinIso.mk.injEq LinIso.mk.sizeOf_spec LinIso.to_inv Minor.brecOn U.brecOn"),
   (`AbelianWalsh.Linear, "def", "Lin LinIso.refl LinIso.symm LinIso.trans drop drop._f drop._sunfold drop._unsafe_rec frame piv piv._f piv._sunfold piv._unsafe_rec piv.match_1 quo smul ~piv.match_1.splitter ~sec.match_1.splitter"),
   (`AbelianWalsh.Linear, "thm", "Lin.exists_dot Lin.xor Lin.zero LinIso.inv_add LinIso.map_zero LinIso.refl._proof_1 LinIso.refl._proof_2 LinIso.trans._proof_1 LinIso.trans._proof_2 LinIso.trans._proof_3 dot_add_left dot_add_right dot_comm dot_zero_left drop.eq_def drop_sec exists_dot_true frame._proof_1 frame._proof_2 frame._proof_3 frame_false frame_true lin_dot piv.eq_def piv_add piv_sec piv_self proj_quo quo.eq_1 quo_add quo_sec quo_self sec.eq_def sec_add sec_drop sec_injective sec_quo smul.eq_1 smul_xor ~piv.match_1.eq_1 ~piv.match_1.eq_2 ~sec.match_1.eq_1 ~sec.match_1.eq_2"),
   (`AbelianWalsh.Walsh, "def", "adj"),
   (`AbelianWalsh.Walsh, "thm", "InBox.zero InBox.zero._proof_1_1 InBox.zero._proof_1_2 Safe.affine Safe.full Safe.proj adj_add adj_adj_inv adj_inv_adj adj_spec box_sign box_sign._proof_1_1 box_sign._proof_1_2 box_zero box_zero._proof_1_1 box_zero._proof_1_2 box_zero._proof_1_3 chi_add_left chi_add_right chi_adj chi_cases chi_comm chi_cons chi_false_left chi_false_right chi_ff chi_ft chi_mul_cancel chi_mul_cancel._proof_1_1 chi_mul_cancel._proof_1_2 chi_tf chi_tt chi_zero_left chi_zero_right dot_ext eq_zero_of_walsh isum_add isum_add._proof_1_1 isum_bij isum_chi isum_chi._proof_1_1 isum_chi_mul isum_congr isum_eq_zero isum_mul_left isum_mul_right isum_one isum_one._proof_1_1 isum_single isum_sub isum_sub._proof_1_1 isum_succ isum_swap isum_translate isum_zero safe_contract safe_contract._proof_1_1 safe_delete safe_iff_zero safe_iff_zero._proof_1_1 safe_iff_zero._proof_1_2 two_pow_int_ne walsh_add walsh_cons_false walsh_cons_true walsh_inversion walsh_sub"),
   (`AbelianWalsh.Transport, "def", "BoxAt ZeroSums cntN cntN._f cntN._sunfold cntN._unsafe_rec cntN.match_1 countNonInt findN findN._f findN._sunfold findN._unsafe_rec nonDiv sumN sumN._f sumN._sunfold sumN._unsafe_rec sumN.match_1 ~cntN.match_1.splitter"),
   (`AbelianWalsh.Transport, "thm", "boxAt_floor boxAt_floor._proof_1_1 boxAt_floor._proof_1_2 box_step box_step._proof_1_1 box_step._proof_1_2 box_step._proof_1_3 box_step._proof_1_4 cntN_congr cntN_congr._proof_1_1 cntN_congr._proof_1_2 cntN_eq_of_subset cntN_eq_of_subset._proof_1_1 cntN_eq_of_subset._proof_1_2 cntN_eq_of_subset._proof_1_3 cntN_eq_of_subset._proof_1_4 cntN_eq_of_subset._proof_1_5 cntN_eq_of_subset._proof_1_6 cntN_eq_of_subset._proof_1_7 cntN_eq_sumN cntN_eq_zero cntN_eq_zero._proof_1_1 cntN_eq_zero._proof_1_2 cntN_eq_zero._proof_1_3 cntN_erase cntN_erase._proof_1_1 cntN_erase._proof_1_2 cntN_erase._proof_1_3 cntN_false cntN_false._proof_1_1 cntN_false._proof_1_2 cntN_le cntN_le._proof_1_1 cntN_le_one cntN_le_one._proof_1_1 cntN_le_one._proof_1_2 cntN_le_one._proof_1_3 cntN_le_one._proof_1_4 cntN_le_one._proof_1_5 cntN_mono cntN_mono._proof_1_1 cntN_mono._proof_1_2 cntN_mono._proof_1_3 cntN_mono._proof_1_4 cntN_pos cntN_pos._proof_1_1 cntN_pos._proof_1_2 cntN_pos_of cntN_pos_of._proof_1_1 cntN_succ div_lt_of_lt div_lt_of_lt._proof_1_1 exists_cycle exists_cycle._proof_1_1 exists_cycle._proof_1_10 exists_cycle._proof_1_11 exists_cycle._proof_1_12 exists_cycle._proof_1_13 exists_cycle._proof_1_14 exists_cycle._proof_1_16 exists_cycle._proof_1_17 exists_cycle._proof_1_18 exists_cycle._proof_1_19 exists_cycle._proof_1_2 exists_cycle._proof_1_20 exists_cycle._proof_1_21 exists_cycle._proof_1_22 exists_cycle._proof_1_3 exists_cycle._proof_1_4 exists_cycle._proof_1_5 exists_cycle._proof_1_6 exists_cycle._proof_1_7 exists_cycle._proof_1_8 exists_cycle._proof_1_9 exists_cycle._simp_1_15 exists_other exists_other._simp_1_1 findN.eq_def findN_spec findN_spec._proof_1_1 findN_spec._proof_1_3 findN_spec._proof_1_4 first_repeat first_repeat._proof_1_1 first_repeat._proof_1_2 first_repeat._proof_1_3 first_repeat._proof_1_4 first_repeat._proof_1_5 first_repeat._proof_1_6 inj_le_cntN inj_le_cntN._proof_1_1 inj_le_cntN._proof_1_2 inj_le_cntN._proof_1_3 inj_le_cntN._proof_1_4 inj_le_cntN._proof_1_5 inj_le_cntN._proof_1_6 nonDiv.eq_1 nonDiv_false nonDiv_true push_cycle push_cycle._proof_1_1 push_cycle._proof_1_10 push_cycle._proof_1_2 push_cycle._proof_1_3 push_cycle._proof_1_4 push_cycle._proof_1_5 push_cycle._proof_1_6 push_cycle._proof_1_7 push_cycle._proof_1_8 push_cycle._proof_1_9 sumN.eq_1 sumN.eq_2 sumN_add sumN_add._proof_1_1 sumN_congr sumN_congr._proof_1_1 sumN_congr._proof_1_2 sumN_dvd sumN_dvd._proof_1_3 sumN_dvd._proof_1_4 sumN_even_odd sumN_even_odd._proof_1_1 sumN_mul_left sumN_single sumN_single._proof_1_1 sumN_single._proof_1_2 sumN_single._proof_1_3 sumN_single._proof_1_4 sumN_single._proof_1_5 sumN_single._proof_1_6 sumN_single._proof_1_7 sumN_split sumN_split._proof_1_3 sumN_sub sumN_sub._proof_1_1 sumN_succ sumN_swap sumN_zero sumN_zero._proof_1_1 sumN_zero._proof_1_2 telescope telescope._proof_1_3 transport_round transport_round._proof_1_1 transport_round._proof_1_2 transport_round._proof_1_4 transport_round._proof_1_5 transport_round._proof_1_6 transport_round._proof_1_7 transport_round._proof_1_8 transport_round._simp_1_3 ~cntN.match_1.eq_1 ~cntN.match_1.eq_2"),
   (`AbelianWalsh.Index, "def", "vec vec._f vec._sunfold vec._unsafe_rec vec.match_1"),
   (`AbelianWalsh.Index, "thm", "sumN_isum sumN_vec sumN_vec._proof_1_1 sumN_vec._proof_1_2 sumN_vec._proof_1_3 sumN_vec._proof_1_4 toNat_inj toNat_lt toNat_lt._proof_1_1 toNat_vec toNat_vec._proof_1_1 toNat_vec._proof_1_2 toNat_vec._proof_1_3 toNat_vec._proof_1_4 vec_toNat vec_toNat._proof_1_1 vec_toNat._proof_1_2 vec_toNat._proof_1_3"),
   (`AbelianWalsh.Wedge, "def", "Split.casesOn Split.mk._flat_ctor Split.recOn fib part roundTiesDown roundTiesUp"),
   (`AbelianWalsh.Wedge, "ind", "Split"),
   (`AbelianWalsh.Wedge, "ctor", "Split.mk"),
   (`AbelianWalsh.Wedge, "rec", "Split.rec"),
   (`AbelianWalsh.Wedge, "thm", "Split.PB Split.QA Split.addP Split.addQ Split.additive Split.additive._proof_1_1 Split.additive._proof_1_2 Split.additive._proof_1_3 Split.decomp Split.fixA Split.fixB Split.idem Split.memA Split.memB Split.p_p Split.p_q Split.qQ Split.q_eq Split.q_p Split.safe_compl Split.safe_compl._proof_1_1 Split.safe_compl._proof_1_2 Split.safe_union Split.safe_union._proof_1_1 Split.safe_union._proof_1_2 Split.sum exists_split fib_eq_zero part_add part_fix part_spec part_unique roundTiesDown_spec roundTiesDown_spec._proof_1_1 roundTiesDown_spec._proof_1_2 roundTiesDown_spec._proof_1_3 roundTiesDown_spec._proof_1_4 roundTiesUp_spec roundTiesUp_spec._proof_1_1 roundTiesUp_spec._proof_1_2 roundTiesUp_spec._proof_1_3 roundTiesUp_spec._proof_1_4 sum_cells sum_fib walsh_fib walsh_of_fib walsh_periodic walsh_periodic._proof_1_1"),
   (`AbelianWalsh.SafeRules, "def", "splitLo"),
   (`AbelianWalsh.SafeRules, "thm", "Minor.safe_both Safe.compGhost Safe.compGhost._proof_1_1 Safe.compGhost._proof_1_2 Safe.compGhost._proof_1_3 Safe.cone Safe.cone._proof_1_1 Safe.cone._proof_1_2 Safe.ghost Safe.ghost._proof_1_1 comp_comp safe_comp_point safe_comp_point._proof_1_1 safe_comp_point._proof_1_2 safe_comp_point._proof_1_3 safe_false splitLo_spec splitLo_spec._proof_1_1 splitLo_spec._proof_1_2 splitLo_spec._proof_1_3 splitLo_spec._proof_1_4 splitLo_spec._proof_1_5 splitLo_spec._proof_1_6 splitLo_spec._proof_1_7 u_implies_safe u_safe_both"),
   (`AbelianWalsh.Unsafe, "def", "Cert.casesOn Cert.mk._flat_ctor Cert.recOn eightLam eightNull fifteenLam fifteenNull ofVals seventeenLam seventeenNull sixLam sixNull tenLam tenNull"),
   (`AbelianWalsh.Unsafe, "ind", "Cert"),
   (`AbelianWalsh.Unsafe, "ctor", "Cert.mk"),
   (`AbelianWalsh.Unsafe, "rec", "Cert.rec"),
   (`AbelianWalsh.Unsafe, "thm", "Cert.comb Cert.not_safe Cert.not_safe._proof_1_1 Cert.not_safe._proof_1_2 Cert.not_safe._proof_1_3 Cert.null Cert.supp Forbidden.not_safe const_of_walsh eight_cert fifteen_cert not_safe_eight not_safe_exchange not_safe_exchange._proof_1_1 not_safe_exchange._proof_1_2 not_safe_exchange._proof_1_3 not_safe_exchange._proof_1_4 not_safe_exchange._proof_1_5 not_safe_exchange._proof_1_6 not_safe_exchange._proof_1_7 not_safe_exchange._proof_1_8 not_safe_fifteen not_safe_of_circuit not_safe_of_circuit._proof_1_1 not_safe_of_circuit._proof_1_2 not_safe_of_circuit._proof_1_3 not_safe_of_circuit._proof_1_4 not_safe_of_circuit._proof_1_5 not_safe_of_circuit._proof_1_6 not_safe_of_circuit._proof_1_7 not_safe_of_circuit._proof_1_8 not_safe_of_circuit._proof_1_9 not_safe_seventeen not_safe_six not_safe_ten seventeen_cert six_cert ten_cert"),
   (`AbelianWalsh.Det, "def", "det det._f det._sunfold det._unsafe_rec det.match_1 setCol sgn skip swapCol"),
   (`AbelianWalsh.Det, "thm", "det_adjacent det_adjacent._proof_1_1 det_adjacent._proof_1_10 det_adjacent._proof_1_11 det_adjacent._proof_1_12 det_adjacent._proof_1_13 det_adjacent._proof_1_14 det_adjacent._proof_1_15 det_adjacent._proof_1_16 det_adjacent._proof_1_17 det_adjacent._proof_1_18 det_adjacent._proof_1_19 det_adjacent._proof_1_2 det_adjacent._proof_1_20 det_adjacent._proof_1_3 det_adjacent._proof_1_4 det_adjacent._proof_1_5 det_adjacent._proof_1_6 det_adjacent._proof_1_7 det_adjacent._proof_1_8 det_adjacent._proof_1_9 det_alt det_alt._proof_1_1 det_congr det_congr._proof_1_1 det_congr._proof_1_2 det_diag det_diag._proof_1_1 det_diag._proof_1_2 det_equal_cols det_equal_cols._proof_1_1 det_equal_cols._proof_1_10 det_equal_cols._proof_1_11 det_equal_cols._proof_1_2 det_equal_cols._proof_1_3 det_equal_cols._proof_1_4 det_equal_cols._proof_1_5 det_equal_cols._proof_1_6 det_equal_cols._proof_1_7 det_equal_cols._proof_1_8 det_equal_cols._proof_1_9 det_lin det_lin._proof_1_1 det_lin._proof_1_10 det_lin._proof_1_11 det_lin._proof_1_2 det_lin._proof_1_3 det_lin._proof_1_4 det_lin._proof_1_5 det_lin._proof_1_6 det_lin._proof_1_7 det_lin._proof_1_8 det_lin._proof_1_9 det_setCol_lin det_setCol_sum det_span det_span._proof_1_1 det_span._proof_1_2 det_succ det_swap det_swap_of_alt det_swap_of_alt._proof_1_1 det_swap_of_alt._proof_1_2 det_swap_of_alt._proof_1_3 setCol_other setCol_same skip_lt skip_lt._proof_1_1 skip_lt._proof_1_2 skip_ne skip_ne._proof_1_1 skip_ne._proof_1_2 sumN_two sumN_two._proof_1_1"),
   (`AbelianWalsh.DetRatio, "def", "colA colB exRow hada walshMat"),
   (`AbelianWalsh.DetRatio, "thm", "colA_inj colB_inj colB_inj._proof_1_1 det_exchange_identity det_exchange_identity._proof_1_1 det_exchange_identity._proof_1_2 det_hada_ne exRow_inj exRow_inj._proof_1_1 exRow_mem exRow_surj exchange_det_ratio exchange_det_ratio._proof_1_1 exchange_det_ratio._proof_1_2 exchange_det_ratio._proof_1_3 hada_orth sum_hada_row vec_inj vec_zero walshMat_A"),
   (`AbelianWalsh.Flats, "def", "VP.casesOn VP.mk._flat_ctor VP.recOn adjoin decExistsSubset decExistsSubset._f decExistsSubset._sunfold decExistsSubset._unsafe_rec decExistsSubset.match_1 decExistsSubset.match_3 decExistsSubset.match_5 glue instDecidableIsSub instDecidableLin instDecidableLin._aux_1 instDecidableVP ker vset"),
   (`AbelianWalsh.Flats, "ind", "VP"),
   (`AbelianWalsh.Flats, "ctor", "VP.mk"),
   (`AbelianWalsh.Flats, "rec", "VP.rec"),
   (`AbelianWalsh.Flats, "thm", "IsSub.add_left IsSub.add_right IsSub.adj IsSub.adj._simp_1_1 IsSub.adj._simp_1_2 IsSub.adj._simp_1_3 IsSub.adj._simp_1_4 IsSub.adj._simp_1_5 IsSub.adj._simp_1_6 IsSub.adj._simp_1_7 IsSub.axis IsSub.card_adj IsSub.card_adj._proof_1_1 IsSub.card_pos IsSub.diff IsSub.diff._simp_1_1 IsSub.diff._simp_1_2 IsSub.diff._simp_1_3 IsSub.diff._simp_1_4 IsSub.diff._simp_1_5 IsSub.diff._simp_1_6 IsSub.diff._simp_1_7 IsSub.half IsSub.inter IsSub.le_of_half IsSub.le_of_half._proof_1_1 IsSub.not_add IsSub.sum3 IsSub.sum3._simp_1_1 IsSub.sum3._simp_1_2 IsSub.sum3._simp_1_3 IsSub.sum3._simp_1_4 IsSub.sum3._simp_1_5 IsSub.sum3._simp_1_6 IsSub.sum3._simp_1_7 IsSub.univ Lin.isSub VP.ca VP.card_hyp VP.card_hyp._proof_1_1 VP.card_hyp._proof_1_2 VP.card_hyp._proof_1_3 VP.card_hyp._proof_1_4 VP.card_hyp._proof_1_5 VP.card_hyp._proof_1_6 VP.card_hyp._proof_1_7 VP.card_lt VP.card_lt' VP.card_lt'._proof_1_1 VP.card_lt._proof_1_1 VP.cb VP.contained VP.exists_left VP.exists_left' VP.pos VP.sa VP.sb VP.span VP.symm VP.two_left VP.two_left._simp_1_1 VP.two_left._simp_1_2 VP.two_left._simp_1_3 VP.two_left._simp_1_4 VP.two_left._simp_1_5 VP.two_left._simp_1_6 VP.two_left._simp_1_7 ac adj_cases adj_false adj_of_mem adj_self card_adjoin_le card_adjoin_le._proof_1_1 card_half card_half._proof_1_8 card_half._simp_1_1 card_half._simp_1_2 card_half._simp_1_3 card_half._simp_1_4 card_half._simp_1_5 card_half._simp_1_6 card_half._simp_1_7 card_hyp card_mul card_mul._simp_1_1 card_mul._simp_1_2 card_mul._simp_1_3 card_mul._simp_1_4 card_mul._simp_1_5 card_mul._simp_1_6 card_mul._simp_1_7 card_vset card_zero center_aux center_aux._simp_1_1 center_aux._simp_1_2 center_aux._simp_1_3 center_aux._simp_1_4 center_aux._simp_1_5 center_aux._simp_1_6 center_aux._simp_1_7 codim_cases codim_cases._proof_1_1 codim_cases._proof_1_2 codim_cases._proof_1_3 codim_cases._proof_1_4 containment decExistsSubset._proof_1 decExistsSubset._proof_2 decExistsSubset._proof_3 decExistsSubset._proof_4 exists_lin exists_lin._proof_1_1 exists_lin._proof_1_2 exists_lin._proof_1_3 exists_two exists_two._proof_1_1 exists_two._proof_1_2 flat_le flat_le._proof_1_1 flat_le._proof_1_2 four_disj four_disj._proof_1_1 four_disj._proof_1_2 four_disj._simp_1_3 four_disj._simp_1_4 four_disj._simp_1_5 four_disj._simp_1_6 four_disj._simp_1_7 four_disj._simp_1_8 four_disj._simp_1_9 glue_eq instDecidableIsSub._proof_1 instDecidableIsSub._proof_2 instDecidableVP._proof_1 instDecidableVP._proof_2 lin_of_big lin_of_big._proof_1_1 lin_unique lin_unique._proof_1_1 lin_unique._proof_1_2 ne_of_mem not_true vset_iff vset_symm"),
   (`AbelianWalsh.Shape, "def", "Pull.casesOn Pull.mk._flat_ctor Pull.recOn Shape.casesOn Shape.recOn"),
   (`AbelianWalsh.Shape, "ind", "Pull Shape"),
   (`AbelianWalsh.Shape, "ctor", "Pull.mk Shape.flat Shape.neg Shape.pos"),
   (`AbelianWalsh.Shape, "rec", "Pull.rec Shape.rec"),
   (`AbelianWalsh.Shape, "thm", "Complementary.shape Complementary.shape._proof_1_1 Complementary.shape._proof_1_2 LinIso.pull Pull.add Pull.card Pull.pow Pull.quarter Pull.sec Pull.shape Pull.sub Pull.vp Pull.vp._simp_1_1 Pull.vp._simp_1_2 Pull.vp._simp_1_3 Pull.vp._simp_1_4 Pull.vp._simp_1_5 Pull.vp._simp_1_6 Pull.vp._simp_1_7 Pull.vset Pull.zero Shape.congr Shape.not Shape.translate Shape.translate._simp_1_1 Shape.translate._simp_1_2 Shape.translate._simp_1_3 Shape.translate._simp_1_4 Shape.translate._simp_1_5 Shape.translate._simp_1_6 Shape.translate._simp_1_7 U.shape U.shape._proof_1_1 U.shape_union card_inj lin_head quo_pull shape_const tail_pull"),
   (`AbelianWalsh.InVSet, "def", "Full.casesOn Full.mk._flat_ctor Full.recOn Good.casesOn Good.mk._flat_ctor Good.recOn Smaller"),
   (`AbelianWalsh.InVSet, "ind", "Full Good"),
   (`AbelianWalsh.InVSet, "ctor", "Full.mk Good.mk"),
   (`AbelianWalsh.InVSet, "rec", "Full.rec Good.rec"),
   (`AbelianWalsh.InVSet, "thm", "Full.contra Full.contra._simp_1_1 Full.contra._simp_1_2 Full.contra._simp_1_3 Full.contra._simp_1_4 Full.contra._simp_1_5 Full.contra._simp_1_6 Full.contra._simp_1_7 Full.coset Full.coset._proof_1_10 Full.coset._proof_1_8 Full.coset._proof_1_9 Full.coset._simp_1_1 Full.coset._simp_1_2 Full.coset._simp_1_3 Full.coset._simp_1_4 Full.coset._simp_1_5 Full.coset._simp_1_6 Full.coset._simp_1_7 Full.fill Full.fill._proof_1_1 Full.fill._simp_1_2 Full.fill._simp_1_3 Full.fill._simp_1_4 Full.fill._simp_1_5 Full.fill._simp_1_6 Full.fill._simp_1_7 Full.fill._simp_1_8 Full.fillQuarter Full.fillQuarter._proof_1_1 Full.fillQuarter._proof_1_2 Full.fillQuarter._proof_1_3 Full.fillQuarter._proof_1_4 Full.fillQuarter._proof_1_5 Full.fillQuarter._proof_1_6 Full.pair Full.side Full.side._proof_1_1 Full.smaller Full.smaller._proof_1_1 Full.smaller._proof_1_2 Full.sub Full.symm Full.vp Full.wedge Full.wedge._proof_1_10 Full.wedge._proof_1_11 Full.wedge._proof_1_12 Full.wedge._proof_1_13 Full.wedge._proof_1_14 Full.wedge._proof_1_15 Full.wedge._proof_1_16 Full.wedge._proof_1_17 Full.wedge._proof_1_18 Full.wedge._proof_1_19 Full.wedge._proof_1_20 Full.wedge._proof_1_8 Full.wedge._proof_1_9 Full.wedge._simp_1_1 Full.wedge._simp_1_2 Full.wedge._simp_1_3 Full.wedge._simp_1_4 Full.wedge._simp_1_5 Full.wedge._simp_1_6 Full.wedge._simp_1_7 Good.compl Good.hyp Good.inVSet Good.inVSet._proof_1_1 Good.inVSet._proof_1_10 Good.inVSet._proof_1_9 Good.inVSet._simp_1_2 Good.inVSet._simp_1_3 Good.inVSet._simp_1_4 Good.inVSet._simp_1_5 Good.inVSet._simp_1_6 Good.inVSet._simp_1_7 Good.inVSet._simp_1_8 Good.inter Good.period Good.shape Good.shape' Good.small Good.small._proof_1_1 Good.small._proof_1_2 Good.translate Good.translate._simp_1_1 Good.translate._simp_1_2 Good.translate._simp_1_3 Good.translate._simp_1_4 Good.translate._simp_1_5 Good.translate._simp_1_6 Good.translate._simp_1_7 Good.union Smaller.symm no_both no_both._proof_1_1 not_mem_of side_iff side_iff._simp_1_1 side_iff._simp_1_2 side_iff._simp_1_3 side_iff._simp_1_4 side_iff._simp_1_5 side_iff._simp_1_6 side_iff._simp_1_7"),
   (`AbelianWalsh.Quarter, "def", "Core.casesOn Core.mk._flat_ctor Core.recOn Exchanged Fat Inter No Quarter.casesOn Quarter.mk._flat_ctor Quarter.recOn piece sumS"),
   (`AbelianWalsh.Quarter, "ind", "Core Quarter"),
   (`AbelianWalsh.Quarter, "ctor", "Core.mk Quarter.mk"),
   (`AbelianWalsh.Quarter, "rec", "Core.rec Quarter.rec"),
   (`AbelianWalsh.Quarter, "thm", "Core.compl Core.hk Core.hyp Core.inter Core.inter' Core.period Core.translate Core.translate._simp_1_1 Core.translate._simp_1_2 Core.translate._simp_1_3 Core.translate._simp_1_4 Core.translate._simp_1_5 Core.translate._simp_1_6 Core.translate._simp_1_7 Good.core Inter.translate Inter.translate._simp_1_1 Inter.translate._simp_1_2 Inter.translate._simp_1_3 Inter.translate._simp_1_4 Inter.translate._simp_1_5 Inter.translate._simp_1_6 Inter.translate._simp_1_7 IsSub.sumS IsSub.sumS._simp_1_1 IsSub.sumS._simp_1_2 IsSub.sumS._simp_1_3 IsSub.sumS._simp_1_4 IsSub.sumS._simp_1_5 IsSub.sumS._simp_1_6 IsSub.sumS._simp_1_7 Quarter.cJ Quarter.core Quarter.cosets Quarter.cosets._proof_1_1 Quarter.cosets._simp_1_2 Quarter.cosets._simp_1_3 Quarter.cosets._simp_1_4 Quarter.cosets._simp_1_5 Quarter.cosets._simp_1_6 Quarter.cosets._simp_1_7 Quarter.cosets._simp_1_8 Quarter.exchanged Quarter.exchanged._proof_1_10 Quarter.exchanged._proof_1_11 Quarter.exchanged._proof_1_12 Quarter.exchanged._proof_1_13 Quarter.exchanged._proof_1_14 Quarter.exchanged._proof_1_15 Quarter.exchanged._proof_1_16 Quarter.exchanged._proof_1_17 Quarter.exchanged._proof_1_18 Quarter.exchanged._proof_1_19 Quarter.exchanged._proof_1_20 Quarter.exchanged._proof_1_21 Quarter.exchanged._proof_1_22 Quarter.exchanged._proof_1_23 Quarter.exchanged._proof_1_24 Quarter.exchanged._proof_1_8 Quarter.exchanged._proof_1_9 Quarter.exchanged._simp_1_1 Quarter.exchanged._simp_1_2 Quarter.exchanged._simp_1_3 Quarter.exchanged._simp_1_4 Quarter.exchanged._simp_1_5 Quarter.exchanged._simp_1_6 Quarter.exchanged._simp_1_7 Quarter.full Quarter.ha Quarter.hb Quarter.hc Quarter.pairs Quarter.pairs._proof_1_8 Quarter.pairs._simp_1_1 Quarter.pairs._simp_1_2 Quarter.pairs._simp_1_3 Quarter.pairs._simp_1_4 Quarter.pairs._simp_1_5 Quarter.pairs._simp_1_6 Quarter.pairs._simp_1_7 Quarter.rot Quarter.rot._simp_1_1 Quarter.rot._simp_1_2 Quarter.rot._simp_1_3 Quarter.rot._simp_1_4 Quarter.rot._simp_1_5 Quarter.rot._simp_1_6 Quarter.rot._simp_1_7 Quarter.sJ Quarter.size Quarter.size._proof_1_1 Quarter.sum Quarter.swap VP.flat VP.flat._proof_1_1 VP.flat._proof_1_10 VP.flat._proof_1_11 VP.flat._proof_1_9 VP.flat._simp_1_2 VP.flat._simp_1_3 VP.flat._simp_1_4 VP.flat._simp_1_5 VP.flat._simp_1_6 VP.flat._simp_1_7 VP.flat._simp_1_8 and_mk piece_iff sumS_iff sumS_left sumS_right two_colour two_colour._simp_1_1 two_colour._simp_1_2 two_colour._simp_1_3 two_colour._simp_1_4 two_colour._simp_1_5 two_colour._simp_1_6 two_colour._simp_1_7 two_disj two_disj._proof_1_1 two_disj._proof_1_2"),
   (`AbelianWalsh.Cross, "def", "Axes.casesOn Axes.mk._flat_ctor Axes.recOn Bar Half Quarter.cross.match_1_8 Twin"),
   (`AbelianWalsh.Cross, "ind", "Axes"),
   (`AbelianWalsh.Cross, "ctor", "Axes.mk"),
   (`AbelianWalsh.Cross, "rec", "Axes.rec"),
   (`AbelianWalsh.Cross, "thm", "Axes.la Axes.lb Axes.sa Axes.sb Axes.span Axes.symm Quarter.cross Quarter.cross._proof_1_10 Quarter.cross._proof_1_11 Quarter.cross._proof_1_12 Quarter.cross._simp_1_1 Quarter.cross._simp_1_2 Quarter.cross._simp_1_3 Quarter.cross._simp_1_4 Quarter.cross._simp_1_5 Quarter.cross._simp_1_6 Quarter.cross._simp_1_7 Quarter.d_ne and_iff_mk"),
   (`AbelianWalsh.Trio, "def", "IsBar.casesOn IsBar.mk._flat_ctor IsBar.recOn Trio.casesOn Trio.mk._flat_ctor Trio.recOn"),
   (`AbelianWalsh.Trio, "ind", "IsBar Trio"),
   (`AbelianWalsh.Trio, "ctor", "IsBar.mk Trio.mk"),
   (`AbelianWalsh.Trio, "rec", "IsBar.rec Trio.rec"),
   (`AbelianWalsh.Trio, "thm", "Axes.hasPair Axes.hasPair._simp_1_1 Axes.hasPair._simp_1_2 Axes.hasPair._simp_1_3 Axes.hasPair._simp_1_4 Axes.hasPair._simp_1_5 Axes.hasPair._simp_1_6 Axes.hasPair._simp_1_7 Axes.mul Axes.notFlat Axes.notFlat._simp_1_1 Axes.notFlat._simp_1_2 Axes.notFlat._simp_1_3 Axes.notFlat._simp_1_4 Axes.notFlat._simp_1_5 Axes.notFlat._simp_1_6 Axes.notFlat._simp_1_7 Axes.notHalf Axes.off Axes.off._proof_1_1 Axes.pairs Axes.pairs._simp_1_1 Axes.pairs._simp_1_2 Axes.pairs._simp_1_3 Axes.pairs._simp_1_4 Axes.pairs._simp_1_5 Axes.pairs._simp_1_6 Axes.pairs._simp_1_7 IsBar.ax IsBar.cA IsBar.cB IsBar.eQ IsBar.eX IsBar.h0 IsBar.hj IsBar.hq IsBar.hu IsBar.mul IsBar.pY Quarter.fat Quarter.noSparse Quarter.noSparse._proof_1_1 Quarter.noSparse._proof_1_10 Quarter.noSparse._proof_1_11 Quarter.noSparse._proof_1_9 Quarter.noSparse._simp_1_2 Quarter.noSparse._simp_1_3 Quarter.noSparse._simp_1_4 Quarter.noSparse._simp_1_5 Quarter.noSparse._simp_1_6 Quarter.noSparse._simp_1_7 Quarter.noSparse._simp_1_8 Quarter.noThree Quarter.noThree._proof_1_10 Quarter.noThree._proof_1_11 Quarter.noThree._proof_1_12 Quarter.noThree._proof_1_13 Quarter.noThree._proof_1_14 Quarter.noThree._proof_1_15 Quarter.noThree._proof_1_8 Quarter.noThree._proof_1_9 Quarter.noThree._simp_1_1 Quarter.noThree._simp_1_2 Quarter.noThree._simp_1_3 Quarter.noThree._simp_1_4 Quarter.noThree._simp_1_5 Quarter.noThree._simp_1_6 Quarter.noThree._simp_1_7 Trio.allHalf Trio.allHalf._proof_1_10 Trio.allHalf._proof_1_11 Trio.allHalf._proof_1_12 Trio.allHalf._proof_1_13 Trio.allHalf._proof_1_14 Trio.allHalf._proof_1_15 Trio.allHalf._proof_1_16 Trio.allHalf._proof_1_17 Trio.allHalf._proof_1_18 Trio.allHalf._proof_1_19 Trio.allHalf._proof_1_20 Trio.allHalf._proof_1_21 Trio.allHalf._proof_1_22 Trio.allHalf._proof_1_23 Trio.allHalf._proof_1_24 Trio.allHalf._proof_1_25 Trio.allHalf._proof_1_26 Trio.allHalf._proof_1_8 Trio.allHalf._proof_1_9 Trio.allHalf._simp_1_1 Trio.allHalf._simp_1_2 Trio.allHalf._simp_1_3 Trio.allHalf._simp_1_4 Trio.allHalf._simp_1_5 Trio.allHalf._simp_1_6 Trio.allHalf._simp_1_7 Trio.bar Trio.bar._proof_1_8 Trio.bar._simp_1_1 Trio.bar._simp_1_2 Trio.bar._simp_1_3 Trio.bar._simp_1_4 Trio.bar._simp_1_5 Trio.bar._simp_1_6 Trio.bar._simp_1_7 Trio.barExact Trio.barExact._proof_1_1 Trio.barExact._proof_1_10 Trio.barExact._proof_1_11 Trio.barExact._proof_1_12 Trio.barExact._proof_1_9 Trio.barExact._simp_1_2 Trio.barExact._simp_1_3 Trio.barExact._simp_1_4 Trio.barExact._simp_1_5 Trio.barExact._simp_1_6 Trio.barExact._simp_1_7 Trio.barExact._simp_1_8 Trio.na Trio.nb Trio.nc Trio.noTwin Trio.noTwin._simp_1_1 Trio.noTwin._simp_1_2 Trio.noTwin._simp_1_3 Trio.noTwin._simp_1_4 Trio.noTwin._simp_1_5 Trio.noTwin._simp_1_6 Trio.noTwin._simp_1_7 Trio.oneHalf Trio.oneHalf._proof_1_1 Trio.oneHalf._proof_1_2 Trio.oneHalf._proof_1_3 Trio.oneHalf._simp_1_10 Trio.oneHalf._simp_1_4 Trio.oneHalf._simp_1_5 Trio.oneHalf._simp_1_6 Trio.oneHalf._simp_1_7 Trio.oneHalf._simp_1_8 Trio.oneHalf._simp_1_9 Trio.rot Trio.swap Trio.toQuarter Trio.trigger Trio.twinExact Trio.twinExact._proof_1_10 Trio.twinExact._proof_1_8 Trio.twinExact._proof_1_9 Trio.twinExact._simp_1_1 Trio.twinExact._simp_1_2 Trio.twinExact._simp_1_3 Trio.twinExact._simp_1_4 Trio.twinExact._simp_1_5 Trio.twinExact._simp_1_6 Trio.twinExact._simp_1_7 bnt flat_eq ne_zero_of ne_zero_of._proof_1_1 rep_eq rep_eq._simp_1_1 rep_eq._simp_1_2 rep_eq._simp_1_3 rep_eq._simp_1_4 rep_eq._simp_1_5 rep_eq._simp_1_6 rep_eq._simp_1_7"),
   (`AbelianWalsh.Skew, "def", "NoMiss OnPlane Quarter.spec.match_1_8 Spec instDecidableHalf"),
   (`AbelianWalsh.Skew, "thm", "Axes.twoKer Quarter.anti Quarter.missed Quarter.missed._simp_1_1 Quarter.missed._simp_1_2 Quarter.missed._simp_1_3 Quarter.missed._simp_1_4 Quarter.missed._simp_1_5 Quarter.missed._simp_1_6 Quarter.missed._simp_1_7 Quarter.result Quarter.spec Quarter.spec._proof_1_10 Quarter.spec._simp_1_1 Quarter.spec._simp_1_2 Quarter.spec._simp_1_3 Quarter.spec._simp_1_4 Quarter.spec._simp_1_5 Quarter.spec._simp_1_6 Quarter.spec._simp_1_7 Trio.false Trio.noHalf Trio.noHalf._proof_1_1 Trio.noHalf._proof_1_2 Trio.sameHalf Trio.sameHalf._proof_1_1 Trio.sameHalf._proof_1_10 Trio.sameHalf._proof_1_11 Trio.sameHalf._proof_1_12 Trio.sameHalf._proof_1_9 Trio.sameHalf._simp_1_2 Trio.sameHalf._simp_1_3 Trio.sameHalf._simp_1_4 Trio.sameHalf._simp_1_5 Trio.sameHalf._simp_1_6 Trio.sameHalf._simp_1_7 Trio.sameHalf._simp_1_8 Trio.skew Trio.skew._proof_1_1 Trio.skew._proof_1_2 Trio.skew._simp_1_3 Trio.skew._simp_1_4 Trio.skew._simp_1_5 Trio.skew._simp_1_6 Trio.skew._simp_1_7 Trio.skew._simp_1_8 Trio.skew._simp_1_9 axisKer axisKer._proof_1_1 axisKer._simp_1_2 axisKer._simp_1_3 axisKer._simp_1_4 axisKer._simp_1_5 axisKer._simp_1_6 axisKer._simp_1_7 axisKer._simp_1_8 half_miss instDecidableHalf._proof_1 instDecidableHalf._proof_2 planeKer"),
   (`AbelianWalsh.Flat, "def", "Core2.casesOn Core2.mk._flat_ctor Core2.recOn Grid.casesOn Grid.mk._flat_ctor Grid.recOn NoFlat Shape2 pairsOf"),
   (`AbelianWalsh.Flat, "ind", "Core2 Grid"),
   (`AbelianWalsh.Flat, "ctor", "Core2.mk Grid.mk"),
   (`AbelianWalsh.Flat, "rec", "Core2.rec Grid.rec"),
   (`AbelianWalsh.Flat, "thm", "Axes.vanish Axes.vanish._proof_1_1 Axes.vanish._proof_1_2 Axes.vanish._simp_1_3 Axes.vanish._simp_1_4 Axes.vanish._simp_1_5 Axes.vanish._simp_1_6 Axes.vanish._simp_1_7 Axes.vanish._simp_1_8 Axes.vanish._simp_1_9 Core.flatShape Core.flatShape._proof_1_1 Core.flatShape._proof_1_2 Core.flatShape._proof_1_3 Core.flatShape._proof_1_4 Core.flatShape._proof_1_5 Core2.core Core2.flat Core2.flat._proof_1_1 Core2.flat._proof_1_10 Core2.flat._proof_1_18 Core2.flat._proof_1_19 Core2.flat._proof_1_2 Core2.flat._proof_1_3 Core2.flat._proof_1_4 Core2.flat._proof_1_5 Core2.flat._proof_1_6 Core2.flat._proof_1_7 Core2.flat._proof_1_8 Core2.flat._proof_1_9 Core2.flat._simp_1_11 Core2.flat._simp_1_12 Core2.flat._simp_1_13 Core2.flat._simp_1_14 Core2.flat._simp_1_15 Core2.flat._simp_1_16 Core2.flat._simp_1_17 Core2.two Grid.along Grid.along._proof_1_1 Grid.ax Grid.cA Grid.cB Grid.cL Grid.centre Grid.centre._proof_1_1 Grid.core Grid.ha0 Grid.haA Grid.haB Grid.hl Grid.hv Grid.la Grid.large Grid.large._proof_1_1 Grid.large._proof_1_10 Grid.large._proof_1_11 Grid.large._proof_1_12 Grid.large._proof_1_13 Grid.large._proof_1_14 Grid.large._proof_1_15 Grid.large._proof_1_16 Grid.large._proof_1_17 Grid.large._proof_1_18 Grid.large._proof_1_19 Grid.large._proof_1_2 Grid.large._proof_1_20 Grid.large._proof_1_3 Grid.large._proof_1_4 Grid.large._proof_1_5 Grid.large._proof_1_6 Grid.large._proof_1_7 Grid.large._proof_1_8 Grid.large._proof_1_9 Grid.max Grid.mul Grid.nS Grid.nT Grid.onL Grid.onL._proof_1_1 Grid.pa Grid.six Grid.six._proof_1_1 Grid.six._proof_1_2 Grid.six._proof_1_3 Grid.six._proof_1_4 Grid.six._proof_1_5 Grid.six._proof_1_6 Grid.six._proof_1_7 Grid.six._proof_1_8 Grid.sixAxis Grid.sixAxis._proof_1_1 Grid.sixAxis._proof_1_2 Grid.small Grid.small._proof_1_1 Grid.small._proof_1_2 Grid.small._simp_1_3 Grid.small._simp_1_4 Grid.small._simp_1_5 Grid.small._simp_1_6 Grid.small._simp_1_7 Grid.small._simp_1_8 Grid.small._simp_1_9 Grid.star Grid.star._proof_1_1 Grid.star._proof_1_11 Grid.star._proof_1_12 Grid.star._proof_1_13 Grid.star._proof_1_14 Grid.star._proof_1_2 Grid.star._proof_1_3 Grid.star._simp_1_10 Grid.star._simp_1_4 Grid.star._simp_1_5 Grid.star._simp_1_6 Grid.star._simp_1_7 Grid.star._simp_1_8 Grid.star._simp_1_9 Grid.symm exists_max ker_iff two_lin two_lin._proof_1_1"),
   (`AbelianWalsh.Large, "def", "Closed.casesOn Closed.mk._flat_ctor Closed.recOn split"),
   (`AbelianWalsh.Large, "ind", "Closed"),
   (`AbelianWalsh.Large, "ctor", "Closed.mk"),
   (`AbelianWalsh.Large, "rec", "Closed.rec"),
   (`AbelianWalsh.Large, "thm", "Closed.one Closed.shape2 Closed.two Exchanged.forbidden Exchanged.forbidden._simp_1_1 Exchanged.forbidden._simp_1_2 Exchanged.forbidden._simp_1_3 Exchanged.forbidden._simp_1_4 Exchanged.forbidden._simp_1_5 Exchanged.forbidden._simp_1_6 Exchanged.forbidden._simp_1_7 Pull.shape2 Pull.trans U.of_comp U.of_hyp U.of_period U.of_vset U.of_vset._simp_1_1 U.of_vset._simp_1_2 U.of_vset._simp_1_3 U.of_vset._simp_1_4 U.of_vset._simp_1_5 U.of_vset._simp_1_6 U.of_vset._simp_1_7 comp_comp' large_dim large_dim._proof_1_1 large_dim._proof_1_2 large_dim._proof_1_3 quarter_of quo_eq_zero split._proof_1 split._proof_2 split._proof_3"),
   (`AbelianWalsh.Transfer, "def", "Bad Fine LinIso.quot pull"),
   (`AbelianWalsh.Transfer, "thm", "Bad.compl Bad.of_minor Bad.pull Fine.compl Fine.pull LinIso.ne_zero LinIso.quot._proof_1 LinIso.quot._proof_2 LinIso.quot._proof_3 Minor.pull Minor.trans proj_pull proj_pull._simp_1_1 proj_pull._simp_1_2 proj_pull._simp_1_3 proj_pull._simp_1_4 proj_pull._simp_1_5 proj_pull._simp_1_6 proj_pull._simp_1_7 pull_inv"),
   (`AbelianWalsh.Orbit, "def", "Covers InBad._sizeOf_1 InBad._sizeOf_inst InBad.casesOn InBad.ctorElim InBad.ctorElimType InBad.ctorIdx InBad.ctorIdx._impl InBad.here.elim InBad.here.noConfusion InBad.noConfusion InBad.noConfusionType InBad.ok InBad.ok.match_1 InBad.proj.elim InBad.proj.noConfusion InBad.recOn InU._sizeOf_1 InU._sizeOf_inst InU.casesOn InU.ctorElim InU.ctorElimType InU.ctorIdx InU.ctorIdx._impl InU.lift.elim InU.lift.noConfusion InU.noConfusion InU.noConfusionType InU.ok InU.ok.match_1 InU.recOn InU.wedge.elim InU.wedge.noConfusion Level._sizeOf_1 Level._sizeOf_inst Level.casesOn Level.count Level.ctorIdx Level.mk._flat_ctor Level.mk.noConfusion Level.noConfusion Level.noConfusionType Level.recOn Level.rep Level.reps Level.rows Moves act actCode allBelow allBelow._f allBelow._sunfold allBelow._unsafe_rec allBelow.match_1 allOk allOk._f allOk._sparseCasesOn_1 allOk._sparseCasesOn_2 allOk._sunfold allOk._unsafe_rec allOk.match_1 build codeI codeU coordA coordA._f coordA._sunfold coordA._unsafe_rec coordA.match_1 coordB coordB._f coordB._sunfold coordB._unsafe_rec either elem levelsOk levelsOk._f levelsOk._sunfold levelsOk._unsafe_rec levelsOk.match_1 memb memb._f memb._sunfold memb._unsafe_rec memb.match_1 okAt okTable onLevels onLevels._f onLevels._sunfold onLevels._unsafe_rec onLevels.match_1 rowOk rowOk._f rowOk._sunfold rowOk._unsafe_rec rowsOk rowsOk._f rowsOk._sunfold rowsOk._unsafe_rec rowsOk.match_1 run run._f run._sunfold run._unsafe_rec run.match_1 setOf shear ~allOk.match_1.splitter"),
   (`AbelianWalsh.Orbit, "ind", "InBad InU Level"),
   (`AbelianWalsh.Orbit, "ctor", "InBad.here InBad.proj InU.lift InU.wedge Level.mk"),
   (`AbelianWalsh.Orbit, "rec", "InBad.rec InU.rec Level.rec"),
   (`AbelianWalsh.Orbit, "thm", "Bad.unmove InBad.here.inj InBad.here.injEq InBad.here.sizeOf_spec InBad.ok.eq_1 InBad.ok.eq_2 InBad.proj.inj InBad.proj.injEq InBad.proj.sizeOf_spec InBad.sound InU.lift.inj InU.lift.injEq InU.lift.sizeOf_spec InU.ok.eq_1 InU.ok.eq_2 InU.sound InU.wedge.inj InU.wedge.injEq InU.wedge.sizeOf_spec Level.mk.inj Level.mk.injEq Level.mk.sizeOf_spec Moves.refl Moves.trans U.unmove act_testBit allBelow.eq_1 allBelow.eq_2 allBelow_iff allOk._sparseCasesOn_1.else_eq allOk._sparseCasesOn_2.else_eq allOk.eq_1 allOk.eq_2 allOk.eq_3 allOk.eq_def allOk_iff build_U coord_compl covers_all covers_all._proof_1_5 covers_all._proof_1_6 covers_succ covers_succ._proof_1_1 covers_succ._proof_1_2 covers_zero covers_zero._proof_1_1 either_fine fine_of_data fine_of_data._proof_1_1 fine_of_data._proof_1_2 levelsOk.eq_1 levelsOk.eq_2 mem_of_memb memb.eq_1 memb.eq_2 moves_act moves_run onLevels.eq_1 onLevels.eq_2 pull_pull rowOk.eq_1 rowOk.eq_2 rowOk_iff rowOk_iff._proof_1_1 rowOk_iff._proof_1_4 rowOk_iff._proof_1_5 rowsOk.eq_1 rowsOk.eq_2 rowsOk_iff rowsOk_iff._proof_1_1 rowsOk_iff._proof_1_4 setOf_zero shear._proof_1 shear._proof_2 shear._simp_1 shear._simp_2 shear._simp_3 shear._simp_4 shear._simp_5 shear._simp_6 shear._simp_7 ~allOk.match_1.eq_1 ~allOk.match_1.eq_2 ~allOk.match_1.eq_3"),
   (`AbelianWalsh.Data1, "def", "Data1.bad Data1.badCert Data1.good Data1.goodCert Data1.level0 Data1.level1 Data1.levels Data1.table"),
   (`AbelianWalsh.Data1, "thm", "Data1.levels_ok Data1.levels_ok._proof_1_1 Data1.reps_ok Data1.reps_ok._proof_1_1 Data1.table_ok Data1.table_ok._proof_1_1"),
   (`AbelianWalsh.Data2, "def", "Data2.bad Data2.badCert Data2.good Data2.goodCert Data2.level0 Data2.level1 Data2.level2 Data2.levels Data2.table"),
   (`AbelianWalsh.Data2, "thm", "Data2.levels_ok Data2.levels_ok._proof_1_1 Data2.reps_ok Data2.reps_ok._proof_1_1 Data2.table_ok Data2.table_ok._proof_1_1"),
   (`AbelianWalsh.Data3, "def", "Data3.bad Data3.badCert Data3.good Data3.goodCert Data3.level0 Data3.level1 Data3.level2 Data3.level3 Data3.level4 Data3.levels Data3.table"),
   (`AbelianWalsh.Data3, "thm", "Data3.levels_ok Data3.levels_ok._proof_1_1 Data3.reps_ok Data3.reps_ok._proof_1_1 Data3.table_ok Data3.table_ok._proof_1_1"),
   (`AbelianWalsh.Data4, "def", "Data4.bad Data4.badCert Data4.good Data4.goodCert Data4.level0 Data4.level1 Data4.level2 Data4.level3 Data4.level4 Data4.level5 Data4.level6 Data4.level7 Data4.level8 Data4.levels Data4.table"),
   (`AbelianWalsh.Data4, "thm", "Data4.levels_ok Data4.levels_ok._proof_1_1 Data4.reps_ok Data4.reps_ok._proof_1_1 Data4.table_ok Data4.table_ok._proof_1_1"),
   (`AbelianWalsh.Data5, "def", "Data5.bad Data5.badCert Data5.good Data5.goodCert Data5.level0 Data5.level1 Data5.level10 Data5.level11 Data5.level12 Data5.level13 Data5.level14 Data5.level15 Data5.level16 Data5.level2 Data5.level3 Data5.level4 Data5.level5 Data5.level6 Data5.level7 Data5.level8 Data5.level9 Data5.levels Data5.table"),
   (`AbelianWalsh.Data5, "thm", "Data5.levels_ok Data5.levels_ok._proof_1_1 Data5.reps_ok Data5.reps_ok._proof_1_1 Data5.table_ok Data5.table_ok._proof_1_1"),
   (`AbelianWalsh.Small, "def", "bad3.match_1_1 bad4.match_1_1 bad5.match_1_1 good1.match_1_1 good2.match_1_1 good3.match_1_1 good4.match_1_1 good5.match_1_1"),
   (`AbelianWalsh.Small, "thm", "all_cons all_nil bad3 bad3._proof_1_3 bad4 bad4._proof_1_3 bad5 bad5._proof_1_3 fine0 fine1 fine1._proof_1_1 fine1._proof_1_2 fine1._proof_1_3 fine2 fine2._proof_1_1 fine2._proof_1_2 fine2._proof_1_3 fine3 fine3._proof_1_1 fine3._proof_1_2 fine3._proof_1_3 fine4 fine4._proof_1_1 fine4._proof_1_2 fine4._proof_1_3 fine5 fine5._proof_1_1 fine5._proof_1_2 fine5._proof_1_3 good0 good1 good1._proof_1_3 good2 good2._proof_1_3 good3 good3._proof_1_3 good4 good4._proof_1_3 good5 good5._proof_1_3 mask_eight mask_eight._proof_1_1 mask_exchange2 mask_exchange2._proof_1_1 mask_exchange3 mask_exchange3._proof_1_1 mask_exchange4 mask_exchange4._proof_1_1 mask_fifteen mask_fifteen._proof_1_1 mask_six mask_six._proof_1_1"),
   (`AbelianWalsh.Main, "def", "Fine.member.match_1_1 NoForbiddenMinor.member.match_1_1 point4 turn turnInv turnTo"),
   (`AbelianWalsh.Main, "thm", "Fine.member Forbidden.compl Forbidden.of_compl Minor.dichotomy NoForbiddenMinor.member NoForbiddenMinor.minor U.noForbiddenMinor comp_eight comp_eight._proof_1_1 comp_exchange det_ratio_six det_ratio_six._proof_1_1 excluded_minor_iff_U lemmaA_projection_closure not_safe_Ok_and_det_ratio not_safe_sporadics safe_iff_U safe_iff_noForbiddenMinor turn._proof_1 turn._proof_2 turn._proof_3"),
   (`AbelianWalsh.Missing, "def", "Deficient InHyp Period Spans Struct Wedge instDecidableDeficient not_spans_two.match_1_1"),
   (`AbelianWalsh.Missing, "thm", "Complementary.card_mul Complementary.card_union Complementary.pre Complementary.symm InHyp.pre IsSub.pre IsSub.small Period.compl Period.pre Struct.compl Struct.pre U.struct Wedge.pre card_colours card_colours._proof_1_1 card_perm card_single card_single_zero comp_twice compl_not_hyp even_of_period even_of_period._proof_1_1 missing_point missing_point._proof_1_1 missing_point._proof_1_2 missing_point._proof_1_3 missing_point_U missing_point_U._proof_1_1 missing_point_U._proof_1_2 not_hyp not_hyp._proof_1_1 not_spans_two odd_of_wedge odd_of_wedge._proof_1_1 odd_of_wedge._proof_1_2 odd_of_wedge._proof_1_3 period_vs_wedge small_wedge spans_of_not_deficient three_avoid three_avoid._proof_1_1 three_avoid._proof_1_2 three_avoid._proof_1_3 three_avoid._proof_1_4 three_points wedge_card wedge_card._proof_1_1 wedge_no_small_defect wedge_shift"),
   (`AbelianWalsh.Quad, "def", "CMod.casesOn CMod.ctorIdx CMod.mk._flat_ctor CMod.mk.noConfusion CMod.noConfusion CMod.noConfusionType CMod.recOn CMod.smul CMod.toAdd CMod.toNeg CMod.toZero CRing.casesOn CRing.ctorIdx CRing.mk._flat_ctor CRing.mk.noConfusion CRing.noConfusion CRing.noConfusionType CRing.recOn CRing.toAdd CRing.toMul CRing.toNeg CRing.toOne CRing.toZero Coplanar Indep3 OddDomain.casesOn OddDomain.mk._flat_ctor OddDomain.recOn comb det3 instCRingInt sm"),
   (`AbelianWalsh.Quad, "ind", "CMod CRing OddDomain"),
   (`AbelianWalsh.Quad, "ctor", "CMod.mk CRing.mk OddDomain.mk"),
   (`AbelianWalsh.Quad, "rec", "CMod.rec CRing.rec OddDomain.rec"),
   (`AbelianWalsh.Quad, "thm", "CMod.add_assoc CMod.add_comm CMod.add_left_cancel CMod.add_neg CMod.add_smul CMod.add_zero' CMod.mul_smul CMod.one_smul CMod.smul_add CMod.zero_add CRing.add_assoc CRing.add_comm CRing.add_left_cancel CRing.add_neg CRing.add_zero CRing.left_distrib CRing.mul_assoc CRing.mul_comm CRing.mul_neg CRing.mul_zero CRing.neg_add CRing.neg_zero CRing.one_mul CRing.zero_add CRing.zero_mul Indep3.unique OddDomain.no_zero_div OddDomain.of_mul OddDomain.pairs OddDomain.two_ne_zero add_sm comb_add coplanar_of_span int_oddDomain mul_sm not_coplanar_triple quad_det quad_needs_domain quad_obstruction quad_obstruction_span sm_add sm_comb sm_zero_left sm_zero_right swap4"),
   (`AbelianWalsh.Pairs, "def", "Additive EA.casesOn EA.ctorIdx EA.mk._flat_ctor EA.mk.noConfusion EA.noConfusion EA.noConfusionType EA.recOn EA.toAdd EA.toZero esum esum._f esum._sunfold esum._unsafe_rec esum.match_1 instEAV ~esum.match_1.splitter"),
   (`AbelianWalsh.Pairs, "ind", "EA"),
   (`AbelianWalsh.Pairs, "ctor", "EA.mk"),
   (`AbelianWalsh.Pairs, "rec", "EA.rec"),
   (`AbelianWalsh.Pairs, "thm", "Additive.zero EA.add4 EA.add_assoc EA.add_cancel EA.add_comm EA.add_eq_zero EA.add_left_comm EA.add_right_cancel EA.add_self EA.add_zero EA.zero_add cyc4 cyc4._proof_1_1 cyc4._simp_1_2 esum.eq_def esum_empty esum_single esum_union_disj ~esum.match_1.eq_1 ~esum.match_1.eq_2"),
   (`AbelianWalsh.Blocks, "def", "FinAb.Conn.casesOn FinAb.Conn.mk._flat_ctor FinAb.Conn.recOn FinAb.IsSubgroup.casesOn FinAb.IsSubgroup.mk._flat_ctor FinAb.IsSubgroup.recOn FinAb.TwoGroup FinAb.block_or.match_1_2 FinAb.block_or.match_1_4 FinAb.cpl FinAb.diff FinAb.dpow FinAb.dpow._f FinAb.dpow._sunfold FinAb.dpow._unsafe_rec FinAb.dpow.match_1 FinAb.inter FinAb.nodup_length._f FinAb.nodup_length.match_1_1 FinAb.size FinAb.size_pos.match_1_1 FinAb.size_pos.match_1_3 FinAb.take_out._f FinAb.take_out.match_1_1 FinAb.tr FinAb.uni FinAbGroup.casesOn FinAbGroup.ctorIdx FinAbGroup.decEq FinAbGroup.elems FinAbGroup.mk._flat_ctor FinAbGroup.mk.noConfusion FinAbGroup.noConfusion FinAbGroup.noConfusionType FinAbGroup.recOn FinAbGroup.toAdd FinAbGroup.toNeg FinAbGroup.toZero allVectors allVectors._f allVectors._sunfold allVectors._unsafe_rec allVectors.match_1 instFinAbGroupV ~allVectors.match_1.splitter"),
   (`AbelianWalsh.Blocks, "ind", "FinAb.Conn FinAb.IsSubgroup FinAbGroup"),
   (`AbelianWalsh.Blocks, "ctor", "FinAb.Conn.mk FinAb.IsSubgroup.mk FinAbGroup.mk"),
   (`AbelianWalsh.Blocks, "rec", "FinAb.Conn.rec FinAb.IsSubgroup.rec FinAbGroup.rec"),
   (`AbelianWalsh.Blocks, "thm", "FinAb.Conn.compl FinAb.Conn.inv FinAb.Conn.pos FinAb.Conn.small FinAb.Conn.sub FinAb.IsSubgroup.add FinAb.IsSubgroup.neg FinAb.IsSubgroup.zero FinAb.add_neg_cancel_right FinAb.add_swap FinAb.add_zero FinAb.block_or FinAb.block_or._simp_1_1 FinAb.block_or._simp_1_6 FinAb.block_or._simp_1_7 FinAb.cards FinAb.cards._proof_1_1 FinAb.coset_of_block FinAb.cpl_cpl FinAb.eq_of_size FinAb.eq_of_size._proof_1_1 FinAb.neg_add FinAb.neg_add_cancel_right FinAb.neg_add_rev FinAb.neg_eq FinAb.neg_neg FinAb.nodup_length FinAb.nodup_length._proof_1_3 FinAb.size_compl FinAb.size_compl._proof_1_1 FinAb.size_compl._proof_1_2 FinAb.size_diff FinAb.size_diff._proof_1_1 FinAb.size_diff._proof_1_2 FinAb.size_le_of_inj FinAb.size_mono FinAb.size_pos FinAb.size_tr FinAb.size_union_inter FinAb.size_union_inter._proof_1_1 FinAb.size_union_inter._proof_1_2 FinAb.size_union_inter._proof_1_3 FinAb.subgroup_size_pow FinAb.subgroup_size_pow._proof_1_1 FinAb.subgroup_size_pow._proof_1_2 FinAb.take_out FinAb.three_sep FinAb.three_sep._proof_1_1 FinAb.three_sep._proof_1_10 FinAb.three_sep._proof_1_11 FinAb.three_sep._proof_1_12 FinAb.three_sep._proof_1_13 FinAb.three_sep._proof_1_14 FinAb.three_sep._proof_1_15 FinAb.three_sep._proof_1_16 FinAb.three_sep._proof_1_17 FinAb.three_sep._proof_1_18 FinAb.three_sep._proof_1_19 FinAb.three_sep._proof_1_2 FinAb.three_sep._proof_1_20 FinAb.three_sep._proof_1_21 FinAb.three_sep._proof_1_3 FinAb.three_sep._proof_1_4 FinAb.three_sep._proof_1_5 FinAb.three_sep._proof_1_6 FinAb.three_sep._proof_1_7 FinAb.three_sep._proof_1_8 FinAb.three_sep._proof_1_9 FinAb.three_sep_two FinAb.three_sep_two._proof_1_1 FinAb.three_sep_two._proof_1_2 FinAb.three_sep_two._proof_1_3 FinAb.two_sep FinAb.two_sep._proof_1_1 FinAb.two_sep._proof_1_10 FinAb.two_sep._proof_1_11 FinAb.two_sep._proof_1_12 FinAb.two_sep._proof_1_13 FinAb.two_sep._proof_1_14 FinAb.two_sep._proof_1_15 FinAb.two_sep._proof_1_16 FinAb.two_sep._proof_1_17 FinAb.two_sep._proof_1_18 FinAb.two_sep._proof_1_2 FinAb.two_sep._proof_1_3 FinAb.two_sep._proof_1_4 FinAb.two_sep._proof_1_5 FinAb.two_sep._proof_1_6 FinAb.two_sep._proof_1_7 FinAb.two_sep._proof_1_8 FinAb.two_sep._proof_1_9 FinAbGroup.add_assoc FinAbGroup.add_comm FinAbGroup.add_neg FinAbGroup.complete FinAbGroup.nodup FinAbGroup.zero_add allVectors.eq_def mem_allVectors nodup_allVectors twoGroup_V ~allVectors.match_1.eq_1 ~allVectors.match_1.eq_2"),
   (`AbelianWalsh.Marker, "def", "Fld.casesOn Fld.ctorIdx Fld.decEq Fld.inv Fld.mk._flat_ctor Fld.mk.noConfusion Fld.noConfusion Fld.noConfusionType Fld.recOn Fld.toCRing Lifts LinEquiv._sizeOf_1 LinEquiv._sizeOf_inst LinEquiv.casesOn LinEquiv.ctorIdx LinEquiv.inv LinEquiv.mk._flat_ctor LinEquiv.mk.noConfusion LinEquiv.noConfusion LinEquiv.noConfusionType LinEquiv.recOn LinEquiv.refl LinEquiv.symm LinEquiv.to LinEquiv.trans Repeated instFldFinOfNatNat pairing row row.match_1"),
   (`AbelianWalsh.Marker, "ind", "Fld LinEquiv"),
   (`AbelianWalsh.Marker, "ctor", "Fld.mk LinEquiv.mk"),
   (`AbelianWalsh.Marker, "rec", "Fld.rec LinEquiv.rec"),
   (`AbelianWalsh.Marker, "thm", "Fld.mul_inv Fld.one_ne_zero LinEquiv.injective LinEquiv.inv_to LinEquiv.map_add LinEquiv.map_smul LinEquiv.mk.inj LinEquiv.mk.injEq LinEquiv.mk.sizeOf_spec LinEquiv.refl._proof_1 LinEquiv.refl._proof_2 LinEquiv.symm._proof_1 LinEquiv.symm._proof_2 LinEquiv.to_inv LinEquiv.trans._proof_1 LinEquiv.trans._proof_2 LinEquiv.trans._proof_3 LinEquiv.trans._proof_4 chi_mul chi_sum chi_sum._proof_1_1 duplicate_of_deficient instFldFinOfNatNat._proof_1 instFldFinOfNatNat._proof_10 instFldFinOfNatNat._proof_11 instFldFinOfNatNat._proof_2 instFldFinOfNatNat._proof_3 instFldFinOfNatNat._proof_4 instFldFinOfNatNat._proof_5 instFldFinOfNatNat._proof_6 instFldFinOfNatNat._proof_7 instFldFinOfNatNat._proof_8 instFldFinOfNatNat._proof_9 isum.eq_1 isum.eq_2 isum_neg marker_isum_congr marker_isum_one marker_isum_one._proof_1_3 marker_isum_translate marker_orthogonal marker_orthogonal._proof_1_1 marker_pair normalize sm_one"),
   (`AbelianWalsh.Guts, "def", "Active CutBound MinimalRep Plane Skew Sub bit bit._f bit._sunfold bit._unsafe_rec bit.match_1 full instDecidableMinimalRep instDecidablePlane instDecidableSkew instDecidableSub join meet mk mk._f mk._sunfold mk._unsafe_rec mk.match_1 sig sig._f sig._sunfold sig._unsafe_rec sig.match_1 single wt wt._f wt._sunfold wt._unsafe_rec wt.match_1"),
   (`AbelianWalsh.Guts, "thm", "Active.congr_simp Active.eq_1 active_mem active_sub bit_add bit_mk bit_zero eq_of_wt eq_of_wt._proof_1_1 eq_of_wt._proof_1_2 exists_bit exists_min exists_min._proof_1_1 full.eq_1 get_min get_min._proof_1_1 join.eq_1 meet.eq_1 meet_of_sub mk._proof_1 projection projection._proof_1_2 realize realize._proof_1_4 sig_add sig_meet_add sig_single sig_zero single.eq_1 split_zero split_zero._proof_1_1 split_zero._proof_1_2 sub_iff vext wt_compl wt_compl._proof_1_1 wt_compl._proof_1_2 wt_le wt_le._proof_1_1 wt_mono wt_mono._proof_1_1 wt_mono._proof_1_2"),
   (`AbelianWalsh.Cyclic, "def", "Excluded GI Transversal cboth cmp col cproj det2 fam fam._f fam._sunfold fam._unsafe_rec fam.match_1 fam_cmp._f fam_cmp.match_1_1 fam_congr._f fam_congr.match_1_1 gmul gnorm gsub instDecidableExcluded ipow ipow._f ipow._sunfold ipow._unsafe_rec ipow.match_1 isConst lift ~fam.match_1.splitter"),
   (`AbelianWalsh.Cyclic, "thm", "col_independent col_values counts counts._proof_1_1 det_norms excluded_iff excluded_lift fam.eq_def fam_cmp fam_congr fam_congr._proof_1_3 fam_congr._proof_1_4 fam_full isConst.eq_1 isConst_cmp isConst_congr isConst_iff isConst_iff._simp_1_2 isConst_iff._simp_1_3 lift_choice_unique lift_choice_unique._proof_1_1 lift_decomp lift_decomp._proof_1_1 lift_high lift_high._proof_1_1 lift_low no_binary_U24 no_four_in_plane proj_lift transversal_excluded transversal_excluded._proof_1_1 transversal_excluded._proof_1_2 transversal_excluded._proof_1_3 transversal_excluded._proof_1_4 ~fam.match_1.eq_1 ~fam.match_1.eq_2")]

/-- Imports of `Check.lean`, in order. -/
def receiptImports : List Name :=
  [`AbelianWalsh.Main, `AbelianWalsh.Missing, `AbelianWalsh.Quad, `AbelianWalsh.Pairs, `AbelianWalsh.Blocks,
   `AbelianWalsh.Marker, `AbelianWalsh.Guts, `AbelianWalsh.Cyclic]

/-- Targets of the `#print axioms` commands of `Check.lean`, in order. -/
def receiptTargets : List Name :=
  [`safe_iff_U, `excluded_minor_iff_U, `safe_iff_noForbiddenMinor, `lemmaA_projection_closure,
   `u_implies_safe, `u_safe_both, `not_safe_Ok_and_det_ratio, `det_ratio_six, `not_safe_sporadics,
   `Forbidden.not_safe, `Forbidden.compl, `large_dim, `missing_point_U, `quad_det, `quad_obstruction,
   `quad_obstruction_span, `int_oddDomain, `quad_needs_domain, `cyc4, `FinAb.two_sep, `FinAb.three_sep,
   `FinAb.three_sep_two, `FinAb.subgroup_size_pow, `twoGroup_V, `marker_orthogonal, `marker_pair, `normalize,
   `realize, `projection, `col_independent, `det_norms, `no_four_in_plane, `no_binary_U24,
   `transversal_excluded, `lift_decomp, `proj_lift, `lift_choice_unique, `excluded_iff, `excluded_lift,
   `counts]

/-- Every instance the package registers, by module in order of registration: name, priority, and the order in
which its arguments are synthesized. -/
def registrations : List (Name × List (Name × Nat × Array Nat)) :=
  [(`AbelianWalsh.Vec,
     [(`instAddV, 1000, #[]), (`instZeroV, 1000, #[]), (`decEqV, 1000, #[]), (`decForall, 1000, #[2]),
      (`decExists, 1000, #[2])]),
   (`AbelianWalsh.Defs,
     [(`LinIso._sizeOf_inst, 1000, #[])]),
   (`AbelianWalsh.Flats,
     [(`decExistsSubset, 1000, #[2]), (`instDecidableIsSub, 1000, #[]), (`instDecidableLin, 1000, #[]),
      (`instDecidableVP, 1000, #[])]),
   (`AbelianWalsh.Skew,
     [(`instDecidableHalf, 1000, #[])]),
   (`AbelianWalsh.Orbit,
     [(`Level._sizeOf_inst, 1000, #[]), (`InU._sizeOf_inst, 1000, #[]), (`InBad._sizeOf_inst, 1000, #[])]),
   (`AbelianWalsh.Missing,
     [(`instDecidableDeficient, 1000, #[])]),
   (`AbelianWalsh.Quad,
     [(`CRing.toAdd, 1000, #[1]), (`CRing.toMul, 1000, #[1]), (`CRing.toNeg, 1000, #[1]),
      (`CRing.toZero, 1000, #[1]), (`CRing.toOne, 1000, #[1]), (`CMod.toAdd, 1000, #[3]),
      (`CMod.toZero, 1000, #[3]), (`CMod.toNeg, 1000, #[3]), (`instCRingInt, 1000, #[])]),
   (`AbelianWalsh.Pairs,
     [(`EA.toAdd, 1000, #[1]), (`EA.toZero, 1000, #[1]), (`instEAV, 1000, #[])]),
   (`AbelianWalsh.Blocks,
     [(`FinAbGroup.toAdd, 1000, #[1]), (`FinAbGroup.toZero, 1000, #[1]), (`FinAbGroup.toNeg, 1000, #[1]),
      (`instFinAbGroupV, 1000, #[])]),
   (`AbelianWalsh.Marker,
     [(`Fld.toCRing, 1000, #[1]), (`LinEquiv._sizeOf_inst, 1000, #[4, 5]), (`instFldFinOfNatNat, 1000, #[])]),
   (`AbelianWalsh.Guts,
     [(`instDecidableSub, 1000, #[]), (`instDecidableMinimalRep, 1000, #[1, 2]),
      (`instDecidablePlane, 1000, #[1, 2]), (`instDecidableSkew, 1000, #[1, 2])]),
   (`AbelianWalsh.Cyclic,
     [(`instDecidableExcluded, 1000, #[])])]

/-- Sum over all constants of a hash of name, kind, type and, except for proofs, body. -/
def fingerprint : UInt64 := 10014525128222474571

/-- Sum over all constants of a hash of the data that is no part of the type or body, see `codeHash`. -/
def codeFingerprint : UInt64 := 16222282374945656384

/-- Name of a constant as written in the inventory. -/
def shortName (m c : Name) : String :=
  let p := (`_private ++ m).num 0
  if p.isPrefixOf c then "~" ++ toString ((c.replacePrefix p .anonymous).replacePrefix `AbelianWalsh .anonymous)
  else if (`AbelianWalsh).isPrefixOf c then toString (c.replacePrefix `AbelianWalsh .anonymous)
  else "/" ++ toString c

/-- Kind of a constant as written in the inventory.  Nothing else may be declared. -/
def kindOf : ConstantInfo → String
  | .thmInfo _ => "thm" | .defnInfo _ => "def" | .inductInfo _ => "ind" | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec" | _ => "without a proof or a body"

/-- Hash of one constant. -/
def constHash (c : Name) (ci : ConstantInfo) : UInt64 :=
  let v := match ci with
    | .thmInfo _ => 7
    | _ => (ci.value?.map Expr.hash).getD 11
  mixHash (mixHash (hash (toString c)) (hash (kindOf ci))) (mixHash ci.type.hash v)

/-- Hash of how one constant unfolds (reducibility attribute, hints, safety) and of its compiled code (`extern`,
`implemented_by`, `export`, inlining). -/
def codeHash (env : Environment) (c : Name) (ci : ConstantInfo) : UInt64 :=
  let hints := match ci.hints with
    | .abbrev => "abbrev" | .regular h => s!"regular {h}" | _ => "none"
  let status := (getReducibilityStatusCore env c).toAttrString
  let code := s!"{isExtern env c} {Compiler.getImplementedBy? env c} {getExportNameFor? env c}"
  mixHash (hash s!"{c} {kindOf ci} {hints} {status} {ci.isUnsafe} {ci.isPartial} {code}")
    (hash (Compiler.inlineAttrs.getValue env c))

/-- The only assumptions a library constant may rest on. -/
def allowed : List Name := [`propext, `Quot.sound]

/-- Replace every comment by a space.  Block comments nest.  The result is `none` if one is left open. -/
def stripComments (line : Bool) (depth : Nat) : List Char → Option (List Char)
  | [] => if depth == 0 then some [] else none
  | '\n' :: cs => ('\n' :: ·) <$> stripComments false depth cs
  | '/' :: '-' :: cs =>
    if line then stripComments true depth cs else (' ' :: ·) <$> stripComments false (depth + 1) cs
  | '-' :: '/' :: cs =>
    if line then stripComments true depth cs
    else if depth == 0 then ('-' :: ·) <$> stripComments false 0 ('/' :: cs)
    else stripComments false (depth - 1) cs
  | '-' :: '-' :: cs =>
    if line then stripComments true depth cs
    else if depth == 0 then (' ' :: ·) <$> stripComments true 0 cs
    else stripComments false depth ('-' :: cs)
  | c :: cs => if line || depth != 0 then stripComments line depth cs else (c :: ·) <$> stripComments false 0 cs

/-- The words of a source text without its comments. -/
def sourceWords (text : String) : Option (List String) :=
  (stripComments false 0 text.toList).map fun cs =>
    ((String.ofList (cs.map fun c => if c.isWhitespace then ' ' else c)).splitOn " ").filter (· != "")

run_cmd liftTermElabM do
  let env ← getEnv
  let expected := packageModules.map Prod.fst
  -- 1. The modules that do not come from the Lean distribution are exactly the pinned ones.
  let mut modules : List Name := []
  for (m, i) in env.header.moduleNames.zipIdx do
    if expected.contains m then
      modules := modules ++ [m]
      let want : Array Import := #[{ module := `Init }, { module := `Init, isMeta := true }] ++
        ((packageModules.lookup m).getD []).toArray.map ({ module := · })
      let got := env.header.moduleData[i]!.imports
      unless got.map toString == want.map toString do throwError "module {m} imports {got}"
    else unless [`Init, `Std, `Lean].contains m.getRoot do throwError "unexpected module {m}"
  unless modules.length == expected.length do
    throwError "package modules are {modules}, expected {expected}"
  -- 2. What these modules declare is exactly the pinned inventory: module, full name and kind.
  let mut pinned : Std.HashMap String Bool := {}
  for (m, kind, names) in inventory do
    for entry in names.splitOn " " do
      let key := s!"{m} {kind} {entry}"
      if pinned.contains key then throwError "{key} is pinned twice"
      pinned := pinned.insert key false
  let mut owned : NameMap Name := {}
  let mut (finger, codes) : UInt64 × UInt64 := (0, 0)
  for (c, ci) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? c | throwError "{c} has no module"
    let m := env.header.moduleNames[idx.toNat]!
    unless expected.contains m do continue
    owned := owned.insert c m
    finger := finger + constHash c ci
    codes := codes + codeHash env c ci
    if isExtern env c then throwError "{c} is bound to external code"
    if getReducibilityStatusCore env c matches .irreducible then throwError "{c} is irreducible"
    let key := s!"{m} {kindOf ci} {shortName m c}"
    unless pinned.contains key do throwError "{c} ({kindOf ci} in {m}) is not in the pinned inventory"
    pinned := pinned.insert key true
  for (key, met) in pinned.toList do
    unless met do throwError "{key} is missing from the library"
  unless owned.size == 2717 && pinned.size == 2717 do throwError "the inventory is not complete"
  -- 3. Headline theorems: exact statement and exact axioms.  Constants met in a statement seed the walk.
  let mut todo : Array (Name × Name) := #[]
  for (n, axs) in headlines do
    let c := `AbelianWalsh ++ n
    let some ti := env.find? c | throwError "missing theorem {n}"
    let some si := env.find? (`AbelianWalsh.Signatures ++ n) | throwError "missing copy of {n}"
    unless ti matches .thmInfo _ do throwError "{n} is not a theorem"
    unless owned.contains c && (env.getModuleIdxFor? (`AbelianWalsh.Signatures ++ n)).isNone do
      throwError "{n} and its copy do not come from the library and this file"
    unless ti.levelParams == si.levelParams do throwError "universe parameters of {n} differ"
    let some ps := eqExprStrict true ti.type si.type #[] | throwError "statement of {n} differs from its copy"
    for (a, b) in ps do
      unless a == b do throwError "statement of {n} has {a} where its copy has {b}"
      if owned.contains a && !((env.find? a).any (· matches .thmInfo _)) then todo := todo.push (a, refName a)
    let got ← collectAxioms c
    unless got.size == axs.length && axs.all got.contains do
      throwError "{n} depends on axioms {got}, expected {axs}"
  unless headlines.length == 40 && (headlines.map Prod.fst).eraseDups.length == 40 do
    throwError "the list of headline theorems is not complete"
  -- 4. Every inductive type with its constructors, and every projection: public name, position, type, body.
  for (c, _) in owned do
    if let some (.inductInfo d) := env.find? c then
      if c.getString! == "below" then continue
      let some cs := inductives.lookup (c.replacePrefix `AbelianWalsh .anonymous) | throwError "unpinned type {c}"
      unless d.ctors == cs.map (c ++ ·) do throwError "constructors of {c} are {d.ctors}"
      if isStructure env c && !(structures.any (`AbelianWalsh ++ ·.1 == c)) then
        throwError "unpinned structure {c}"
      todo := todo.push (c, refName c)
  for (s, _) in inductives do
    unless owned.contains (`AbelianWalsh ++ s) do throwError "missing inductive type {s}"
  let mut nProjections : Nat := 0
  for (s, fields) in structures do
    let (c, d) := (`AbelianWalsh ++ s, `AbelianWalsh.Reference ++ s)
    unless [c, d].all (fun t => isStructure env t && getStructureFields env t == fields.toArray) do
      throwError "fields of {c} differ from the pinned list"
    for (f, i) in fields.zipIdx do
      unless [c, d].all (fun t => getProjFnForField? env t f == some (t ++ f)) do
        throwError "{c ++ f} is not the public projection of its field"
      let (some pc, some pd) := (env.getProjectionFnInfo? (c ++ f), env.getProjectionFnInfo? (d ++ f)) |
        throwError "{c ++ f} is not a projection"
      unless pc.i == i && pd.i == i && pc.numParams == pd.numParams && pc.fromClass == pd.fromClass &&
          pc.ctorName == c ++ `mk && pd.ctorName == d ++ `mk do
        throwError "{c ++ f} does not project field {i} of {c}"
      let (some ci, some di) := (env.find? (c ++ f), env.find? (d ++ f)) | throwError "missing {c ++ f}"
      let some ps := (do eqExprStrict true (← ci.value? true) (← di.value? true) (← eqDecl true ci di)) |
        throwError "{c ++ f} differs from its reference copy"
      todo := todo ++ ps
      nProjections := nProjections + 1
  -- 5. Every constant with a reference copy equals it, and so does everything it uses.
  for (c, _) in owned do
    if (env.find? c).any (· matches .thmInfo _) then continue
    if refName c != c && env.contains (refName c) then todo := todo.push (c, refName c)
  let mut seen : Std.HashSet (Name × Name) := {}
  let mut matched : NameSet := {}
  for _ in [0:200000] do
    let some (c, d) := todo.back? | break
    todo := todo.pop
    if seen.contains (c, d) then continue
    seen := seen.insert (c, d)
    let some ci := env.find? c | throwError "missing constant {c}"
    if c == d then
      unless !owned.contains c || ci matches .thmInfo _ do
        throwError "a reference copy rests on the library definition {c}"
      continue
    let some di := env.find? d | throwError "{c} has no reference copy"
    unless owned.contains c && (env.getModuleIdxFor? d).isNone do
      throwError "{c} and {d} are not a library constant and a copy from this file"
    unless d == refName c || (isMatcherCore env c && isMatcherCore env d) do
      throwError "{c} stands where the reference has {d}"
    let some ps := eqDecl (d == refName c) ci di | throwError "{c} differs from its reference copy"
    unless (Compiler.getImplementedBy? env c).map refName == Compiler.getImplementedBy? env d &&
        isExtern env c == isExtern env d do
      throwError "compiled code of {c} is replaced"
    matched := matched.insert c
    todo := todo ++ ps
  unless todo.isEmpty do throwError "comparison did not finish"
  for (d, di) in env.constants.map₂.toList do
    if (`AbelianWalsh.Reference).isPrefixOf d && !(di matches .thmInfo _) then
      unless matched.contains (libName d) || isMatcherCore env d do
        throwError "{libName d} is missing from the library"
  let mut nDefs : Nat := 0
  for c in matched.toList do
    if (env.find? c).any (· matches .defnInfo _) && (← findDeclarationRanges? c).isSome &&
        !(env.isProjectionFn c || c.isInternalDetail || isMatcherCore env c || isAuxRecursor env c ||
          isNoConfusion env c) then
      nDefs := nDefs + 1
  -- 6. Axioms of every constant of the package, and of the copies above.
  let mut theorems : Nat := 0
  for (c, _) in owned do
    if (env.find? c).any (· matches .thmInfo _) then theorems := theorems + 1
    for a in ← collectAxioms c do
      unless allowed.contains a do throwError "{c} depends on {a}"
  for (c, _) in env.constants.map₂.toList do
    if [`AbelianWalsh.Reference, `AbelianWalsh.Signatures, `AbelianWalsh.Locks].any (·.isPrefixOf c) then
      for a in ← collectAxioms c do
        unless allowed.contains a do throwError "{c} depends on {a}"
  -- 7. All types and all definition bodies, then how every constant unfolds and compiles.
  unless finger == fingerprint do throwError "the fingerprint of the library is {finger}"
  unless codes == codeFingerprint do throwError "the unfolding and code fingerprint of the library is {codes}"
  -- 8. Instance registrations: what each module stores, then what instance search sees in this file.
  let mut nInstances : Nat := 0
  for (m, i) in env.header.moduleNames.zipIdx do
    unless expected.contains m do continue
    unless (reducibilityExtraExt.ext.getModuleEntries env i).isEmpty do
      throwError "{m} changes how a constant of another module unfolds"
    let mut stored : List (Name × Nat × Array Nat) := []
    for entry in instanceExtension.ext.getModuleEntries env i do
      let .global e := entry | throwError "{m} registers a scoped instance"
      let some n := e.globalName? | throwError "{m} registers an instance without a name"
      unless e.attrKind == .global do throwError "instance {n} is not global"
      stored := stored ++ [(n, e.priority, e.synthOrder)]
    let want := ((registrations.lookup m).getD []).map fun (n, p, o) => (`AbelianWalsh ++ n, p, o)
    unless stored == want do throwError "{m} registers the instances {stored}, expected {want}"
    unless (defaultInstanceExtension.getModuleEntries env i).isEmpty do throwError "{m} registers a default instance"
    nInstances := nInstances + stored.length
  let pinnedInstances := (registrations.map Prod.snd).flatten
  unless nInstances == pinnedInstances.length do throwError "the list of instances is not complete"
  let active := instanceExtension.getState env
  for (n, p, o) in pinnedInstances do
    let some e := active.instanceNames.find? (`AbelianWalsh ++ n) | throwError "instance {n} is not active"
    unless e.priority == p && e.synthOrder == o do
      throwError "instance {n} is active with priority {e.priority} and argument order {e.synthOrder}"
    unless getReducibilityStatusCore env (`AbelianWalsh ++ n) matches .instanceReducible do
      throwError "instance {n} has another reducibility"
  -- 9. The commands of `Check.lean`, from its text.  Lean runs this file from the directory of the package.
  let some got := sourceWords (← IO.FS.readFile "AbelianWalsh/Check.lean") | throwError "open comment in Check.lean"
  let imports := receiptImports.map fun m => ["import", toString m]
  let prints := receiptTargets.map fun n => ["#print", "axioms", toString (`AbelianWalsh ++ n)]
  unless receiptTargets.length == headlines.length && receiptTargets.eraseDups.length == headlines.length &&
      headlines.all (receiptTargets.contains ·.1) do
    throwError "the pinned commands of Check.lean do not cover the headline theorems"
  unless got == (imports ++ prints).flatten do
    throwError "the commands of Check.lean are not the pinned imports and #print axioms commands in order"
  logInfo m!"{headlines.length} statements and axiom lists matched, {matched.size} constants equal to their \
    reference copies ({nDefs} written definitions, {inductives.length} inductive types, {nProjections} \
    projections), {theorems} theorems among {owned.size} pinned constants in {modules.length} modules with \
    pinned imports, {nInstances} instance registrations and {prints.length} ordered commands of Check.lean"
  logInfo m!"SIGNATURE_AND_AXIOM_AUDIT_PASSED ({owned.size} constants, 0 forbidden axioms, 0 Classical.choice)"

end AbelianWalsh.Audit
