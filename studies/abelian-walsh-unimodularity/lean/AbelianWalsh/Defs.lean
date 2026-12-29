import AbelianWalsh.Vec

/-
The definitions behind the headline theorems: Walsh sums, safety, the five-rule family, projections,
minors and the list of excluded sets.
-/

namespace AbelianWalsh

/-! ## Walsh sums and safety -/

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

/-! ## Maps and subspaces -/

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

/-! ## The five-rule family -/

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

/-! ## Projections and minors -/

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

/-! ## The excluded sets -/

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

end AbelianWalsh
