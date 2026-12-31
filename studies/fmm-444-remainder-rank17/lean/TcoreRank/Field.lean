import TcoreRank.Basic

/-!
# The field with two elements and maps from the integers

`F2` is defined from scratch with a `Lean.Grind.CommRing` instance whose axioms are checked by
`decide`. (The core instance on `Fin 2` depends on the axiom of choice.) A ring map `ℤ → R` is
recorded as an `IntHom R`; integer tensors are transported along it.
-/

namespace TcoreRank

/-- The field with two elements. -/
inductive F2 where
  | o
  | l
  deriving DecidableEq, Repr

namespace F2

/-- Addition, exclusive or. -/
def add : F2 → F2 → F2
  | o, x => x
  | l, o => l
  | l, l => o

/-- Multiplication, logical and. -/
def mul : F2 → F2 → F2
  | o, _ => o
  | l, x => x

/-- The image of a natural number. -/
def ofNat' : Nat → F2
  | 0 => o
  | n + 1 => add (ofNat' n) l

/-- The image of an integer. -/
def ofInt' : Int → F2
  | Int.ofNat n => ofNat' n
  | Int.negSucc n => ofNat' (n + 1)

/-- Powers. -/
def pow (x : F2) : Nat → F2
  | 0 => l
  | n + 1 => mul (pow x n) x

instance decForall {P : F2 → Prop} [DecidablePred P] : Decidable (∀ a, P a) :=
  if h0 : P o then
    if h1 : P l then isTrue fun a => by cases a <;> assumption
    else isFalse fun h => h1 (h l)
  else isFalse fun h => h0 (h o)

instance : Add F2 := ⟨add⟩
instance : Mul F2 := ⟨mul⟩
instance : Neg F2 := ⟨fun x => x⟩
instance : Sub F2 := ⟨add⟩
instance (n : Nat) : OfNat F2 n := ⟨ofNat' n⟩
instance : NatCast F2 := ⟨ofNat'⟩
instance : IntCast F2 := ⟨ofInt'⟩
instance : SMul Nat F2 := ⟨fun n x => mul (ofNat' n) x⟩
instance : SMul Int F2 := ⟨fun n x => mul (ofInt' n) x⟩
instance : HPow F2 Nat F2 := ⟨pow⟩

theorem intCast_neg' : ∀ i : Int, ofInt' (-i) = ofInt' i
  | Int.ofNat 0 => rfl
  | Int.ofNat (_ + 1) => rfl
  | Int.negSucc _ => rfl

instance commRing : Lean.Grind.CommRing F2 where
  add_zero := by decide
  add_comm := by decide
  add_assoc := by decide
  mul_assoc := by decide
  mul_one := by decide
  one_mul := by decide
  left_distrib := by decide
  right_distrib := by decide
  zero_mul := by decide
  mul_zero := by decide
  pow_zero := fun _ => rfl
  pow_succ := fun _ _ => rfl
  ofNat_succ := fun _ => rfl
  ofNat_eq_natCast := fun _ => rfl
  nsmul_eq_natCast_mul := fun _ _ => rfl
  neg_add_cancel := by decide
  sub_eq_add_neg := by decide
  neg_zsmul := fun i a => by
    show mul (ofInt' (-i)) a = mul (ofInt' i) a
    rw [intCast_neg']
  zsmul_natCast_eq_nsmul := fun _ _ => rfl
  intCast_ofNat := fun _ => rfl
  intCast_neg := intCast_neg'
  mul_comm := by decide

end F2

open Lean.Grind

/-- A ring map from the integers. Any commutative ring has one. -/
structure IntHom (R : Type) [CommRing R] where
  f : Int → R
  map_zero : f 0 = 0
  map_add : ∀ a b, f (a + b) = f a + f b
  map_mul : ∀ a b, f (a * b) = f a * f b

/-- The identity of the integers. -/
def IntHom.id : IntHom Int := ⟨fun z => z, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- Reduction modulo two. -/
def mod2 (z : Int) : F2 := if z % 2 = 0 then .o else .l

theorem emod_two_cases (a : Int) : a % 2 = 0 ∨ a % 2 = 1 := by
  have h0 : 0 ≤ a % 2 := Int.emod_nonneg a (by decide)
  have h1 : a % 2 < 2 := Int.emod_lt_of_pos a (by decide)
  match h : a % 2, h0, h1 with
  | 0, _, _ => exact Or.inl rfl
  | 1, _, _ => exact Or.inr rfl
  | Int.ofNat (n + 2), _, h1 => exact absurd h1 (by
      intro hlt
      have : (n + 2 : Nat) < 2 := Int.ofNat_lt.mp hlt
      exact Nat.not_succ_le_zero n (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ this)))
  | Int.negSucc _, h0, _ => exact absurd h0 (by intro h; cases h)

theorem mod2_eq (a : Int) : mod2 a = mod2 (a % 2) := by
  unfold mod2
  rw [Int.emod_emod_of_dvd a (Int.dvd_refl 2)]

/-- Reduction modulo two is a ring map. -/
def IntHom.mod2 : IntHom F2 where
  f := TcoreRank.mod2
  map_zero := rfl
  map_add a b := by
    rw [mod2_eq (a + b), Int.add_emod, mod2_eq a, mod2_eq b]
    rcases emod_two_cases a with ha | ha <;> rcases emod_two_cases b with hb | hb <;>
      rw [ha, hb] <;> rfl
  map_mul a b := by
    rw [mod2_eq (a * b), Int.mul_emod, mod2_eq a, mod2_eq b]
    rcases emod_two_cases a with ha | ha <;> rcases emod_two_cases b with hb | hb <;>
      rw [ha, hb] <;> rfl

section Transport

variable {R : Type} [CommRing R]

theorem IntHom.map_fsum (φ : IntHom R) : ∀ (n : Nat) (g : Fin n → Int),
    φ.f (fsum n g) = fsum n (fun i => φ.f (g i))
  | 0, _ => φ.map_zero
  | n + 1, g => by
    rw [fsum_succ, fsum_succ, ← IntHom.map_fsum φ n]
    exact φ.map_add _ _

/-- An integer tensor transported to `R`. -/
def mapT {a b c : Nat} (φ : IntHom R) (T : Tensor Int a b c) : Tensor R a b c :=
  fun i j l => φ.f (T i j l)

/-- An integer matrix transported to `R`. -/
def mapM {n m : Nat} (φ : IntHom R) (L : Fin m → Fin n → Int) : Fin m → Fin n → R :=
  fun i j => φ.f (L i j)

theorem mapT_contract {a b c a' b' c' : Nat} (φ : IntHom R) (L₁ : Fin a' → Fin a → Int)
    (L₂ : Fin b' → Fin b → Int) (L₃ : Fin c' → Fin c → Int) (T : Tensor Int a b c) :
    mapT φ (contract L₁ L₂ L₃ T) = contract (mapM φ L₁) (mapM φ L₂) (mapM φ L₃) (mapT φ T) := by
  funext i j l
  simp only [mapT, mapM, contract, contract1, contract2, contract3, IntHom.map_fsum, φ.map_mul]

/-- Integer decompositions transport to every commutative ring. -/
theorem HasRank.map {a b c k : Nat} (φ : IntHom R) {T : Tensor Int a b c} (h : HasRank T k) :
    HasRank (mapT φ T) k := by
  obtain ⟨u, v, w, e⟩ := h
  refine ⟨fun r i => φ.f (u r i), fun r j => φ.f (v r j), fun r l => φ.f (w r l),
    fun i j l => ?_⟩
  simp only [mapT, e, IntHom.map_fsum, φ.map_mul]

end Transport

end TcoreRank
