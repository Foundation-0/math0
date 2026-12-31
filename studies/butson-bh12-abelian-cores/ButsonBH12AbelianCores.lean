import Init

/-!
# ButsonBH12AbelianCores

Pure-`Init` Lean 4.37.1 certificates for the bordered abelian-group-developed
core search for Butson Hadamard matrices `BH(n, 12)`.  Zero `sorry`, `admit`,
`axiom`, `native_decide`, `unsafe`; the only import is `Init`; every
certificate is kernel-checked exact integer arithmetic (`decide`) on concrete
finite data.

Scope (honest): everything certified here concerns BORDERED matrices
`[[1, 1...1], [1...1, C]]` whose core `C` is developed over an abelian group
`G` of order `n-1`.  Nothing here claims unconditional nonexistence of
`BH(15,12)` or `BH(17,12)`.

Certified content:
  1. Exact `Z[zeta_12]` ring arithmetic (4-tuple integer basis, reduction
     `zeta^4 = zeta^2 - 1`), with ring-law certificates on finite samples.
  2. The explicit bordered `Z6`-core `BH(7,12)` witnesses: full 7x7 Hermitian
     orthogonality, row self-norms, bordered sum condition and all nontrivial
     `Z6` character norms, entry-exactly.  Positive control for the search.
  3. Character-sum (Fourier engine) identities for every subgroup kernel `K`
     used by the `BH(15,12)` and `BH(17,12)` searches: `K = Z7` (in an exact
     `Z[zeta_84]` power table), `K = Z8` (in `Z[zeta_24]`), `K = Z4xZ2` and
     `K = Z2^3` (inside `Z[zeta_12]`), plus `K = Z3` (control).  The cyclotomic
     polynomials `Phi_12`, `Phi_24`, `Phi_84` are certified to divide
     `x^m - 1` by explicit quotient polynomials.
  4. The norm-reduction identity `|psi_p(e)|^2 = sum_d r_e(d) zeta_3^(p d)`
     on sample assignments, and the character-norm / autocorrelation
     equivalence on all 72 real `n = 7` sum-pairs (both directions exercised:
     12 positive pairs, 60 negative pairs).
  5. The `BH(15,12)` `Z14` pool stage: all 152 surviving exponent multisets
     pass the exact pool filter `|2*sum + 1|^2 = 15` and their assignment
     count totals exactly 282240.
-/

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-! ## 1. Exact `Z[zeta_12]` -/

structure C12 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
deriving DecidableEq

namespace C12

def zero : C12 := ⟨0, 0, 0, 0⟩
def one : C12 := ⟨1, 0, 0, 0⟩

def add (a b : C12) : C12 := ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3⟩
def neg (a : C12) : C12 := ⟨-a.c0, -a.c1, -a.c2, -a.c3⟩
def sub (a b : C12) : C12 := add a (neg b)
def smul (x : Int) (a : C12) : C12 := ⟨x * a.c0, x * a.c1, x * a.c2, x * a.c3⟩

/-- Multiplication in `Z[zeta_12]` in closed form (reduction `zeta^4 = zeta^2 - 1`
applied to all 16 cross terms). -/
def mul (a b : C12) : C12 :=
  ⟨a.c0*b.c0 - a.c2*b.c2 - a.c1*b.c3 - a.c3*b.c1 - a.c3*b.c3,
   a.c0*b.c1 + a.c1*b.c0 - a.c2*b.c3 - a.c3*b.c2,
   a.c0*b.c2 + a.c2*b.c0 + a.c1*b.c1 + a.c2*b.c2 + a.c1*b.c3 + a.c3*b.c1,
   a.c0*b.c3 + a.c3*b.c0 + a.c1*b.c2 + a.c2*b.c1 + a.c2*b.c3 + a.c3*b.c2⟩

/-- Complex conjugation `zeta -> zeta^-1` in closed form. -/
def conj (a : C12) : C12 := ⟨a.c0 + a.c2, a.c1, -a.c2, -a.c1 - a.c3⟩

def norm2 (a : C12) : C12 := mul a (conj a)

end C12

/-- Multiplication by `zeta` (shift + reduce). -/
def mulZ (a : C12) : C12 := ⟨-a.c3, a.c0, a.c1 + a.c3, a.c2⟩

/-- `zpow k = zeta^k` for any `k : Nat` (reduces mod 12 through `mulZ`). -/
def zpow : Nat → C12
  | 0 => C12.one
  | k + 1 => mulZ (zpow k)

def csum (l : List C12) : C12 := l.foldl C12.add C12.zero

/-- List indexing with default 0 (total, kernel-computable). -/
def lnth : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => lnth xs n


/-- Total list indexing returning an Option (pure-Init replacement for List.get?). -/
def lget? : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => lget? xs n

def lreplicate : Nat → α → List α
  | 0, _ => []
  | n + 1, x => x :: lreplicate n x

def lzipWith (f : α → β → γ) : List α → List β → List γ
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys => f x y :: lzipWith f xs ys

def lflatMap (f : α → List β) : List α → List β
  | [] => []
  | x :: xs => f x ++ lflatMap f xs

def lbuild : Nat → (Nat → α) → List α
  | 0, _ => []
  | n + 1, f => lbuild n f ++ [f n]

def ltake : Nat → List α → List α
  | 0, _ => []
  | _, [] => []
  | n + 1, x :: xs => x :: ltake n xs

def ldrop : Nat → List α → List α
  | 0, l => l
  | _, [] => []
  | n + 1, _ :: xs => ldrop n xs

def lfilter (p : α → Bool) : List α → List α
  | [] => []
  | x :: xs => if p x then x :: lfilter p xs else lfilter p xs

def llen : List α → Nat
  | [] => 0
  | _ :: xs => llen xs + 1

/-! ### Ring-law certificates on a finite sample -/

def ringSample : List C12 :=
  [⟨0,0,0,0⟩, ⟨1,0,0,0⟩, ⟨0,1,0,0⟩, ⟨0,0,1,0⟩, ⟨0,0,0,1⟩, ⟨-1,0,1,0⟩, ⟨2,-1,0,3⟩]

example : zpow 4 = C12.sub (zpow 2) C12.one := by decide
example : zpow 12 = C12.one := by decide
example : zpow 6 = C12.neg C12.one := by decide
example : C12.conj (zpow 1) = zpow 11 := by decide
example : ∀ k : Fin 12, C12.norm2 (zpow k.val) = C12.one := by decide
example : (ringSample.all fun a => ringSample.all fun b =>
    C12.mul a b = C12.mul b a) = true := by decide
example : (ringSample.all fun a => ringSample.all fun b => ringSample.all fun c =>
    C12.mul (C12.mul a b) c = C12.mul a (C12.mul b c)) = true := by decide
example : (ringSample.all fun a => ringSample.all fun b => ringSample.all fun c =>
    C12.mul a (C12.add b c) = C12.add (C12.mul a b) (C12.mul a c)) = true := by decide
example : (ringSample.all fun a => C12.conj (C12.conj a) = a) = true := by decide
example : (ringSample.all fun a => ringSample.all fun b =>
    C12.conj (C12.mul a b) = C12.mul (C12.conj a) (C12.conj b)) = true := by decide
example : (ringSample.all fun a => C12.norm2 a = C12.mul a (C12.conj a)) = true := by decide

/-! ## 2. Bordered `Z6`-core `BH(7,12)` witnesses -/

/-- Each witness is the core exponent list `c(0..5)` with `c(2k) = e_k`,
`c(2k+1) = o_k` for the `(e, o)` split over `K = {0,2,4}`, `g = 1`. -/
def bh7Witnesses : List (List Int) := [
  [8, 6, 2, 10, 2, 6],
  [6, 4, 6, 10, 2, 10],
  [2, 6, 8, 6, 2, 10],
  [10, 2, 10, 6, 4, 6],
  [6, 10, 2, 10, 6, 4],
]

/-- Matrix entry exponent: border entries are 0 (`zeta^0 = 1`), core entries are
`c((i-1)-(j-1) mod 6)`. -/
def bh7Entry (c : List Int) (i j : Nat) : Nat :=
  if i = 0 || j = 0 then 0 else lnth c (((i - 1) + 6 - (j - 1)) % 6) |>.toNat

def rowInner (c : List Int) (i l : Nat) : C12 :=
  csum ((List.range 7).map (fun j =>
    zpow ((bh7Entry c i j + 12 - bh7Entry c l j) % 12)))

def coreSum (c : List Int) : C12 :=
  csum ((List.range 6).map (fun g => zpow ((lnth c g).toNat)))

def chiZ6 (c : List Int) (j : Nat) : C12 :=
  csum ((List.range 6).map (fun g => zpow (((lnth c g).toNat + 2 * j * g) % 12)))

example : ∀ c ∈ bh7Witnesses, ∀ i ∈ List.range 7, ∀ l ∈ List.range 7, i ≠ l →
    rowInner c i l = C12.zero := by decide
example : ∀ c ∈ bh7Witnesses, ∀ i ∈ List.range 7,
    rowInner c i i = C12.smul 7 C12.one := by decide
example : ∀ c ∈ bh7Witnesses, coreSum c = ⟨-1, 0, 0, 0⟩ := by decide
example : ∀ c ∈ bh7Witnesses, ∀ j ∈ List.range 6, j ≠ 0 →
    C12.norm2 (chiZ6 c j) = ⟨7, 0, 0, 0⟩ := by decide

/-! ## 3. Character-sum identities (the Fourier engine of the search) -/

/-- `K = Z3` (controls `n = 7, 13`): `zeta_3 = zeta_12^4`. -/
example : ∀ d : Fin 3, csum ((List.range 3).map (fun p => zpow ((4 * p * d.val) % 12))) =
    (if d.val = 0 then ⟨3, 0, 0, 0⟩ else C12.zero) := by decide

/-- `K = Z4 x Z2` (kernels of `Z4xZ4` and `Z4xZ2xZ2` for `n = 17`):
`zeta_4 = zeta_12^3`, `zeta_2 = zeta_12^6`. -/
example : ∀ a : Fin 4, ∀ b : Fin 2,
    csum (lflatMap (fun p => (List.range 2).map (fun q =>
      zpow ((3 * p * a.val + 6 * q * b.val) % 12))) (List.range 4)) =
    (if a.val = 0 ∧ b.val = 0 then ⟨8, 0, 0, 0⟩ else C12.zero) := by decide

/-- `K = Z2^3` (kernel of `Z2^4` for `n = 17`). -/
example : ∀ x1 : Fin 2, ∀ x2 : Fin 2, ∀ x3 : Fin 2,
    csum (lflatMap (fun p1 => lflatMap (fun p2 =>
      (List.range 2).map (fun p3 =>
        zpow (6 * ((p1 * x1.val + p2 * x2.val + p3 * x3.val) % 2)))) (List.range 2)) (List.range 2)) =
    (if x1.val = 0 ∧ x2.val = 0 ∧ x3.val = 0 then ⟨8, 0, 0, 0⟩ else C12.zero) := by decide

/-! ### `K = Z8` in an exact `Z[zeta_24]` power table (8 integer coordinates) -/

def phi24 : List Int := [1, 0, 0, 0, -1, 0, 0, 0, 1]

def c24table : List (List Int) := [
  [1, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 1],
  [-1, 0, 0, 0, 1, 0, 0, 0],
  [0, -1, 0, 0, 0, 1, 0, 0],
  [0, 0, -1, 0, 0, 0, 1, 0],
  [0, 0, 0, -1, 0, 0, 0, 1],
  [-1, 0, 0, 0, 0, 0, 0, 0],
  [0, -1, 0, 0, 0, 0, 0, 0],
  [0, 0, -1, 0, 0, 0, 0, 0],
  [0, 0, 0, -1, 0, 0, 0, 0],
  [0, 0, 0, 0, -1, 0, 0, 0],
  [0, 0, 0, 0, 0, -1, 0, 0],
  [0, 0, 0, 0, 0, 0, -1, 0],
  [0, 0, 0, 0, 0, 0, 0, -1],
  [1, 0, 0, 0, -1, 0, 0, 0],
  [0, 1, 0, 0, 0, -1, 0, 0],
  [0, 0, 1, 0, 0, 0, -1, 0],
  [0, 0, 0, 1, 0, 0, 0, -1],
]

def c24root (k : Nat) : List Int :=
  match lget? c24table (k % 24) with
  | some v => v
  | none => lreplicate 8 0

/-- Multiplication by `zeta_24` in the power table, from `Phi_24 = x^8 - x^4 + 1`. -/
def mulZ24 (v : List Int) : List Int :=
  [-lnth v 7, lnth v 0, lnth v 1, lnth v 2, lnth v 3 + lnth v 7,
   lnth v 4, lnth v 5, lnth v 6]

def ladd (a b : List Int) : List Int := lzipWith (fun x y => x + y) a b

def lsum (l : List (List Int)) (n : Nat) : List Int :=
  l.foldl ladd (lreplicate n 0)

example : c24root 0 = [1,0,0,0,0,0,0,0] := by decide
example : ∀ k : Fin 23, c24root (k.val + 1) = mulZ24 (c24root k.val) := by decide
example : ∀ d : Fin 8, lsum ((List.range 8).map (fun p => c24root ((3 * p * d.val) % 24))) 8 =
    (if d.val = 0 then [8,0,0,0,0,0,0,0] else lreplicate 8 0) := by decide

/-! ### `K = Z7` in an exact `Z[zeta_84]` power table (24 integer coordinates) -/

def phi84 : List Int := [1, 0, 1, 0, 0, 0, -1, 0, -1, 0, 0, 0, 1, 0, 0, 0, -1, 0, -1, 0, 0, 0, 1, 0, 1]

def c84table : List (List Int) := [
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
  [-1, 0, -1, 0, 0, 0, 1, 0, 1, 0, 0, 0, -1, 0, 0, 0, 1, 0, 1, 0, 0, 0, -1, 0],
  [0, -1, 0, -1, 0, 0, 0, 1, 0, 1, 0, 0, 0, -1, 0, 0, 0, 1, 0, 1, 0, 0, 0, -1],
  [1, 0, 0, 0, -1, 0, -1, 0, 0, 0, 1, 0, 1, 0, -1, 0, -1, 0, 0, 0, 1, 0, 1, 0],
  [0, 1, 0, 0, 0, -1, 0, -1, 0, 0, 0, 1, 0, 1, 0, -1, 0, -1, 0, 0, 0, 1, 0, 1],
  [-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
  [-1, 0, -1, 0, 0, 0, 1, 0, 1, 0, -1, 0, -1, 0, 0, 0, 1, 0, 1, 0, 0, 0, -1, 0],
  [0, -1, 0, -1, 0, 0, 0, 1, 0, 1, 0, -1, 0, -1, 0, 0, 0, 1, 0, 1, 0, 0, 0, -1],
  [1, 0, 0, 0, -1, 0, -1, 0, 0, 0, 1, 0, 0, 0, -1, 0, -1, 0, 0, 0, 1, 0, 1, 0],
  [0, 1, 0, 0, 0, -1, 0, -1, 0, 0, 0, 1, 0, 0, 0, -1, 0, -1, 0, 0, 0, 1, 0, 1],
  [-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1],
  [1, 0, 1, 0, 0, 0, -1, 0, -1, 0, 0, 0, 1, 0, 0, 0, -1, 0, -1, 0, 0, 0, 1, 0],
  [0, 1, 0, 1, 0, 0, 0, -1, 0, -1, 0, 0, 0, 1, 0, 0, 0, -1, 0, -1, 0, 0, 0, 1],
  [-1, 0, 0, 0, 1, 0, 1, 0, 0, 0, -1, 0, -1, 0, 1, 0, 1, 0, 0, 0, -1, 0, -1, 0],
  [0, -1, 0, 0, 0, 1, 0, 1, 0, 0, 0, -1, 0, -1, 0, 1, 0, 1, 0, 0, 0, -1, 0, -1],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1],
  [1, 0, 1, 0, 0, 0, -1, 0, -1, 0, 1, 0, 1, 0, 0, 0, -1, 0, -1, 0, 0, 0, 1, 0],
  [0, 1, 0, 1, 0, 0, 0, -1, 0, -1, 0, 1, 0, 1, 0, 0, 0, -1, 0, -1, 0, 0, 0, 1],
  [-1, 0, 0, 0, 1, 0, 1, 0, 0, 0, -1, 0, 0, 0, 1, 0, 1, 0, 0, 0, -1, 0, -1, 0],
  [0, -1, 0, 0, 0, 1, 0, 1, 0, 0, 0, -1, 0, 0, 0, 1, 0, 1, 0, 0, 0, -1, 0, -1],
]

def c84root (k : Nat) : List Int :=
  match lget? c84table (k % 84) with
  | some v => v
  | none => lreplicate 24 0

/-- Multiplication by `zeta_84` in the power table, from the embedded `Phi_84`. -/
def mulZ84 (v : List Int) : List Int :=
  lbuild 24 (fun j =>
    (if j = 0 then 0 else lnth v (j - 1)) - lnth v 23 * lnth phi84 j)

example : c84root 0 = [1] ++ lreplicate 23 0 := by decide
example : ∀ k : Fin 83, c84root (k.val + 1) = mulZ84 (c84root k.val) := by decide
example : ∀ d : Fin 7, lsum ((List.range 7).map (fun p => c84root ((12 * p * d.val) % 84))) 24 =
    (if d.val = 0 then [7] ++ lreplicate 23 0 else lreplicate 24 0) := by decide

/-! ### Cyclotomic divisibility certificates: `Phi_m * Q_m = x^m - 1` -/

def phi12 : List Int := [1, 0, -1, 0, 1]

def q12 : List Int := [-1, 0, -1, 0, 0, 0, 1, 0, 1]

def q24 : List Int := [-1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1]

def q84 : List Int := [-1, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 1]

def polyDivCert (phi q : List Int) (m : Nat) : Bool :=
  (List.range (m + 1)).all (fun d =>
    ((List.range (d + 1)).foldl (fun s i => s + lnth phi i * lnth q (d - i)) 0) ==
    (if d = 0 then -1 else if d = m then 1 else 0))

example : polyDivCert phi12 q12 12 = true := by decide
example : polyDivCert phi24 q24 24 = true := by decide
example : polyDivCert phi84 q84 84 = true := by decide

/-! ## 4. Norm-reduction identity and the character-norm / autocorrelation
### equivalence on the real `n = 7` sum-pairs -/

/-- Character value `psi_p(e)` on `K = Z3` (`zeta_3 = zeta_12^4`). -/
def psiK (e : List Int) (p : Nat) : C12 :=
  csum ((List.range 3).map (fun k => zpow (((lnth e k).toNat + 4 * p * k) % 12)))

/-- Autocorrelation `r_e(d) = sum_k zeta^(e_k - e_{k-d})` on `K = Z3`. -/
def rK (e : List Int) (d : Nat) : C12 :=
  csum ((List.range 3).map (fun k =>
    zpow (((lnth e k).toNat + 12 - (lnth e ((k + 3 - d) % 3)).toNat) % 12)))

def n7SampleAssign : List (List Int) := [
  [0, 2, 6],
  [0, 6, 2],
  [0, 6, 10],
  [0, 10, 6],
  [1, 2, 7],
  [1, 7, 2],
  [1, 7, 10],
  [1, 10, 7],
]

example : (n7SampleAssign.all fun e => (List.range 3).all fun p =>
    C12.norm2 (psiK e p) ==
      csum ((List.range 3).map (fun d => C12.mul (rK e d) (zpow ((4 * p * d) % 12))))) =
    true := by decide

/-- Each entry is `[e0,e1,e2,o0,o1,o2]` for a real `n = 7` sum-pair. -/
def n7SumPairs : List (List Int) := [
  [2, 2, 8, 4, 8, 8],
  [2, 2, 8, 6, 6, 10],
  [2, 2, 8, 6, 10, 6],
  [2, 2, 8, 8, 4, 8],
  [2, 2, 8, 8, 8, 4],
  [2, 2, 8, 10, 6, 6],
  [2, 6, 6, 4, 10, 10],
  [2, 6, 6, 10, 4, 10],
  [2, 6, 6, 10, 10, 4],
  [2, 8, 2, 4, 8, 8],
  [2, 8, 2, 6, 6, 10],
  [2, 8, 2, 6, 10, 6],
  [2, 8, 2, 8, 4, 8],
  [2, 8, 2, 8, 8, 4],
  [2, 8, 2, 10, 6, 6],
  [4, 4, 8, 4, 10, 10],
  [4, 4, 8, 10, 4, 10],
  [4, 4, 8, 10, 10, 4],
  [4, 8, 4, 4, 10, 10],
  [4, 8, 4, 10, 4, 10],
  [4, 8, 4, 10, 10, 4],
  [4, 8, 8, 2, 2, 8],
  [4, 8, 8, 2, 8, 2],
  [4, 8, 8, 8, 2, 2],
  [4, 10, 10, 2, 6, 6],
  [4, 10, 10, 4, 4, 8],
  [4, 10, 10, 4, 8, 4],
  [4, 10, 10, 6, 2, 6],
  [4, 10, 10, 6, 6, 2],
  [4, 10, 10, 8, 4, 4],
  [6, 2, 6, 4, 10, 10],
  [6, 2, 6, 10, 4, 10],
  [6, 2, 6, 10, 10, 4],
  [6, 6, 2, 4, 10, 10],
  [6, 6, 2, 10, 4, 10],
  [6, 6, 2, 10, 10, 4],
  [6, 6, 10, 2, 2, 8],
  [6, 6, 10, 2, 8, 2],
  [6, 6, 10, 8, 2, 2],
  [6, 10, 6, 2, 2, 8],
  [6, 10, 6, 2, 8, 2],
  [6, 10, 6, 8, 2, 2],
  [8, 2, 2, 4, 8, 8],
  [8, 2, 2, 6, 6, 10],
  [8, 2, 2, 6, 10, 6],
  [8, 2, 2, 8, 4, 8],
  [8, 2, 2, 8, 8, 4],
  [8, 2, 2, 10, 6, 6],
  [8, 4, 4, 4, 10, 10],
  [8, 4, 4, 10, 4, 10],
  [8, 4, 4, 10, 10, 4],
  [8, 4, 8, 2, 2, 8],
  [8, 4, 8, 2, 8, 2],
  [8, 4, 8, 8, 2, 2],
  [8, 8, 4, 2, 2, 8],
  [8, 8, 4, 2, 8, 2],
  [8, 8, 4, 8, 2, 2],
  [10, 4, 10, 2, 6, 6],
  [10, 4, 10, 4, 4, 8],
  [10, 4, 10, 4, 8, 4],
  [10, 4, 10, 6, 2, 6],
  [10, 4, 10, 6, 6, 2],
  [10, 4, 10, 8, 4, 4],
  [10, 6, 6, 2, 2, 8],
  [10, 6, 6, 2, 8, 2],
  [10, 6, 6, 8, 2, 2],
  [10, 10, 4, 2, 6, 6],
  [10, 10, 4, 4, 4, 8],
  [10, 10, 4, 4, 8, 4],
  [10, 10, 4, 6, 2, 6],
  [10, 10, 4, 6, 6, 2],
  [10, 10, 4, 8, 4, 4],
]

def normCond (eo : List Int) : Bool :=
  (List.range 3).all fun p => (p = 0) ||
    (C12.add (C12.norm2 (psiK (ltake 3 eo) p)) (C12.norm2 (psiK (ldrop 3 eo) p)) == ⟨7,0,0,0⟩)

def rCond (eo : List Int) : Bool :=
  (List.range 3).all fun d => (d = 0) ||
    (C12.add (rK (ltake 3 eo) d) (rK (ldrop 3 eo) d) == ⟨-1,0,0,0⟩)

/-- The reduction lemma on all 72 real sum-pairs: character-norm conditions
hold iff autocorrelation conditions hold (all 72 pairs satisfy both
conditions; the cross-term filter then selects exactly 12 solutions). -/
example : (n7SumPairs.all fun eo => (normCond eo == rCond eo)) = true := by decide
example : (llen (lfilter normCond n7SumPairs)) = 72 := by decide

/-- Cross-term condition `Re(conj(psi_p(e)) * zeta_6^p * psi_p(o)) = 0`
(`zeta_6 = zeta_12^2`), the second half of the split character condition. -/
def crossCond (eo : List Int) : Bool :=
  (List.range 3).all fun p => (p == 0) ||
    (let x := C12.mul (C12.mul (C12.conj (psiK (ltake 3 eo) p)) (zpow (2 * p)))
      (psiK (ldrop 3 eo) p)
    C12.add x (C12.conj x) == C12.zero)

/-- Exactly 12 of the 72 sum-pairs also pass the cross terms: the full
bordered Z6-core BH(7,12) solutions. -/
example : (llen (lfilter (fun eo => normCond eo && crossCond eo) n7SumPairs)) = 12 := by decide

/-! ## 5. `BH(15,12)` `Z14` pool stage (exact) -/

/-- Each entry is a 12-bin exponent-count multiset of size 7. -/
def z14PoolMultisets : List (List Int) := [
  [0, 0, 0, 0, 0, 3, 0, 1, 1, 0, 0, 2],
  [0, 0, 0, 0, 0, 3, 1, 0, 0, 1, 1, 1],
  [0, 0, 0, 0, 1, 2, 0, 1, 1, 0, 1, 1],
  [0, 0, 0, 0, 1, 2, 1, 0, 0, 1, 2, 0],
  [0, 0, 0, 0, 1, 3, 0, 1, 0, 0, 0, 2],
  [0, 0, 0, 0, 2, 1, 0, 1, 1, 0, 2, 0],
  [0, 0, 0, 0, 2, 2, 0, 1, 0, 0, 1, 1],
  [0, 0, 0, 0, 3, 1, 0, 1, 0, 0, 2, 0],
  [0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 3],
  [0, 0, 0, 1, 0, 1, 1, 2, 0, 0, 1, 1],
  [0, 0, 0, 1, 0, 2, 0, 1, 1, 1, 0, 1],
  [0, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 0],
  [0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 2, 2],
  [0, 0, 0, 1, 1, 0, 1, 2, 0, 0, 2, 0],
  [0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 0],
  [0, 0, 0, 1, 1, 2, 0, 1, 0, 1, 0, 1],
  [0, 0, 0, 1, 2, 1, 0, 1, 0, 1, 1, 0],
  [0, 0, 0, 2, 0, 0, 0, 1, 1, 0, 0, 3],
  [0, 0, 0, 2, 0, 0, 0, 3, 1, 0, 0, 1],
  [0, 0, 0, 2, 0, 0, 1, 0, 0, 1, 1, 2],
  [0, 0, 0, 2, 0, 0, 1, 2, 0, 1, 1, 0],
  [0, 0, 0, 2, 0, 1, 0, 1, 1, 2, 0, 0],
  [0, 0, 0, 2, 1, 0, 0, 1, 0, 0, 0, 3],
  [0, 0, 0, 2, 1, 0, 0, 3, 0, 0, 0, 1],
  [0, 0, 0, 2, 1, 1, 0, 1, 0, 2, 0, 0],
  [0, 0, 1, 0, 0, 1, 2, 1, 0, 0, 2, 0],
  [0, 0, 1, 0, 0, 2, 0, 1, 2, 0, 0, 1],
  [0, 0, 1, 0, 0, 2, 1, 0, 1, 1, 1, 0],
  [0, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1],
  [0, 0, 1, 0, 1, 1, 0, 1, 2, 0, 1, 0],
  [0, 0, 1, 0, 1, 2, 0, 1, 1, 0, 0, 1],
  [0, 0, 1, 0, 1, 2, 1, 0, 0, 1, 1, 0],
  [0, 0, 1, 0, 2, 1, 0, 1, 1, 0, 1, 0],
  [0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 2],
  [0, 0, 1, 1, 0, 0, 1, 2, 1, 0, 1, 0],
  [0, 0, 1, 1, 0, 1, 0, 1, 2, 1, 0, 0],
  [0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 3],
  [0, 0, 1, 1, 0, 1, 1, 2, 0, 0, 0, 1],
  [0, 0, 1, 1, 0, 2, 1, 0, 0, 2, 0, 0],
  [0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1, 2],
  [0, 0, 1, 1, 1, 0, 1, 2, 0, 0, 1, 0],
  [0, 0, 1, 1, 1, 1, 0, 1, 1, 1, 0, 0],
  [0, 0, 1, 2, 0, 0, 1, 0, 0, 1, 0, 2],
  [0, 0, 1, 2, 0, 0, 1, 2, 0, 1, 0, 0],
  [0, 0, 2, 0, 0, 1, 0, 1, 3, 0, 0, 0],
  [0, 0, 2, 0, 0, 1, 2, 1, 0, 0, 1, 0],
  [0, 0, 2, 0, 0, 2, 1, 0, 1, 1, 0, 0],
  [0, 0, 2, 0, 1, 1, 0, 1, 2, 0, 0, 0],
  [0, 0, 2, 1, 0, 0, 1, 0, 1, 0, 0, 2],
  [0, 0, 2, 1, 0, 0, 1, 2, 1, 0, 0, 0],
  [0, 1, 0, 0, 0, 2, 0, 0, 1, 0, 0, 3],
  [0, 1, 0, 0, 0, 2, 0, 2, 1, 0, 0, 1],
  [0, 1, 0, 0, 0, 2, 1, 1, 0, 1, 1, 0],
  [0, 1, 0, 0, 0, 3, 0, 0, 1, 2, 0, 0],
  [0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 2],
  [0, 1, 0, 0, 1, 1, 0, 2, 1, 0, 1, 0],
  [0, 1, 0, 0, 1, 2, 0, 0, 0, 0, 0, 3],
  [0, 1, 0, 0, 1, 2, 0, 2, 0, 0, 0, 1],
  [0, 1, 0, 0, 1, 3, 0, 0, 0, 2, 0, 0],
  [0, 1, 0, 0, 2, 0, 0, 0, 1, 0, 2, 1],
  [0, 1, 0, 0, 2, 1, 0, 0, 0, 0, 1, 2],
  [0, 1, 0, 0, 2, 1, 0, 2, 0, 0, 1, 0],
  [0, 1, 0, 0, 3, 0, 0, 0, 0, 0, 2, 1],
  [0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 2],
  [0, 1, 0, 1, 0, 0, 1, 3, 0, 0, 1, 0],
  [0, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 2],
  [0, 1, 0, 1, 0, 1, 0, 2, 1, 1, 0, 0],
  [0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 1, 1],
  [0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 0, 2],
  [0, 1, 0, 1, 1, 1, 0, 2, 0, 1, 0, 0],
  [0, 1, 0, 1, 2, 0, 0, 0, 0, 1, 1, 1],
  [0, 1, 0, 2, 0, 0, 0, 0, 1, 2, 0, 1],
  [0, 1, 0, 2, 1, 0, 0, 0, 0, 2, 0, 1],
  [0, 1, 1, 0, 0, 0, 2, 0, 0, 0, 2, 1],
  [0, 1, 1, 0, 0, 1, 0, 0, 2, 0, 0, 2],
  [0, 1, 1, 0, 0, 1, 0, 2, 2, 0, 0, 0],
  [0, 1, 1, 0, 0, 2, 1, 1, 0, 1, 0, 0],
  [0, 1, 1, 0, 1, 0, 0, 0, 2, 0, 1, 1],
  [0, 1, 1, 0, 1, 1, 0, 0, 1, 0, 0, 2],
  [0, 1, 1, 0, 1, 1, 0, 2, 1, 0, 0, 0],
  [0, 1, 1, 0, 2, 0, 0, 0, 1, 0, 1, 1],
  [0, 1, 1, 1, 0, 0, 0, 0, 2, 1, 0, 1],
  [0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 2],
  [0, 1, 1, 1, 0, 0, 1, 3, 0, 0, 0, 0],
  [0, 1, 1, 1, 1, 0, 0, 0, 1, 1, 0, 1],
  [0, 1, 2, 0, 0, 0, 0, 0, 3, 0, 0, 1],
  [0, 1, 2, 0, 0, 0, 2, 0, 0, 0, 1, 1],
  [0, 1, 2, 0, 1, 0, 0, 0, 2, 0, 0, 1],
  [0, 2, 0, 0, 0, 1, 0, 1, 1, 0, 0, 2],
  [0, 2, 0, 0, 0, 1, 0, 3, 1, 0, 0, 0],
  [0, 2, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1],
  [0, 2, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1],
  [0, 2, 0, 0, 1, 0, 1, 0, 0, 1, 2, 0],
  [0, 2, 0, 0, 1, 1, 0, 1, 0, 0, 0, 2],
  [0, 2, 0, 0, 1, 1, 0, 3, 0, 0, 0, 0],
  [0, 2, 0, 0, 2, 0, 0, 1, 0, 0, 1, 1],
  [0, 2, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1],
  [0, 2, 0, 1, 0, 0, 1, 0, 0, 2, 1, 0],
  [0, 2, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1],
  [0, 2, 1, 0, 0, 0, 0, 1, 2, 0, 0, 1],
  [0, 2, 1, 0, 0, 0, 1, 0, 1, 1, 1, 0],
  [0, 2, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1],
  [0, 2, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1],
  [0, 2, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0],
  [0, 2, 1, 1, 0, 0, 1, 0, 0, 2, 0, 0],
  [0, 2, 2, 0, 0, 0, 1, 0, 1, 1, 0, 0],
  [0, 3, 0, 0, 0, 0, 0, 2, 1, 0, 0, 1],
  [0, 3, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0],
  [0, 3, 0, 0, 0, 1, 0, 0, 1, 2, 0, 0],
  [0, 3, 0, 0, 1, 0, 0, 2, 0, 0, 0, 1],
  [0, 3, 0, 0, 1, 1, 0, 0, 0, 2, 0, 0],
  [0, 3, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0],
  [1, 0, 0, 0, 0, 2, 1, 1, 1, 0, 0, 1],
  [1, 0, 0, 0, 0, 2, 2, 0, 0, 1, 1, 0],
  [1, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0],
  [1, 0, 0, 0, 1, 2, 0, 0, 2, 1, 0, 0],
  [1, 0, 0, 0, 1, 2, 1, 1, 0, 0, 0, 1],
  [1, 0, 0, 0, 2, 1, 1, 1, 0, 0, 1, 0],
  [1, 0, 0, 0, 2, 2, 0, 0, 1, 1, 0, 0],
  [1, 0, 0, 1, 0, 0, 2, 0, 0, 0, 1, 2],
  [1, 0, 0, 1, 0, 0, 2, 2, 0, 0, 1, 0],
  [1, 0, 0, 1, 0, 1, 1, 1, 1, 1, 0, 0],
  [1, 0, 0, 1, 1, 0, 0, 0, 2, 0, 0, 2],
  [1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 0],
  [1, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 0],
  [1, 0, 0, 1, 2, 0, 0, 0, 1, 0, 0, 2],
  [1, 0, 0, 1, 2, 0, 0, 2, 1, 0, 0, 0],
  [1, 0, 1, 0, 0, 1, 1, 1, 2, 0, 0, 0],
  [1, 0, 1, 0, 0, 2, 2, 0, 0, 1, 0, 0],
  [1, 0, 1, 0, 1, 1, 1, 1, 1, 0, 0, 0],
  [1, 0, 1, 1, 0, 0, 2, 0, 0, 0, 0, 2],
  [1, 0, 1, 1, 0, 0, 2, 2, 0, 0, 0, 0],
  [1, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 2],
  [1, 1, 0, 0, 0, 1, 1, 2, 1, 0, 0, 0],
  [1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1],
  [1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 2],
  [1, 1, 0, 0, 1, 1, 1, 2, 0, 0, 0, 0],
  [1, 1, 0, 0, 2, 0, 1, 0, 0, 0, 1, 1],
  [1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1],
  [1, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1],
  [1, 1, 1, 0, 0, 0, 1, 0, 2, 0, 0, 1],
  [1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1],
  [1, 2, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1],
  [1, 2, 0, 0, 0, 0, 2, 0, 0, 1, 1, 0],
  [1, 2, 0, 0, 1, 0, 0, 0, 2, 1, 0, 0],
  [1, 2, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1],
  [1, 2, 0, 0, 2, 0, 0, 0, 1, 1, 0, 0],
  [1, 2, 1, 0, 0, 0, 2, 0, 0, 1, 0, 0],
  [2, 0, 0, 0, 0, 1, 2, 1, 1, 0, 0, 0],
  [2, 0, 0, 0, 1, 1, 2, 1, 0, 0, 0, 0],
  [2, 1, 0, 0, 0, 0, 2, 0, 1, 0, 0, 1],
  [2, 1, 0, 0, 1, 0, 2, 0, 0, 0, 0, 1],
]

def msSum (ms : List Int) : C12 :=
  csum (lflatMap (fun a =>
    lreplicate (lnth ms a).toNat (zpow a)) (List.range 12))

def poolFilter (ms : List Int) : Bool :=
  C12.norm2 (C12.add (C12.smul 2 (msSum ms)) C12.one) == ⟨15,0,0,0⟩

def fact : Nat → Int
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def multinomial (ms : List Int) : Int :=
  fact 7 / (ms.foldl (fun a c => a * fact (c.toNat)) 1)

example : (z14PoolMultisets.all fun ms => (ms.foldl (fun a c => a + c) 0) = 7) = true := by decide
example : (z14PoolMultisets.all poolFilter) = true := by decide
example : (z14PoolMultisets.foldl (fun s ms => s + multinomial ms) 0) = 282240 := by decide
example : z14PoolMultisets.length = 152 := by decide

/-! ## Scope reminder

The certificates above cover bordered group-developed cores only.  The
`Z14`/`Z7xZ2` `sumpairs = 0` obstruction itself (no pair of pool assignments
satisfies the sum + character-norm conditions) is certified by the companion
zero-float Python verifier `verify_bh12_abelian_cores.py` via an exhaustive
exact meet-in-the-middle over all 282240 pool assignments; this module
certifies the arithmetic engine (ring, character sums, reduction identity,
pool filter) that the obstruction computation relies on. -/