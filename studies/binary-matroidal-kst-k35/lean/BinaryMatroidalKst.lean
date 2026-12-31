/-
BinaryMatroidalKst: pure-Init Lean 4.37.1 formalization of the binary matroidal
KST certification for A_m = {(x, y, x^3 + x y^2 + y^3) : x,y in F_{2^m}} subset F_2^{3m}.

import Init ONLY. No Std, no Mathlib, no external dependencies.
No sorry/admit/axiom/native_decide/unsafe/implemented_by/partial anywhere.
All finite computations are proved by kernel `decide`.

Mathematical summary (verified exhaustively in Python, see
../verify_matroidal_kst_f2.py; all constants re-verified before formalization):

  f(x,y) = x^3 + x y^2 + y^3 over F_{2^m};  D_{(a,b)} f(x,y) = f(x+a,y+b) + f(x,y)
         = a x^2 + (a+b) y^2 + (a^2+b^2) x + b^2 y + f(a,b)   (char 2, Module B1)
  The projective conic D_{(a,b)}f = gamma is singular iff a^5 + a^4 b + b^5 = 0,
  iff (for b != 0) t = a/b satisfies t^5 + t^4 + 1 = 0.
  Over F_2:  t^5 + t^4 + 1 = (t^2 + t + 1)(t^3 + t + 1)   (Module A1)
  Roots of t^2+t+1 lie in F_{2^m} iff 2|m; roots of t^3+t+1 iff 3|m (Module A3,
  Frobenius orbits).  Hence gcd(m,6)=1 => no degenerate direction => every
  derivative conic is smooth/irreducible => two distinct shifts share <= 4
  solutions (Bezout) => A_m contains no faithful linear copy of Vec_2[K_{3,5}]
  (faithful = vertex labels F_2-linearly independent), while |A_m| = 2^{2m} =
  2^{2n/3} with n = 3m.  Module C certifies the finite-field witnesses and the
  sharpness counter-witnesses (m=4 fails: faithful K_{3,9} exists).
-/

import Init

/-! ## Module A: F_2 polynomial arithmetic (Nat bitmasks), factorization,
   irreducibility, Frobenius obstruction -/

/- F_2 polynomials as Nat bitmasks: bit i of n = coefficient of t^i.
   t^5+t^4+1 = 0b110001 = 49;  t^2+t+1 = 7;  t^3+t+1 = 11;  t = 2;  t+1 = 3. -/

/-- Degree (position of highest set bit) of a bitmask polynomial, by fuel-bounded
    structural recursion (fuel 1024 covers every number used in this file). -/
def bitDegGo : Nat → Nat → Nat
  | 0, _ => 0
  | fuel+1, a => if a ≤ 1 then 0 else 1 + bitDegGo fuel (a >>> 1)

def bitDeg (a : Nat) : Nat := bitDegGo 1024 a

/-- Carry-less multiply, mirroring
    `clMul a b = if b==0 then 0 else (if b&1==1 then a else 0) ^ clMul (a<<1) (b>>1)`.
    Fuel b+1 exceeds the bit length of b, so the loop always terminates. -/
def clMulGo : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel+1, a, b =>
    if b == 0 then 0
    else (if (b &&& 1) == 1 then a else 0) ^^^ clMulGo fuel (a <<< 1) (b >>> 1)

def clMul (a b : Nat) : Nat := clMulGo (b + 1) a b

/-- Carry-less remainder: repeatedly xor the shifted divisor while the degree
    allows.  Each step strictly decreases `a` (the top bit is cleared and no
    higher bit is set), so fuel a+1 suffices.  Never called with b = 0. -/
def clRemGo (b : Nat) : Nat → Nat → Nat
  | 0, a => a
  | fuel+1, a =>
    if a == 0 then 0
    else if bitDeg b ≤ bitDeg a then
      clRemGo b fuel (a ^^^ (b <<< (bitDeg a - bitDeg b)))
    else a

def clRem (a b : Nat) : Nat := clRemGo b (a + 1) a

/-! ### A1: factorization t^5+t^4+1 = (t^2+t+1)(t^3+t+1) over F_2 -/

theorem factorization : clMul 7 11 = 49 := by decide

/-! ### A2: irreducibility of 7 = t^2+t+1 and 11 = t^3+t+1 over F_2.
    A degree-2 (resp. degree-3) polynomial over F_2 is irreducible iff it has no
    root in F_2 and (for degree 3) no monic degree-2 divisor... precisely: any
    factorization of a degree-d polynomial has a monic factor of degree <= d/2,
    so enumerating monic divisors of degree 1..d/2 suffices.  For 7 the only
    monic divisors of degree 1 are t=2 and t+1=3; for 11 they are 2, 3 (degree 1)
    and 4,5,6,7 (monic degree 2). -/

theorem irred_7 : ¬(clRem 7 2 = 0) ∧ ¬(clRem 7 3 = 0) := by decide

theorem irred_11 : ¬(clRem 11 2 = 0) ∧ ¬(clRem 11 3 = 0) ∧ ¬(clRem 11 4 = 0) ∧
    ¬(clRem 11 5 = 0) ∧ ¬(clRem 11 6 = 0) ∧ ¬(clRem 11 7 = 0) := by decide

/-- Monic polynomials of degree d as bitmasks: (1<<<d) ||| low for low < 2^d. -/
def monicOfDeg (d : Nat) : List Nat :=
  (List.range (1 <<< d)).map (fun low => (1 <<< d) ||| low)

/-- Irreducibility of a degree-m modulus by exhaustive monic-divisor enumeration
    (degrees 1..m/2), plus a degree check. -/
def irreducibleByEnum (p m : Nat) : Bool :=
  (bitDeg p == m) &&
  ((List.range (m / 2)).map (fun i => i + 1)).all (fun d =>
    (monicOfDeg d).all (fun g => !(clRem p g == 0)))

/-- The GF(2^m) moduli used in Module C, certified irreducible by enumeration:
    m=2: 0b111=7, m=3: 0b1011=11, m=4: 0b10011=19, m=5: 0b100101=37. -/
theorem irred_modulus_m2 : irreducibleByEnum 7 2 = true := by decide
theorem irred_modulus_m3 : irreducibleByEnum 11 3 = true := by decide
theorem irred_modulus_m4 : irreducibleByEnum 19 4 = true := by decide
theorem irred_modulus_m5 : irreducibleByEnum 37 5 = true := by decide

/-! ### A3: Frobenius orbit sequences (root-field obstruction).

    s_p(k) = t^(2^k) mod p, computed by repeated squaring starting from t = 2.
    Interpretation: p has a root in F_{2^m}  iff  t^(2^m) ≡ t (mod p)
    iff s_p(m) = 2 (since t = 2 as a bitmask and deg t < deg p). -/

def s7 : Nat → Nat
  | 0 => 2
  | k+1 => clRem (clMul (s7 k) (s7 k)) 7

def s11 : Nat → Nat
  | 0 => 2
  | k+1 => clRem (clMul (s11 k) (s11 k)) 11

/-- Orbit of t modulo t^2+t+1 has period 2: t -> t+1 -> t
    (clRem (clMul 2 2) 7 = 3, clRem (clMul 3 3) 7 = 2). -/
theorem s7_eq : ∀ k, s7 k = if k % 2 = 0 then 2 else 3 := by
  intro k
  induction k with
  | zero => decide
  | succ k ih =>
    simp only [s7]
    rw [ih]
    by_cases h : k % 2 = 0
    · simp [h]
      have hstep : clRem (clMul 2 2) 7 = 3 := by decide
      rw [hstep]
      have hmod : (k + 1) % 2 = 1 := by omega
      simp [hmod]
    · simp [h]
      have hstep : clRem (clMul 3 3) 7 = 2 := by decide
      rw [hstep]
      have hmod : (k + 1) % 2 = 0 := by omega
      simp [hmod]

/-- Orbit of t modulo t^3+t+1 has period 3: t -> t^2 -> t^2+t -> t
    (t^7 = 1 mod (t^3+t+1); clRem (clMul 2 2) 11 = 4, clRem (clMul 4 4) 11 = 6,
    clRem (clMul 6 6) 11 = 2). -/
theorem s11_eq : ∀ k, s11 k = if k % 3 = 0 then 2 else (if k % 3 = 1 then 4 else 6) := by
  intro k
  induction k with
  | zero => decide
  | succ k ih =>
    simp only [s11]
    rw [ih]
    by_cases h0 : k % 3 = 0
    · simp [h0]
      have hstep : clRem (clMul 2 2) 11 = 4 := by decide
      rw [hstep]
      have hmod : (k + 1) % 3 = 1 := by omega
      simp [hmod]
    · by_cases h1 : k % 3 = 1
      · simp [h1]
        have hstep : clRem (clMul 4 4) 11 = 6 := by decide
        rw [hstep]
        have hmod : (k + 1) % 3 = 2 := by omega
        simp [hmod]
      · have h2 : k % 3 = 2 := by
          have hlt := Nat.mod_lt k (by decide : 0 < 3)
          omega
        simp [h2]
        have hstep : clRem (clMul 6 6) 11 = 2 := by decide
        rw [hstep]
        have hmod : (k + 1) % 3 = 0 := by omega
        simp [hmod]

/-- Root-field obstruction: when m is odd and 3 ∤ m (i.e. gcd(m,6)=1), neither
    t^2+t+1 nor t^3+t+1 has a root in F_{2^m}: s7 m ≠ 2 and s11 m ≠ 2.
    Hence no direction (a,b) is degenerate (a^5+a^4 b+b^5 = b^5*(t^5+t^4+1) with
    t = a/b can only vanish if t^5+t^4+1 has a root in F_{2^m}), every derivative
    conic is smooth hence irreducible, and two distinct shifts share <= 4
    solutions by Bezout — the K_{3,5}-freeness mechanism. -/
theorem frobenius_obstruction : ∀ m, m % 2 = 1 → ¬(m % 3 = 0) → ¬(s7 m = 2) ∧ ¬(s11 m = 2) := by
  intro m h2 h3
  have h7 := s7_eq m
  have h11 := s11_eq m
  constructor
  · rw [h7]
    have hz : ¬(m % 2 = 0) := by omega
    simp [hz]
  · rw [h11]
    simp [h3]
    by_cases h1 : m % 3 = 1 <;> simp [h1]

/-- Bridge (corrected form): the orbit value IS the remainder of t^(2^m):
    clRem (t^(2^m)) p = s_p(m), checked for m <= 5 (2^m <= 32 keeps the kernel
    computation small; the spec's optional m <= 8 extension was trimmed to
    protect the 30s leanchecker budget). -/
theorem a3_bridge_pure_7 : ∀ m ∈ List.range 6, clRem (1 <<< (2 ^ m)) 7 = s7 m := by decide
theorem a3_bridge_pure_11 : ∀ m ∈ List.range 6, clRem (1 <<< (2 ^ m)) 11 = s11 m := by decide

/-- Bridge, root-condition form: p divides t^(2^m) + t  iff  s_p(m) = 2
    (i.e. p has a root in F_{2^m}).  Note polynomial addition is XOR (^^^);
    the spec's `|||` form is only equivalent for m >= 1 and is wrong at m = 0. -/
theorem a3_bridge_root_7 : ∀ m ∈ List.range 6, (clRem ((1 <<< (2 ^ m)) ^^^ 2) 7 == 0) == (s7 m == 2) := by decide
theorem a3_bridge_root_11 : ∀ m ∈ List.range 6, (clRem ((1 <<< (2 ^ m)) ^^^ 2) 11 == 0) == (s11 m == 2) := by decide

/-! ## Module B: char-2 algebraic identities, symbolic over F_2[a,b,x,y] / F_2[t,b,x,y].

    Multivariate polynomials over F_2 in 4 variables as `List Nat` of packed
    monomials, kept sorted ascending and duplicate-free after every operation.
    Exponents (e0,e1,e2,e3) are packed base-16 as e0 + 16*e1 + 256*e2 + 4096*e3;
    every exponent digit stays below 16 in this formalization (max digit is 5,
    in B2), so plain Nat addition of packed codes never carries across digits. -/

/-- Insertion into a sorted-ascending list (structural). -/
def insertSorted (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b::l => if a ≤ b then a::b::l else b :: insertSorted a l

/-- Merge sort via structural insertion sort (own sort; no Std/Mathlib). -/
def sortList : List Nat → List Nat
  | [] => []
  | a::l => insertSorted a (sortList l)

/-- Cancel adjacent duplicates in a SORTED list (characteristic 2: pairs cancel).
    Requires sorted input; `normalize` below sorts first. -/
def cancelAdj : List Nat → List Nat
  | [] => []
  | [a] => [a]
  | a::b::l => if a == b then cancelAdj l else a :: cancelAdj (b::l)

/-- Sort + duplicate-cancel: the normal form of a multiset of monomials mod 2. -/
def normalize (l : List Nat) : List Nat := cancelAdj (sortList l)

/-- mvAdd: merge-xor of two normal forms (duplicates cancel, char 2). -/
def mvAdd (l1 l2 : List Nat) : List Nat := normalize (l1 ++ l2)

/-- All pairwise packed-code sums (exponent-wise addition, no digit carries). -/
def pairwiseSum : List Nat → List Nat → List Nat
  | [], _ => []
  | a::as, l2 => (l2.map (fun b => a + b)) ++ pairwiseSum as l2

/-- mvMul: all pairwise packed-code sums, then sort + dedup-xor. -/
def mvMul (l1 l2 : List Nat) : List Nat := normalize (pairwiseSum l1 l2)

/-- mvPow by repeated mvMul. -/
def mvPow : List Nat → Nat → List Nat
  | _, 0 => [0]
  | p, n+1 => mvMul (mvPow p n) p

/-- Variables: mvVar i = [16^i] (packed exponent vector with e_i = 1). -/
def mvVar (i : Nat) : List Nat :=
  match i with
  | 0 => [1]
  | 1 => [16]
  | 2 => [256]
  | 3 => [4096]
  | _ => [0]

/-- The constant polynomial 1 = [0]; 0 = []. -/
def mvOne : List Nat := [0]

/-- f X Y = X^3 + X*Y^2 + Y^3 (symbolic, over F_2). -/
def mvF (X Y : List Nat) : List Nat :=
  mvAdd (mvAdd (mvPow X 3) (mvMul X (mvPow Y 2))) (mvPow Y 3)

/-! ### B1: derivative identity (variables a=0, b=1, x=2, y=3).
    f(x+a, y+b) + f(x,y) = a*x^2 + (a+b)*y^2 + (a^2+b^2)*x + b^2*y + f(a,b).
    Valid in every char-2 ring; all exponents <= 3, packing safe. -/

def b1LHS : List Nat :=
  mvAdd (mvF (mvAdd (mvVar 2) (mvVar 0)) (mvAdd (mvVar 3) (mvVar 1)))
        (mvF (mvVar 2) (mvVar 3))

def b1RHS : List Nat :=
  let a := mvVar 0; let b := mvVar 1; let x := mvVar 2; let y := mvVar 3
  mvAdd (mvAdd (mvAdd (mvAdd
    (mvMul a (mvPow x 2))
    (mvMul (mvAdd a b) (mvPow y 2)))
    (mvMul (mvAdd (mvPow a 2) (mvPow b 2)) x))
    (mvMul (mvPow b 2) y))
    (mvF a b)

theorem b1_derivative_identity : b1LHS = b1RHS := by decide

/-! ### B2: line-splitting identity (variables t=0, b=1, x=2, y=3).
    With Q = t*b*x^2 + (t+1)*b*y^2 + (t^2*b^2 + b^2)*x + b^2*y  (the gamma-free
    part of D_{(a,b)}f for a := t*b) and B = (t+1)^2*x + y:
        Q + b*(t+1)*B^2 + b^2*B = b*x^2*(t^5+t^4+1).
    Consequence: when t^5+t^4+1 = 0, Q = B*(b*(t+1)*B + b^2) — the derivative
    conic splits into two parallel lines B = const, which is exactly the
    degeneracy mechanism; when t^5+t^4+1 != 0 the conic is smooth (singularity
    criterion a^5+a^4*b+b^5 = b^5*(t^5+t^4+1) for a = t*b).  t-exponents reach
    5; base-16 packing is safe (max digit 5 < 16). -/

def b2LHS : List Nat :=
  let t := mvVar 0; let b := mvVar 1; let x := mvVar 2; let y := mvVar 3
  let Q := mvAdd (mvAdd (mvAdd
    (mvMul (mvMul t b) (mvPow x 2))
    (mvMul (mvMul (mvAdd t mvOne) b) (mvPow y 2)))
    (mvMul (mvAdd (mvMul (mvPow t 2) (mvPow b 2)) (mvPow b 2)) x))
    (mvMul (mvPow b 2) y)
  let B := mvAdd (mvMul (mvPow (mvAdd t mvOne) 2) x) y
  mvAdd (mvAdd Q (mvMul (mvMul b (mvAdd t mvOne)) (mvPow B 2)))
        (mvMul (mvPow b 2) B)

def b2RHS : List Nat :=
  let t := mvVar 0; let b := mvVar 1; let x := mvVar 2
  mvMul (mvMul b (mvPow x 2)) (mvAdd (mvAdd (mvPow t 5) (mvPow t 4)) mvOne)

theorem b2_line_splitting : b2LHS = b2RHS := by decide

-- The exhaustive finite enumerations below recurse over lists of up to 1024
-- elements inside kernel `decide`, exceeding the default recursion depth.
set_option maxRecDepth 1000000

/-! ## Module C: finite-field computational witnesses (kernel `decide`).

    GF(2^m) elements as Nat bitmasks with modulus from
    IRRED = {2: 7, 3: 11, 4: 19, 5: 37} (certified irreducible above).
    Vectors in F_2^{3m} as Nat bitmasks: vec u v w = u | (v << m) | (w << 2m). -/

/-- Shift-xor multiply-reduce mod poly, mirroring Python `gf_mul_raw`.
    Fuel m+1 covers the m bits of any field element b < 2^m. -/
def gfMulGo (poly top : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, r => r
  | fuel+1, a, b, r =>
    if b == 0 then r
    else
      let r' := if (b &&& 1) == 1 then r ^^^ a else r
      let a1 := a <<< 1
      let a2 := if (a1 &&& top) != 0 then a1 ^^^ poly else a1
      gfMulGo poly top fuel a2 (b >>> 1) r'

def gfMul (poly m a b : Nat) : Nat := gfMulGo poly (1 <<< m) (m + 1) a b 0

def gfSq (poly m a : Nat) : Nat := gfMul poly m a a

def gfCube (poly m a : Nat) : Nat := gfMul poly m (gfSq poly m a) a

/-- f x y = x^3 + x*y^2 + y^3 in GF(2^m). -/
def fval (poly m x y : Nat) : Nat :=
  gfCube poly m x ^^^ gfMul poly m x (gfSq poly m y) ^^^ gfCube poly m y

/-- D x y a b = f(x+a, y+b) + f(x,y) (ground-truth derivative). -/
def Dval (poly m x y a b : Nat) : Nat :=
  fval poly m (x ^^^ a) (y ^^^ b) ^^^ fval poly m x y

/-- Singularity criterion: conic D_{(a,b)}f = gamma is singular iff
    sing a b = a^5 + a^4*b + b^5 = 0. -/
def singVal (poly m a b : Nat) : Nat :=
  let a2 := gfSq poly m a
  let a4 := gfSq poly m a2
  let b2 := gfSq poly m b
  let b4 := gfSq poly m b2
  gfMul poly m a4 a ^^^ gfMul poly m a4 b ^^^ gfMul poly m b4 b

/-- Vector in F_2^{3m}: vec u v w = u | (v << m) | (w << 2m). -/
def vec (m u v w : Nat) : Nat := u ||| (v <<< m) ||| (w <<< (2 * m))

/-! ### F_2 linear rank by basis insertion (mirrors Python `rank_f2`):
    for each v, reduce by the current (descending-sorted) basis keeping
    min(cur, cur^b), insert if nonzero. -/

def reduceBasis (basis : List Nat) (v : Nat) : Nat :=
  basis.foldl (fun cur b => min cur (cur ^^^ b)) v

def insertDesc (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b::l => if a ≥ b then a::b::l else b :: insertDesc a l

def rankF2Go : List Nat → List Nat → Nat
  | basis, [] => basis.length
  | basis, v::vs =>
    let cur := reduceBasis basis v
    if cur == 0 then rankF2Go basis vs
    else rankF2Go (insertDesc cur basis) vs

def rankF2 (vs : List Nat) : Nat := rankF2Go [] vs

/-! ### Enumeration helpers (own bind; List.bind is not in Init). -/

def listBind {α β : Type} (l : List α) (f : α → List β) : List β :=
  match l with
  | [] => []
  | a::as => f a ++ listBind as f

/-- All (x,y) points of GF(2^m)^2, lexicographic order. -/
def pointsList (q : Nat) : List (Nat × Nat) :=
  listBind (List.range q) (fun x => (List.range q).map (fun y => (x, y)))

/-- All nonzero directions (a,b) != (0,0) in GF(2^m)^2, lexicographic order. -/
def dirsList (q : Nat) : List (Nat × Nat) :=
  (pointsList q).filter (fun p => p.1 != 0 || p.2 != 0)

def listMax (l : List Nat) : Nat := l.foldl (fun a b => max a b) 0

/-! ### C1 (m=2, poly=7, q=4): exhaustive over all unordered pairs of distinct
    nonzero directions.  For a fixed direction pair, grouping the 16 points by
    the key (D2, D3) and taking the maximum group size gives exactly the maximum
    over all (gamma2, gamma3) in F_4^2 of |{(x,y) : D2 = gamma2 ∧ D3 = gamma3}|,
    so the max-frequency formulation is equivalent to the gamma-loop formulation
    (and 16x cheaper for the kernel). -/

def dTable (poly m : Nat) (dirs : List (Nat × Nat)) : List (List Nat) :=
  dirs.map (fun (a, b) => (pointsList (1 <<< m)).map (fun (x, y) => Dval poly m x y a b))

def zipPair : List Nat → List Nat → List (Nat × Nat)
  | [], _ => []
  | _, [] => []
  | a::as, b::bs => (a, b) :: zipPair as bs

def countOcc (k : Nat × Nat) (ks : List (Nat × Nat)) : Nat :=
  (ks.filter (fun k' => k' == k)).length

def maxFreq (ks : List (Nat × Nat)) : Nat :=
  listMax (ks.map (fun k => countOcc k ks))

/-- Max over (gamma2,gamma3) of the common-solution count for one direction pair. -/
def maxCommonFromTables (t2 t3 : List Nat) : Nat :=
  maxFreq (zipPair t2 t3)

/-- Checks every unordered pair of distinct directions exactly once
    (each table against all later tables). -/
def pairCheckLe (bound : Nat) : List (List Nat) → Bool
  | [] => true
  | t2::rest => (rest.all (fun t3 => decide (maxCommonFromTables t2 t3 ≤ bound))) && pairCheckLe bound rest

/-- Max over all unordered pairs of distinct nonzero directions of the max
    common-solution count. -/
def maxCommonAllPairs : List (List Nat) → Nat
  | [] => 0
  | t2::rest => max (listMax (rest.map (fun t3 => maxCommonFromTables t2 t3))) (maxCommonAllPairs rest)

/-- Direct count for concrete directions and gammas. -/
def countCommon (poly m a2 b2 a3 b3 g2 g3 : Nat) : Nat :=
  ((pointsList (1 <<< m)).filter (fun (x, y) =>
    (Dval poly m x y a2 b2 == g2) && (Dval poly m x y a3 b3 == g3))).length

/-- C1: over F_4, every unordered pair of distinct nonzero directions and every
    (gamma2,gamma3) gives at most 4 common solutions, and the bound 4 is
    achieved (max = 4). -/
theorem c1_max_common_eq_4 : maxCommonAllPairs (dTable 7 2 (dirsList 4)) = 4 := by decide

theorem c1_all_pairs_le_4 : pairCheckLe 4 (dTable 7 2 (dirsList 4)) = true := by decide

/-- C1 witness: shifts (a2,b2,g2)=(1,2,0), (a3,b3,g3)=(2,3,0) with base points
    [(0,3),(1,0),(2,2),(3,1)] achieve exactly 4 common solutions. -/
theorem c1_witness_count : countCommon 7 2 1 2 2 3 0 0 = 4 := by decide

/-- C1 witness faithfulness: rankF2 of the 6 vertex vectors is 6, so the
    faithful t = rank - 2 = 4 (max faithful t = 4 at m=2). -/
def c1VertexVecs : List Nat :=
  [vec 2 1 2 0, vec 2 2 3 0] ++
  ( [(0,3),(1,0),(2,2),(3,1)].map (fun (x, y) => vec 2 x y (fval 7 2 x y)) )

theorem c1_witness_rank : rankF2 c1VertexVecs = 6 := by decide

/-! ### C2 (m=3, poly=11, q=8). -/

/-- Degenerate directions by the sing criterion a^5+a^4*b+b^5 = 0. -/
def degDirsByCriterion (poly m : Nat) : List (Nat × Nat) :=
  (dirsList (1 <<< m)).filter (fun (a, b) => singVal poly m a b == 0)

/-- Degenerate directions by the t-root formulation: b != 0 and t = a/b
    (searched exhaustively over all t) satisfies t^5 + t^4 + 1 = 0. -/
def degDirsByTroot (poly m : Nat) : List (Nat × Nat) :=
  (dirsList (1 <<< m)).filter (fun (a, b) =>
    (b != 0) && (List.range (1 <<< m)).any (fun t =>
      (gfMul poly m t b == a) &&
      (let t2 := gfSq poly m t
       let t4 := gfSq poly m t2
       (gfMul poly m t4 t ^^^ t4 ^^^ 1) == 0)))

/-- C2(i): exactly 21 degenerate directions in F_8^2. -/
theorem c2_deg_dirs_count : (degDirsByCriterion 11 3).length = 21 := by decide

/-- C2(i) cross-check: the sing criterion and the t-root formulation agree
    exactly (same ordered list). -/
theorem c2_deg_dirs_xcheck : degDirsByCriterion 11 3 = degDirsByTroot 11 3 := by decide

/-! ### Witness verification helpers.
    equationsOk: every base point satisfies both derivative equations AND every
    edge a_i + b_j lies in A (f(x+a, y+b) = f(x,y) + g).
    witnessFullOk: additionally rankF2 of the vertex vectors equals expectedRank
    (faithful t = rank - 2). -/

def equationsOk (poly m : Nat) (shifts : List (Nat × Nat × Nat)) (base : List (Nat × Nat)) : Bool :=
  base.all (fun (x, y) =>
    shifts.all (fun (a, b, g) =>
      (Dval poly m x y a b == g) &&
      (fval poly m (x ^^^ a) (y ^^^ b) == (fval poly m x y ^^^ g))))

def vertexVecs (poly m : Nat) (shifts : List (Nat × Nat × Nat)) (base : List (Nat × Nat)) : List Nat :=
  (shifts.map (fun (a, b, g) => vec m a b g)) ++
  (base.map (fun (x, y) => vec m x y (fval poly m x y)))

def witnessFullOk (poly m : Nat) (shifts : List (Nat × Nat × Nat)) (base : List (Nat × Nat))
    (expectedRank : Nat) : Bool :=
  equationsOk poly m shifts base && (rankF2 (vertexVecs poly m shifts base) == expectedRank)

/-- C2(ii): faithful K_{3,4} witness at m=3: shifts (0,1,7),(1,0,5), base points
    [(0,2),(2,6),(4,4),(6,0)]; equations hold, edges in A, rank of the 6 vertex
    vectors = 6 (faithful t = 4). -/
theorem c2_witness_m3 : witnessFullOk 11 3 [(0,1,7),(1,0,5)] [(0,2),(2,6),(4,4),(6,0)] 6 = true := by decide

/-- C2(iii) negative control: the tampered witness with base point (6,0)
    replaced by (6,1) FAILS the equation/edge checks. -/
theorem c2_tampered_m3 : equationsOk 11 3 [(0,1,7),(1,0,5)] [(0,2),(2,6),(4,4),(6,1)] = false := by decide

/-! ### C3 (m=4, poly=19, q=16): the construction FAILS at m=4 (2 | m, so
    t^2+t+1 has roots in F_16 and degenerate directions exist) — an honest
    sharpness counter-witness. -/

/-- C3(i): exactly 30 degenerate directions in F_16^2. -/
theorem c3_deg_dirs_count : (degDirsByCriterion 19 4).length = 30 := by decide

/-- C3(ii): faithful K_{3,9} witness at m=4: shifts (1,6,1),(2,12,5), 16 base
    points; equations hold, edges in A, rankF2 of the 18 vertex vectors = 11,
    so faithful t = 9 >= 5: A_4 contains a faithful linear copy of Vec_2[K_{3,5}]
    (indeed K_{3,9}), confirming gcd(m,6)=1 is necessary. -/
theorem c3_witness_m4 : witnessFullOk 19 4 [(1,6,1),(2,12,5)]
    [(0,4),(1,3),(2,10),(3,13),(4,11),(5,12),(6,5),(7,2),(8,9),(9,14),(10,7),(11,0),
     (12,6),(13,1),(14,8),(15,15)] 11 = true := by decide

/-! ### C4 (m=5, poly=37, q=32): gcd(5,6)=1. -/

/-- C4(i): ZERO degenerate directions in F_32^2 (exhaustive over all 1024
    directions via the sing criterion) — consistent with the Frobenius
    obstruction (Module A3): 5 is odd and 3 ∤ 5. -/
theorem c4_deg_dirs_count : (degDirsByCriterion 37 5).length = 0 := by decide

/-- C4(ii): faithful K_{3,4} witness at m=5: shifts (0,1,7),(3,2,7), base points
    [(0,2),(15,20),(18,5),(29,19)]; equations hold, edges in A, rankF2 of the 6
    vertex vectors = 6 (faithful t = 4, matching the Bezout bound <= 4). -/
theorem c4_witness_m5 : witnessFullOk 37 5 [(0,1,7),(3,2,7)] [(0,2),(15,20),(18,5),(29,19)] 6 = true := by decide

/-! ### C5 negative control (deviation from spec, documented):
    the spec's tampered `f' = f + 1` does NOT break the derivative identity —
    adding a constant cancels in f(x+a,y+b) + f(x,y).  We use the tampered
    `f' = f + x*y` instead, which genuinely breaks it at m=2; a concrete
    counterexample is (a,b,x,y) = (0,1,1,0). -/

def fTam (poly m x y : Nat) : Nat := fval poly m x y ^^^ gfMul poly m x y

def DTam (poly m x y a b : Nat) : Nat :=
  fTam poly m (x ^^^ a) (y ^^^ b) ^^^ fTam poly m x y

def c5ExistsCounterexample : Bool :=
  (pointsList 4).any (fun (x, y) =>
    (pointsList 4).any (fun (a, b) => !(DTam 7 2 x y a b == Dval 7 2 x y a b)))

theorem c5_tampered_derivative_fails : c5ExistsCounterexample = true := by decide

theorem c5_concrete_counterexample : ¬(DTam 7 2 1 0 0 1 = Dval 7 2 1 0 0 1) := by decide
