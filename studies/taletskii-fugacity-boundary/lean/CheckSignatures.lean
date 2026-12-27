import Lean
import TaletskiiFugacity

/-!
Exact structural signature, transitive core structure/definition, and full-environment axiom
verifier for `TaletskiiFugacity`. Checks `eqExprStrict` (exact expression structure, binder
infos, and universe parameters) for 7 core structures (`SimpleGraph`, `CommRing`,
`OrderedField`, `Ivl`, `LocalScalars`, `RestoreScalars`, `Frac`), all 77 core definitions
(including `refinedRows`, `coarseCheck`, `cert`, `fastCert`, `esumP`, polynomial and graph
definitions, and `Rational` operations) plus 12 kernel `rfl` locks (`completeGraph`, `G8`,
`fracSetoid`, and `Rational` ordered-field operations), verifies transitive closure so zero
unpinned library definitions or structures are reachable from any of the 18 headline theorem
statements, verifies all 1,331 constants across all 11 `TaletskiiFugacity` modules against
`{propext, Quot.sound}` with zero declared axioms, zero opaque constants, and zero
`Classical.choice`, and enforces two-way equality of the exact 80-name zero-axiom set over
all 334 explicit public theorems.
-/

namespace F0D1Audit

open Taletskii

universe u

private structure Spec_SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ v, adj v v = false

private class Spec_CommRing (K : Type u) extends Zero K, One K, Add K, Mul K, Neg K where
  add_assoc : ∀ a b c : K, a + b + c = a + (b + c)
  add_comm : ∀ a b : K, a + b = b + a
  add_zero : ∀ a : K, a + 0 = a
  add_neg : ∀ a : K, a + -a = 0
  mul_assoc : ∀ a b c : K, a * b * c = a * (b * c)
  mul_comm : ∀ a b : K, a * b = b * a
  mul_one : ∀ a : K, a * 1 = a
  mul_add : ∀ a b c : K, a * (b + c) = a * b + a * c

private class Spec_OrderedField (K : Type u) extends CommRing K, Inv K, LE K, LT K where
  zero_ne_one : (0 : K) ≠ 1
  mul_inv_cancel : ∀ a : K, a ≠ 0 → a * a⁻¹ = 1
  le_refl : ∀ a : K, a ≤ a
  le_trans : ∀ a b c : K, a ≤ b → b ≤ c → a ≤ c
  le_antisymm : ∀ a b : K, a ≤ b → b ≤ a → a = b
  le_total : ∀ a b : K, a ≤ b ∨ b ≤ a
  lt_iff_le_not_le : ∀ a b : K, a < b ↔ a ≤ b ∧ ¬ b ≤ a
  add_le_add_left : ∀ a b c : K, a ≤ b → c + a ≤ c + b
  mul_nonneg : ∀ a b : K, 0 ≤ a → 0 ≤ b → 0 ≤ a * b

private structure Spec_Ivl where
  aNum : Nat
  aDen : Nat
  bNum : Nat
  bDen : Nat

private structure Spec_LocalScalars {K : Type u} [OrderedField K] (lam t : K) : Prop where
  lam_pos : 0 < lam
  one_le : 1 ≤ t
  big : 1 + lam ≤ t ^ 4
  row : ∀ c d h, 1 ≤ c → c ≤ 3 → h ≤ d → d ≤ c + 3 → (c = 1 → d = 4 ∧ h = 0) → RowOK lam t c d h
  clique : ∀ n, 1 ≤ n → n ≤ 4 → esum lam n (ind 2) ≤ t ^ n * esum lam n (ind 1)
  noexit : ∀ d, d = 2 ∨ d = 3 →
    lam * (1 + ofNat d * lam) - Yv t 1 d * (1 + ofNat d * lam + lam * lam) ≤ lam * t ^ (d + 1)
  exit_nonneg : ∀ d, d = 2 ∨ d = 3 → 0 ≤ exitSlack lam t d
  exit_ratio : ∀ d, d = 2 ∨ d = 3 → ∀ kap : K, kap * (1 + lam) ^ (d - 1) = 1 →
    lam * (lam - t * Yv t 1 d) ≤ exitSlack lam t d * t * (1 + lam * kap)

private structure Spec_RestoreScalars {K : Type u} [OrderedField K] (lam t : K) : Prop where
  zero : t ^ 3 ≤ 1 + lam
  one : t ^ 2 * (1 + lam) ≤ 1 + 2 * lam
  two : t * (1 + lam) ^ 2 ≤ (1 + lam) ^ 2 + lam

private structure Spec_Frac where
  num : Int
  den : Int
  pos : 0 < den

-- OrderedRing definitions
@[instance_reducible] private def Def_instSub {K : Type u} [CommRing K] : Sub K := ⟨fun a b => a + -b⟩

private def Def_pow {K : Type u} [CommRing K] (x : K) : Nat → K
  | 0 => 1
  | n + 1 => Def_pow x n * x

@[instance_reducible] private def Def_instPow {K : Type u} [CommRing K] : Pow K Nat := ⟨pow⟩

private def Def_ofNat {K : Type u} [CommRing K] : Nat → K
  | 0 => 0
  | 1 => 1
  | n + 2 => Def_ofNat (n + 1) + 1

@[instance_reducible] private def Def_instOfNat {K : Type u} [CommRing K] (n : Nat) : OfNat K (n + 2) := ⟨ofNat (n + 2)⟩

private def Def_ofInt {K : Type u} [CommRing K] : Int → K
  | Int.ofNat n => ofNat n
  | Int.negSucc n => -(ofNat (n + 1))

@[instance_reducible] private def Def_instDiv {K : Type u} [OrderedField K] : Div K := ⟨fun a b => a * b⁻¹⟩

-- PolyCert definitions
private def Def_padd : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: Def_padd p q

private def Def_pscale (c : Int) : List Int → List Int
  | [] => []
  | a :: p => (c * a) :: Def_pscale c p

private def Def_psub (p q : List Int) : List Int := padd p (pscale (-1) q)

private def Def_pmul : List Int → List Int → List Int
  | [], _ => []
  | a :: p, q => padd (pscale a q) (0 :: Def_pmul p q)

private def Def_ppow (p : List Int) : Nat → List Int
  | 0 => [1]
  | n + 1 => pmul (Def_ppow p n) p

private def Def_pX : Nat → List Int
  | 0 => [1]
  | n + 1 => 0 :: Def_pX n

private def Def_evalPoly {K : Type u} [CommRing K] : List Int → K → K
  | [], _ => 0
  | a :: p, x => ofInt a + x * Def_evalPoly p x

private def Def_forceZ {β : Type} (z : Int) (k : Int → β) : β :=
  match z with
  | Int.ofNat n => match n with
    | 0 => k 0
    | m + 1 => k (Int.ofNat (m + 1))
  | Int.negSucc n => match n with
    | 0 => k (Int.negSucc 0)
    | m + 1 => k (Int.negSucc (m + 1))

private def Def_forceP {β : Type} : List Int → (List Int → β) → β
  | [], k => k []
  | a :: p, k => forceZ a fun a' => Def_forceP p fun p' => k (a' :: p')

private def Def_mulLin (A B : Int) (r : List Int) : List Int :=
  padd (pscale A (r ++ [0])) (0 :: pscale B r)

private def Def_mobiusAux (A B D : Int) : List Int → List Int × List Int
  | [] => ([], [1])
  | c :: p => match Def_mobiusAux A B D p with
    | (r, w) => forceP (padd (pscale c w) (mulLin A B r)) fun r' =>
      forceP (mulLin D D w) fun w' => (r', w')

private def Def_mobiusClear (p : List Int) (aNum aDen bNum bDen : Nat) : List Int :=
  (mobiusAux ((aNum * bDen : Nat) : Int) ((bNum * aDen : Nat) : Int) ((aDen * bDen : Nat) : Int) p).1

private def Def_allNonneg : List Int → Bool
  | [] => true
  | Int.ofNat _ :: p => Def_allNonneg p
  | Int.negSucc _ :: _ => false

-- Packed definitions
private def Def_boundAux (A B D : Nat) : List Int → Nat × Nat
  | [] => (0, 1)
  | c :: p => match Def_boundAux A B D p with
    | (b, e) => (c.natAbs * e + (A + B) * b, (D + D) * e)

private def Def_packAux (V T : Int) : List Int → Int × Int
  | [] => (0, 1)
  | c :: p => match Def_packAux V T p with
    | (r, w) => forceZ (c * w + V * r) fun r' => forceZ (T * w) fun w' => (r', w')

private def Def_smallDigits (Z : Nat) : Nat → Nat → Bool
  | 0, m => Nat.beq m 0
  | n + 1, m => Nat.blt (2 * (m % Z)) Z && Def_smallDigits Z n (m / Z)

private def Def_isDigits (Z n : Nat) : Int → Bool
  | Int.ofNat m => smallDigits Z n m
  | Int.negSucc _ => false

private def Def_packedCheck (A B D Z : Nat) (p : List Int) : Bool :=
  isDigits Z p.length (packAux ((A : Int) + B * Z) ((D : Int) + D * Z) p).1

private def Def_fastCert (p : List Int) (aNum aDen bNum bDen : Nat) : Bool :=
  packedCheck (aNum * bDen) (bNum * aDen) (aDen * bDen)
    (2 * (boundAux (aNum * bDen) (bNum * aDen) (aDen * bDen) p).1 + 1) p

-- LocalScalars definitions
private def Def_esum {K : Type u} [OrderedField K] (lam : K) : Nat → (Nat → K) → K
  | 0, f => f 0
  | n + 1, f => Def_esum lam n f + lam * Def_esum lam n (fun k => f (k + 1))

private def Def_ind {K : Type u} [OrderedField K] (c k : Nat) : K := if k ≤ c then 1 else 0

private def Def_Yv {K : Type u} [OrderedField K] (t : K) (c e : Nat) : K := (t ^ c - 1) * t ^ e

private def Def_mu {K : Type u} [OrderedField K] (lam Y kap : K) (c a k : Nat) : K :=
  if a + k ≤ c then lam - (if k = 0 then Y else if k = 1 then Y * kap else 0) else 0

private def Def_Refined {K : Type u} [OrderedField K] (lam t : K) (c d h : Nat) : Prop :=
  ∃ (kap : K) (M : Nat → K), 0 ≤ kap ∧ ((c = 2 ∧ kap * (1 + lam) ^ (d - 1) ≤ 1) ∨ kap = 0) ∧
    Yv t c (d + h) * kap ≤ lam ∧
    M 0 = esum lam h (mu lam (Yv t c (d + h)) kap c 0) ∧
    (∀ a, 0 ≤ M (a + 1) ∧ esum lam h (mu lam (Yv t c (d + h)) kap c (a + 1)) ≤ M (a + 1)) ∧
    esum lam (d - h) M ≤ lam * t ^ (c + d + h)

private def Def_RowOK {K : Type u} [OrderedField K] (lam t : K) (c d h : Nat) : Prop :=
  1 + lam ≤ t ^ c ∨
  (1 + lam - t ^ c) * esum lam d (ind c) ≤ lam * t ^ (c + d + h) ∨
  Refined lam t c d h

private def Def_exitSlack {K : Type u} [OrderedField K] (lam t : K) (d : Nat) : K :=
  lam * t ^ (d + 1) - (lam - Yv t 1 d) * (1 + ofNat (d - 1) * lam)

private def Def_cert (J : Ivl) (p : List Int) : Bool :=
  forceP p fun p => fastCert p J.aNum J.aDen J.bNum J.bDen

private def Def_tab : Nat → (Nat → List Int) → List (List Int)
  | 0, f => [f 0]
  | n + 1, f => forceP (f 0) fun x => x :: Def_tab n (fun k => f (k + 1))

private def Def_pascal (L Q : List Int) : List (List Int) → List (List Int)
  | [] => []
  | x :: r => match r with
    | [] => []
    | y :: _ => forceP (padd (pmul Q x) (pmul L y)) fun z => z :: Def_pascal L Q r

private def Def_esumT (L Q : List Int) : Nat → List (List Int) → List Int
  | 0, [] => []
  | 0, x :: _ => x
  | n + 1, r => Def_esumT L Q n (pascal L Q r)

private def Def_esumP (L Q : List Int) (n : Nat) (f : Nat → List Int) : List Int :=
  esumT L Q n (tab n f)

private def Def_indP (c k : Nat) : List Int := if k ≤ c then [1] else []

private def Def_coarseCheck (J : Ivl) (L Q : List Int) (c d h : Nat) : Bool :=
  cert J (psub (pmul (pmul L (ppow Q d)) (pX (c + d + h)))
    (pmul (psub (padd Q L) (pmul Q (pX c))) (esumP L Q d (indP c))))

-- Certificates definitions
private def Def_sqrtL : List Int := [-1, 0, 1]
private def Def_sqrtQ : List Int := [2, 0, -1]
private def Def_cubeL : List Int := [-1, 0, 0, 1]
private def Def_oneP : List Int := [1]
private def Def_sqrtIvl : Ivl := ⟨1, 1, 123163, 100000⟩
private def Def_cubeIvlA : Ivl := ⟨1, 1, 11, 10⟩
private def Def_cubeIvlB : Ivl := ⟨11, 10, 6, 5⟩

private def Def_allRows : List (Nat × Nat × Nat) :=
  [2, 3].flatMap fun c => (List.range (c + 4)).flatMap fun d =>
    (List.range (d + 1)).map fun h => (c, d, h)

private def Def_refinedRows (J : Ivl) (L Q : List Int) : List (Nat × Nat × Nat) :=
  allRows.filter fun x => !coarseCheck J L Q x.1 x.2.1 x.2.2

-- Graph definitions
private def Def_sublists {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: l => Def_sublists l ++ (Def_sublists l).map (a :: ·)

private def Def_sumList {K : Type u} [OrderedField K] : List K → K
  | [] => 0
  | x :: l => x + Def_sumList l

private def Def_wsum {K : Type u} [OrderedField K] {α : Type}
    (p : List α → Bool) (lam : K) (vs : List α) : K :=
  sumList ((sublists vs).map fun A => if p A then lam ^ A.length else 0)

private def Def_degIn {n : Nat} (G : SimpleGraph n) (vs : List (Fin n)) (v : Fin n) : Nat :=
  vs.countP fun w => G.adj v w

private def Def_indep {n : Nat} (G : SimpleGraph n) (A : List (Fin n)) : Bool :=
  A.all fun u => A.all fun v => !G.adj u v

private def Def_admiss {n : Nat} (G : SimpleGraph n) (cap : Fin n → Nat) (A : List (Fin n)) : Bool :=
  A.all fun v => decide (degIn G A v ≤ cap v)

private def Def_capSum {n : Nat} (cap : Fin n → Nat) (vs : List (Fin n)) : Nat :=
  (vs.map cap).sum

private def Def_indepPoly {n : Nat} {K : Type u} [OrderedField K]
    (G : SimpleGraph n) (vs : List (Fin n)) (lam : K) : K :=
  wsum (indep G) lam vs

private def Def_admissPoly {n : Nat} {K : Type u} [OrderedField K]
    (G : SimpleGraph n) (cap : Fin n → Nat) (vs : List (Fin n)) (lam : K) : K :=
  wsum (admiss G cap) lam vs

-- Main definitions
private def Def_degFull {n : Nat} (G : SimpleGraph n) (v : Fin n) : Nat :=
  degIn G (List.finRange n) v

private def Def_demandCap {n : Nat} (G : SimpleGraph n) (r : Fin n → Fin 4) (v : Fin n) : Int :=
  (degFull G v : Int) - (r v).val

private def Def_posCapSum {n : Nat} (G : SimpleGraph n) (r : Fin n → Fin 4) : Nat :=
  capSum (fun v => (demandCap G r v).toNat) (List.finRange n)

private def Def_negCapSum {n : Nat} (G : SimpleGraph n) (r : Fin n → Fin 4) : Nat :=
  capSum (fun v => (-demandCap G r v).toNat) (List.finRange n)

private def Def_demandOK {n : Nat} (G : SimpleGraph n) (r : Fin n → Fin 4) (A : List (Fin n)) : Bool :=
  A.all fun v => decide ((degIn G A v : Int) ≤ demandCap G r v)

private def Def_DemandAdmissPoly {K : Type u} [OrderedField K] {n : Nat}
    (G : SimpleGraph n) (r : Fin n → Fin 4) (lam : K) : K :=
  wsum (demandOK G r) lam (List.finRange n)

private def Def_IndepPolyFull {K : Type u} [OrderedField K] {n : Nat}
    (G : SimpleGraph n) (lam : K) : K :=
  indepPoly G (List.finRange n) lam

private def Def_IsMinRate {K : Type u} [OrderedField K] (lam t : K) : Prop :=
  (t ^ 3 = 1 + lam ∧ t ^ 2 * (1 + lam) ≤ 1 + 2 * lam) ∨
  (t ^ 2 * (1 + lam) = 1 + 2 * lam ∧ t ^ 3 ≤ 1 + lam)

private def Def_allowed (p q : Nat) : Nat := (q ^ 2 + 4 * p * q + 6 * p ^ 2) * (q + p) ^ 2

private def Def_independent (p q : Nat) : Nat := q * (q + 4 * p) * (q + 2 * p) ^ 2

private def Def_r8 (v : Fin 8) : Fin 4 :=
  if v.val < 4 then 2 else if v.val % 2 = 0 then 1 else 3

-- RationalModel definitions
private def Def_Rational : Type := Quotient fracSetoid

private def Def_Rational_mk (x : Frac) : Rational := Quotient.mk _ x

private def Def_fadd (x y : Frac) : Frac :=
  ⟨x.num * y.den + y.num * x.den, x.den * y.den, Int.mul_pos x.pos y.pos⟩

private def Def_fmul (x y : Frac) : Frac :=
  ⟨x.num * y.num, x.den * y.den, Int.mul_pos x.pos y.pos⟩

private def Def_fneg (x : Frac) : Frac := ⟨-x.num, x.den, x.pos⟩

private def Def_finv (x : Frac) : Frac :=
  if h : 0 < x.num then ⟨x.den, x.num, h⟩
  else if h' : x.num < 0 then ⟨-x.den, -x.num, by omega⟩ else ⟨0, 1, by decide⟩

private def Def_fle (x y : Frac) : Prop := x.num * y.den ≤ y.num * x.den

private def Def_le (a b : Rational) : Prop := Quotient.lift₂ Rational.fle Rational.fle_congr a b

-- Kernel rfl locks for data fields of proof-carrying records/instances
private theorem Lock_completeGraph_adj (n : Nat) (u v : Fin n) :
    (completeGraph n).adj u v = !decide (u = v) := rfl

private theorem Lock_G8_adj (u v : Fin 8) :
    G8.adj u v = (!decide (u = v) &&
      (decide (u.val < 4 ∧ v.val < 4) ||
        decide (4 ≤ u.val ∧ 4 ≤ v.val ∧ u.val / 2 = v.val / 2))) := rfl

private theorem Lock_fracSetoid_r (x y : Frac) :
    fracSetoid.r x y = (x.num * y.den = y.num * x.den) := rfl

private theorem Lock_Rational_zero :
    (0 : Rational) = Rational.mk ⟨0, 1, by decide⟩ := rfl

private theorem Lock_Rational_one :
    (1 : Rational) = Rational.mk ⟨1, 1, by decide⟩ := rfl

private theorem Lock_Rational_add (x y : Frac) :
    Rational.mk x + Rational.mk y = Rational.mk (Rational.fadd x y) := rfl

private theorem Lock_Rational_mul (x y : Frac) :
    Rational.mk x * Rational.mk y = Rational.mk (Rational.fmul x y) := rfl

private theorem Lock_Rational_neg (x : Frac) :
    -Rational.mk x = Rational.mk (Rational.fneg x) := rfl

private theorem Lock_Rational_inv (x : Frac) :
    (Rational.mk x)⁻¹ = Rational.mk (Rational.finv x) := rfl

private theorem Lock_Rational_le (a b : Rational) :
    (a ≤ b) = Rational.le a b := rfl

private theorem Lock_Rational_lt (a b : Rational) :
    (a < b) = (a ≤ b ∧ ¬ b ≤ a) := rfl

private theorem Lock_Rational_of_ops :
    Rational.instOrderedField.toCommRing.toZero = Rational.instZero ∧
    Rational.instOrderedField.toCommRing.toOne = Rational.instOne ∧
    Rational.instOrderedField.toCommRing.toAdd = Rational.instAdd ∧
    Rational.instOrderedField.toCommRing.toMul = Rational.instMul ∧
    Rational.instOrderedField.toCommRing.toNeg = Rational.instNeg ∧
    Rational.instOrderedField.toInv = Rational.instInv ∧
    Rational.instOrderedField.toLE = Rational.instLE ∧
    Rational.instOrderedField.toLT = Rational.instLT :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- Headline theorem signature specifications
abbrev Sig_evalPoly_nonneg_of_mobius : Prop :=
  ∀ {K : Type u} [OrderedField K] (p : List Int) (aNum aDen bNum bDen : Nat),
    0 < aDen → 0 < bDen → ∀ (x : K),
      ofNat aNum / ofNat aDen ≤ x → x ≤ ofNat bNum / ofNat bDen →
      allNonneg (mobiusClear p aNum aDen bNum bDen) = true → 0 ≤ evalPoly p x

abbrev Sig_fixed_cap_bound : Prop :=
  ∀ {K : Type u} [OrderedField K] {n : Nat} {lam t : K},
    LocalScalars lam t →
      ∀ (G : SimpleGraph n) (cap : Fin n → Nat) (vs : List (Fin n)),
        vs.Nodup → (∀ (v : Fin n), v ∈ vs → 1 ≤ cap v ∧ degIn G vs v ≤ cap v + 3) →
        admissPoly G cap vs lam ≤ t ^ capSum cap vs * indepPoly G vs lam

abbrev Sig_reduction_to_fixed_caps : Prop :=
  ∀ {K : Type u} [OrderedField K] {n : Nat} {lam t : K},
    LocalScalars lam t → RestoreScalars lam t →
      ∀ (G : SimpleGraph n) (r : Fin n → Fin 4),
        DemandAdmissPoly G r lam * t ^ negCapSum G r ≤ t ^ posCapSum G r * IndepPolyFull G lam

abbrev Sig_universal_potential_sqrt : Prop :=
  ∀ {K : Type u} [OrderedField K] {n : Nat} {lam t : K},
    0 < lam → 0 < t → t ^ 2 * (1 + lam) = 1 + 2 * lam → t ^ 3 ≤ 1 + lam →
      6 * lam ^ 3 ≤ 5 * lam + 2 → ∀ (G : SimpleGraph n) (r : Fin n → Fin 4),
        DemandAdmissPoly G r lam * t ^ negCapSum G r ≤ t ^ posCapSum G r * IndepPolyFull G lam

abbrev Sig_universal_potential_cube : Prop :=
  ∀ {K : Type u} [OrderedField K] {n : Nat} {lam t : K},
    0 < lam → 0 < t → t ^ 3 = 1 + lam → t ^ 2 * (1 + lam) ≤ 1 + 2 * lam →
      ∀ (G : SimpleGraph n) (r : Fin n → Fin 4),
        DemandAdmissPoly G r lam * t ^ negCapSum G r ≤ t ^ posCapSum G r * IndepPolyFull G lam

abbrev Sig_universal_potential : Prop :=
  ∀ {K : Type u} [OrderedField K] {n : Nat} {lam t : K},
    0 < lam → 0 < t → IsMinRate lam t → 6 * lam ^ 3 ≤ 5 * lam + 2 →
      ∀ (G : SimpleGraph n) (r : Fin n → Fin 4),
        DemandAdmissPoly G r lam * t ^ negCapSum G r ≤ t ^ posCapSum G r * IndepPolyFull G lam

abbrev Sig_necessity_obstruction_K4_2K2 : Prop :=
  ∀ {K : Type u} [OrderedField K] (lam : K),
    posCapSum G8 r8 = 4 ∧ negCapSum G8 r8 = 4 ∧
      DemandAdmissPoly G8 r8 lam - IndepPolyFull G8 lam = lam * (6 * lam ^ 3 - 5 * lam - 2)

abbrev Sig_necessity_of_universal : Prop :=
  ∀ {K : Type u} [OrderedField K] {lam : K},
    0 < lam →
      (∀ (n : Nat) (G : SimpleGraph n) (r : Fin n → Fin 4),
        posCapSum G r ≤ negCapSum G r → DemandAdmissPoly G r lam ≤ IndepPolyFull G lam) →
      6 * lam ^ 3 ≤ 5 * lam + 2

abbrev Sig_fugacity_phase_boundary_iff : Prop :=
  ∀ {K : Type u} [OrderedField K] {lam t : K},
    0 < lam → 0 < t → IsMinRate lam t →
      ((∀ (n : Nat) (G : SimpleGraph n) (r : Fin n → Fin 4),
        posCapSum G r ≤ negCapSum G r → DemandAdmissPoly G r lam ≤ IndepPolyFull G lam) ↔
      6 * lam ^ 3 ≤ 5 * lam + 2)

abbrev Sig_critical_fugacity_bracket : Prop :=
  allowed 1069983 1000000 < independent 1069983 1000000 ∧
    independent 1069984 1000000 < allowed 1069984 1000000

abbrev Sig_bracket_meaning : Prop :=
  ∀ {K : Type u} [OrderedField K] {lam : K} {p q : Nat},
    ofNat q * lam = ofNat p →
      (ofNat (allowed p q) : K) = ofNat q ^ 4 * DemandAdmissPoly G8 r8 lam ∧
        (ofNat (independent p q) : K) = ofNat q ^ 4 * IndepPolyFull G8 lam

abbrev Sig_two_branch_necessity_half : Prop :=
  ∀ {K : Type u} [OrderedField K] {t : K},
    0 < t → t ^ 2 * (1 + 1 / 2) = 1 + 2 * (1 / 2) →
      ((3 : K) / 2) ^ 2 < (4 / 3) ^ 3 ∧
        ¬ DemandAdmissPoly (completeGraph 1) (fun _ => 3) (1 / 2 : K) *
            t ^ negCapSum (completeGraph 1) (fun _ => 3) ≤
          t ^ posCapSum (completeGraph 1) (fun _ => 3) * IndepPolyFull (completeGraph 1) (1 / 2)

abbrev Sig_unit_exchange_interval_iff : Prop :=
  ∀ {K : Type u} [OrderedField K] {t : K},
    0 < t →
      ((∀ (n : Nat) (G : SimpleGraph n) (r : Fin n → Fin 4),
        DemandAdmissPoly G r (1 : K) * t ^ negCapSum G r ≤ t ^ posCapSum G r * IndepPolyFull G 1) ↔
      11 ≤ 5 * t ^ 4 ∧ 2 * t ^ 2 ≤ 3)

abbrev Sig_sqrt_refinedRows : Prop :=
  refinedRows sqrtIvl sqrtL sqrtQ =
    [(2, 3, 0), (2, 3, 1), (2, 4, 0), (2, 4, 1), (2, 4, 2), (2, 5, 0), (2, 5, 1), (2, 5, 2),
      (2, 5, 3), (3, 5, 0), (3, 6, 0), (3, 6, 1)]

abbrev Sig_cube_refinedRows : Prop :=
  refinedRows cubeIvlA cubeL oneP = [] ∧ refinedRows cubeIvlB cubeL oneP = [(2, 5, 0)]

abbrev Sig_branch_crossover : Prop :=
  (125 + 2 * 91) ^ 3 * 125 ^ 2 < (125 + 91) ^ 5

abbrev Sig_rational_unit_base : Prop :=
  ∀ (n : Nat) (G : SimpleGraph n) (r : Fin n → Fin 4),
    DemandAdmissPoly G r (1 : Rational) * Rational.mk ⟨61, 50, by decide⟩ ^ negCapSum G r ≤
      Rational.mk ⟨61, 50, by decide⟩ ^ posCapSum G r * IndepPolyFull G 1

abbrev Sig_rational_sqrt_instance : Prop :=
  ∀ (n : Nat) (G : SimpleGraph n) (r : Fin n → Fin 4),
    posCapSum G r ≤ negCapSum G r →
      DemandAdmissPoly G r (Rational.mk ⟨11, 14, by decide⟩) ≤
        IndepPolyFull G (Rational.mk ⟨11, 14, by decide⟩)

open Lean Meta

private def isAutoProof (n : Name) : Bool :=
  match n with
  | .str _ s => s.startsWith "_proof_"
  | _ => false

private def isCompilerAux (n : Name) : Bool :=
  match n with
  | .str _ s => s.startsWith "match_" || s == "_f"
  | _ => false

private def unfoldAutoOrAux (env : Environment) (e : Expr) : Expr :=
  match e with
  | .const n ls =>
      if isAutoProof n then
        match env.find? n with
        | some (.thmInfo ti) => ti.value.instantiateLevelParams ti.levelParams ls
        | _ => e
      else if isCompilerAux n then
        match env.find? n with
        | some (.defnInfo di) => di.value.instantiateLevelParams di.levelParams ls
        | _ => e
      else e
  | _ => e

private def eqExprStrict (env : Environment) (aliases : List (Name × Name)) : Nat → Expr → Expr → Bool
  | 0, _, _ => false
  | fuel + 1, .mdata _ e1, e2 => eqExprStrict env aliases fuel e1 e2
  | fuel + 1, e1, .mdata _ e2 => eqExprStrict env aliases fuel e1 e2
  | fuel + 1, e1, e2 =>
      let u1 := unfoldAutoOrAux env e1
      let u2 := unfoldAutoOrAux env e2
      if u1 != e1 || u2 != e2 then
        eqExprStrict env aliases fuel u1 u2
      else
        match e1, e2 with
        | .bvar i, .bvar j => i == j
        | .fvar i, .fvar j => i == j
        | .mvar i, .mvar j => i == j
        | .sort u, .sort v => u == v
        | .const n1 ls1, .const n2 ls2 =>
            (n1 == n2 || aliases.contains (n1, n2)) && ls1 == ls2
        | .app f1 a1, .app f2 a2 =>
            eqExprStrict env aliases fuel f1 f2 && eqExprStrict env aliases fuel a1 a2
        | .lam _ t1 b1 bi1, .lam _ t2 b2 bi2 =>
            bi1 == bi2 && eqExprStrict env aliases fuel t1 t2 && eqExprStrict env aliases fuel b1 b2
        | .forallE _ t1 b1 bi1, .forallE _ t2 b2 bi2 =>
            bi1 == bi2 && eqExprStrict env aliases fuel t1 t2 && eqExprStrict env aliases fuel b1 b2
        | .letE _ t1 v1 b1 nd1, .letE _ t2 v2 b2 nd2 =>
            nd1 == nd2 && eqExprStrict env aliases fuel t1 t2 &&
              eqExprStrict env aliases fuel v1 v2 && eqExprStrict env aliases fuel b1 b2
        | .lit l1, .lit l2 => l1 == l2
        | .proj n1 i1 s1, .proj n2 i2 s2 =>
            (n1 == n2 || aliases.contains (n1, n2)) && i1 == i2 && eqExprStrict env aliases fuel s1 s2
        | _, _ => false

#eval show MetaM Unit from do
  let env ← getEnv

  let structPairs : List (Name × Name) := [
    (`Taletskii.SimpleGraph, ``Spec_SimpleGraph),
    (`Taletskii.CommRing, ``Spec_CommRing),
    (`Taletskii.OrderedField, ``Spec_OrderedField),
    (`Taletskii.Ivl, ``Spec_Ivl),
    (`Taletskii.LocalScalars, ``Spec_LocalScalars),
    (`Taletskii.RestoreScalars, ``Spec_RestoreScalars),
    (`Taletskii.Frac, ``Spec_Frac)
  ]
  for (gotName, specName) in structPairs do
    let some (.inductInfo ig) := env.find? gotName
      | throwError "missing inductive/structure {gotName}"
    let some (.inductInfo ie) := env.find? specName
      | throwError "missing spec structure {specName}"
    let als := [(gotName, specName)]
    if ig.levelParams != ie.levelParams || ig.numParams != ie.numParams ||
        ig.numIndices != ie.numIndices || ig.ctors.length != ie.ctors.length ||
        !eqExprStrict env als 1000 ig.type ie.type then
      throwError "strict structure mismatch for {gotName}"
    for (cGot, cExp) in ig.ctors.zip ie.ctors do
      let some (.ctorInfo cg) := env.find? cGot | throwError "missing ctor {cGot}"
      let some (.ctorInfo ce) := env.find? cExp | throwError "missing spec ctor {cExp}"
      if cg.levelParams != ce.levelParams || cg.numParams != ce.numParams ||
          cg.numFields != ce.numFields || !eqExprStrict env als 1000 cg.type ce.type then
        throwError "strict constructor mismatch for {cGot}:\n  got: {cg.type}\n  exp: {ce.type}"

  let defPairs : List (Name × Name) := [
    -- OrderedRing (7)
    (`Taletskii.instSub, ``Def_instSub),
    (`Taletskii.pow, ``Def_pow),
    (`Taletskii.instPow, ``Def_instPow),
    (`Taletskii.ofNat, ``Def_ofNat),
    (`Taletskii.instOfNat, ``Def_instOfNat),
    (`Taletskii.ofInt, ``Def_ofInt),
    (`Taletskii.instDiv, ``Def_instDiv),
    -- PolyCert (13)
    (`Taletskii.padd, ``Def_padd),
    (`Taletskii.pscale, ``Def_pscale),
    (`Taletskii.psub, ``Def_psub),
    (`Taletskii.pmul, ``Def_pmul),
    (`Taletskii.ppow, ``Def_ppow),
    (`Taletskii.pX, ``Def_pX),
    (`Taletskii.evalPoly, ``Def_evalPoly),
    (`Taletskii.forceZ, ``Def_forceZ),
    (`Taletskii.forceP, ``Def_forceP),
    (`Taletskii.mulLin, ``Def_mulLin),
    (`Taletskii.mobiusAux, ``Def_mobiusAux),
    (`Taletskii.mobiusClear, ``Def_mobiusClear),
    (`Taletskii.allNonneg, ``Def_allNonneg),
    -- Packed (6)
    (`Taletskii.boundAux, ``Def_boundAux),
    (`Taletskii.packAux, ``Def_packAux),
    (`Taletskii.smallDigits, ``Def_smallDigits),
    (`Taletskii.isDigits, ``Def_isDigits),
    (`Taletskii.packedCheck, ``Def_packedCheck),
    (`Taletskii.fastCert, ``Def_fastCert),
    -- LocalScalars (14)
    (`Taletskii.esum, ``Def_esum),
    (`Taletskii.ind, ``Def_ind),
    (`Taletskii.Yv, ``Def_Yv),
    (`Taletskii.mu, ``Def_mu),
    (`Taletskii.Refined, ``Def_Refined),
    (`Taletskii.RowOK, ``Def_RowOK),
    (`Taletskii.exitSlack, ``Def_exitSlack),
    (`Taletskii.cert, ``Def_cert),
    (`Taletskii.tab, ``Def_tab),
    (`Taletskii.pascal, ``Def_pascal),
    (`Taletskii.esumT, ``Def_esumT),
    (`Taletskii.esumP, ``Def_esumP),
    (`Taletskii.indP, ``Def_indP),
    (`Taletskii.coarseCheck, ``Def_coarseCheck),
    -- Certificates (9)
    (`Taletskii.sqrtL, ``Def_sqrtL),
    (`Taletskii.sqrtQ, ``Def_sqrtQ),
    (`Taletskii.cubeL, ``Def_cubeL),
    (`Taletskii.oneP, ``Def_oneP),
    (`Taletskii.sqrtIvl, ``Def_sqrtIvl),
    (`Taletskii.cubeIvlA, ``Def_cubeIvlA),
    (`Taletskii.cubeIvlB, ``Def_cubeIvlB),
    (`Taletskii.allRows, ``Def_allRows),
    (`Taletskii.refinedRows, ``Def_refinedRows),
    -- Graph (9)
    (`Taletskii.sublists, ``Def_sublists),
    (`Taletskii.sumList, ``Def_sumList),
    (`Taletskii.wsum, ``Def_wsum),
    (`Taletskii.degIn, ``Def_degIn),
    (`Taletskii.indep, ``Def_indep),
    (`Taletskii.admiss, ``Def_admiss),
    (`Taletskii.capSum, ``Def_capSum),
    (`Taletskii.indepPoly, ``Def_indepPoly),
    (`Taletskii.admissPoly, ``Def_admissPoly),
    -- Main (11)
    (`Taletskii.degFull, ``Def_degFull),
    (`Taletskii.demandCap, ``Def_demandCap),
    (`Taletskii.posCapSum, ``Def_posCapSum),
    (`Taletskii.negCapSum, ``Def_negCapSum),
    (`Taletskii.demandOK, ``Def_demandOK),
    (`Taletskii.DemandAdmissPoly, ``Def_DemandAdmissPoly),
    (`Taletskii.IndepPolyFull, ``Def_IndepPolyFull),
    (`Taletskii.IsMinRate, ``Def_IsMinRate),
    (`Taletskii.allowed, ``Def_allowed),
    (`Taletskii.independent, ``Def_independent),
    (`Taletskii.r8, ``Def_r8),
    -- RationalModel (8)
    (`Taletskii.Rational, ``Def_Rational),
    (`Taletskii.Rational.mk, ``Def_Rational_mk),
    (`Taletskii.Rational.fadd, ``Def_fadd),
    (`Taletskii.Rational.fmul, ``Def_fmul),
    (`Taletskii.Rational.fneg, ``Def_fneg),
    (`Taletskii.Rational.finv, ``Def_finv),
    (`Taletskii.Rational.fle, ``Def_fle),
    (`Taletskii.Rational.le, ``Def_le)
  ]
  for (defName, specName) in defPairs do
    let some (.defnInfo dGot) := env.find? defName
      | throwError "missing definition {defName}"
    let some (.defnInfo dExp) := env.find? specName
      | throwError "missing spec {specName}"
    let als := [(defName, specName)]
    if dGot.levelParams != dExp.levelParams || !eqExprStrict env als 2000 dGot.type dExp.type ||
        !eqExprStrict env als 2000 dGot.value dExp.value then
      throwError "strict definition mismatch for {defName}"

  let _ := @Lock_completeGraph_adj
  let _ := @Lock_G8_adj
  let _ := @Lock_fracSetoid_r
  let _ := @Lock_Rational_zero
  let _ := @Lock_Rational_one
  let _ := @Lock_Rational_add
  let _ := @Lock_Rational_mul
  let _ := @Lock_Rational_neg
  let _ := @Lock_Rational_inv
  let _ := @Lock_Rational_le
  let _ := @Lock_Rational_lt
  let _ := @Lock_Rational_of_ops

  let pairs : List (Name × Name) := [
    (`Taletskii.evalPoly_nonneg_of_mobius, `F0D1Audit.Sig_evalPoly_nonneg_of_mobius),
    (`Taletskii.fixed_cap_bound, `F0D1Audit.Sig_fixed_cap_bound),
    (`Taletskii.reduction_to_fixed_caps, `F0D1Audit.Sig_reduction_to_fixed_caps),
    (`Taletskii.universal_potential_sqrt, `F0D1Audit.Sig_universal_potential_sqrt),
    (`Taletskii.universal_potential_cube, `F0D1Audit.Sig_universal_potential_cube),
    (`Taletskii.universal_potential, `F0D1Audit.Sig_universal_potential),
    (`Taletskii.necessity_obstruction_K4_2K2, `F0D1Audit.Sig_necessity_obstruction_K4_2K2),
    (`Taletskii.necessity_of_universal, `F0D1Audit.Sig_necessity_of_universal),
    (`Taletskii.fugacity_phase_boundary_iff, `F0D1Audit.Sig_fugacity_phase_boundary_iff),
    (`Taletskii.critical_fugacity_bracket, `F0D1Audit.Sig_critical_fugacity_bracket),
    (`Taletskii.bracket_meaning, `F0D1Audit.Sig_bracket_meaning),
    (`Taletskii.two_branch_necessity_half, `F0D1Audit.Sig_two_branch_necessity_half),
    (`Taletskii.unit_exchange_interval_iff, `F0D1Audit.Sig_unit_exchange_interval_iff),
    (`Taletskii.sqrt_refinedRows, `F0D1Audit.Sig_sqrt_refinedRows),
    (`Taletskii.cube_refinedRows, `F0D1Audit.Sig_cube_refinedRows),
    (`Taletskii.branch_crossover, `F0D1Audit.Sig_branch_crossover),
    (`Taletskii.rational_unit_base, `F0D1Audit.Sig_rational_unit_base),
    (`Taletskii.rational_sqrt_instance, `F0D1Audit.Sig_rational_sqrt_instance)
  ]
  for (thmName, sigName) in pairs do
    let some (.thmInfo ti) := env.find? thmName
      | throwError "missing or non-theorem {thmName}"
    let some (.defnInfo di) := env.find? sigName
      | throwError "missing signature spec {sigName}"
    if ti.levelParams != di.levelParams || !eqExprStrict env [] 2000 ti.type di.value then
      throwError "strict signature/binder mismatch for {thmName}:\n  got: {ti.type}\n  exp: {di.value}"

  let allowed : List Name := [`propext, `Quot.sound]
  let mods : List Name := [
    `TaletskiiFugacity,
    `TaletskiiFugacity.OrderedRing,
    `TaletskiiFugacity.PolyCert,
    `TaletskiiFugacity.Packed,
    `TaletskiiFugacity.LocalScalars,
    `TaletskiiFugacity.Certificates,
    `TaletskiiFugacity.Branches,
    `TaletskiiFugacity.Graph,
    `TaletskiiFugacity.Induction,
    `TaletskiiFugacity.Main,
    `TaletskiiFugacity.RationalModel
  ]
  let mut libSet : Std.HashSet Name := {}
  let mut totalConsts : Nat := 0
  for mod in mods do
    let some idx := env.getModuleIdx? mod
      | throwError "missing module {mod}"
    let names := env.header.moduleData[idx.toNat]!.constNames
    for n in names do
      libSet := libSet.insert n
      totalConsts := totalConsts + 1
      let some ci := env.find? n | throwError "missing constant {n}"
      if ci matches .axiomInfo _ then
        throwError "declared axiom forbidden: {n}"
      if ci matches .opaqueInfo _ then
        throwError "opaque constant forbidden: {n}"
      let axs ← Lean.collectAxioms n
      for a in axs do
        if !allowed.contains a then
          throwError "unauthorized axiom {a} in {n}"
  if totalConsts != 1331 then
    throwError "expected 1331 TaletskiiFugacity constants, got {totalConsts}"

  -- Transitive closure audit: zero unpinned Taletskii library definitions/structures reachable
  -- from any of the 18 headline theorem types, 7 pinned structures, or 77 pinned definitions.
  let mut pinnedStructs : Std.HashSet Name := {}
  let mut pinnedStructCtors : Std.HashSet Name := {}
  for (gotName, _) in structPairs do
    pinnedStructs := pinnedStructs.insert gotName
    if let some (.inductInfo ig) := env.find? gotName then
      for c in ig.ctors do
        pinnedStructCtors := pinnedStructCtors.insert c
  let mut pinnedDefs : Std.HashSet Name := {}
  for (defName, _) in defPairs do
    pinnedDefs := pinnedDefs.insert defName
  let rflLocked : Std.HashSet Name :=
    [`Taletskii.completeGraph, `Taletskii.G8, `Taletskii.fracSetoid,
     `Taletskii.Rational.instZero, `Taletskii.Rational.instOne,
     `Taletskii.Rational.instAdd, `Taletskii.Rational.instMul,
     `Taletskii.Rational.instNeg, `Taletskii.Rational.instInv,
     `Taletskii.Rational.instLE, `Taletskii.Rational.instLT,
     `Taletskii.Rational.instOrderedField].foldl (fun s n => s.insert n) {}

  let mut work : List Name := []
  let mut visited : Std.HashSet Name := {}
  for (thmName, _) in pairs do
    if let some (.thmInfo ti) := env.find? thmName then
      for c in ti.type.getUsedConstants do
        work := c :: work
  for (gotName, _) in structPairs do
    if let some (.inductInfo ig) := env.find? gotName then
      for c in ig.type.getUsedConstants do
        work := c :: work
      for ctor in ig.ctors do
        if let some (.ctorInfo cg) := env.find? ctor then
          for c in cg.type.getUsedConstants do
            work := c :: work
  for (defName, _) in defPairs do
    work := defName :: work

  let isPinnedStructAux (c : Name) : Bool :=
    if pinnedStructs.contains c || pinnedStructCtors.contains c then
      true
    else
      match env.getProjectionFnInfo? c with
      | some pi => pinnedStructCtors.contains pi.ctorName
      | none =>
        match c with
        | .str parent suffix =>
            pinnedStructs.contains parent &&
              (suffix == "rec" || suffix == "recOn" || suffix == "casesOn" ||
               suffix == "noConfusion" || suffix == "noConfusionType" ||
               suffix == "below" || suffix == "brecOn")
        | _ => false

  let mut steps : Nat := 0
  while !work.isEmpty do
    steps := steps + 1
    if steps > 100000 then
      throwError "transitive closure audit exceeded step budget"
    match work with
    | [] => pure ()
    | c :: rest =>
      work := rest
      if visited.contains c || !libSet.contains c then
        continue
      visited := visited.insert c
      let some ci := env.find? c | throwError "missing library constant {c}"
      match ci with
      | .thmInfo _ =>
        -- Proof terms are proof-irrelevant and already axiom-checked across all 1,331 constants
        continue
      | .defnInfo di =>
        if pinnedDefs.contains c || isCompilerAux c || isPinnedStructAux c then
          for u in di.type.getUsedConstants do work := u :: work
          for u in di.value.getUsedConstants do work := u :: work
        else if rflLocked.contains c then
          -- Data fields are locked by Lock_* rfl theorems; remaining fields are Prop proofs
          continue
        else
          throwError "unpinned library definition transitively reachable from audited spec: {c}"
      | .inductInfo _ | .ctorInfo _ | .recInfo _ =>
        if !isPinnedStructAux c then
          throwError "unpinned library inductive/ctor/rec reachable from audited spec: {c}"
      | _ =>
        throwError "unexpected library constant kind reachable from audited spec: {c}"

  let allPublicTheorems : List Name := [
    `Taletskii.sub_def, `Taletskii.pow_zero, `Taletskii.pow_succ, `Taletskii.zero_add,
    `Taletskii.one_mul, `Taletskii.add_mul, `Taletskii.add_left_comm, `Taletskii.mul_left_comm,
    `Taletskii.neg_add_self, `Taletskii.add_left_cancel, `Taletskii.mul_zero, `Taletskii.zero_mul,
    `Taletskii.eq_neg_of_add_eq_zero, `Taletskii.neg_zero, `Taletskii.neg_neg, `Taletskii.neg_add,
    `Taletskii.neg_mul, `Taletskii.mul_neg, `Taletskii.ofNat_zero, `Taletskii.ofNat_one,
    `Taletskii.ofNat_succ, `Taletskii.ofNat_add, `Taletskii.ofNat_mul, `Taletskii.ofInt_natCast,
    `Taletskii.ofInt_sub_nat, `Taletskii.int_split, `Taletskii.ofInt_add, `Taletskii.ofInt_neg,
    `Taletskii.ofInt_nat_mul, `Taletskii.ofInt_mul, `Taletskii.pow_add, `Taletskii.mul_pow,
    `Taletskii.one_pow, `Taletskii.monD_nil, `Taletskii.monD_mul, `Taletskii.monBeq_eq,
    `Taletskii.monD_atom, `Taletskii.addTerm_den, `Taletskii.mpAdd_den, `Taletskii.mpMulTerm_den,
    `Taletskii.mpMul_den, `Taletskii.ofInt_one, `Taletskii.mpPow_den, `Taletskii.ofInt_neg_one_mul,
    `Taletskii.norm_den, `Taletskii.sub_self, `Taletskii.eq_of_sub_eq_zero, `Taletskii.ring_sound,
    `Taletskii.div_def, `Taletskii.le_rfl, `Taletskii.le_of_eq, `Taletskii.le_tr,
    `Taletskii.le_of_lt, `Taletskii.not_le_of_lt, `Taletskii.lt_of_not_le, `Taletskii.ne_of_gt,
    `Taletskii.lt_of_lt_of_le, `Taletskii.lt_of_le_of_lt, `Taletskii.add_le_add, `Taletskii.le_cert,
    `Taletskii.sub_nonneg, `Taletskii.le_of_sub_nonneg, `Taletskii.mul_nn, `Taletskii.add_nn,
    `Taletskii.mul_le_left, `Taletskii.mul_le_right, `Taletskii.mul_le_mul, `Taletskii.sq_nonneg,
    `Taletskii.zero_le_one, `Taletskii.zero_lt_one, `Taletskii.ofNat_nonneg, `Taletskii.ofNat_le,
    `Taletskii.ofNat_pos, `Taletskii.ofNat_lt, `Taletskii.ofInt_nonneg, `Taletskii.mul_eq_zero_left,
    `Taletskii.mul_pos, `Taletskii.add_pos_of_pos_of_nonneg, `Taletskii.le_of_mul_le_mul_left, `Taletskii.nonneg_of_mul_nonneg,
    `Taletskii.inv_pos, `Taletskii.div_le_iff, `Taletskii.le_div_iff, `Taletskii.pow_nonneg,
    `Taletskii.pow_pos, `Taletskii.one_le_pow, `Taletskii.pow_mono, `Taletskii.pow_le_pow_left,
    `Taletskii.forceZ_eq, `Taletskii.forceP_eq, `Taletskii.eval_nil, `Taletskii.eval_padd,
    `Taletskii.eval_pscale, `Taletskii.eval_psub, `Taletskii.eval_pmul, `Taletskii.eval_one,
    `Taletskii.eval_ppow, `Taletskii.eval_pX, `Taletskii.length_pscale, `Taletskii.length_padd,
    `Taletskii.hval_pscale, `Taletskii.hval_padd, `Taletskii.hval_snoc_zero, `Taletskii.length_mulLin,
    `Taletskii.hval_mulLin, `Taletskii.length_mobiusAux, `Taletskii.hval_mobiusAux, `Taletskii.hval_nonneg,
    `Taletskii.nonneg_of_hom, `Taletskii.evalPoly_nonneg_of_cleared, `Taletskii.evalPoly_nonneg_of_mobius, `Taletskii.ofNat_int,
    `Taletskii.ofInt_int, `Taletskii.nrm_padd, `Taletskii.nrm_pscale, `Taletskii.nrm_snoc,
    `Taletskii.nrm_mulLin, `Taletskii.nrm_mobiusAux, `Taletskii.eval_snoc, `Taletskii.eval_mulLin,
    `Taletskii.eval_mobiusAux, `Taletskii.allNonneg_of_digits, `Taletskii.mobiusClear_of_fastCert, `Taletskii.esum_congr,
    `Taletskii.esum_step, `Taletskii.esum_zero, `Taletskii.rep_head, `Taletskii.rep_tab,
    `Taletskii.rep_pascal, `Taletskii.eval_esumT, `Taletskii.eval_esumP, `Taletskii.eval_indP,
    `Taletskii.eval_YP, `Taletskii.eval_const, `Taletskii.allBelow_spec, `Taletskii.bothB_spec,
    `Taletskii.cert_spec, `Taletskii.point_of_mem, `Taletskii.del_sound, `Taletskii.coarse_sound,
    `Taletskii.inv_pow_mul, `Taletskii.sum_eq, `Taletskii.eval_muP, `Taletskii.exists_sign,
    `Taletskii.mu_zero_of_lt, `Taletskii.refined_sound, `Taletskii.row_sound, `Taletskii.rows_sound,
    `Taletskii.clique_sound, `Taletskii.noexit_sound, `Taletskii.eval_slackP, `Taletskii.exit_sound,
    `Taletskii.localScalars_of_checkAll, `Taletskii.sqrt_checks_two, `Taletskii.sqrt_checks_three, `Taletskii.sqrt_checks_rest,
    `Taletskii.sqrt_checks, `Taletskii.cube_checks_low, `Taletskii.cube_checks_high, `Taletskii.cube_clique_four,
    `Taletskii.unit_checks, `Taletskii.allRows_length, `Taletskii.sqrt_refinedRows, `Taletskii.cube_refinedRows,
    `Taletskii.sqrt_restore_check, `Taletskii.cube_restore_check, `Taletskii.esum_four_two, `Taletskii.esum_four_one,
    `Taletskii.one_le_of_pow, `Taletskii.one_lt_one_add, `Taletskii.sqrt_upper, `Taletskii.eval_sqrtQ,
    `Taletskii.eval_sqrtL, `Taletskii.eval_cubeL, `Taletskii.ofNat_one_mul, `Taletskii.sqrt_point,
    `Taletskii.sqrt_clique_four, `Taletskii.localScalars_sqrt, `Taletskii.restoreScalars_sqrt, `Taletskii.cube_upper,
    `Taletskii.cube_one_le, `Taletskii.eval_oneP_pos, `Taletskii.cube_rel, `Taletskii.localScalars_cube,
    `Taletskii.restoreScalars_cube, `Taletskii.branch_crossover, `Taletskii.unit_lower, `Taletskii.unit_upper,
    `Taletskii.localScalars_unit, `Taletskii.restoreScalars_unit, `Taletskii.sumList_append, `Taletskii.sumList_sublists,
    `Taletskii.wsum_eq, `Taletskii.ssum_le, `Taletskii.ssum_congr, `Taletskii.ssum_lin,
    `Taletskii.ssum_zero, `Taletskii.ssum_mul, `Taletskii.ssum_nonneg, `Taletskii.ssum_nonpos,
    `Taletskii.ssum_append, `Taletskii.ssum_perm, `Taletskii.ssum_filter, `Taletskii.ssum_card,
    `Taletskii.ssum_sublist, `Taletskii.ssum_le_nil, `Taletskii.wt_nonneg, `Taletskii.wt_true,
    `Taletskii.wt_false, `Taletskii.exists_perm_cons, `Taletskii.indep_iff, `Taletskii.admiss_iff,
    `Taletskii.compat_iff, `Taletskii.compat_one, `Taletskii.mem_resid, `Taletskii.resid_sublist,
    `Taletskii.filter_eq_nil, `Taletskii.resid_nil, `Taletskii.resid_eq_self, `Taletskii.resid_append,
    `Taletskii.indep_perm, `Taletskii.degIn_perm, `Taletskii.admiss_perm, `Taletskii.degIn_append,
    `Taletskii.degIn_cons, `Taletskii.degIn_mono, `Taletskii.degIn_full, `Taletskii.degIn_none,
    `Taletskii.degIn_pos, `Taletskii.admiss_mono, `Taletskii.indep_append, `Taletskii.indep_nil,
    `Taletskii.indep_single, `Taletskii.capSum_perm, `Taletskii.capSum_append, `Taletskii.capSum_cons,
    `Taletskii.capSum_mono, `Taletskii.indepPoly_eq, `Taletskii.admissPoly_eq, `Taletskii.indepPoly_nonneg,
    `Taletskii.admissPoly_nonneg, `Taletskii.indepPoly_perm, `Taletskii.admissPoly_perm, `Taletskii.indepPoly_mono,
    `Taletskii.psi_nonneg, `Taletskii.indepPoly_append, `Taletskii.indepPoly_cons, `Taletskii.admissPoly_cons,
    `Taletskii.presentPart_le, `Taletskii.presentPart_append, `Taletskii.card_le_cap, `Taletskii.light_isolated,
    `Taletskii.phi_zero, `Taletskii.phi_le, `Taletskii.admissPoly_component, `Taletskii.indepPoly_component,
    `Taletskii.indepPoly_cons_le, `Taletskii.one_add_nonneg, `Taletskii.one_le_one_add, `Taletskii.indepPoly_append_le,
    `Taletskii.indepPoly_le_resid, `Taletskii.restoration, `Taletskii.exterior_ratio, `Taletskii.cap_zero_conditioning,
    `Taletskii.bound_perm, `Taletskii.LocalScalars.lam_nonneg, `Taletskii.LocalScalars.t_pos, `Taletskii.LocalScalars.t_nonneg,
    `Taletskii.Yv_nonneg, `Taletskii.Pivot.indep_pivot, `Taletskii.Pivot.bound_del, `Taletskii.Pivot.bound_of_present,
    `Taletskii.Pivot.ihR, `Taletskii.Pivot.resid_bound, `Taletskii.Pivot.phi_bound, `Taletskii.Pivot.coarse_bound,
    `Taletskii.Pivot.bound_coarse, `Taletskii.Pivot.net_nonpos, `Taletskii.Pivot.present_eq_net, `Taletskii.Pivot.exists_adj_of_not_indep,
    `Taletskii.Pivot.net_le, `Taletskii.Pivot.bound_refined, `Taletskii.Pivot.esum_two, `Taletskii.Pivot.bound_clique,
    `Taletskii.Pivot.net_nil, `Taletskii.Pivot.net_single, `Taletskii.Pivot.net_two, `Taletskii.Pivot.net_sum,
    `Taletskii.Pivot.unit_capSum, `Taletskii.Pivot.bound_noexit, `Taletskii.Pivot.bound_exit, `Taletskii.exists_max,
    `Taletskii.exists_pivot, `Taletskii.Pivot.bound_row, `Taletskii.fixed_cap_step, `Taletskii.fixed_cap_bound,
    `Taletskii.demandOK_iff, `Taletskii.capSum_signed, `Taletskii.nonneg_cap_bound, `Taletskii.restore_one,
    `Taletskii.reduction_to_fixed_caps, `Taletskii.universal_potential_sqrt, `Taletskii.universal_potential_cube, `Taletskii.universal_potential,
    `Taletskii.ssum_countPoly, `Taletskii.demandPoly_of_count, `Taletskii.indepFull_of_count, `Taletskii.G8_caps,
    `Taletskii.G8_demand, `Taletskii.G8_indep, `Taletskii.necessity_obstruction_K4_2K2, `Taletskii.necessity_of_universal,
    `Taletskii.fugacity_phase_boundary_iff, `Taletskii.critical_fugacity_bracket, `Taletskii.bracket_meaning, `Taletskii.K1_caps,
    `Taletskii.two_branch_necessity_half, `Taletskii.K4_caps, `Taletskii.K2_caps, `Taletskii.unit_exchange_interval_iff,
    `Taletskii.int_cancel, `Taletskii.Rational.fadd_congr, `Taletskii.Rational.fmul_congr, `Taletskii.Rational.fneg_congr,
    `Taletskii.Rational.num_pos_congr, `Taletskii.Rational.num_neg_congr, `Taletskii.Rational.finv_congr, `Taletskii.Rational.finv_mul,
    `Taletskii.Rational.fle_mono, `Taletskii.Rational.fle_congr, `Taletskii.Rational.mk_eq, `Taletskii.Rational.mk_le,
    `Taletskii.rational_unit_base, `Taletskii.rational_sqrt_instance
  ]
  let zeroAxiomTargets : List Name := [
    `Taletskii.sub_def, `Taletskii.pow_zero, `Taletskii.pow_succ, `Taletskii.zero_add,
    `Taletskii.one_mul, `Taletskii.add_mul, `Taletskii.add_left_comm, `Taletskii.mul_left_comm,
    `Taletskii.neg_add_self, `Taletskii.add_left_cancel, `Taletskii.mul_zero, `Taletskii.zero_mul,
    `Taletskii.eq_neg_of_add_eq_zero, `Taletskii.neg_zero, `Taletskii.neg_neg, `Taletskii.neg_add,
    `Taletskii.neg_mul, `Taletskii.mul_neg, `Taletskii.ofNat_zero, `Taletskii.ofNat_one,
    `Taletskii.ofNat_succ, `Taletskii.ofNat_add, `Taletskii.ofNat_mul, `Taletskii.ofInt_natCast,
    `Taletskii.pow_add, `Taletskii.mul_pow, `Taletskii.one_pow, `Taletskii.monD_nil,
    `Taletskii.monD_mul, `Taletskii.monD_atom, `Taletskii.ofInt_one, `Taletskii.sub_self,
    `Taletskii.eq_of_sub_eq_zero, `Taletskii.div_def, `Taletskii.le_rfl, `Taletskii.le_of_eq,
    `Taletskii.le_tr, `Taletskii.le_of_lt, `Taletskii.not_le_of_lt, `Taletskii.lt_of_not_le,
    `Taletskii.ne_of_gt, `Taletskii.lt_of_lt_of_le, `Taletskii.lt_of_le_of_lt, `Taletskii.add_le_add,
    `Taletskii.mul_nn, `Taletskii.forceZ_eq, `Taletskii.forceP_eq, `Taletskii.eval_nil,
    `Taletskii.esum_congr, `Taletskii.esum_step, `Taletskii.rep_head, `Taletskii.rep_tab,
    `Taletskii.eval_const, `Taletskii.exists_sign, `Taletskii.sqrt_checks_two, `Taletskii.sqrt_checks_three,
    `Taletskii.sqrt_checks_rest, `Taletskii.cube_checks_low, `Taletskii.cube_checks_high, `Taletskii.cube_clique_four,
    `Taletskii.unit_checks, `Taletskii.allRows_length, `Taletskii.sqrt_refinedRows, `Taletskii.cube_refinedRows,
    `Taletskii.sqrt_restore_check, `Taletskii.cube_restore_check, `Taletskii.ofNat_one_mul, `Taletskii.branch_crossover,
    `Taletskii.ssum_le, `Taletskii.ssum_congr, `Taletskii.ssum_append, `Taletskii.wt_true,
    `Taletskii.wt_false, `Taletskii.exists_perm_cons, `Taletskii.filter_eq_nil, `Taletskii.indep_nil,
    `Taletskii.presentPart_append, `Taletskii.LocalScalars.lam_nonneg, `Taletskii.Pivot.ihR, `Taletskii.critical_fugacity_bracket
  ]
  if allPublicTheorems.length != 334 then
    throwError "expected 334 public theorems, got {allPublicTheorems.length}"
  let mut actualZeroCount : Nat := 0
  for n in allPublicTheorems do
    let some (.thmInfo _) := env.find? n
      | throwError "public theorem target is not a theorem: {n}"
    let axs ← Lean.collectAxioms n
    let expectedZero := zeroAxiomTargets.contains n
    if axs.isEmpty != expectedZero then
      throwError "zero-axiom exact-set mismatch for {n}: axioms={axs.toList}, expectedZero={expectedZero}"
    if axs.isEmpty then
      actualZeroCount := actualZeroCount + 1
  if actualZeroCount != zeroAxiomTargets.length then
    throwError "expected {zeroAxiomTargets.length} zero-axiom theorems, got {actualZeroCount}"

end F0D1Audit
