/-
  Isogeny invariance of the Birch–Swinnerton-Dyer quotient: the bookkeeping.

  For an isogeny `φ : E → E'` of elliptic curves over `ℚ` with dual `φ'`, write

    k  = |E(ℚ)[φ]|,          k' = |E'(ℚ)[φ']|,
    c  = |E'(ℚ)/φE(ℚ)|,      c' = |E(ℚ)/φ'E'(ℚ)|,
    s  = |Ш(E)[φ]|,          s' = |Ш(E')[φ']|,
    P  = ∏_v |coker φ_v| / |ker φ_v|   (product over all places).

  Four classical inputs are taken as hypotheses:

    (Sel)   |Sel^φ| / |Sel^φ'| = (k/k') · P            (Cassels)
            with |Sel^φ| = c·s and |Sel^φ'| = c'·s'    (descent sequences)
    (CT)    |Ш(E)| / |Ш(E')| = s / s'                  (Cassels–Tate duality)
    (loc)   P = Ω' ∏c'_p / (Ω ∏c_p)                    (local Euler characteristics)
    (MW)    c/k = i·t'/t,  c'/k' = i'·t/t',  Reg'·i = Reg·i'
                                                       (index of φ on the free parts)

  The theorems below prove that these force the quotient
  `Ω · Reg · |Ш| · ∏c_p / |tors|²` to be the same for `E` and `E'`, record
  the exact class data found by the accompanying verifier, and show that the
  partial product `Reg · |Ш|` is not an isogeny invariant.

  Only the `Init` prelude is used.
-/
namespace BsdQuotientIsogeny

/-! ## The quotient and its invariance -/

/-- Arithmetic data of one curve. `omega` and `reg` are measured in units of a
fixed real number, so that only their ratios inside an isogeny class matter. -/
structure Data where
  omega : Rat
  reg : Rat
  sha : Rat
  tam : Rat
  tors : Rat

def Data.quotient (E : Data) : Rat :=
  E.omega * E.reg * E.sha * E.tam / (E.tors * E.tors)

theorem mul_cancel_left {a b c : Rat} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have h0 : a * (b - c) = 0 := by grind
  rcases Rat.mul_eq_zero.mp h0 with h1 | h1
  · exact absurd h1 ha
  · grind

theorem mul_self_ne_zero {a : Rat} (ha : a ≠ 0) : a * a ≠ 0 := by
  intro h
  rcases Rat.mul_eq_zero.mp h with h1 | h1 <;> exact ha h1

/-- From `Reg' · i² = d^r · Reg` and `i · i' = d^r` one gets `Reg' · i = Reg · i'`. -/
theorem reg_index (reg reg' i i' dr : Rat) (hi : i ≠ 0)
    (h1 : reg' * (i * i) = dr * reg) (h2 : i * i' = dr) : reg' * i = reg * i' := by
  apply mul_cancel_left hi
  grind

/-- The Selmer-ratio identity forces the three ratios to multiply to one
(cross-multiplied form: `P · (c'/k') · s' = (c/k) · s`). -/
theorem selmer_bookkeeping (c c' k k' s s' P : Rat) (hk : k ≠ 0) (hk' : k' ≠ 0)
    (hSel : c * s * k' = c' * s' * k * P) :
    P * (c' / k') * s' = (c / k) * s := by
  have e1 : c' / k' * k' = c' := Rat.div_mul_cancel hk'
  have e2 : c / k * k = c := Rat.div_mul_cancel hk
  apply mul_cancel_left hk
  apply mul_cancel_left hk'
  grind

/-- The polynomial core of the invariance: `P · i' · s' · t² = i · s · t'²`. -/
theorem index_core (c c' k k' s s' i i' P t t' : Rat) (hk : k ≠ 0) (hk' : k' ≠ 0)
    (hz : c * t = i * t' * k) (hz' : c' * t' = i' * t * k')
    (hSel : c * s * k' = c' * s' * k * P) :
    P * i' * s' * (t * t) = i * s * (t' * t') := by
  apply mul_cancel_left hk
  apply mul_cancel_left hk'
  grind

/-- **Isogeny invariance of the BSD quotient** (Cassels), reduced to its four
inputs. -/
theorem quotient_isogeny_invariant (E E' : Data) (c c' k k' s s' i i' P : Rat)
    (ht : E.tors ≠ 0) (ht' : E'.tors ≠ 0)
    (hk : k ≠ 0) (hk' : k' ≠ 0) (hs : s ≠ 0) (hi : i ≠ 0)
    (hloc : E'.omega * E'.tam = P * (E.omega * E.tam))
    (hCT : E.sha * s' = E'.sha * s)
    (hz : c * E.tors = i * E'.tors * k)
    (hz' : c' * E'.tors = i' * E.tors * k')
    (hreg : E'.reg * i = E.reg * i')
    (hSel : c * s * k' = c' * s' * k * P) :
    E'.quotient = E.quotient := by
  have core := index_core c c' k k' s s' i i' P E.tors E'.tors hk hk' hz hz' hSel
  have htt := mul_self_ne_zero ht
  have htt' := mul_self_ne_zero ht'
  have cross : E'.omega * E'.reg * E'.sha * E'.tam * (E.tors * E.tors)
      = E.omega * E.reg * E.sha * E.tam * (E'.tors * E'.tors) := by
    apply mul_cancel_left hi
    apply mul_cancel_left hs
    grind
  simp only [Data.quotient]
  have e1 := Rat.div_mul_cancel (a := E'.omega * E'.reg * E'.sha * E'.tam) htt'
  have e2 := Rat.div_mul_cancel (a := E.omega * E.reg * E.sha * E.tam) htt
  apply mul_cancel_left htt
  apply mul_cancel_left htt'
  grind

/-! ## Exact class data (from the verifier) -/

/-- One curve of a class, relative to the first curve of the class:
`Ω/Ω₀ = on/od`, `Reg/Reg₀ = rn/rd`, Tamagawa product, torsion order, `|Ш|`. -/
structure Row where
  on : Nat
  od : Nat
  rn : Nat
  rd : Nat
  tam : Nat
  tors : Nat
  sha : Nat
deriving DecidableEq

/-- Cross-multiplied equality of the quotients of two rows. -/
def Row.sameQuotient (x y : Row) : Bool :=
  x.on * x.rn * x.sha * x.tam * (y.od * y.rd * (y.tors * y.tors))
    == y.on * y.rn * y.sha * y.tam * (x.od * x.rd * (x.tors * x.tors))

/-- Cross-multiplied equality of `Reg · |Ш|` for two rows. -/
def Row.sameRegSha (x y : Row) : Bool :=
  x.rn * x.sha * y.rd == y.rn * y.sha * x.rd

def allSame : List Row → Bool
  | [] => true
  | x :: xs => xs.all (Row.sameQuotient x)

/-- `11a3, 11a1, 11a2` (5-isogenies, rank 0). -/
def class11a : List Row :=
  [⟨1, 1, 1, 1, 1, 5, 1⟩, ⟨1, 5, 1, 1, 5, 5, 1⟩, ⟨1, 25, 1, 1, 1, 1, 1⟩]

/-- `37b3, 37b1, 37b2` (3-isogenies, rank 0). -/
def class37b : List Row :=
  [⟨1, 1, 1, 1, 1, 3, 1⟩, ⟨1, 3, 1, 1, 3, 3, 1⟩, ⟨1, 9, 1, 1, 1, 1, 1⟩]

/-- The four curves of `681b` (2-isogenies, rank 0, `|Ш| = 9`). -/
def class681b : List Row :=
  [⟨1, 1, 1, 1, 4, 4, 9⟩, ⟨1, 1, 1, 1, 4, 4, 9⟩, ⟨1, 2, 1, 1, 2, 2, 9⟩, ⟨1, 1, 1, 1, 1, 2, 9⟩]

/-- Four curves of conductor 777 (2-isogenies, rank 0, `|Ш|` jumps from 1 to 4). -/
def class777 : List Row :=
  [⟨1, 1, 1, 1, 8, 4, 1⟩, ⟨2, 1, 1, 1, 1, 2, 1⟩, ⟨1, 2, 1, 1, 4, 4, 4⟩, ⟨1, 2, 1, 1, 4, 2, 1⟩]

/-- `65a1, 65a2` (2-isogeny, rank 1, index 2). -/
def class65a : List Row :=
  [⟨1, 1, 1, 1, 1, 2, 1⟩, ⟨1, 2, 1, 2, 4, 2, 1⟩]

/-- Two curves of conductor 2454 (2-isogeny, rank 2, index 1). -/
def class2454 : List Row :=
  [⟨1, 1, 1, 1, 4, 2, 1⟩, ⟨1, 2, 4, 1, 2, 2, 1⟩]

theorem class11a_invariant : allSame class11a = true := by decide
theorem class37b_invariant : allSame class37b = true := by decide
theorem class681b_invariant : allSame class681b = true := by decide
theorem class777_invariant : allSame class777 = true := by decide
theorem class65a_invariant : allSame class65a = true := by decide
theorem class2454_invariant : allSame class2454 = true := by decide

/-- In `11a` the period, the Tamagawa product and the torsion order all move. -/
theorem class11a_factors_jump :
    class11a.map (fun x => (x.on, x.od, x.tam, x.tors))
      = [(1, 1, 1, 5), (1, 5, 5, 5), (1, 25, 1, 1)] := by decide

/-- In the conductor-777 class the order of `Ш` is not constant. -/
theorem class777_sha_jumps : class777.map (fun x => x.sha) = [1, 1, 4, 1] := by decide

/-- `Reg · |Ш|` differs between the two curves of `65a` (ratio `1/2`). -/
theorem class65a_regsha_jumps :
    (class65a.map (fun x => Row.sameRegSha ⟨1, 1, 1, 1, 1, 2, 1⟩ x)) = [true, false] := by decide

/-- `Reg · |Ш|` differs between the two rank-2 curves of conductor 2454 (ratio `4`). -/
theorem class2454_regsha_jumps :
    (class2454.map (fun x => Row.sameRegSha ⟨1, 1, 1, 1, 4, 2, 1⟩ x)) = [true, false] := by decide

/-! ## `Reg · |Ш|` is never invariant under a 2-isogeny in odd rank -/

theorem even_of_sq_even (x : Nat) (h : (x * x) % 2 = 0) : x % 2 = 0 := by
  rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
  · exact h0
  · rw [Nat.mul_mod, h1] at h; omega

/-- `√2` is irrational: `x² = 2y²` has no solution with `y > 0`. -/
theorem sq_ne_two_mul_sq : ∀ (y x : Nat), 0 < y → x * x ≠ 2 * (y * y)
  | y, x, hy, h => by
    have hx : x % 2 = 0 := even_of_sq_even x (by omega)
    have hxk : x = 2 * (x / 2) := by omega
    have h2 : y * y = 2 * ((x / 2) * (x / 2)) := by
      have h3 : 2 * (x / 2) * (2 * (x / 2)) = 2 * (y * y) := by rw [← hxk]; exact h
      have h4 : 2 * (x / 2) * (2 * (x / 2)) = 2 * (2 * ((x / 2) * (x / 2))) := by
        ac_rfl
      omega
    have hk : 0 < x / 2 := by
      rcases Nat.eq_zero_or_pos (x / 2) with h0 | h0
      · rw [h0] at h2
        have : y * y = 0 := by omega
        have : y = 0 := by
          rcases Nat.mul_eq_zero.mp this with h5 | h5 <;> exact h5
        omega
      · exact h0
    have hlt : x / 2 < y := by
      apply Nat.mul_self_lt_mul_self_iff.mp
      have : 0 < (x / 2) * (x / 2) := Nat.mul_pos hk hk
      omega
    exact sq_ne_two_mul_sq (x / 2) y hk h2
termination_by y => y

/-- `2^(2m+1)` is not a rational square: `x² = 2^(2m+1) y²` has no solution with `y > 0`. -/
theorem sq_ne_odd_pow_two_mul_sq (m y x : Nat) (hy : 0 < y) :
    x * x ≠ 2 ^ (2 * m + 1) * (y * y) := by
  intro h
  have hq : 2 ^ (2 * m) = 2 ^ m * 2 ^ m := by rw [Nat.two_mul, Nat.pow_add]
  have hp : 2 ^ (2 * m + 1) = 2 * (2 ^ m * 2 ^ m) := by
    rw [Nat.pow_succ, hq, Nat.mul_comm]
  have h2 : x * x = 2 * ((2 ^ m * y) * (2 ^ m * y)) := by
    rw [h, hp]
    ac_rfl
  exact sq_ne_two_mul_sq (2 ^ m * y) x (Nat.mul_pos (Nat.pow_pos (by omega)) hy) h2

/-- **`Reg · |Ш|` is not an isogeny invariant.** Let `φ` be a 2-isogeny between
curves of odd rank `2m+1`, with Mordell–Weil index `i`, so that
`Reg' · i² = 2^(2m+1) · Reg`; here `ρ, ρ'` are the regulators in a common unit.
Since `|Ш| = x²` and `|Ш'| = x'²` are squares (Cassels–Tate), the products
`Reg · |Ш|` and `Reg' · |Ш'|` are different. -/
theorem reg_sha_not_invariant (m ρ ρ' i x x' : Nat) (hρ : 0 < ρ) (hx' : 0 < x')
    (hlaw : ρ' * (i * i) = 2 ^ (2 * m + 1) * ρ) :
    ρ' * (x' * x') ≠ ρ * (x * x) := by
  intro heq
  have h1 : ρ * ((x * i) * (x * i)) = ρ * (2 ^ (2 * m + 1) * (x' * x')) := by
    calc ρ * ((x * i) * (x * i)) = (ρ * (x * x)) * (i * i) := by
            ac_rfl
      _ = (ρ' * (x' * x')) * (i * i) := by rw [heq]
      _ = (ρ' * (i * i)) * (x' * x') := by
            ac_rfl
      _ = (2 ^ (2 * m + 1) * ρ) * (x' * x') := by rw [hlaw]
      _ = ρ * (2 ^ (2 * m + 1) * (x' * x')) := by
            ac_rfl
  have h2 := Nat.eq_of_mul_eq_mul_left hρ h1
  exact sq_ne_odd_pow_two_mul_sq m x' (x * i) hx' h2

/-! ## Index cancellation in the Weil-étale Euler characteristic

Over a global function field the leading coefficient is `q^χ` times an
alternating product of orders of finite groups, and a degree discriminant. The
torsion part is `|Ш| ∏c_v / (I · |A_tors| · |A^∨_tors|)` and the discriminant on
the connected sections is `Reg · I`, where `I` is an index on free quotients. The
index cancels. -/
theorem weil_etale_index_cancel (sha tam I t t' reg : Rat) (hI : I ≠ 0) (ht : t ≠ 0)
    (ht' : t' ≠ 0) :
    (sha * tam / (I * t * t')) * (reg * I) = sha * reg * tam / (t * t') := by
  have hIt : I * t * t' ≠ 0 := by
    intro h
    rcases Rat.mul_eq_zero.mp h with h1 | h1
    · rcases Rat.mul_eq_zero.mp h1 with h2 | h2
      · exact hI h2
      · exact ht h2
    · exact ht' h1
  have htt : t * t' ≠ 0 := by
    intro h
    rcases Rat.mul_eq_zero.mp h with h1 | h1
    · exact ht h1
    · exact ht' h1
  have e1 := Rat.div_mul_cancel (a := sha * tam) hIt
  have e2 := Rat.div_mul_cancel (a := sha * reg * tam) htt
  apply mul_cancel_left hIt
  apply mul_cancel_left htt
  grind

end BsdQuotientIsogeny
