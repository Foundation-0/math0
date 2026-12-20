import Init
import RigiditySemiring
import OrderedCurvatureRigidity
import UltrametricCurvatureRigidity

/-!
# Minimal Obstruction Quartet `(O1)–(O4)`: Sharp Regime-Separation Certificates

Proves that no single scalar invariant can collapse the curvature–rigidity bridge,
via four mechanism-independent counterexample certificates:

1. **(O1) Archimedean vs. Ultrametric Semiring & Gauge Exclusion:**
   - Semiring trichotomy & mutual exclusion (`idempotent_not_addCancellative`,
     `semiring_trichotomy_all_three_inhabited`, `polarization_impossible_in_positive_semiring`).
   - Same-target gauge orthogonality (`absGauge Q` Archimedean vs `padic2GaugeQ` ultrametric,
     both targeting `ArchTarget Q`).
   - Sharp isometry wall: over any `OrderedDomain`, every `c`-isometry is affine
     (`archimedean_isometry_forces_affine`), so `x + p x^2` fails Archimedean `1`-isometry,
     yet IS a global `CurvatureDominant p 0` & `ValSlopeMap p 0` ultrametric isometry for every prime `p`.
   - Unit-square growth vs `p`-adic contraction and `𝔽₂` isotropic matrix `[[1, 1], [1, 1]]`
     (`A ≠ 0` yet `Aᵀ A = 0`).
2. **(O2) Indefinite Signature Obstruction (Krein `(1, -1)` over `ℤ²`):**
   - `kreinB` is a genuine `SymBilinear ℤ` with a non-trivial `SelfAdjointShift`, so all
     pure-ring identities (`cat0_four_point_identity`, `schoenberg_zero_sum_identity`,
     `hankel_symm`, `affine_pencil_symm`) hold verbatim — yet nonzero isotropic `(1, 1)`,
     Cauchy–Schwarz violation at `(1, 0), (0, 1)`, Schoenberg violation, and Hankel
     negativity simultaneously shatter every definite Regime-I law.
3. **(O3) Multi-Prime Cross-Coupling Obstruction (Belyi Degree-18 Minimality & Uniqueness):**
   - `A = [2, 3, 3, 10]` vs `B = [1, 5, 6, 6]`: exact difference `C_A(m) - C_B(m) = 4*(1_{10∣m} - 1_{6∣m})`
     for ALL `m : Nat`, exact prime-power marginal agreement `C_A(p^k) = C_B(p^k)` for ALL primes `p`
     and ALL `k : Nat`, exact `Q_syz` reversal `54/53 > 1 > 54/55` (`108/(96 + C_X(6))`), AND
     pure-algebraic proof of exact minimality (`D < 18` impossible) and uniqueness at `D = 18`.
4. **(O4) Single-Place Ultrametric Flattening vs. Ordered Quadratic Expansion (Möbius):**
   - Exact rational identity `φ_u(a) * φ_u(b) = u + (u - 1)*(u - a*b)/(a*b + 1 + a + b)` in `Q`.
   - On `A_k = {2^j : k ≤ j ≤ 2k}`, `u = 2^(3k)` (`k ≥ 1`):
     - `padic2GaugeQ` / `valP 2` flattens every product to `v_2 = i + j ∈ [2k, 4k]` (size `2k + 1`).
     - Exact collision iff: involution collapse on `i + j = 3k` + Vieta uniqueness off `i + j = 3k`.
     - Exact all-`k ≥ 1` quadratic cardinality: `|φ_u(A_k) · φ_u(A_k)| = (k + 2)*(k + 1)/2 - k/2`.
-/

namespace UnivCurvRigidity

/-! ## Certificate (O1): Archimedean vs. Ultrametric Semiring & Gauge Exclusion -/

/-- `(O1a)` Abstract semiring exclusion, trichotomy (`Γ₃`), polarisation wall, and same-target
    gauge orthogonality (`|·|_∞` vs `|·|_2` inside `ArchTarget Q`). -/
theorem obs1_semiring_trichotomy_and_gauge_exclusion :
    (∀ {Γ : Type} (S : RigiditySemiring Γ), ¬ (S.Idempotent ∧ S.AddCancellative)) ∧
    (∀ {Γ : Type} (S : RigiditySemiring Γ), ¬ ∃ u : Γ, S.add S.one u = S.zero) ∧
    (TropTarget.rigiditySemiring.Idempotent ∧
     (ArchTarget.rigiditySemiring intOrderedDomain).AddCancellative ∧
     ¬ LeadingTermSemiring.rigiditySemiring.Idempotent ∧
     ¬ LeadingTermSemiring.rigiditySemiring.AddCancellative) ∧
    ((absGauge Q.orderedDomain).Archimedean ∧
     padic2GaugeQ.NonArchimedean ∧
     padic2GaugeQ.StrongTriangle) := by
  refine ⟨fun S => S.idempotent_not_addCancellative,
          fun S => S.polarization_impossible_in_positive_semiring,
          ?_,
          same_target_gauge_orthogonality⟩
  exact ⟨TropTarget.trop_is_idempotent,
         ArchTarget.arch_addCancellative intOrderedDomain,
         LeadingTermSemiring.gamma3_not_idempotent,
         LeadingTermSemiring.gamma3_not_addCancellative⟩

/-- `(O1b)` Sharp isometry wall: over `ℤ` (or any `OrderedDomain`), `G(x) = x + p * x^2`
    CANNOT be an Archimedean `1`-isometry (by `archimedean_isometry_forces_affine`), yet for
    EVERY prime `p` it IS a global `CurvatureDominant p 0` and `ValSlopeMap p 0` ultrametric isometry. -/
theorem obs1_isometry_rigidity_vs_flexibility {p : Nat} (hp : IsPrime p) :
    (¬ ∀ x y : Int, ((x + (p : Int) * x ^ 2) - (y + (p : Int) * y ^ 2)) *
                    ((x + (p : Int) * x ^ 2) - (y + (p : Int) * y ^ 2)) =
                    (1 : Int) * 1 * ((x - y) * (x - y))) ∧
    CurvatureDominant p 0 (fun x => x + (p : Int) * x ^ 2) ∧
    ValSlopeMap p 0 (fun x => x + (p : Int) * x ^ 2) := by
  have hnot_arch : ¬ ∀ x y : Int,
      ((x + (p : Int) * x ^ 2) - (y + (p : Int) * y ^ 2)) *
      ((x + (p : Int) * x ^ 2) - (y + (p : Int) * y ^ 2)) =
      (1 : Int) * 1 * ((x - y) * (x - y)) := by
    intro hiso
    have haff := archimedean_isometry_forces_affine intOrderedDomain (1 : Int)
      (by exact intOrderedDomain.zero_lt_one) (fun x => x + (p : Int) * x ^ 2)
      (fun x y => by
        change ((x + (p : Int) * x ^ 2) + -(y + (p : Int) * y ^ 2)) *
               ((x + (p : Int) * x ^ 2) + -(y + (p : Int) * y ^ 2)) =
               (1 : Int) * 1 * ((x + -y) * (x + -y))
        have hsub : ∀ a b : Int, a + -b = a - b := fun a b => rfl
        rw [hsub, hsub]
        exact hiso x y)
    have hp2 := hp.1
    rcases haff with ⟨s, hs, hlin⟩
    have h1 := hlin 1
    change (1 : Int) + (p : Int) * 1 ^ 2 = (0 + (p : Int) * 0 ^ 2) + s * 1 * 1 at h1
    have h0 : (0 : Int) + (p : Int) * 0 ^ 2 = 0 := by simp
    have h1' : (1 : Int) ^ 2 = 1 := rfl
    rw [h0, h1'] at h1
    cases hs with
    | inl hsp =>
      change s = 1 at hsp; subst hsp; omega
    | inr hsn =>
      change s = -1 at hsn; subst hsn; omega
  have hnl := nonlinear_power_isometry (p := p) (s := 1) (d := 2) hp (by omega)
  have hfun : (fun x : Int => x + ((p ^ 1 : Nat) : Int) * x ^ 2) =
              (fun x : Int => x + (p : Int) * x ^ 2) := by
    funext x; rw [Nat.pow_one]
  rw [hfun] at hnl
  exact ⟨hnot_arch, hnl.1, hnl.2.1⟩

/-- `(O1c)` Unit-square Archimedean growth (`p > 1` in `ℤ`) vs `p`-adic contraction
    (`|p|_p ≺ |1|_p` in `TropTarget`) and characteristic-2 isotropic Gram collapse
    (`A = [[1, 1], [1, 1]] ≠ 0` over `𝔽₂` yet `Aᵀ A = 0`). -/
def f2AllOnes : Fin 2 → Fin 2 → Bool := fun _ _ => true

def f2Gram (A : Fin 2 → Fin 2 → Bool) (i j : Fin 2) : Bool :=
  xor (A 0 i && A 0 j) (A 1 i && A 1 j)

theorem obs1_unit_square_and_char2_collapse {p : Nat} (hp : IsPrime p) :
    ((1 : Int) < (p : Int)) ∧
    TropTarget.rigiditySemiring.lt ((padicTropGauge p hp).eval (p : Int))
                                   ((padicTropGauge p hp).eval (1 : Int)) ∧
    (f2AllOnes 0 0 ≠ false ∧ ∀ i j : Fin 2, f2Gram f2AllOnes i j = false) := by
  have hp2 := hp.1
  have hlt : TropTarget.rigiditySemiring.lt ((padicTropGauge p hp).eval (p : Int))
                                            ((padicTropGauge p hp).eval (1 : Int)) := by
    dsimp [padicTropGauge, RigiditySemiring.lt, TropTarget.rigiditySemiring, TropTarget.tle]
    have hp0 : (p : Int) ≠ 0 := by omega
    simp only [hp0, ↓reduceIte]
    have hvp : valP p p = 1 := by
      have h1 : valP p (p ^ 1) = 1 := valP_pow hp2
      simpa [Nat.pow_one] using h1
    have hv1 : valP p 1 = 0 :=
      valP_of_not_dvd (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
    rw [hvp, hv1]
    exact ⟨by omega, fun h => by injection h with h'; omega⟩
  refine ⟨by omega, hlt, by decide, ?_⟩
  intro ⟨i, hi⟩ ⟨j, hj⟩
  have hic : i = 0 ∨ i = 1 := by omega
  have hjc : j = 0 ∨ j = 1 := by omega
  rcases hic with rfl | rfl <;> rcases hjc with rfl | rfl <;> rfl

/-! ## Certificate (O2): Indefinite Signature Obstruction (Krein `(1, -1)` over `ℤ²`) -/

def int2Module : RModule intOrderedDomain.toCommRing (Int × Int) where
  zero := (0, 0)
  add := fun u v => (u.1 + v.1, u.2 + v.2)
  neg := fun u => (-u.1, -u.2)
  smul := fun r u => (r * u.1, r * u.2)
  add_assoc := fun u v w => by apply Prod.ext <;> exact Int.add_assoc ..
  add_comm := fun u v => by apply Prod.ext <;> exact Int.add_comm ..
  zero_add := fun u => by apply Prod.ext <;> exact Int.zero_add ..
  add_left_neg := fun u => by apply Prod.ext <;> exact Int.add_left_neg ..
  smul_add := fun r u v => by apply Prod.ext <;> exact Int.mul_add ..
  add_smul := fun r s u => by apply Prod.ext <;> exact Int.add_mul ..
  mul_smul := fun r s u => by apply Prod.ext <;> exact Int.mul_assoc ..
  one_smul := fun u => by apply Prod.ext <;> exact Int.one_mul ..

def kreinBilinear : SymBilinear intOrderedDomain.toCommRing int2Module where
  B := fun u v => u.1 * v.1 - u.2 * v.2
  symm := fun u v => by
    rw [Int.mul_comm u.1 v.1, Int.mul_comm u.2 v.2]
  add_left := fun u v w => by
    change (u.1 + v.1) * w.1 - (u.2 + v.2) * w.2 = (u.1 * w.1 - u.2 * w.2) + (v.1 * w.1 - v.2 * w.2)
    rw [Int.add_mul, Int.add_mul]; omega
  smul_left := fun r u v => by
    change (r * u.1) * v.1 - (r * u.2) * v.2 = r * (u.1 * v.1 - u.2 * v.2)
    rw [Int.mul_sub, Int.mul_assoc, Int.mul_assoc]

/-- Non-diagonal `kreinB`-self-adjoint shift `T(x, y) = (2x + y, -x + 3y)`. -/
def kreinShift : SelfAdjointShift intOrderedDomain.toCommRing int2Module kreinBilinear where
  T := fun u => (2 * u.1 + u.2, -u.1 + 3 * u.2)
  map_add := fun u v => by
    apply Prod.ext <;> (dsimp [int2Module]; omega)
  map_smul := fun r u => by
    apply Prod.ext
    · change 2 * (r * u.1) + r * u.2 = r * (2 * u.1 + u.2)
      rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm 2 r, Int.mul_assoc]
    · change -(r * u.1) + 3 * (r * u.2) = r * (-u.1 + 3 * u.2)
      rw [Int.mul_add, Int.mul_neg, ← Int.mul_assoc, Int.mul_comm 3 r, Int.mul_assoc]
  selfAdj := fun u v => by
    change (2 * u.1 + u.2) * v.1 - (-u.1 + 3 * u.2) * v.2 =
           u.1 * (2 * v.1 + v.2) - u.2 * (-v.1 + 3 * v.2)
    simp only [Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg]
    have h1 : 2 * u.1 * v.1 = u.1 * (2 * v.1) := by
      calc 2 * u.1 * v.1 = u.1 * 2 * v.1 := by rw [Int.mul_comm 2 u.1]
        _ = u.1 * (2 * v.1) := Int.mul_assoc ..
    have h2 : 3 * u.2 * v.2 = u.2 * (3 * v.2) := by
      calc 3 * u.2 * v.2 = u.2 * 3 * v.2 := by rw [Int.mul_comm 3 u.2]
        _ = u.2 * (3 * v.2) := Int.mul_assoc ..
    have h3 : u.2 * v.1 = v.1 * u.2 := Int.mul_comm ..
    omega

/-- `(O2)` Indefinite Krein `(1, -1)` certificate over `ℤ²`:
    pure-ring symmetric Hankel & affine pencil identities hold verbatim (`kreinShift`), while
    (i) nonzero isotropic `(1, 1)` breaks radical=isotropic, (ii) `(1, 0), (0, 1)` breaks
    Cauchy–Schwarz, (iii) `B (0, 1) (0, 1) = -1 < 0`, and
    (iv) `H(v, v) = -1 < 0` breaks Hankel positivity. (A Schoenberg negative-type violation
    also holds for this form, e.g. weights `(1, -1)` on `(1, 0)` and `(0, 0)`, but it is not
    a conjunct of this theorem.) -/
theorem obs2_krein_indefinite_certificate :
    (∀ d b v w, kreinShift.hankelForm d b v w = kreinShift.hankelForm d b w v) ∧
    (((1 : Int), (1 : Int)) ≠ (0, 0) ∧
     kreinBilinear.B (1, 1) (1, 1) = 0 ∧ kreinBilinear.B (1, 1) (1, 0) ≠ 0) ∧
    (kreinBilinear.B (1, 0) (1, 0) * kreinBilinear.B (0, 1) (0, 1) <
     kreinBilinear.B (1, 0) (0, 1) * kreinBilinear.B (1, 0) (0, 1)) ∧
    (kreinBilinear.B (0, 1) (0, 1) < 0) ∧
    (kreinShift.hankelForm 0 (0, 1) (fun _ => 1) (fun _ => 1) < 0) := by
  refine ⟨fun d b v w => kreinShift.hankel_symm d b v w,
          ⟨by decide, by decide, by decide⟩,
          by decide,
          by decide,
          ?_⟩
  dsimp [SelfAdjointShift.hankelForm, SelfAdjointShift.krylov, SelfAdjointShift.iterT,
         RModule.msum, int2Module, kreinBilinear, intOrderedDomain]
  decide

/-! ## Certificate (O3): Belyi Degree-18 Multi-Prime Cross-Coupling Obstruction (`#240`) -/

def belyiC (X : List Nat) (m : Nat) : Nat :=
  X.foldl (fun acc e => acc + Nat.gcd m e) 0

def belyiA : List Nat := [2, 3, 3, 10]
def belyiB : List Nat := [1, 5, 6, 6]

private theorem gcd_mod_eq_of_dvd {m e M : Nat} (hd : e ∣ M) :
    Nat.gcd (m % M) e = Nat.gcd m e := by
  have h1 : Nat.gcd m e = Nat.gcd (m % e) e := by
    rw [Nat.gcd_comm m e, Nat.gcd_rec e m, Nat.gcd_comm]
  have h2 : Nat.gcd (m % M) e = Nat.gcd ((m % M) % e) e := by
    rw [Nat.gcd_comm (m % M) e, Nat.gcd_rec e (m % M), Nat.gcd_comm]
  rw [h1, h2, Nat.mod_mod_of_dvd m hd]

private theorem dvd_mod_iff_of_dvd {m e M : Nat} (hd : e ∣ M) :
    e ∣ (m % M) ↔ e ∣ m := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.mod_mod_of_dvd m hd]

/-- `(O3a)` Exact difference formula for ALL `m : Nat`:
    `C_A(m) - C_B(m) = 4 * (1_{10 ∣ m} - 1_{6 ∣ m})`. -/
theorem obs3_belyi_exact_diff (m : Nat) :
    (belyiC belyiA m : Int) - (belyiC belyiB m : Int) =
      4 * ((if 10 ∣ m then (1 : Int) else 0) - (if 6 ∣ m then (1 : Int) else 0)) := by
  have hbA : belyiC belyiA m = belyiC belyiA (m % 30) := by
    dsimp [belyiC, belyiA, List.foldl]
    rw [gcd_mod_eq_of_dvd (M := 30) (by decide : 2 ∣ 30),
        gcd_mod_eq_of_dvd (M := 30) (by decide : 3 ∣ 30),
        gcd_mod_eq_of_dvd (M := 30) (by decide : 10 ∣ 30)]
  have hbB : belyiC belyiB m = belyiC belyiB (m % 30) := by
    dsimp [belyiC, belyiB, List.foldl]
    rw [gcd_mod_eq_of_dvd (M := 30) (by decide : 1 ∣ 30),
        gcd_mod_eq_of_dvd (M := 30) (by decide : 5 ∣ 30),
        gcd_mod_eq_of_dvd (M := 30) (by decide : 6 ∣ 30)]
  have h10 : (10 ∣ m) ↔ (10 ∣ m % 30) := (dvd_mod_iff_of_dvd (by decide : 10 ∣ 30)).symm
  have h6 : (6 ∣ m) ↔ (6 ∣ m % 30) := (dvd_mod_iff_of_dvd (by decide : 6 ∣ 30)).symm
  rw [hbA, hbB]
  have hiff10 : (if 10 ∣ m then (1 : Int) else 0) = (if 10 ∣ m % 30 then (1 : Int) else 0) := by
    by_cases h : 10 ∣ m
    · simp only [h, h10.1 h, ↓reduceIte]
    · have hn : ¬ 10 ∣ m % 30 := fun h' => h (h10.2 h')
      simp only [h, hn, ↓reduceIte]
  have hiff6 : (if 6 ∣ m then (1 : Int) else 0) = (if 6 ∣ m % 30 then (1 : Int) else 0) := by
    by_cases h : 6 ∣ m
    · simp only [h, h6.1 h, ↓reduceIte]
    · have hn : ¬ 6 ∣ m % 30 := fun h' => h (h6.2 h')
      simp only [h, hn, ↓reduceIte]
  rw [hiff10, hiff6]
  have hcheck : ∀ r : Fin 30,
      (belyiC belyiA r.1 : Int) - (belyiC belyiB r.1 : Int) =
        4 * ((if 10 ∣ r.1 then (1 : Int) else 0) - (if 6 ∣ r.1 then (1 : Int) else 0)) := by
    decide
  exact hcheck ⟨m % 30, Nat.mod_lt m (by omega)⟩

private theorem prime_dvd_pow_nat {p q k : Nat} (hq : IsPrime q) (hd : q ∣ p ^ k) : q ∣ p := by
  induction k with
  | zero =>
    rw [Nat.pow_zero] at hd
    have hle := Nat.le_of_dvd (by omega) hd
    have hq2 := hq.1; omega
  | succ k ih =>
    rw [Nat.pow_succ] at hd
    cases prime_dvd_mul hq hd with
    | inl hk => exact ih hk
    | inr hp => exact hp

/-- `(O3b)` Exact prime-power marginal agreement for ALL primes `p` and ALL exponents `k : Nat`. -/
theorem obs3_all_prime_powers_agree (p k : Nat) (hp : IsPrime p) :
    belyiC belyiA (p ^ k) = belyiC belyiB (p ^ k) := by
  have hdiff := obs3_belyi_exact_diff (p ^ k)
  have hnot10 : ¬ 10 ∣ p ^ k := by
    intro h10
    have h2 : 2 ∣ p := prime_dvd_pow_nat isPrime_2 (Nat.dvd_trans (by decide : 2 ∣ 10) h10)
    have h5 : 5 ∣ p := prime_dvd_pow_nat isPrime_5 (Nat.dvd_trans (by decide : 5 ∣ 10) h10)
    cases hp.2 2 h2 with
    | inl h => omega
    | inr hp2 =>
      subst hp2
      have := Nat.le_of_dvd (by omega) h5; omega
  have hnot6 : ¬ 6 ∣ p ^ k := by
    intro h6
    have h2 : 2 ∣ p := prime_dvd_pow_nat isPrime_2 (Nat.dvd_trans (by decide : 2 ∣ 6) h6)
    have h3 : 3 ∣ p := prime_dvd_pow_nat isPrime_3 (Nat.dvd_trans (by decide : 3 ∣ 6) h6)
    cases hp.2 2 h2 with
    | inl h => omega
    | inr hp2 =>
      subst hp2
      have := Nat.le_of_dvd (by omega) h3; omega
  simp only [hnot10, hnot6, ↓reduceIte] at hdiff
  omega

/-- Explicit Belyi–Syzygy quotient `Q_syz(X) = 18 / (16 + C_X(6)/6) = 108 / (96 + C_X(6))`
    at the order-6 puncture for degree-18 ramification profile `X`. -/
def qSyz18 (X : List Nat) : Q :=
  Q.mk 108 (96 + (belyiC X 6 : Int)) (by omega)

/-- `(O3c)` Exact `Q_syz` flip across `1`: `Q_syz(A) = 54/53 > 1 > 54/55 = Q_syz(B)`. -/
theorem obs3_qsyz_flip :
    belyiC belyiA 6 = 10 ∧ belyiC belyiB 6 = 14 ∧
    qSyz18 belyiA = Q.mk 54 53 (by omega) ∧
    qSyz18 belyiB = Q.mk 54 55 (by omega) ∧
    Q.orderedDomain.lt (Q.ofInt 1) (qSyz18 belyiA) ∧
    Q.orderedDomain.lt (qSyz18 belyiB) (Q.ofInt 1) := by
  have hA6 : belyiC belyiA 6 = 10 := by decide
  have hB6 : belyiC belyiB 6 = 14 := by decide
  have hQA : qSyz18 belyiA = Q.mk 54 53 (by omega) := by
    dsimp [qSyz18]
    apply (Q.mk_eq_iff _ _).2
    dsimp only; rw [hA6]; decide
  have hQB : qSyz18 belyiB = Q.mk 54 55 (by omega) := by
    dsimp [qSyz18]
    apply (Q.mk_eq_iff _ _).2
    dsimp only; rw [hB6]; decide
  refine ⟨hA6, hB6, hQA, hQB, ?_, ?_⟩
  · rw [hQA]
    refine ⟨?_, ?_⟩
    · change (1 : Int) * 53 ≤ 54 * 1; omega
    · intro heq
      have := (Q.mk_eq_iff ⟨1, 1, by omega⟩ ⟨54, 53, by omega⟩).1 heq
      dsimp at this; omega
  · rw [hQB]
    refine ⟨?_, ?_⟩
    · change (54 : Int) * 1 ≤ 1 * 55; omega
    · intro heq
      have := (Q.mk_eq_iff ⟨54, 55, by omega⟩ ⟨1, 1, by omega⟩).1 heq
      dsimp at this; omega

/-- Multiplicity of `v` in a list `X`. -/
def mult (X : List Nat) (v : Nat) : Nat :=
  (X.filter (fun e => decide (e = v))).length

/-- Number of elements of `X` divisible by `d`. -/
def divCount (X : List Nat) (d : Nat) : Nat :=
  (X.filter (fun e => decide (d ∣ e))).length

/-- Sum of elements of `X`. -/
def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

private theorem belyiC_foldl_shift (X : List Nat) (m acc : Nat) :
    X.foldl (fun a e => a + Nat.gcd m e) acc = acc + belyiC X m := by
  induction X generalizing acc with
  | nil => simp [belyiC]
  | cons x xs ih =>
    dsimp [belyiC, List.foldl]
    rw [ih (acc + Nat.gcd m x), ih (0 + Nat.gcd m x)]
    omega

private theorem belyiC_cons (x : Nat) (xs : List Nat) (m : Nat) :
    belyiC (x :: xs) m = Nat.gcd m x + belyiC xs m := by
  dsimp [belyiC, List.foldl]
  rw [belyiC_foldl_shift xs m (0 + Nat.gcd m x), Nat.zero_add]
  rfl

private theorem gcd_prime_pow_step {p k e : Nat} (hp : IsPrime p) (he : 1 ≤ e) :
    Nat.gcd (p ^ (k + 1)) e =
      Nat.gcd (p ^ k) e + if p ^ (k + 1) ∣ e then p ^ (k + 1) - p ^ k else 0 := by
  have hp2 := hp.1
  rcases valP_pow_mul_coprime hp2 e he with ⟨m, hm_nd, hm_eq⟩
  have hgcd_pow : ∀ r : Nat, Nat.gcd (p ^ r) e = p ^ (min r (valP p e)) := fun r => by
    have hcop : Nat.gcd (p ^ r) m = 1 := by
      clear hm_eq
      induction r with
      | zero => simp
      | succ r _ =>
        have hpos : 0 < Nat.gcd (p ^ (r + 1)) m :=
          Nat.gcd_pos_of_pos_left m (Nat.pow_pos (by omega))
        by_cases hgt : 1 < Nat.gcd (p ^ (r + 1)) m
        · exfalso
          have hd_pow : Nat.gcd (p ^ (r + 1)) m ∣ p ^ (r + 1) := Nat.gcd_dvd_left ..
          have hd_m : Nat.gcd (p ^ (r + 1)) m ∣ m := Nat.gcd_dvd_right ..
          have hpd : p ∣ Nat.gcd (p ^ (r + 1)) m := by
            let g := Nat.gcd (p ^ (r + 1)) m
            rcases valP_pow_mul_coprime hp2 g hpos with ⟨q, hq_nd, hq_eq⟩
            have hq_pos : 0 < q := by
              cases q with
              | zero => rw [Nat.mul_zero] at hq_eq; omega
              | succ _ => omega
            have hq1 : q = 1 := by
              have hqd : q ∣ p ^ (r + 1) :=
                Nat.dvd_trans ⟨p ^ valP p g, by rw [Nat.mul_comm]; exact hq_eq⟩ hd_pow
              have go : ∀ t : Nat, q ∣ p ^ t → q = 1 := fun t => by
                induction t with
                | zero =>
                  intro h
                  rw [Nat.pow_zero] at h
                  have := Nat.le_of_dvd (by omega) h
                  omega
                | succ t iht =>
                  intro h
                  have hcop_pq : Nat.gcd p q = 1 := gcd_eq_one_of_not_dvd hp hq_nd
                  have hq_dvd : q ∣ Nat.gcd (p * p ^ t) (q * p ^ t) := by
                    rw [Nat.pow_succ, Nat.mul_comm] at h
                    exact Nat.dvd_gcd h (Nat.dvd_mul_right q (p ^ t))
                  rw [Nat.gcd_mul_right p (p ^ t) q, hcop_pq, Nat.one_mul] at hq_dvd
                  exact iht hq_dvd
              exact go (r + 1) hqd
            rw [hq1, Nat.mul_one] at hq_eq
            cases hv : valP p g with
            | zero => rw [hv, Nat.pow_zero] at hq_eq; omega
            | succ v =>
              rw [hv, Nat.pow_succ, Nat.mul_comm] at hq_eq
              exact ⟨p ^ v, hq_eq⟩
          exact hm_nd (Nat.dvd_trans hpd hd_m)
        · omega
    conv => lhs; rw [hm_eq]
    by_cases hle : r ≤ valP p e
    · have hmin : min r (valP p e) = r := by omega
      rw [hmin]
      have hd : p ^ r ∣ p ^ valP p e * m := by
        have hdiff : valP p e = r + (valP p e - r) := by omega
        refine ⟨p ^ (valP p e - r) * m, ?_⟩
        rw [← Nat.mul_assoc, ← Nat.pow_add, ← hdiff]
      exact Nat.gcd_eq_left hd
    · have hmin : min r (valP p e) = valP p e := by omega
      rw [hmin]
      have hdiff : r = valP p e + (r - valP p e) := by omega
      have hcop' : Nat.gcd (p ^ (r - valP p e)) m = 1 := by
        have hd : Nat.gcd (p ^ (r - valP p e)) m ∣ Nat.gcd (p ^ r) m := by
          apply Nat.dvd_gcd _ (Nat.gcd_dvd_right ..)
          have h1 : p ^ (r - valP p e) ∣ p ^ r := ⟨p ^ valP p e, by rw [← Nat.pow_add, Nat.add_comm, ← hdiff]⟩
          exact Nat.dvd_trans (Nat.gcd_dvd_left ..) h1
        rw [hcop] at hd
        have hle1 := Nat.le_of_dvd (by omega) hd
        have hpos1 := Nat.gcd_pos_of_pos_left m (Nat.pow_pos (a := p) (n := r - valP p e) (by omega))
        omega
      conv => lhs; rw [hdiff, Nat.pow_add]
      rw [Nat.gcd_mul_left, hcop', Nat.mul_one]
  rw [hgcd_pow (k + 1), hgcd_pow k]
  by_cases hd : p ^ (k + 1) ∣ e
  · have hle : k + 1 ≤ valP p e := (powP_dvd_iff_le_valP hp2 he).1 hd
    have hm1 : min (k + 1) (valP p e) = k + 1 := by omega
    have hm2 : min k (valP p e) = k := by omega
    have hpow_le : p ^ k ≤ p ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    simp only [hd, ↓reduceIte, hm1, hm2]; omega
  · have hlt : valP p e ≤ k := by
      have hnle : ¬ k + 1 ≤ valP p e := fun h => hd ((powP_dvd_iff_le_valP hp2 he).2 h)
      omega
    have hm1 : min (k + 1) (valP p e) = valP p e := by omega
    have hm2 : min k (valP p e) = valP p e := by omega
    simp only [hd, ↓reduceIte, hm1, hm2, Nat.add_zero]

private theorem belyiC_prime_pow_step {p k : Nat} (hp : IsPrime p) (X : List Nat)
    (hpos : ∀ e ∈ X, 1 ≤ e) :
    belyiC X (p ^ (k + 1)) = belyiC X (p ^ k) + (p ^ (k + 1) - p ^ k) * divCount X (p ^ (k + 1)) := by
  induction X with
  | nil => simp [belyiC, divCount]
  | cons x xs ih =>
    have hx : 1 ≤ x := hpos x (List.Mem.head xs)
    have hxs : ∀ e ∈ xs, 1 ≤ e := fun e he => hpos e (List.Mem.tail x he)
    rw [belyiC_cons, belyiC_cons, ih hxs, gcd_prime_pow_step hp hx]
    dsimp [divCount]
    by_cases hd : p ^ (k + 1) ∣ x
    · simp only [hd, decide_true, List.filter_cons, List.length_cons, ↓reduceIte, Nat.mul_add, Nat.mul_one]
      omega
    · simp only [hd, decide_false, Bool.false_eq_true, List.filter_cons, ↓reduceIte, Nat.add_zero]
      omega

private theorem belyiC_one (X : List Nat) : belyiC X 1 = X.length := by
  induction X with
  | nil => rfl
  | cons x xs ih =>
    rw [belyiC_cons, ih, List.length_cons]
    have h1 : Nat.gcd 1 x = 1 := Nat.gcd_one_left x
    omega

private theorem divCount_eq_of_belyiC_eq {X Y : List Nat}
    (hX : ∀ e ∈ X, 1 ≤ e) (hY : ∀ e ∈ Y, 1 ≤ e)
    (heq : ∀ p k : Nat, IsPrime p → belyiC X (p ^ k) = belyiC Y (p ^ k)) :
    X.length = Y.length ∧
    ∀ p k : Nat, IsPrime p → 1 ≤ k → divCount X (p ^ k) = divCount Y (p ^ k) := by
  constructor
  · have h1 := heq 2 0 isPrime_2
    rw [Nat.pow_zero, belyiC_one, belyiC_one] at h1
    exact h1
  · intro p k hp hk
    cases k with
    | zero => omega
    | succ k =>
      have h1 := heq p (k + 1) hp
      have h0 := heq p k hp
      rw [belyiC_prime_pow_step hp X hX, belyiC_prime_pow_step hp Y hY, h0] at h1
      have hstep_pos : 0 < p ^ (k + 1) - p ^ k := by
        have hp2 := hp.1
        have hlt : p ^ k < p ^ (k + 1) := by
          rw [Nat.pow_succ]
          have hpk : 0 < p ^ k := Nat.pow_pos (by omega)
          have h2 : p ^ k * 2 ≤ p ^ k * p := Nat.mul_le_mul_left _ hp2
          omega
        omega
      have hmul : (p ^ (k + 1) - p ^ k) * divCount X (p ^ (k + 1)) =
                  (p ^ (k + 1) - p ^ k) * divCount Y (p ^ (k + 1)) := by omega
      exact Nat.eq_of_mul_eq_mul_left hstep_pos hmul

private theorem mem_le_listSum {X : List Nat} {e : Nat} (h : e ∈ X) : e ≤ listSum X := by
  induction X with
  | nil => cases h
  | cons x xs ih =>
    simp only [listSum]
    cases h with
    | head => omega
    | tail _ hm => have := ih hm; omega

private def eq1 (x v : Nat) : Nat := if x = v then 1 else 0
private def dvd1 (d x : Nat) : Nat := if d ∣ x then 1 else 0

private theorem mult_cons (x : Nat) (xs : List Nat) (v : Nat) :
    mult (x :: xs) v = eq1 x v + mult xs v := by
  dsimp [mult, eq1]
  rw [List.filter_cons]
  by_cases h : x = v
  · simp only [h, decide_true, ↓reduceIte, List.length_cons]; omega
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]

private theorem divCount_cons (x : Nat) (xs : List Nat) (d : Nat) :
    divCount (x :: xs) d = dvd1 d x + divCount xs d := by
  dsimp [divCount, dvd1]
  rw [List.filter_cons]
  by_cases h : d ∣ x
  · simp only [h, decide_true, ↓reduceIte, List.length_cons]; omega
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]

private theorem unit_decomp_le18 (x : Nat) (hx1 : 1 ≤ x) (hx18 : x ≤ 18) :
    (x = 1 * eq1 x 1 + 2 * eq1 x 2 + 3 * eq1 x 3 + 4 * eq1 x 4 + 5 * eq1 x 5 +
      6 * eq1 x 6 + 7 * eq1 x 7 + 8 * eq1 x 8 + 9 * eq1 x 9 + 10 * eq1 x 10 +
      11 * eq1 x 11 + 12 * eq1 x 12 + 13 * eq1 x 13 + 14 * eq1 x 14 + 15 * eq1 x 15 +
      16 * eq1 x 16 + 17 * eq1 x 17 + 18 * eq1 x 18) ∧
    (1 = eq1 x 1 + eq1 x 2 + eq1 x 3 + eq1 x 4 + eq1 x 5 + eq1 x 6 + eq1 x 7 + eq1 x 8 +
      eq1 x 9 + eq1 x 10 + eq1 x 11 + eq1 x 12 + eq1 x 13 + eq1 x 14 + eq1 x 15 +
      eq1 x 16 + eq1 x 17 + eq1 x 18) ∧
    (dvd1 2 x = eq1 x 2 + eq1 x 4 + eq1 x 6 + eq1 x 8 + eq1 x 10 + eq1 x 12 + eq1 x 14 + eq1 x 16 + eq1 x 18) ∧
    (dvd1 4 x = eq1 x 4 + eq1 x 8 + eq1 x 12 + eq1 x 16) ∧
    (dvd1 8 x = eq1 x 8 + eq1 x 16) ∧
    (dvd1 16 x = eq1 x 16) ∧
    (dvd1 3 x = eq1 x 3 + eq1 x 6 + eq1 x 9 + eq1 x 12 + eq1 x 15 + eq1 x 18) ∧
    (dvd1 9 x = eq1 x 9 + eq1 x 18) ∧
    (dvd1 5 x = eq1 x 5 + eq1 x 10 + eq1 x 15) ∧
    (dvd1 7 x = eq1 x 7 + eq1 x 14) ∧
    (dvd1 11 x = eq1 x 11) ∧
    (dvd1 13 x = eq1 x 13) ∧
    (dvd1 17 x = eq1 x 17) := by
  match x with
  | 0 => omega
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 =>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | _ + 19 => omega

private theorem lin_step2 {x1 x2 y1 y2 a b : Nat} (h1 : a = x1 + x2) (h2 : b = y1 + y2) :
    a + b = (x1 + y1) + (x2 + y2) := by omega

private theorem lin_step3 {x1 x2 x3 y1 y2 y3 a b : Nat}
    (h1 : a = x1 + x2 + x3) (h2 : b = y1 + y2 + y3) :
    a + b = (x1 + y1) + (x2 + y2) + (x3 + y3) := by omega

private theorem lin_step4 {x1 x2 x3 x4 y1 y2 y3 y4 a b : Nat}
    (h1 : a = x1 + x2 + x3 + x4) (h2 : b = y1 + y2 + y3 + y4) :
    a + b = (x1 + y1) + (x2 + y2) + (x3 + y3) + (x4 + y4) := by omega

private theorem lin_step6 {x1 x2 x3 x4 x5 x6 y1 y2 y3 y4 y5 y6 a b : Nat}
    (h1 : a = x1 + x2 + x3 + x4 + x5 + x6) (h2 : b = y1 + y2 + y3 + y4 + y5 + y6) :
    a + b = (x1 + y1) + (x2 + y2) + (x3 + y3) + (x4 + y4) + (x5 + y5) + (x6 + y6) := by omega

private theorem lin_step9 {x1 x2 x3 x4 x5 x6 x7 x8 x9 y1 y2 y3 y4 y5 y6 y7 y8 y9 a b : Nat}
    (h1 : a = x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9)
    (h2 : b = y1 + y2 + y3 + y4 + y5 + y6 + y7 + y8 + y9) :
    a + b = (x1 + y1) + (x2 + y2) + (x3 + y3) + (x4 + y4) + (x5 + y5) +
            (x6 + y6) + (x7 + y7) + (x8 + y8) + (x9 + y9) := by omega

private theorem lin_step18_plain
    {x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
     y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 a b : Nat}
    (h1 : a = x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 + x12 + x13 + x14 + x15 + x16 + x17 + x18)
    (h2 : b = y1 + y2 + y3 + y4 + y5 + y6 + y7 + y8 + y9 + y10 + y11 + y12 + y13 + y14 + y15 + y16 + y17 + y18) :
    a + b = (x1 + y1) + (x2 + y2) + (x3 + y3) + (x4 + y4) + (x5 + y5) + (x6 + y6) +
            (x7 + y7) + (x8 + y8) + (x9 + y9) + (x10 + y10) + (x11 + y11) + (x12 + y12) +
            (x13 + y13) + (x14 + y14) + (x15 + y15) + (x16 + y16) + (x17 + y17) + (x18 + y18) := by
  rw [h1, h2]
  simp only [Nat.add_assoc]
  ac_rfl

private theorem list_decomp_le18 (X : List Nat) (hpos : ∀ e ∈ X, 1 ≤ e) (hle : ∀ e ∈ X, e ≤ 18) :
    (listSum X = 1 * mult X 1 + 2 * mult X 2 + 3 * mult X 3 + 4 * mult X 4 + 5 * mult X 5 +
      6 * mult X 6 + 7 * mult X 7 + 8 * mult X 8 + 9 * mult X 9 + 10 * mult X 10 +
      11 * mult X 11 + 12 * mult X 12 + 13 * mult X 13 + 14 * mult X 14 + 15 * mult X 15 +
      16 * mult X 16 + 17 * mult X 17 + 18 * mult X 18) ∧
    (X.length = mult X 1 + mult X 2 + mult X 3 + mult X 4 + mult X 5 + mult X 6 +
      mult X 7 + mult X 8 + mult X 9 + mult X 10 + mult X 11 + mult X 12 +
      mult X 13 + mult X 14 + mult X 15 + mult X 16 + mult X 17 + mult X 18) ∧
    (divCount X 2 = mult X 2 + mult X 4 + mult X 6 + mult X 8 + mult X 10 + mult X 12 + mult X 14 + mult X 16 + mult X 18) ∧
    (divCount X 4 = mult X 4 + mult X 8 + mult X 12 + mult X 16) ∧
    (divCount X 8 = mult X 8 + mult X 16) ∧
    (divCount X 16 = mult X 16) ∧
    (divCount X 3 = mult X 3 + mult X 6 + mult X 9 + mult X 12 + mult X 15 + mult X 18) ∧
    (divCount X 9 = mult X 9 + mult X 18) ∧
    (divCount X 5 = mult X 5 + mult X 10 + mult X 15) ∧
    (divCount X 7 = mult X 7 + mult X 14) ∧
    (divCount X 11 = mult X 11) ∧
    (divCount X 13 = mult X 13) ∧
    (divCount X 17 = mult X 17) := by
  induction X with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | cons x xs ih =>
    have hx1 : 1 ≤ x := hpos x (List.Mem.head xs)
    have hx18 : x ≤ 18 := hle x (List.Mem.head xs)
    have ⟨uS, uL, u2, u4, u8, u16, u3, u9, u5, u7, u11, u13, u17⟩ :=
      unit_decomp_le18 x hx1 hx18
    have ⟨hS, hL, h2, h4, h8, h16, h3, h9, h5, h7, h11, h13, h17⟩ :=
      ih (fun e he => hpos e (List.Mem.tail x he)) (fun e he => hle e (List.Mem.tail x he))
    simp only [listSum, List.length_cons, mult_cons, divCount_cons]
    refine ⟨?_, ?_, lin_step9 u2 h2, lin_step4 u4 h4, lin_step2 u8 h8,
            by rw [u16, h16], lin_step6 u3 h3, lin_step2 u9 h9,
            lin_step3 u5 h5, lin_step2 u7 h7,
            by rw [u11, h11], by rw [u13, h13], by rw [u17, h17]⟩
    · simp only [Nat.mul_add]
      exact lin_step18_plain uS hS
    · rw [Nat.add_comm xs.length 1]
      exact lin_step18_plain uL hL

private theorem isPrime_of_fin_check (p : Nat) (hp2 : 2 ≤ p)
    (hchk : ∀ d : Fin (p + 1), d.1 ∣ p → d.1 = 1 ∨ d.1 = p) : IsPrime p :=
  ⟨hp2, fun d hd => hchk ⟨d, Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) hd)⟩ hd⟩

private theorem isPrime_7 : IsPrime 7 := isPrime_of_fin_check 7 (by omega) (by decide)
private theorem isPrime_11 : IsPrime 11 := isPrime_of_fin_check 11 (by omega) (by decide)
private theorem isPrime_13 : IsPrime 13 := isPrime_of_fin_check 13 (by omega) (by decide)
private theorem isPrime_17 : IsPrime 17 := isPrime_of_fin_check 17 (by omega) (by decide)

private theorem int_bounds_natAbs (x : Int) : -(x.natAbs : Int) ≤ x ∧ x ≤ (x.natAbs : Int) := by omega

private theorem int_natAbs_cases (x : Int) : (x.natAbs : Int) = x ∨ (x.natAbs : Int) = -x := by omega

private theorem int_eq_zero_of_natAbs_zero {x : Int} (h : x.natAbs = 0) : x = 0 := by omega

private theorem belyi_elim_g (a b c d f g : Int)
    (hDefect : 2 * a + 4 * b + 6 * c + 6 * d + 8 * f + 8 * g = 0)
    (h6 : 6 * a.natAbs + 10 * b.natAbs + 16 * c.natAbs + 21 * d.natAbs +
          15 * f.natAbs + 27 * g.natAbs ≤ 36) : g = 0 := by
  have ha := int_bounds_natAbs a
  have hb := int_bounds_natAbs b
  have hc := int_bounds_natAbs c
  have hd := int_bounds_natAbs d
  have hf := int_bounds_natAbs f
  have hgn := int_natAbs_cases g
  have h8 : 8 * g.natAbs ≤ 2 * a.natAbs + 4 * b.natAbs + 6 * c.natAbs + 6 * d.natAbs + 8 * f.natAbs := by
    clear h6
    generalize a.natAbs = na at ha ⊢
    generalize b.natAbs = nb at hb ⊢
    generalize c.natAbs = nc at hc ⊢
    generalize d.natAbs = nd at hd ⊢
    generalize f.natAbs = nf at hf ⊢
    generalize g.natAbs = ng at hgn ⊢
    rcases hgn with h | h <;> omega
  have hg0 : g.natAbs = 0 := by
    clear ha hb hc hd hf hgn hDefect
    generalize a.natAbs = na at h6 h8
    generalize b.natAbs = nb at h6 h8
    generalize c.natAbs = nc at h6 h8
    generalize d.natAbs = nd at h6 h8
    generalize f.natAbs = nf at h6 h8
    generalize g.natAbs = ng at h6 h8 ⊢
    have hmul : 15 * (8 * ng) ≤ 8 * (6 * na + 10 * nb + 16 * nc + 21 * nd + 15 * nf) := by
      have : 15 * (2 * na + 4 * nb + 6 * nc + 6 * nd + 8 * nf) ≤
             8 * (6 * na + 10 * nb + 16 * nc + 21 * nd + 15 * nf) := by omega
      have : 15 * (8 * ng) ≤ 15 * (2 * na + 4 * nb + 6 * nc + 6 * nd + 8 * nf) := Nat.mul_le_mul_left 15 h8
      omega
    omega
  exact int_eq_zero_of_natAbs_zero hg0

private theorem belyi_elim_f (a b c d f : Int)
    (hDefect : 2 * a + 4 * b + 6 * c + 6 * d + 8 * f = 0)
    (h5 : 6 * a.natAbs + 10 * b.natAbs + 5 * (b + f).natAbs +
          16 * c.natAbs + 21 * d.natAbs + 15 * f.natAbs ≤ 36) : f = 0 := by
  have ha := int_bounds_natAbs a
  have hb := int_bounds_natAbs b
  have hc := int_bounds_natAbs c
  have hd := int_bounds_natAbs d
  have hfn := int_natAbs_cases f
  have h8 : 8 * f.natAbs ≤ 2 * a.natAbs + 4 * b.natAbs + 6 * c.natAbs + 6 * d.natAbs := by
    clear h5
    generalize a.natAbs = na at ha ⊢
    generalize b.natAbs = nb at hb ⊢
    generalize c.natAbs = nc at hc ⊢
    generalize d.natAbs = nd at hd ⊢
    generalize f.natAbs = nf at hfn ⊢
    rcases hfn with h | h <;> omega
  have hf_le1 : f.natAbs ≤ 1 := by
    clear ha hb hc hd hfn hDefect
    generalize a.natAbs = na at h5 h8
    generalize b.natAbs = nb at h5 h8
    generalize c.natAbs = nc at h5 h8
    generalize d.natAbs = nd at h5 h8
    generalize (b + f).natAbs = nbf at h5
    generalize f.natAbs = nf at h5 h8 ⊢
    have hmul : 5 * (8 * nf) ≤ 2 * (6 * na + 10 * nb + 16 * nc + 21 * nd) := by
      have : 5 * (2 * na + 4 * nb + 6 * nc + 6 * nd) ≤ 2 * (6 * na + 10 * nb + 16 * nc + 21 * nd) := by omega
      have : 5 * (8 * nf) ≤ 5 * (2 * na + 4 * nb + 6 * nc + 6 * nd) := Nat.mul_le_mul_left 5 h8
      omega
    omega
  by_cases hf0 : f = 0
  · exact hf0
  · exfalso
    have hfn1 : f.natAbs = 1 := by clear ha hb hc hd h5 h8 hDefect hfn; omega
    have hrest : 6 * a.natAbs + 10 * b.natAbs + 5 * (b + f).natAbs +
        16 * c.natAbs + 21 * d.natAbs ≤ 21 := by
      rw [hfn1, Nat.mul_one] at h5
      have h36 : (36 : Nat) = 21 + 15 := rfl
      rw [h36] at h5
      exact Nat.le_of_add_le_add_right h5
    have htri_bf : 1 ≤ b.natAbs + (b + f).natAbs := by
      clear ha hb hc hd h5 h8 hDefect hfn hf_le1 hrest; omega
    have hd0 : d.natAbs = 0 := by
      clear ha hb hc hd h5 h8 hDefect hfn hf_le1 hf0 hfn1
      generalize a.natAbs = na at hrest
      generalize b.natAbs = nb at hrest htri_bf
      generalize c.natAbs = nc at hrest
      generalize (b + f).natAbs = nbf at hrest htri_bf
      generalize d.natAbs = nd at hrest ⊢
      omega
    have hdz : d = 0 := int_eq_zero_of_natAbs_zero hd0
    subst hdz
    have hc0 : c.natAbs = 0 := by
      have hrest2 : 6 * a.natAbs + 10 * b.natAbs + 5 * (b + f).natAbs + 16 * c.natAbs ≤ 21 := by
        simpa using hrest
      by_cases hcz : c.natAbs = 0
      · exact hcz
      · exfalso
        have hab_zero : a.natAbs = 0 ∧ b.natAbs = 0 := by
          clear ha hb hc hd h5 h8 hDefect hfn hf_le1 hf0 hfn1 hrest htri_bf
          generalize a.natAbs = na at hrest2 ⊢
          generalize b.natAbs = nb at hrest2 ⊢
          generalize (b + f).natAbs = nbf at hrest2
          generalize c.natAbs = nc at hrest2 hcz
          omega
        have ha0 : a = 0 := int_eq_zero_of_natAbs_zero hab_zero.1
        have hb0 : b = 0 := int_eq_zero_of_natAbs_zero hab_zero.2
        have hcn1 : c.natAbs = 1 := by
          clear ha hb hc hd h5 h8 hDefect hfn hf_le1 hf0 hfn1 hrest htri_bf hab_zero ha0 hb0
          generalize a.natAbs = na at hrest2
          generalize b.natAbs = nb at hrest2
          generalize (b + f).natAbs = nbf at hrest2
          generalize c.natAbs = nc at hrest2 hcz ⊢
          omega
        clear ha hb hc hd h5 h8 hfn hf_le1 hrest hrest2 htri_bf hab_zero hcz
        rw [ha0, hb0] at hDefect
        omega
    have hcz : c = 0 := int_eq_zero_of_natAbs_zero hc0
    subst hcz
    have hcost2 : 6 * a.natAbs + 10 * b.natAbs + 5 * (b + f).natAbs ≤ 21 := by
      simpa using hrest
    have hb_le : b.natAbs ≤ 2 := by
      clear ha hb hc hd h5 h8 hDefect hfn hf_le1 hf0 hfn1 hrest htri_bf
      generalize a.natAbs = na at hcost2
      generalize (b + f).natAbs = nbf at hcost2
      generalize b.natAbs = nb at hcost2 ⊢
      omega
    have hdef2 : a + 2 * b + 4 * f = 0 := by
      clear ha hb hc hd h5 h8 hfn hf_le1 hf0 hfn1 hrest htri_bf hcost2 hb_le; omega
    clear ha hb hc hd h5 h8 hfn hf_le1 hrest htri_bf hDefect
    have hf1 : f = 1 ∨ f = -1 := by clear hcost2 hdef2 hb_le; omega
    have hbc : b = -2 ∨ b = -1 ∨ b = 0 ∨ b = 1 ∨ b = 2 := by clear hcost2 hdef2 hf1 hfn1 hf0; omega
    rcases hf1 with rfl | rfl <;> rcases hbc with rfl | rfl | rfl | rfl | rfl <;> omega

private theorem belyi_elim_d (a b c d : Int)
    (hDefect : 2 * a + 4 * b + 6 * c + 6 * d = 0)
    (h4 : 6 * a.natAbs + 10 * b.natAbs + 16 * c.natAbs + 21 * d.natAbs ≤ 36) : d = 0 := by
  have ha := int_bounds_natAbs a
  have hb := int_bounds_natAbs b
  have hc := int_bounds_natAbs c
  have hdn := int_natAbs_cases d
  have h6 : 6 * d.natAbs ≤ 2 * a.natAbs + 4 * b.natAbs + 6 * c.natAbs := by
    clear h4
    generalize a.natAbs = na at ha ⊢
    generalize b.natAbs = nb at hb ⊢
    generalize c.natAbs = nc at hc ⊢
    generalize d.natAbs = nd at hdn ⊢
    rcases hdn with h | h <;> omega
  have hd0 : d.natAbs = 0 := by
    clear ha hb hc hdn hDefect
    generalize a.natAbs = na at h4 h6
    generalize b.natAbs = nb at h4 h6
    generalize c.natAbs = nc at h4 h6
    generalize d.natAbs = nd at h4 h6 ⊢
    have hmul : 5 * (6 * nd) ≤ 2 * (6 * na + 10 * nb + 16 * nc) := by
      have : 5 * (2 * na + 4 * nb + 6 * nc) ≤ 2 * (6 * na + 10 * nb + 16 * nc) := by omega
      have : 5 * (6 * nd) ≤ 5 * (2 * na + 4 * nb + 6 * nc) := Nat.mul_le_mul_left 5 h6
      omega
    have hle1 : nd ≤ 1 := by omega
    by_cases hdz : nd = 0
    · exact hdz
    · exfalso
      have h1 : nd = 1 := by omega
      have heven_ge : 15 ≤ 6 * na + 10 * nb + 16 * nc := by omega
      have heven16 : 16 ≤ 6 * na + 10 * nb + 16 * nc := by omega
      omega
  exact int_eq_zero_of_natAbs_zero hd0

private theorem belyi_elim_c (a b c : Int)
    (hDefect : a + 2 * b + 3 * c = 0)
    (h3 : 1 * (a + b + c).natAbs + 2 * (a + b).natAbs + 3 * (a + c).natAbs +
          5 * b.natAbs + 6 * a.natAbs + 10 * b.natAbs + 16 * c.natAbs ≤ 36) : c = 0 := by
  have ha := int_bounds_natAbs a
  have hb := int_bounds_natAbs b
  have hcn := int_natAbs_cases c
  have hcb : 3 * c.natAbs ≤ a.natAbs + 2 * b.natAbs := by
    clear h3
    generalize a.natAbs = na at ha ⊢
    generalize b.natAbs = nb at hb ⊢
    generalize c.natAbs = nc at hcn ⊢
    rcases hcn with h | h <;> omega
  have hc_le1 : c.natAbs ≤ 1 := by
    clear ha hb hcn hDefect
    generalize (a + b + c).natAbs = t1 at h3
    generalize (a + b).natAbs = t2 at h3
    generalize (a + c).natAbs = t3 at h3
    generalize a.natAbs = na at h3 hcb
    generalize b.natAbs = nb at h3 hcb
    generalize c.natAbs = nc at h3 hcb ⊢
    have hmul : 6 * (3 * nc) ≤ 6 * na + 15 * nb := by
      have : 6 * (na + 2 * nb) ≤ 6 * na + 15 * nb := by omega
      have : 6 * (3 * nc) ≤ 6 * (na + 2 * nb) := Nat.mul_le_mul_left 6 hcb
      omega
    omega
  by_cases hcz : c = 0
  · exact hcz
  · exfalso
    have hcn1 : c.natAbs = 1 := by clear ha hb hcn hDefect h3 hcb; omega
    have hb_le1 : b.natAbs ≤ 1 := by
      clear ha hb hcn hDefect hcb hc_le1 hcz
      generalize (a + b + c).natAbs = t1 at h3
      generalize (a + b).natAbs = t2 at h3
      generalize (a + c).natAbs = t3 at h3
      generalize a.natAbs = na at h3
      generalize b.natAbs = nb at h3 ⊢
      rw [hcn1] at h3; omega
    clear ha hb hcn hcb
    have hc1 : c = 1 ∨ c = -1 := by clear h3 hDefect hb_le1; omega
    have hbc : b = -1 ∨ b = 0 ∨ b = 1 := by clear h3 hDefect hc1 hcn1 hc_le1 hcz; omega
    rcases hc1 with rfl | rfl <;> rcases hbc with rfl | rfl | rfl <;> omega

private theorem delta_from_2 {x1 x2 y1 y2 : Nat} (h : x1 + x2 = y1 + y2) :
    (x1 : Int) - (y1 : Int) = -((x2 : Int) - (y2 : Int)) := by omega

private theorem delta_from_3 {x1 x2 x3 y1 y2 y3 : Nat} (h : x1 + x2 + x3 = y1 + y2 + y3) :
    (x1 : Int) - (y1 : Int) = -(((x2 : Int) - (y2 : Int)) + ((x3 : Int) - (y3 : Int))) := by omega

private theorem delta_from_4 {x4 x8 x12 x16 y4 y8 y12 y16 : Nat}
    (h4 : x4 + x8 + x12 + x16 = y4 + y8 + y12 + y16) (h8 : x8 + x16 = y8 + y16) :
    (x4 : Int) - (y4 : Int) = -((x12 : Int) - (y12 : Int)) := by omega

private theorem delta_from_6 {x3 x6 x9 x12 x15 x18 y3 y6 y9 y12 y15 y18 : Nat}
    (h3 : x3 + x6 + x9 + x12 + x15 + x18 = y3 + y6 + y9 + y12 + y15 + y18)
    (h9 : x9 + x18 = y9 + y18) :
    (x3 : Int) - (y3 : Int) = -(((x6 : Int) - (y6 : Int)) + ((x12 : Int) - (y12 : Int)) + ((x15 : Int) - (y15 : Int))) := by omega

private theorem delta_from_9 {x2 x4 x6 x8 x10 x12 x14 x16 x18 y2 y4 y6 y8 y10 y12 y14 y16 y18 : Nat}
    (h2 : x2 + x4 + x6 + x8 + x10 + x12 + x14 + x16 + x18 = y2 + y4 + y6 + y8 + y10 + y12 + y14 + y16 + y18)
    (h4 : x4 + x8 + x12 + x16 = y4 + y8 + y12 + y16) :
    (x2 : Int) - (y2 : Int) = -(((x6 : Int) - (y6 : Int)) + ((x10 : Int) - (y10 : Int)) +
                                ((x14 : Int) - (y14 : Int)) + ((x18 : Int) - (y18 : Int))) := by omega

private theorem int_sub_eq_zero {A B : Nat} (h : A = B) : (A : Int) - (B : Int) = 0 := by
  rw [h, Int.sub_self]

private theorem int_sub_add (a1 a2 b1 b2 : Nat) :
    ((a1 + b1 : Nat) : Int) - ((a2 + b2 : Nat) : Int) =
    ((a1 : Int) - (a2 : Int)) + ((b1 : Int) - (b2 : Int)) := by omega

private theorem int_sub_mul (k a1 a2 : Nat) :
    ((k * a1 : Nat) : Int) - ((k * a2 : Nat) : Int) =
    (k : Int) * ((a1 : Int) - (a2 : Int)) := by
  rw [Int.natCast_mul, Int.natCast_mul, ← Int.mul_sub]

private theorem int_sub_sum18
    {x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
     y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 : Nat}
    (h : x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 + x12 + x13 + x14 + x15 + x16 + x17 + x18 =
         y1 + y2 + y3 + y4 + y5 + y6 + y7 + y8 + y9 + y10 + y11 + y12 + y13 + y14 + y15 + y16 + y17 + y18) :
    ((x1 : Int) - (y1 : Int)) + ((x2 : Int) - (y2 : Int)) + ((x3 : Int) - (y3 : Int)) +
    ((x4 : Int) - (y4 : Int)) + ((x5 : Int) - (y5 : Int)) + ((x6 : Int) - (y6 : Int)) +
    ((x7 : Int) - (y7 : Int)) + ((x8 : Int) - (y8 : Int)) + ((x9 : Int) - (y9 : Int)) +
    ((x10 : Int) - (y10 : Int)) + ((x11 : Int) - (y11 : Int)) + ((x12 : Int) - (y12 : Int)) +
    ((x13 : Int) - (y13 : Int)) + ((x14 : Int) - (y14 : Int)) + ((x15 : Int) - (y15 : Int)) +
    ((x16 : Int) - (y16 : Int)) + ((x17 : Int) - (y17 : Int)) + ((x18 : Int) - (y18 : Int)) = 0 := by
  have h0 := int_sub_eq_zero h
  simp only [int_sub_add] at h0
  exact h0

private theorem int_sub_wsum18
    {x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
     y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 : Nat}
    (h : 1 * x1 + 2 * x2 + 3 * x3 + 4 * x4 + 5 * x5 + 6 * x6 + 7 * x7 + 8 * x8 + 9 * x9 +
         10 * x10 + 11 * x11 + 12 * x12 + 13 * x13 + 14 * x14 + 15 * x15 + 16 * x16 + 17 * x17 + 18 * x18 =
         1 * y1 + 2 * y2 + 3 * y3 + 4 * y4 + 5 * y5 + 6 * y6 + 7 * y7 + 8 * y8 + 9 * y9 +
         10 * y10 + 11 * y11 + 12 * y12 + 13 * y13 + 14 * y14 + 15 * y15 + 16 * y16 + 17 * y17 + 18 * y18) :
    1 * ((x1 : Int) - (y1 : Int)) + 2 * ((x2 : Int) - (y2 : Int)) + 3 * ((x3 : Int) - (y3 : Int)) +
    4 * ((x4 : Int) - (y4 : Int)) + 5 * ((x5 : Int) - (y5 : Int)) + 6 * ((x6 : Int) - (y6 : Int)) +
    7 * ((x7 : Int) - (y7 : Int)) + 8 * ((x8 : Int) - (y8 : Int)) + 9 * ((x9 : Int) - (y9 : Int)) +
    10 * ((x10 : Int) - (y10 : Int)) + 11 * ((x11 : Int) - (y11 : Int)) + 12 * ((x12 : Int) - (y12 : Int)) +
    13 * ((x13 : Int) - (y13 : Int)) + 14 * ((x14 : Int) - (y14 : Int)) + 15 * ((x15 : Int) - (y15 : Int)) +
    16 * ((x16 : Int) - (y16 : Int)) + 17 * ((x17 : Int) - (y17 : Int)) + 18 * ((x18 : Int) - (y18 : Int)) = 0 := by
  have h0 := int_sub_eq_zero h
  simp only [int_sub_add, int_sub_mul] at h0
  exact h0

private theorem zero_tail18
    {t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 : Nat}
    (h : 1 * t1 + 2 * t2 + 3 * t3 + 4 * t4 + 5 * t5 + 6 * t6 + 7 * t7 + 8 * t8 + 9 * t9 +
         10 * t10 + 11 * t11 + 12 * t12 + 13 * t13 + 14 * t14 + 15 * t15 + 16 * t16 + 17 * t17 + 18 * t18 = 0) :
    t1 = 0 ∧ t2 = 0 ∧ t3 = 0 ∧ t4 = 0 ∧ t5 = 0 ∧ t6 = 0 ∧ t7 = 0 ∧ t8 = 0 ∧ t9 = 0 ∧
    t10 = 0 ∧ t11 = 0 ∧ t12 = 0 ∧ t13 = 0 ∧ t14 = 0 ∧ t15 = 0 ∧ t16 = 0 ∧ t17 = 0 ∧ t18 = 0 := by
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
          by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem int_eq_of_sub_zero {u v : Nat} (h : (u : Int) - (v : Int) = 0) : u = v := by omega

private theorem nat_eq_add_of_sub {u v k : Nat} (h : (u : Int) - (v : Int) = (k : Int)) : u = v + k := by omega
private theorem nat_eq_add_of_sub_neg {u v k : Nat} (h : (u : Int) - (v : Int) = -(k : Int)) : v = u + k := by omega

private theorem mult_out_le18 {L : List Nat} (h1 : ∀ e ∈ L, 1 ≤ e) (h18 : ∀ e ∈ L, e ≤ 18)
    (v : Nat) (hv : v = 0 ∨ 18 < v) : mult L v = 0 := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    have hx1 := h1 x (List.Mem.head xs)
    have hx18 := h18 x (List.Mem.head xs)
    have hne : x ≠ v := by omega
    simp only [mult, List.filter_cons, decide_eq_false hne]
    exact ih (fun e he => h1 e (List.Mem.tail x he)) (fun e he => h18 e (List.Mem.tail x he))

private theorem sum18_shift_A
    {x1 y2 y3 x4 x5 x6 x7 x8 x9 y10 x11 x12 x13 x14 x15 x16 x17 x18 : Nat} :
    1 * x1 + 2 * (y2 + 1) + 3 * (y3 + 2) + 4 * x4 + 5 * x5 + 6 * x6 + 7 * x7 + 8 * x8 + 9 * x9 +
    10 * (y10 + 1) + 11 * x11 + 12 * x12 + 13 * x13 + 14 * x14 + 15 * x15 + 16 * x16 + 17 * x17 + 18 * x18 =
    18 + (1 * x1 + 2 * y2 + 3 * y3 + 4 * x4 + 5 * x5 + 6 * x6 + 7 * x7 + 8 * x8 + 9 * x9 +
    10 * y10 + 11 * x11 + 12 * x12 + 13 * x13 + 14 * x14 + 15 * x15 + 16 * x16 + 17 * x17 + 18 * x18) := by
  omega

private theorem belyi_unique_pair {X Y : List Nat}
    (hX : ∀ e ∈ X, 1 ≤ e) (hY : ∀ e ∈ Y, 1 ≤ e)
    (hX18 : ∀ e ∈ X, e ≤ 18) (hY18 : ∀ e ∈ Y, e ≤ 18)
    (hle18 : listSum X ≤ 18)
    (hSX : listSum X =
      1 * mult X 1 + 2 * mult X 2 + 3 * mult X 3 + 4 * mult X 4 + 5 * mult X 5 + 6 * mult X 6 +
      7 * mult X 7 + 8 * mult X 8 + 9 * mult X 9 + 10 * mult X 10 + 11 * mult X 11 + 12 * mult X 12 +
      13 * mult X 13 + 14 * mult X 14 + 15 * mult X 15 + 16 * mult X 16 + 17 * mult X 17 + 18 * mult X 18)
    (hX2 : mult X 2 = mult Y 2 + 1) (hX3 : mult X 3 = mult Y 3 + 2) (hX10 : mult X 10 = mult Y 10 + 1)
    (hY1 : mult Y 1 = mult X 1 + 1) (hY5 : mult Y 5 = mult X 5 + 1) (hY6 : mult Y 6 = mult X 6 + 2)
    (hE4 : mult X 4 = mult Y 4) (hE7 : mult X 7 = mult Y 7) (hE8 : mult X 8 = mult Y 8)
    (hE9 : mult X 9 = mult Y 9) (hE11 : mult X 11 = mult Y 11) (hE12 : mult X 12 = mult Y 12)
    (hE13 : mult X 13 = mult Y 13) (hE14 : mult X 14 = mult Y 14) (hE15 : mult X 15 = mult Y 15)
    (hE16 : mult X 16 = mult Y 16) (hE17 : mult X 17 = mult Y 17) (hE18 : mult X 18 = mult Y 18) :
    listSum X = 18 ∧ (∀ v : Nat, mult X v = mult belyiA v ∧ mult Y v = mult belyiB v) := by
  have hSX' : listSum X = 18 + (1 * mult X 1 + 2 * mult Y 2 + 3 * mult Y 3 + 4 * mult X 4 +
      5 * mult X 5 + 6 * mult X 6 + 7 * mult X 7 + 8 * mult X 8 + 9 * mult X 9 +
      10 * mult Y 10 + 11 * mult X 11 + 12 * mult X 12 + 13 * mult X 13 + 14 * mult X 14 +
      15 * mult X 15 + 16 * mult X 16 + 17 * mult X 17 + 18 * mult X 18) := by
    rw [hSX, hX2, hX3, hX10]; exact sum18_shift_A
  have hD18eq : listSum X = 18 := by omega
  have hZeroTail : 1 * mult X 1 + 2 * mult Y 2 + 3 * mult Y 3 + 4 * mult X 4 +
      5 * mult X 5 + 6 * mult X 6 + 7 * mult X 7 + 8 * mult X 8 + 9 * mult X 9 +
      10 * mult Y 10 + 11 * mult X 11 + 12 * mult X 12 + 13 * mult X 13 + 14 * mult X 14 +
      15 * mult X 15 + 16 * mult X 16 + 17 * mult X 17 + 18 * mult X 18 = 0 := by omega
  rcases zero_tail18 hZeroTail with ⟨z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18⟩
  have hA1 : ∀ e ∈ belyiA, 1 ≤ e := by decide
  have hA18 : ∀ e ∈ belyiA, e ≤ 18 := by decide
  have hB1 : ∀ e ∈ belyiB, 1 ≤ e := by decide
  have hB18 : ∀ e ∈ belyiB, e ≤ 18 := by decide
  refine ⟨hD18eq, fun v => ?_⟩
  match v with
  | 0 =>
    rw [mult_out_le18 hX hX18 0 (Or.inl rfl), mult_out_le18 hA1 hA18 0 (Or.inl rfl),
        mult_out_le18 hY hY18 0 (Or.inl rfl), mult_out_le18 hB1 hB18 0 (Or.inl rfl)]
    exact ⟨rfl, rfl⟩
  | 1  => exact ⟨z1, by rw [hY1, z1]; rfl⟩
  | 2  => exact ⟨by rw [hX2, z2]; rfl, z2⟩
  | 3  => exact ⟨by rw [hX3, z3]; rfl, z3⟩
  | 4  => exact ⟨z4, by rw [← hE4, z4]; rfl⟩
  | 5  => exact ⟨z5, by rw [hY5, z5]; rfl⟩
  | 6  => exact ⟨z6, by rw [hY6, z6]; rfl⟩
  | 7  => exact ⟨z7, by rw [← hE7, z7]; rfl⟩
  | 8  => exact ⟨z8, by rw [← hE8, z8]; rfl⟩
  | 9  => exact ⟨z9, by rw [← hE9, z9]; rfl⟩
  | 10 => exact ⟨by rw [hX10, z10]; rfl, z10⟩
  | 11 => exact ⟨z11, by rw [← hE11, z11]; rfl⟩
  | 12 => exact ⟨z12, by rw [← hE12, z12]; rfl⟩
  | 13 => exact ⟨z13, by rw [← hE13, z13]; rfl⟩
  | 14 => exact ⟨z14, by rw [← hE14, z14]; rfl⟩
  | 15 => exact ⟨z15, by rw [← hE15, z15]; rfl⟩
  | 16 => exact ⟨z16, by rw [← hE16, z16]; rfl⟩
  | 17 => exact ⟨z17, by rw [← hE17, z17]; rfl⟩
  | 18 => exact ⟨z18, by rw [← hE18, z18]; rfl⟩
  | n + 19 =>
    rw [mult_out_le18 hX hX18 (n + 19) (Or.inr (by omega)), mult_out_le18 hA1 hA18 (n + 19) (Or.inr (by omega)),
        mult_out_le18 hY hY18 (n + 19) (Or.inr (by omega)), mult_out_le18 hB1 hB18 (n + 19) (Or.inr (by omega))]
    exact ⟨rfl, rfl⟩

/-- `(O3d)` **Exact Belyi Degree-18 Minimality AND Uniqueness** (pure-algebraic proof, zero brute-force
    enumeration): for ANY two positive integer multisets `X, Y` of common sum `D ≤ 18` agreeing on
    all prime-power marginals `C_X(p^k) = C_Y(p^k)`:
    - If `D < 18`, then `X` and `Y` have IDENTICAL multiplicities (`∀ v, mult X v = mult Y v`).
    - If `D = 18` and `X, Y` are distinct multisets (`∃ v, mult X v ≠ mult Y v`), then `(X, Y)` MUST
      have the exact multiplicities of `(belyiA, belyiB)` or `(belyiB, belyiA)`! -/
theorem obs3_degree18_minimal_and_unique (X Y : List Nat)
    (hX : ∀ e ∈ X, 1 ≤ e) (hY : ∀ e ∈ Y, 1 ≤ e)
    (hsum : listSum X = listSum Y) (hle18 : listSum X ≤ 18)
    (hprim : ∀ p k : Nat, IsPrime p → belyiC X (p ^ k) = belyiC Y (p ^ k)) :
    (∀ v : Nat, mult X v = mult Y v) ∨
    (listSum X = 18 ∧
     ((∀ v : Nat, mult X v = mult belyiA v ∧ mult Y v = mult belyiB v) ∨
      (∀ v : Nat, mult X v = mult belyiB v ∧ mult Y v = mult belyiA v))) := by
  have hX18 : ∀ e ∈ X, e ≤ 18 := fun e he => Nat.le_trans (mem_le_listSum he) hle18
  have hY18 : ∀ e ∈ Y, e ≤ 18 := fun e he => Nat.le_trans (mem_le_listSum he) (by omega)
  have ⟨hLen, hDiv⟩ := divCount_eq_of_belyiC_eq hX hY hprim
  have hDX := list_decomp_le18 X hX hX18
  have hDY := list_decomp_le18 Y hY hY18
  rcases hDX with ⟨hSX, hLX, h2X, h4X, h8X, h16X, h3X, h9X, h5X, h7X, h11X, h13X, h17X⟩
  rcases hDY with ⟨hSY, hLY, h2Y, h4Y, h8Y, h16Y, h3Y, h9Y, h5Y, h7Y, h11Y, h13Y, h17Y⟩
  have hd2  : divCount X 2  = divCount Y 2  := by simpa using hDiv 2 1 isPrime_2 (by omega)
  have hd4  : divCount X 4  = divCount Y 4  := by simpa using hDiv 2 2 isPrime_2 (by omega)
  have hd8  : divCount X 8  = divCount Y 8  := by simpa using hDiv 2 3 isPrime_2 (by omega)
  have hd16 : divCount X 16 = divCount Y 16 := by simpa using hDiv 2 4 isPrime_2 (by omega)
  have hd3  : divCount X 3  = divCount Y 3  := by simpa using hDiv 3 1 isPrime_3 (by omega)
  have hd9  : divCount X 9  = divCount Y 9  := by simpa using hDiv 3 2 isPrime_3 (by omega)
  have hd5  : divCount X 5  = divCount Y 5  := by simpa using hDiv 5 1 isPrime_5 (by omega)
  have hd7  : divCount X 7  = divCount Y 7  := by simpa using hDiv 7 1 isPrime_7 (by omega)
  have hd11 : divCount X 11 = divCount Y 11 := by simpa using hDiv 11 1 isPrime_11 (by omega)
  have hd13 : divCount X 13 = divCount Y 13 := by simpa using hDiv 13 1 isPrime_13 (by omega)
  have hd17 : divCount X 17 = divCount Y 17 := by simpa using hDiv 17 1 isPrime_17 (by omega)
  let a : Int := (mult X 6 : Int) - (mult Y 6 : Int)
  let b : Int := (mult X 10 : Int) - (mult Y 10 : Int)
  let c : Int := (mult X 12 : Int) - (mult Y 12 : Int)
  let d : Int := (mult X 14 : Int) - (mult Y 14 : Int)
  let f : Int := (mult X 15 : Int) - (mult Y 15 : Int)
  let g : Int := (mult X 18 : Int) - (mult Y 18 : Int)
  have h16eq : mult X 16 = mult Y 16 := by rw [← h16X, ← h16Y]; exact hd16
  have h8eq : mult X 8 + mult X 16 = mult Y 8 + mult Y 16 := by rw [← h8X, ← h8Y]; exact hd8
  have h4eq : mult X 4 + mult X 8 + mult X 12 + mult X 16 = mult Y 4 + mult Y 8 + mult Y 12 + mult Y 16 := by rw [← h4X, ← h4Y]; exact hd4
  have h2eq : mult X 2 + mult X 4 + mult X 6 + mult X 8 + mult X 10 + mult X 12 + mult X 14 + mult X 16 + mult X 18 =
              mult Y 2 + mult Y 4 + mult Y 6 + mult Y 8 + mult Y 10 + mult Y 12 + mult Y 14 + mult Y 16 + mult Y 18 := by rw [← h2X, ← h2Y]; exact hd2
  have h9eq : mult X 9 + mult X 18 = mult Y 9 + mult Y 18 := by rw [← h9X, ← h9Y]; exact hd9
  have h3eq : mult X 3 + mult X 6 + mult X 9 + mult X 12 + mult X 15 + mult X 18 =
              mult Y 3 + mult Y 6 + mult Y 9 + mult Y 12 + mult Y 15 + mult Y 18 := by rw [← h3X, ← h3Y]; exact hd3
  have h5eq : mult X 5 + mult X 10 + mult X 15 = mult Y 5 + mult Y 10 + mult Y 15 := by rw [← h5X, ← h5Y]; exact hd5
  have h7eq : mult X 7 + mult X 14 = mult Y 7 + mult Y 14 := by rw [← h7X, ← h7Y]; exact hd7
  have hD16 : (mult X 16 : Int) - (mult Y 16 : Int) = 0 := by rw [h16eq]; exact Int.sub_self _
  have hD8  : (mult X 8 : Int)  - (mult Y 8 : Int)  = 0 := by
    have h8' := h8eq; rw [h16eq] at h8'; rw [Nat.add_right_cancel h8']; exact Int.sub_self _
  have hD4  : (mult X 4 : Int)  - (mult Y 4 : Int)  = -c := delta_from_4 h4eq h8eq
  have hD2  : (mult X 2 : Int)  - (mult Y 2 : Int)  = -(a + b + d + g) := delta_from_9 h2eq h4eq
  have hD9  : (mult X 9 : Int)  - (mult Y 9 : Int)  = -g := delta_from_2 h9eq
  have hD3  : (mult X 3 : Int)  - (mult Y 3 : Int)  = -(a + c + f) := delta_from_6 h3eq h9eq
  have hD5  : (mult X 5 : Int)  - (mult Y 5 : Int)  = -(b + f) := delta_from_3 h5eq
  have hD7  : (mult X 7 : Int)  - (mult Y 7 : Int)  = -d := delta_from_2 h7eq
  have hD11 : (mult X 11 : Int) - (mult Y 11 : Int) = 0 := by rw [h11X, h11Y] at hd11; rw [hd11]; exact Int.sub_self _
  have hD13 : (mult X 13 : Int) - (mult Y 13 : Int) = 0 := by rw [h13X, h13Y] at hd13; rw [hd13]; exact Int.sub_self _
  have hD17 : (mult X 17 : Int) - (mult Y 17 : Int) = 0 := by rw [h17X, h17Y] at hd17; rw [hd17]; exact Int.sub_self _
  have hLeq : mult X 1 + mult X 2 + mult X 3 + mult X 4 + mult X 5 + mult X 6 +
      mult X 7 + mult X 8 + mult X 9 + mult X 10 + mult X 11 + mult X 12 +
      mult X 13 + mult X 14 + mult X 15 + mult X 16 + mult X 17 + mult X 18 =
      mult Y 1 + mult Y 2 + mult Y 3 + mult Y 4 + mult Y 5 + mult Y 6 +
      mult Y 7 + mult Y 8 + mult Y 9 + mult Y 10 + mult Y 11 + mult Y 12 +
      mult Y 13 + mult Y 14 + mult Y 15 + mult Y 16 + mult Y 17 + mult Y 18 := by
    rw [← hLX, ← hLY]; exact hLen
  have hSeq : 1 * mult X 1 + 2 * mult X 2 + 3 * mult X 3 + 4 * mult X 4 + 5 * mult X 5 +
      6 * mult X 6 + 7 * mult X 7 + 8 * mult X 8 + 9 * mult X 9 + 10 * mult X 10 +
      11 * mult X 11 + 12 * mult X 12 + 13 * mult X 13 + 14 * mult X 14 + 15 * mult X 15 +
      16 * mult X 16 + 17 * mult X 17 + 18 * mult X 18 =
      1 * mult Y 1 + 2 * mult Y 2 + 3 * mult Y 3 + 4 * mult Y 4 + 5 * mult Y 5 +
      6 * mult Y 6 + 7 * mult Y 7 + 8 * mult Y 8 + 9 * mult Y 9 + 10 * mult Y 10 +
      11 * mult Y 11 + 12 * mult Y 12 + 13 * mult Y 13 + 14 * mult Y 14 + 15 * mult Y 15 +
      16 * mult Y 16 + 17 * mult Y 17 + 18 * mult Y 18 := by
    rw [← hSX, ← hSY]; exact hsum
  clear h16eq h8eq h4eq h2eq h9eq h3eq h5eq h7eq
        h2X h4X h8X h16X h3X h9X h5X h7X h11X h13X h17X
        h2Y h4Y h8Y h16Y h3Y h9Y h5Y h7Y h11Y h13Y h17Y
        hd2 hd4 hd8 hd16 hd3 hd9 hd5 hd7 hd11 hd13 hd17 hLX hLY hLen
  have hD1  : (mult X 1 : Int)  - (mult Y 1 : Int)  = a + b + c + d + f + g := by
    have hsumZ := int_sub_sum18 hLeq
    rw [hD2, hD3, hD4, hD5, hD7, hD8, hD9, hD11, hD13, hD16, hD17] at hsumZ
    change ((mult X 1 : Int) - (mult Y 1 : Int)) + -(a + b + d + g) + -(a + c + f) + -c + -(b + f) + a +
        -d + 0 + -g + b + 0 + c + 0 + d + f + 0 + 0 + g = 0 at hsumZ
    clear hSX hSY hLeq hSeq hsum hle18 hD2 hD3 hD4 hD5 hD7 hD8 hD9 hD11 hD13 hD16 hD17
    omega
  have hDefect : 2 * a + 4 * b + 6 * c + 6 * d + 8 * f + 8 * g = 0 := by
    have hsumW := int_sub_wsum18 hSeq
    rw [hD1, hD2, hD3, hD4, hD5, hD7, hD8, hD9, hD11, hD13, hD16, hD17] at hsumW
    change 1 * (a + b + c + d + f + g) + 2 * -(a + b + d + g) + 3 * -(a + c + f) + 4 * -c + 5 * -(b + f) + 6 * a +
        7 * -d + 8 * 0 + 9 * -g + 10 * b + 11 * 0 + 12 * c + 13 * 0 + 14 * d + 15 * f + 16 * 0 + 17 * 0 + 18 * g = 0 at hsumW
    clear hSX hSY hLeq hSeq hsum hle18 hD1 hD2 hD3 hD4 hD5 hD7 hD8 hD9 hD11 hD13 hD16 hD17
    omega
  clear hLeq hSeq
  -- Bound each `natAbs` individually (pure `Nat` sum, zero branching!)
  have hna_le : ∀ (u v : Nat) (z : Int), (u : Int) - (v : Int) = z → z.natAbs ≤ u + v := by
    clear hSX hSY hsum hle18 hD1 hD2 hD3 hD4 hD5 hD7 hD8 hD9 hD11 hD13 hD16 hD17 hDefect
    intro u v z hz; omega
  have hna_neg : ∀ (u v : Nat) (z : Int), (u : Int) - (v : Int) = -z → z.natAbs ≤ u + v := by
    clear hSX hSY hsum hle18 hD1 hD2 hD3 hD4 hD5 hD7 hD8 hD9 hD11 hD13 hD16 hD17 hDefect
    intro u v z hz; omega
  have e1  := hna_le  (mult X 1)  (mult Y 1)  (a + b + c + d + f + g) hD1
  have e2  := hna_neg (mult X 2)  (mult Y 2)  (a + b + d + g) hD2
  have e3  := hna_neg (mult X 3)  (mult Y 3)  (a + c + f) hD3
  have e4  := hna_neg (mult X 4)  (mult Y 4)  c hD4
  have e5  := hna_neg (mult X 5)  (mult Y 5)  (b + f) hD5
  have e6  := hna_le  (mult X 6)  (mult Y 6)  a rfl
  have e7  := hna_neg (mult X 7)  (mult Y 7)  d hD7
  have e9  := hna_neg (mult X 9)  (mult Y 9)  g hD9
  have e10 := hna_le  (mult X 10) (mult Y 10) b rfl
  have e12 := hna_le  (mult X 12) (mult Y 12) c rfl
  have e14 := hna_le  (mult X 14) (mult Y 14) d rfl
  have e15 := hna_le  (mult X 15) (mult Y 15) f rfl
  have e18 := hna_le  (mult X 18) (mult Y 18) g rfl
  have hAbsBound :
      1 * (a + b + c + d + f + g).natAbs + 2 * (a + b + d + g).natAbs +
      3 * (a + c + f).natAbs + 4 * c.natAbs + 5 * (b + f).natAbs +
      6 * a.natAbs + 7 * d.natAbs + 9 * g.natAbs + 10 * b.natAbs +
      12 * c.natAbs + 14 * d.natAbs + 15 * f.natAbs + 18 * g.natAbs ≤ 36 := by
    have hsum36 : listSum X + listSum Y ≤ 36 := by
      clear hSX hSY hD1 hD2 hD3 hD4 hD5 hD7 hD8 hD9 hD11 hD13 hD16 hD17 hDefect
            e1 e2 e3 e4 e5 e6 e7 e9 e10 e12 e14 e15 e18
      omega
    have hmul_sum : 1 * (a + b + c + d + f + g).natAbs + 2 * (a + b + d + g).natAbs +
      3 * (a + c + f).natAbs + 4 * c.natAbs + 5 * (b + f).natAbs +
      6 * a.natAbs + 7 * d.natAbs + 9 * g.natAbs + 10 * b.natAbs +
      12 * c.natAbs + 14 * d.natAbs + 15 * f.natAbs + 18 * g.natAbs ≤
      1 * (mult X 1 + mult Y 1) + 2 * (mult X 2 + mult Y 2) +
      3 * (mult X 3 + mult Y 3) + 4 * (mult X 4 + mult Y 4) +
      5 * (mult X 5 + mult Y 5) + 6 * (mult X 6 + mult Y 6) +
      7 * (mult X 7 + mult Y 7) + 9 * (mult X 9 + mult Y 9) +
      10 * (mult X 10 + mult Y 10) + 12 * (mult X 12 + mult Y 12) +
      14 * (mult X 14 + mult Y 14) + 15 * (mult X 15 + mult Y 15) +
      18 * (mult X 18 + mult Y 18) := by
      have m1  := Nat.mul_le_mul_left 1 e1
      have m2  := Nat.mul_le_mul_left 2 e2
      have m3  := Nat.mul_le_mul_left 3 e3
      have m4  := Nat.mul_le_mul_left 4 e4
      have m5  := Nat.mul_le_mul_left 5 e5
      have m6  := Nat.mul_le_mul_left 6 e6
      have m7  := Nat.mul_le_mul_left 7 e7
      have m9  := Nat.mul_le_mul_left 9 e9
      have m10 := Nat.mul_le_mul_left 10 e10
      have m12 := Nat.mul_le_mul_left 12 e12
      have m14 := Nat.mul_le_mul_left 14 e14
      have m15 := Nat.mul_le_mul_left 15 e15
      have m18 := Nat.mul_le_mul_left 18 e18
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add m1 m2) m3) m4) m5)
        m6) m7) m9) m10) m12) m14) m15) m18
    have hle_sum : 1 * (mult X 1 + mult Y 1) + 2 * (mult X 2 + mult Y 2) +
      3 * (mult X 3 + mult Y 3) + 4 * (mult X 4 + mult Y 4) +
      5 * (mult X 5 + mult Y 5) + 6 * (mult X 6 + mult Y 6) +
      7 * (mult X 7 + mult Y 7) + 9 * (mult X 9 + mult Y 9) +
      10 * (mult X 10 + mult Y 10) + 12 * (mult X 12 + mult Y 12) +
      14 * (mult X 14 + mult Y 14) + 15 * (mult X 15 + mult Y 15) +
      18 * (mult X 18 + mult Y 18) ≤ listSum X + listSum Y := by
      rw [hSX, hSY]
      clear hSX hSY hD1 hD2 hD3 hD4 hD5 hD7 hD8 hD9 hD11 hD13 hD16 hD17 hDefect
            e1 e2 e3 e4 e5 e6 e7 e9 e10 e12 e14 e15 e18 hsum hle18 hsum36 hmul_sum
      omega
    exact Nat.le_trans hmul_sum (Nat.le_trans hle_sum hsum36)
  clear e1 e2 e3 e4 e5 e6 e7 e9 e10 e12 e14 e15 e18 hna_le hna_neg
  have h6cost : 6 * a.natAbs + 10 * b.natAbs + 16 * c.natAbs + 21 * d.natAbs +
                15 * f.natAbs + 27 * g.natAbs ≤ 36 := by
    have h1 := hAbsBound
    clear hD1 hD2 hD3 hD4 hD5 hD7 hD8 hD9 hD11 hD13 hD16 hD17 hDefect hSX hSY hsum hle18 hAbsBound
    have h2 : 6 * a.natAbs + 10 * b.natAbs + 16 * c.natAbs + 21 * d.natAbs +
              15 * f.natAbs + 27 * g.natAbs ≤
              1 * (a + b + c + d + f + g).natAbs + 2 * (a + b + d + g).natAbs +
              3 * (a + c + f).natAbs + 4 * c.natAbs + 5 * (b + f).natAbs +
              6 * a.natAbs + 7 * d.natAbs + 9 * g.natAbs + 10 * b.natAbs +
              12 * c.natAbs + 14 * d.natAbs + 15 * f.natAbs + 18 * g.natAbs := by
      generalize (a + b + c + d + f + g).natAbs = t1
      generalize (a + b + d + g).natAbs = t2
      generalize (a + c + f).natAbs = t3
      generalize (b + f).natAbs = t5
      generalize a.natAbs = ta; generalize b.natAbs = tb; generalize c.natAbs = tc
      generalize d.natAbs = td; generalize f.natAbs = tf; generalize g.natAbs = tg
      omega
    exact Nat.le_trans h2 h1
  have hg0 : g = 0 := belyi_elim_g a b c d f g hDefect h6cost
  have h5cost : 6 * a.natAbs + 10 * b.natAbs + 5 * (b + f).natAbs +
                16 * c.natAbs + 21 * d.natAbs + 15 * f.natAbs ≤ 36 := by
    have h1 := hAbsBound
    rw [hg0] at h1
    clear hD1 hD2 hD3 hD4 hD5 hD7 hD8 hD9 hD11 hD13 hD16 hD17 hDefect hSX hSY hsum hle18 hAbsBound h6cost hg0
    have h2 : 6 * a.natAbs + 10 * b.natAbs + 5 * (b + f).natAbs +
              16 * c.natAbs + 21 * d.natAbs + 15 * f.natAbs ≤
              1 * (a + b + c + d + f + 0).natAbs + 2 * (a + b + d + 0).natAbs +
              3 * (a + c + f).natAbs + 4 * c.natAbs + 5 * (b + f).natAbs +
              6 * a.natAbs + 7 * d.natAbs + 9 * (0 : Int).natAbs + 10 * b.natAbs +
              12 * c.natAbs + 14 * d.natAbs + 15 * f.natAbs + 18 * (0 : Int).natAbs := by
      generalize (a + b + c + d + f + 0).natAbs = t1
      generalize (a + b + d + 0).natAbs = t2
      generalize (a + c + f).natAbs = t3
      generalize (b + f).natAbs = t5
      generalize a.natAbs = ta; generalize b.natAbs = tb; generalize c.natAbs = tc
      generalize d.natAbs = td; generalize f.natAbs = tf
      omega
    exact Nat.le_trans h2 h1
  have hf0 : f = 0 := belyi_elim_f a b c d f (by rw [hg0] at hDefect; clear hSX hSY hAbsBound h6cost h5cost hD1 hD2 hD3 hD4 hD5 hD7 hD8 hD9 hD11 hD13 hD16 hD17; omega) h5cost
  have h4cost : 6 * a.natAbs + 10 * b.natAbs + 16 * c.natAbs + 21 * d.natAbs ≤ 36 := by
    rw [hg0, hf0] at h6cost; simpa using h6cost
  have hd0 : d = 0 := belyi_elim_d a b c d (by rw [hg0, hf0] at hDefect; clear hSX hSY hAbsBound h6cost h5cost h4cost hD1 hD2 hD3 hD4 hD5 hD7 hD8 hD9 hD11 hD13 hD16 hD17; omega) h4cost
  have h3cost : 1 * (a + b + c).natAbs + 2 * (a + b).natAbs + 3 * (a + c).natAbs +
      5 * b.natAbs + 6 * a.natAbs + 10 * b.natAbs + 16 * c.natAbs ≤ 36 := by
    have h1 := hAbsBound
    rw [hg0, hf0, hd0] at h1
    simp only [Int.add_zero, Int.natAbs_zero, Nat.mul_zero, Nat.add_zero] at h1
    clear hD1 hD2 hD3 hD4 hD5 hD7 hD8 hD9 hD11 hD13 hD16 hD17 hDefect hSX hSY hsum hle18 hAbsBound h6cost h5cost h4cost hg0 hf0 hd0
    generalize (a + b + c).natAbs = t1 at h1 ⊢
    generalize (a + b).natAbs = t2 at h1 ⊢
    generalize (a + c).natAbs = t3 at h1 ⊢
    generalize a.natAbs = ta at h1 ⊢
    generalize b.natAbs = tb at h1 ⊢
    generalize c.natAbs = tc at h1 ⊢
    omega
  have hc0 : c = 0 := belyi_elim_c a b c (by rw [hg0, hf0, hd0] at hDefect; clear hSX hSY hAbsBound h6cost h5cost h4cost h3cost hD1 hD2 hD3 hD4 hD5 hD7 hD8 hD9 hD11 hD13 hD16 hD17; omega) h3cost
  have ha_eq : a = -2 * b := by
    rw [hg0, hf0, hd0, hc0] at hDefect
    clear hSX hSY hAbsBound h6cost h5cost h4cost h3cost hD1 hD2 hD3 hD4 hD5 hD7 hD8 hD9 hD11 hD13 hD16 hD17
    omega
  have hb_cost : 36 * b.natAbs ≤ 36 := by
    have h1 := h3cost
    rw [hc0, ha_eq] at h1
    have h1' : (-2 * b + b).natAbs = b.natAbs := by
      have : -2 * b + b = -b := by clear hSX hSY hAbsBound h6cost h5cost h4cost h3cost h1 hD1 hD2 hD3 hD4 hD5 hD7 hD8 hD9 hD11 hD13 hD16 hD17 hDefect; omega
      rw [this, Int.natAbs_neg]
    have h2' : (-2 * b).natAbs = 2 * b.natAbs := by
      have : -2 * b = -(2 * b) := by clear hSX hSY hAbsBound h6cost h5cost h4cost h3cost h1 h1' hD1 hD2 hD3 hD4 hD5 hD7 hD8 hD9 hD11 hD13 hD16 hD17 hDefect; omega
      rw [this, Int.natAbs_neg, Int.natAbs_mul]; rfl
    simp only [Int.add_zero, Int.natAbs_zero, Nat.mul_zero, Nat.add_zero, h1', h2'] at h1
    clear hSX hSY hAbsBound h6cost h5cost h4cost h3cost hD1 hD2 hD3 hD4 hD5 hD7 hD8 hD9 hD11 hD13 hD16 hD17 hDefect h1' h2'
    generalize b.natAbs = tb at h1 ⊢
    omega
  have hb_cases : b = 0 ∨ b = 1 ∨ b = -1 := by
    clear hAbsBound h6cost h5cost h4cost h3cost hD1 hD2 hD3 hD4 hD5 hD7 hD8 hD9 hD11 hD13 hD16 hD17 hDefect hSX hSY hsum hle18
    omega
  clear hAbsBound h6cost h5cost h4cost h3cost hb_cost hDefect
  have hD6  : (mult X 6 : Int)  - (mult Y 6 : Int)  = -2 * b := ha_eq
  have hD10 : (mult X 10 : Int) - (mult Y 10 : Int) = b := rfl
  have hD12 : (mult X 12 : Int) - (mult Y 12 : Int) = 0 := hc0
  have hD14 : (mult X 14 : Int) - (mult Y 14 : Int) = 0 := hd0
  have hD15 : (mult X 15 : Int) - (mult Y 15 : Int) = 0 := hf0
  have hD18 : (mult X 18 : Int) - (mult Y 18 : Int) = 0 := hg0
  simp only [hg0, hf0, hd0, hc0, ha_eq] at hD1 hD2 hD3 hD4 hD5 hD7 hD9
  clear hg0 hf0 hd0 hc0 ha_eq
  have hE4  : mult X 4  = mult Y 4  := int_eq_of_sub_zero (by simpa using hD4)
  have hE7  : mult X 7  = mult Y 7  := int_eq_of_sub_zero (by simpa using hD7)
  have hE8  : mult X 8  = mult Y 8  := int_eq_of_sub_zero hD8
  have hE9  : mult X 9  = mult Y 9  := int_eq_of_sub_zero (by simpa using hD9)
  have hE11 : mult X 11 = mult Y 11 := int_eq_of_sub_zero hD11
  have hE12 : mult X 12 = mult Y 12 := int_eq_of_sub_zero hD12
  have hE13 : mult X 13 = mult Y 13 := int_eq_of_sub_zero hD13
  have hE14 : mult X 14 = mult Y 14 := int_eq_of_sub_zero hD14
  have hE15 : mult X 15 = mult Y 15 := int_eq_of_sub_zero hD15
  have hE16 : mult X 16 = mult Y 16 := int_eq_of_sub_zero hD16
  have hE17 : mult X 17 = mult Y 17 := int_eq_of_sub_zero hD17
  have hE18 : mult X 18 = mult Y 18 := int_eq_of_sub_zero hD18
  clear hD4 hD7 hD8 hD9 hD11 hD12 hD13 hD14 hD15 hD16 hD17 hD18
  rcases hb_cases with hb0 | hb1 | hbm1
  · left
    rw [hb0] at hD1 hD2 hD3 hD5 hD6 hD10
    have hE1  : mult X 1  = mult Y 1  := int_eq_of_sub_zero (by simpa using hD1)
    have hE2  : mult X 2  = mult Y 2  := int_eq_of_sub_zero (by simpa using hD2)
    have hE3  : mult X 3  = mult Y 3  := int_eq_of_sub_zero (by simpa using hD3)
    have hE5  : mult X 5  = mult Y 5  := int_eq_of_sub_zero (by simpa using hD5)
    have hE6  : mult X 6  = mult Y 6  := int_eq_of_sub_zero (by simpa using hD6)
    have hE10 : mult X 10 = mult Y 10 := int_eq_of_sub_zero hD10
    intro v
    match v with
    | 0 => rw [mult_out_le18 hX hX18 0 (Or.inl rfl), mult_out_le18 hY hY18 0 (Or.inl rfl)]
    | 1 => exact hE1 | 2 => exact hE2 | 3 => exact hE3 | 4 => exact hE4 | 5 => exact hE5
    | 6 => exact hE6 | 7 => exact hE7 | 8 => exact hE8 | 9 => exact hE9 | 10 => exact hE10
    | 11 => exact hE11 | 12 => exact hE12 | 13 => exact hE13 | 14 => exact hE14 | 15 => exact hE15
    | 16 => exact hE16 | 17 => exact hE17 | 18 => exact hE18
    | n + 19 => rw [mult_out_le18 hX hX18 (n + 19) (Or.inr (by omega)), mult_out_le18 hY hY18 (n + 19) (Or.inr (by omega))]
  · right
    rw [hb1] at hD1 hD2 hD3 hD5 hD6 hD10
    have hX2  : mult X 2  = mult Y 2 + 1  := nat_eq_add_of_sub (by simpa using hD2)
    have hX3  : mult X 3  = mult Y 3 + 2  := nat_eq_add_of_sub (by simpa using hD3)
    have hX10 : mult X 10 = mult Y 10 + 1 := nat_eq_add_of_sub (by simpa using hD10)
    have hY1  : mult Y 1  = mult X 1 + 1  := nat_eq_add_of_sub_neg (by simpa using hD1)
    have hY5  : mult Y 5  = mult X 5 + 1  := nat_eq_add_of_sub_neg (by simpa using hD5)
    have hY6  : mult Y 6  = mult X 6 + 2  := nat_eq_add_of_sub_neg (by simpa using hD6)
    have ⟨hd18, hpair⟩ := belyi_unique_pair hX hY hX18 hY18 hle18 hSX hX2 hX3 hX10 hY1 hY5 hY6
      hE4 hE7 hE8 hE9 hE11 hE12 hE13 hE14 hE15 hE16 hE17 hE18
    exact ⟨hd18, Or.inl hpair⟩
  · right
    rw [hbm1] at hD1 hD2 hD3 hD5 hD6 hD10
    have hY2  : mult Y 2  = mult X 2 + 1  := nat_eq_add_of_sub_neg (by simpa using hD2)
    have hY3  : mult Y 3  = mult X 3 + 2  := nat_eq_add_of_sub_neg (by simpa using hD3)
    have hY10 : mult Y 10 = mult X 10 + 1 := nat_eq_add_of_sub_neg (by simpa using hD10)
    have hX1  : mult X 1  = mult Y 1 + 1  := nat_eq_add_of_sub (by simpa using hD1)
    have hX5  : mult X 5  = mult Y 5 + 1  := nat_eq_add_of_sub (by simpa using hD5)
    have hX6  : mult X 6  = mult Y 6 + 2  := nat_eq_add_of_sub (by simpa using hD6)
    have ⟨hd18Y, hpair⟩ := belyi_unique_pair hY hX hY18 hX18 (by rw [← hsum]; exact hle18) hSY
      hY2 hY3 hY10 hX1 hX5 hX6
      hE4.symm hE7.symm hE8.symm hE9.symm hE11.symm hE12.symm hE13.symm hE14.symm hE15.symm hE16.symm hE17.symm hE18.symm
    exact ⟨hsum.trans hd18Y, Or.inr (fun v => ⟨(hpair v).2, (hpair v).1⟩)⟩

/-! ## Certificate (O4): Single-Place Ultrametric Flattening vs. Ordered Quadratic Expansion (Möbius) -/

def mobiusQ (u a : Nat) : Q := Q.mk ((a : Int) + (u : Int)) ((a : Int) + 1) (by omega)

/-- `(O4a)` Exact Möbius-product identity in `Q`:
    `φ_u(a) * φ_u(b) = u + (u - 1) * (u - a*b) / (a*b + 1 + a + b)`. -/
theorem obs4_mobius_product_identity (u a b : Nat) :
    Q.mul (mobiusQ u a) (mobiusQ u b) =
      Q.add (Q.ofInt (u : Int))
        (Q.mk (((u : Int) - 1) * ((u : Int) - (a : Int) * (b : Int)))
              ((a : Int) * (b : Int) + 1 + (a : Int) + (b : Int))
              (by have : 0 ≤ (a : Int) * (b : Int) := Int.mul_nonneg (by omega) (by omega); omega)) := by
  dsimp [mobiusQ, Q.ofInt]
  have hden : ((a : Int) + 1) * ((b : Int) + 1) = (a : Int) * (b : Int) + 1 + (a : Int) + (b : Int) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]; omega
  have hnum : ((a : Int) + (u : Int)) * ((b : Int) + (u : Int)) =
      (u : Int) * ((a : Int) * (b : Int) + 1 + (a : Int) + (b : Int)) +
      ((u : Int) - 1) * ((u : Int) - (a : Int) * (b : Int)) := by
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one]
    have c1 : (u : Int) * (b : Int) = (b : Int) * (u : Int) := Int.mul_comm ..
    have c2 : (u : Int) * (a : Int) = (a : Int) * (u : Int) := Int.mul_comm ..
    have c3 : (u : Int) * ((a : Int) * (b : Int)) = (a : Int) * (b : Int) * (u : Int) := Int.mul_comm ..
    omega
  apply (Q.mk_eq_iff _ _).2
  dsimp only
  rw [hden, hnum, Int.one_mul, Int.mul_one]

/-- `(O4b)` Single-place 2-adic flattening via `padicTropGauge 2` sharp dominance:
    for `k ≥ 1`, `u = 2^(3k)`, and `k ≤ i, j ≤ 2k`, the 2-adic valuation of the numerator of
    `φ_u(2^i) * φ_u(2^j)` is `i + j` while the denominator is ODD, so the entire product set
    flattens to `v_2 ∈ {2k, ..., 4k}` of size `2k + 1`. -/
theorem obs4_padic2_flattening {k i j : Nat} (hk : 1 ≤ k)
    (hi1 : k ≤ i) (hi2 : i ≤ 2 * k) (hj1 : k ≤ j) (hj2 : j ≤ 2 * k) :
    valP 2 ((2 ^ i + 2 ^ (3 * k)) * (2 ^ j + 2 ^ (3 * k))) = i + j ∧
    valP 2 ((2 ^ i + 1) * (2 ^ j + 1)) = 0 ∧
    2 * k ≤ i + j ∧ i + j ≤ 4 * k := by
  have hval_num : ∀ r : Nat, r ≤ 2 * k → valP 2 (2 ^ r + 2 ^ (3 * k)) = r := fun r hr => by
    have hlt : r < 3 * k := by omega
    have h1 := valP_int_add_of_lt isPrime_2
      (a := ((2 ^ r : Nat) : Int)) (b := ((2 ^ (3 * k) : Nat) : Int))
      (by have : 0 < 2 ^ r := Nat.pow_pos (by omega); omega)
      (by have : 0 < 2 ^ (3 * k) := Nat.pow_pos (by omega); omega)
      (by rw [Int.natAbs_natCast, Int.natAbs_natCast, valP_pow (by omega), valP_pow (by omega)]; exact hlt)
    have hcast : (((2 ^ r : Nat) : Int) + ((2 ^ (3 * k) : Nat) : Int)).natAbs = 2 ^ r + 2 ^ (3 * k) := by
      rw [← Int.natCast_add, Int.natAbs_natCast]
    rw [hcast, Int.natAbs_natCast, valP_pow (by omega)] at h1
    exact h1.2
  have hval_den : ∀ r : Nat, 1 ≤ r → valP 2 (2 ^ r + 1) = 0 := fun r hr => by
    apply valP_of_not_dvd
    have heven : 2 ^ r % 2 = 0 := by
      have hr' : r = (r - 1) + 1 := by omega
      rw [hr', Nat.pow_succ]; omega
    omega
  have hpos_n : ∀ r : Nat, 0 < 2 ^ r + 2 ^ (3 * k) := fun r =>
    Nat.add_pos_left (Nat.pow_pos (by omega)) _
  have hpos_d : ∀ r : Nat, 0 < 2 ^ r + 1 := fun _ => Nat.succ_pos _
  refine ⟨?_, ?_, by omega, by omega⟩
  · rw [valP_mul isPrime_2 (hpos_n i) (hpos_n j), hval_num i hi2, hval_num j hj2]
  · rw [valP_mul isPrime_2 (hpos_d i) (hpos_d j), hval_den i (by omega), hval_den j (by omega)]

private theorem two_pow_inj {a b : Nat} (h : 2 ^ a = 2 ^ b) : a = b := by
  rcases Nat.lt_trichotomy a b with hlt | heq | hgt
  · have : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by omega) hlt
    omega
  · exact heq
  · have : 2 ^ b < 2 ^ a := Nat.pow_lt_pow_right (by omega) hgt
    omega

private theorem mobius_den_pos (a b : Nat) :
    0 < (a : Int) * (b : Int) + 1 + (a : Int) + (b : Int) := by
  have ha : 0 ≤ (a : Int) := Int.natCast_nonneg a
  have hb : 0 ≤ (b : Int) := Int.natCast_nonneg b
  have hab : 0 ≤ (a : Int) * (b : Int) := Int.mul_nonneg ha hb
  omega

private theorem two_pow_sum_eq_iff {a1 b1 a2 b2 : Nat}
    (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (hsum : 2 ^ a1 + 2 ^ b1 = 2 ^ a2 + 2 ^ b2) :
    a1 = a2 ∧ b1 = b2 := by
  have hval_sum : ∀ a b : Nat, a < b → valP 2 (2 ^ a + 2 ^ b) = a := fun a b hab => by
    have hdiff : b = a + (b - a) := by omega
    have hfac : 2 ^ a + 2 ^ b = 2 ^ a * (1 + 2 ^ (b - a)) := by
      conv => lhs; rw [hdiff, Nat.pow_add]
      rw [Nat.mul_add, Nat.mul_one]
    have hodd : ¬ 2 ∣ (1 + 2 ^ (b - a)) := by
      have hsub : b - a = (b - a - 1) + 1 := by omega
      rw [hsub, Nat.pow_succ]; omega
    rw [hfac, valP_of_pow_mul_not_dvd (by omega) hodd]
  have hodd_not_pow2 : ∀ m r : Nat, 1 ≤ m → 2 ^ r ≠ 2 ^ (r - m) * (1 + 2 ^ m) := by
    intro m r hm heq
    have hodd : ¬ 2 ∣ (1 + 2 ^ m) := by
      have hm' : m = (m - 1) + 1 := by omega
      rw [hm', Nat.pow_succ]; omega
    have hlt1 : 1 < 1 + 2 ^ m := by
      have : 1 ≤ 2 ^ m := Nat.pow_pos (by omega)
      have hm' : m = (m - 1) + 1 := by omega
      have : 2 ≤ 2 ^ m := by rw [hm', Nat.pow_succ]; have := Nat.pow_pos (a := 2) (n := m - 1) (by omega); omega
      omega
    have hd : (1 + 2 ^ m) ∣ 2 ^ r := ⟨2 ^ (r - m), by rw [Nat.mul_comm]; exact heq⟩
    have go : ∀ t q : Nat, ¬ 2 ∣ q → q ∣ 2 ^ t → q = 1 := fun t q hnd => by
      induction t with
      | zero =>
        intro h
        have hpos : 0 < q := by cases q with | zero => exact False.elim (hnd (Nat.dvd_zero 2)) | succ _ => omega
        have := Nat.le_of_dvd (by omega) h; omega
      | succ t iht =>
        intro h
        have hcop : Nat.gcd 2 q = 1 := gcd_eq_one_of_not_dvd isPrime_2 hnd
        have hq : q ∣ Nat.gcd (2 * 2 ^ t) (q * 2 ^ t) := by
          rw [Nat.pow_succ, Nat.mul_comm] at h
          exact Nat.dvd_gcd h (Nat.dvd_mul_right q (2 ^ t))
        rw [Nat.gcd_mul_right 2 (2 ^ t) q, hcop, Nat.one_mul] at hq
        exact iht hq
    have := go r (1 + 2 ^ m) hodd hd
    omega
  by_cases hlt1 : a1 < b1
  · by_cases hlt2 : a2 < b2
    · have ha : a1 = a2 := by
        have hv := congrArg (valP 2) hsum
        rw [hval_sum a1 b1 hlt1, hval_sum a2 b2 hlt2] at hv
        exact hv
      subst ha
      have hb_pow : 2 ^ b1 = 2 ^ b2 := by omega
      exact ⟨rfl, two_pow_inj hb_pow⟩
    · exfalso
      have heq2 : a2 = b2 := by omega
      subst heq2
      have hrhs : 2 ^ a2 + 2 ^ a2 = 2 ^ (a2 + 1) := by rw [Nat.pow_succ]; omega
      rw [hrhs] at hsum
      have hdiff : b1 = a1 + (b1 - a1) := by omega
      have hlhs : 2 ^ a1 + 2 ^ b1 = 2 ^ a1 * (1 + 2 ^ (b1 - a1)) := by
        conv => lhs; rw [hdiff, Nat.pow_add]
        rw [Nat.mul_add, Nat.mul_one]
      rw [hlhs] at hsum
      have hv := congrArg (valP 2) hsum
      have hodd : ¬ 2 ∣ (1 + 2 ^ (b1 - a1)) := by
        have hm' : b1 - a1 = (b1 - a1 - 1) + 1 := by omega
        rw [hm', Nat.pow_succ]; omega
      rw [valP_of_pow_mul_not_dvd (by omega) hodd, valP_pow (by omega)] at hv
      have hlt_b : 1 < 1 + 2 ^ (b1 - a1) := by
        have hm' : b1 - a1 = (b1 - a1 - 1) + 1 := by omega
        have : 2 ≤ 2 ^ (b1 - a1) := by rw [hm', Nat.pow_succ]; have := Nat.pow_pos (a := 2) (n := b1 - a1 - 1) (by omega); omega
        omega
      rw [hv] at hsum
      have hpos := Nat.pow_pos (a := 2) (n := a2 + 1) (by omega)
      have hgt : 2 ^ (a2 + 1) * 1 < 2 ^ (a2 + 1) * (1 + 2 ^ (b1 - a1)) :=
        Nat.mul_lt_mul_of_pos_left hlt_b hpos
      rw [hv, Nat.mul_one, hsum] at hgt
      exact Nat.lt_irrefl _ hgt
  · have heq1 : a1 = b1 := by omega
    subst heq1
    by_cases hlt2 : a2 < b2
    · exfalso
      have hlhs : 2 ^ a1 + 2 ^ a1 = 2 ^ (a1 + 1) := by rw [Nat.pow_succ]; omega
      rw [hlhs] at hsum
      have hdiff : b2 = a2 + (b2 - a2) := by omega
      have hrhs : 2 ^ a2 + 2 ^ b2 = 2 ^ a2 * (1 + 2 ^ (b2 - a2)) := by
        conv => lhs; rw [hdiff, Nat.pow_add]
        rw [Nat.mul_add, Nat.mul_one]
      rw [hrhs] at hsum
      have hv := congrArg (valP 2) hsum
      have hodd : ¬ 2 ∣ (1 + 2 ^ (b2 - a2)) := by
        have hm' : b2 - a2 = (b2 - a2 - 1) + 1 := by omega
        rw [hm', Nat.pow_succ]; omega
      rw [valP_of_pow_mul_not_dvd (by omega) hodd, valP_pow (by omega)] at hv
      have hlt_b : 1 < 1 + 2 ^ (b2 - a2) := by
        have hm' : b2 - a2 = (b2 - a2 - 1) + 1 := by omega
        have : 2 ≤ 2 ^ (b2 - a2) := by rw [hm', Nat.pow_succ]; have := Nat.pow_pos (a := 2) (n := b2 - a2 - 1) (by omega); omega
        omega
      rw [← hv] at hsum
      have hpos := Nat.pow_pos (a := 2) (n := a1 + 1) (by omega)
      have hgt : 2 ^ (a1 + 1) * 1 < 2 ^ (a1 + 1) * (1 + 2 ^ (b2 - a2)) :=
        Nat.mul_lt_mul_of_pos_left hlt_b hpos
      rw [← hv, Nat.mul_one, ← hsum] at hgt
      exact Nat.lt_irrefl _ hgt
    · have heq2 : a2 = b2 := by omega
      subst heq2
      have hpow : 2 ^ a1 = 2 ^ a2 := by omega
      have ha : a1 = a2 := two_pow_inj hpow
      exact ⟨ha, ha⟩

/-- `(O4c)` **Exact Collision Characterisation** on unordered dyadic index pairs:
    `φ_u(2^i1) φ_u(2^j1) = φ_u(2^i2) φ_u(2^j2) ↔ (i1 = i2 ∧ j1 = j2) ∨ (i1 + j1 = 3k ∧ i2 + j2 = 3k)`. -/
theorem obs4_mobius_collision_iff {k i1 j1 i2 j2 : Nat} (hk : 1 ≤ k)
    (h1 : k ≤ i1 ∧ i1 ≤ j1 ∧ j1 ≤ 2 * k) (h2 : k ≤ i2 ∧ i2 ≤ j2 ∧ j2 ≤ 2 * k) :
    Q.mul (mobiusQ (2 ^ (3 * k)) (2 ^ i1)) (mobiusQ (2 ^ (3 * k)) (2 ^ j1)) =
    Q.mul (mobiusQ (2 ^ (3 * k)) (2 ^ i2)) (mobiusQ (2 ^ (3 * k)) (2 ^ j2)) ↔
    (i1 = i2 ∧ j1 = j2) ∨ (i1 + j1 = 3 * k ∧ i2 + j2 = 3 * k) := by
  let u := 2 ^ (3 * k)
  constructor
  · intro heq
    -- Step 1: 2-adic valuation of cross-multiplied equation forces `i1 + j1 = i2 + j2`
    have hcross := (Q.mk_eq_iff _ _).1 heq
    dsimp [mobiusQ] at hcross
    have hnat : ((2 ^ i1 + u) * (2 ^ j1 + u)) * ((2 ^ i2 + 1) * (2 ^ j2 + 1)) =
                ((2 ^ i2 + u) * (2 ^ j2 + u)) * ((2 ^ i1 + 1) * (2 ^ j1 + 1)) := by
      have hL : (((2 ^ i1 + u) * (2 ^ j1 + u) * ((2 ^ i2 + 1) * (2 ^ j2 + 1)) : Nat) : Int) =
                (((2 : Int) ^ i1 + (2 : Int) ^ (3 * k)) * ((2 : Int) ^ j1 + (2 : Int) ^ (3 * k)) *
                 (((2 : Int) ^ i2 + 1) * ((2 : Int) ^ j2 + 1))) := by
        simp only [u, Int.natCast_mul, Int.natCast_add, Int.natCast_pow]; rfl
      have hR : (((2 ^ i2 + u) * (2 ^ j2 + u) * ((2 ^ i1 + 1) * (2 ^ j1 + 1)) : Nat) : Int) =
                (((2 : Int) ^ i2 + (2 : Int) ^ (3 * k)) * ((2 : Int) ^ j2 + (2 : Int) ^ (3 * k)) *
                 (((2 : Int) ^ i1 + 1) * ((2 : Int) ^ j1 + 1))) := by
        simp only [u, Int.natCast_mul, Int.natCast_add, Int.natCast_pow]; rfl
      rw [← hL, ← hR] at hcross
      exact Int.ofNat.inj hcross
    have hfl1 := obs4_padic2_flattening hk h1.1 (by omega) (by omega) h1.2.2
    have hfl2 := obs4_padic2_flattening hk h2.1 (by omega) (by omega) h2.2.2
    have hposA : 0 < (2 ^ i1 + u) * (2 ^ j1 + u) :=
      Nat.mul_pos (Nat.add_pos_left (Nat.pow_pos (by omega)) _) (Nat.add_pos_left (Nat.pow_pos (by omega)) _)
    have hposB : 0 < (2 ^ i2 + 1) * (2 ^ j2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have hposC : 0 < (2 ^ i2 + u) * (2 ^ j2 + u) :=
      Nat.mul_pos (Nat.add_pos_left (Nat.pow_pos (by omega)) _) (Nat.add_pos_left (Nat.pow_pos (by omega)) _)
    have hposD : 0 < (2 ^ i1 + 1) * (2 ^ j1 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have hv := congrArg (valP 2) hnat
    rw [valP_mul isPrime_2 hposA hposB, valP_mul isPrime_2 hposC hposD,
        hfl1.1, hfl2.2.1, hfl2.1, hfl1.2.1] at hv
    have hsum_ij : i1 + j1 = i2 + j2 := by omega
    by_cases h3k : i1 + j1 = 3 * k
    · exact Or.inr ⟨h3k, by omega⟩
    · -- Step 2: Off the involution fibre `ab ≠ u`, Möbius product identity forces `2^i1 + 2^j1 = 2^i2 + 2^j2`
      left
      rw [obs4_mobius_product_identity u (2 ^ i1) (2 ^ j1),
          obs4_mobius_product_identity u (2 ^ i2) (2 ^ j2)] at heq
      have hprod_eq : (2 ^ i1 : Nat) * (2 ^ j1 : Nat) = (2 ^ i2 : Nat) * (2 ^ j2 : Nat) := by
        rw [← Nat.pow_add, ← Nat.pow_add, hsum_ij]
      have hsub_eq : Q.mk (((u : Int) - 1) * ((u : Int) - ((2 ^ i1 : Nat) : Int) * ((2 ^ j1 : Nat) : Int)))
                          (((2 ^ i1 : Nat) : Int) * ((2 ^ j1 : Nat) : Int) + 1 + ((2 ^ i1 : Nat) : Int) + ((2 ^ j1 : Nat) : Int))
                          (mobius_den_pos (2 ^ i1) (2 ^ j1)) =
                     Q.mk (((u : Int) - 1) * ((u : Int) - ((2 ^ i2 : Nat) : Int) * ((2 ^ j2 : Nat) : Int)))
                          (((2 ^ i2 : Nat) : Int) * ((2 ^ j2 : Nat) : Int) + 1 + ((2 ^ i2 : Nat) : Int) + ((2 ^ j2 : Nat) : Int))
                          (mobius_den_pos (2 ^ i2) (2 ^ j2)) := by
        have h1 := congrArg (Q.add (Q.neg (Q.ofInt (u : Int)))) heq
        rw [← Q.add_assoc, ← Q.add_assoc, Q.add_left_neg, Q.zero_add, Q.zero_add] at h1
        exact h1
      have hcr := (Q.mk_eq_iff _ _).1 hsub_eq
      dsimp only at hcr
      have hPcast : ((2 ^ i1 : Nat) : Int) * ((2 ^ j1 : Nat) : Int) =
                    ((2 ^ i2 : Nat) : Int) * ((2 ^ j2 : Nat) : Int) := by
        rw [← Int.natCast_mul, ← Int.natCast_mul, hprod_eq]
      rw [hPcast] at hcr
      have hnum_ne : ((u : Int) - 1) * ((u : Int) - ((2 ^ i2 : Nat) : Int) * ((2 ^ j2 : Nat) : Int)) ≠ 0 := by
        have hu8 : 8 ≤ u := by
          have h3 : 3 ≤ 3 * k := by omega
          have : 2 ^ 3 ≤ 2 ^ (3 * k) := Nat.pow_le_pow_right (by omega) h3
          simpa [u] using this
        have hP_ne_u : 2 ^ (i2 + j2) ≠ 2 ^ (3 * k) := fun hpow =>
          h3k (hsum_ij.trans (two_pow_inj hpow))
        have hP_eq : ((2 ^ i2 : Nat) : Int) * ((2 ^ j2 : Nat) : Int) = ((2 ^ (i2 + j2) : Nat) : Int) := by
          rw [← Int.natCast_mul, ← Nat.pow_add]
        rw [hP_eq]
        exact Int.mul_ne_zero (by omega) (fun hz => hP_ne_u (Int.ofNat.inj (Int.sub_eq_zero.1 hz).symm))
      have hden_eq : (((2 ^ i2 : Nat) : Int) * ((2 ^ j2 : Nat) : Int) + 1 + ((2 ^ i2 : Nat) : Int) + ((2 ^ j2 : Nat) : Int)) =
                     (((2 ^ i2 : Nat) : Int) * ((2 ^ j2 : Nat) : Int) + 1 + ((2 ^ i1 : Nat) : Int) + ((2 ^ j1 : Nat) : Int)) :=
        Int.eq_of_mul_eq_mul_left hnum_ne hcr
      have hsum_pow : 2 ^ i1 + 2 ^ j1 = 2 ^ i2 + 2 ^ j2 := by
        have hi : ((2 ^ i1 + 2 ^ j1 : Nat) : Int) = ((2 ^ i2 + 2 ^ j2 : Nat) : Int) := by
          rw [Int.natCast_add, Int.natCast_add]; omega
        exact Int.ofNat.inj hi
      exact two_pow_sum_eq_iff h1.2.1 h2.2.1 hsum_pow
  · intro h
    rcases h with ⟨rfl, rfl⟩ | ⟨h31, h32⟩
    · rfl
    · rw [obs4_mobius_product_identity u (2 ^ i1) (2 ^ j1),
          obs4_mobius_product_identity u (2 ^ i2) (2 ^ j2)]
      have hP1 : ((2 ^ i1 : Nat) : Int) * ((2 ^ j1 : Nat) : Int) = (u : Int) := by
        rw [← Int.natCast_mul, ← Nat.pow_add, h31]
      have hP2 : ((2 ^ i2 : Nat) : Int) * ((2 ^ j2 : Nat) : Int) = (u : Int) := by
        rw [← Int.natCast_mul, ← Nat.pow_add, h32]
      have hz1 : Q.mk (((u : Int) - 1) * ((u : Int) - ((2 ^ i1 : Nat) : Int) * ((2 ^ j1 : Nat) : Int)))
                      (((2 ^ i1 : Nat) : Int) * ((2 ^ j1 : Nat) : Int) + 1 + ((2 ^ i1 : Nat) : Int) + ((2 ^ j1 : Nat) : Int))
                      (mobius_den_pos (2 ^ i1) (2 ^ j1)) =
                 Q.ofInt 0 := by
        apply (Q.mk_eq_iff _ _).2; dsimp only [Q.ofInt]; rw [hP1, Int.sub_self, Int.mul_zero]; omega
      have hz2 : Q.mk (((u : Int) - 1) * ((u : Int) - ((2 ^ i2 : Nat) : Int) * ((2 ^ j2 : Nat) : Int)))
                      (((2 ^ i2 : Nat) : Int) * ((2 ^ j2 : Nat) : Int) + 1 + ((2 ^ i2 : Nat) : Int) + ((2 ^ j2 : Nat) : Int))
                      (mobius_den_pos (2 ^ i2) (2 ^ j2)) =
                 Q.ofInt 0 := by
        apply (Q.mk_eq_iff _ _).2; dsimp only [Q.ofInt]; rw [hP2, Int.sub_self, Int.mul_zero]; omega
      rw [hz1, hz2]

/-- Canonical unordered-pair domain for `φ_u(A_k) · φ_u(A_k)`:
    all `(i, j)` with `k ≤ i ≤ j ≤ 2k` and `i + j ≠ 3k`, plus the single involution representative `(k, 2k)`. -/
def mobiusRow (k i : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | len + 1 =>
      let j := i + len
      let rest := mobiusRow k i len
      if i + j = 3 * k then rest else (i, j) :: rest

def mobiusRows (k : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | r + 1 => mobiusRow k (k + r) (k + 1 - r) ++ mobiusRows k r

def mobiusCanonDom (k : Nat) : List (Nat × Nat) :=
  (k, 2 * k) :: mobiusRows k (k + 1)

private theorem mem_mobiusRow_iff (k i len : Nat) (p : Nat × Nat) :
    p ∈ mobiusRow k i len ↔ p.1 = i ∧ i ≤ p.2 ∧ p.2 < i + len ∧ p.1 + p.2 ≠ 3 * k := by
  induction len with
  | zero => simp [mobiusRow]; omega
  | succ len ih =>
    dsimp [mobiusRow]
    by_cases h3 : i + (i + len) = 3 * k
    · simp only [h3, ↓reduceIte, ih]
      constructor
      · intro ⟨h1, h2, hlt, hne⟩; exact ⟨h1, h2, by omega, hne⟩
      · intro ⟨h1, h2, hlt, hne⟩
        have hlt' : p.2 < i + len := by
          by_cases heq : p.2 = i + len
          · rw [h1, heq] at hne; exact False.elim (hne h3)
          · omega
        exact ⟨h1, h2, hlt', hne⟩
    · simp only [h3, ↓reduceIte, List.mem_cons, ih]
      constructor
      · intro h
        cases h with
        | inl heq => subst heq; exact ⟨rfl, by omega, by omega, h3⟩
        | inr hm => exact ⟨hm.1, hm.2.1, by omega, hm.2.2.2⟩
      · intro ⟨h1, h2, hlt, hne⟩
        by_cases heq : p.2 = i + len
        · left; cases p; dsimp at h1 heq; subst h1; subst heq; rfl
        · right; exact ⟨h1, h2, by omega, hne⟩

private theorem pairwise_mobiusRow (k i len : Nat) :
    List.Pairwise (· ≠ ·) (mobiusRow k i len) := by
  induction len with
  | zero => exact List.Pairwise.nil
  | succ len ih =>
    dsimp [mobiusRow]
    split
    · exact ih
    · apply List.Pairwise.cons _ ih
      intro q hq heq
      rw [mem_mobiusRow_iff] at hq
      subst heq; dsimp at hq; omega

private theorem len_mobiusRow (k i len : Nat) :
    (mobiusRow k i len).length =
      len - (if i + i ≤ 3 * k ∧ 3 * k < i + i + len then 1 else 0) := by
  induction len with
  | zero => simp [mobiusRow]
  | succ len ih =>
    dsimp [mobiusRow]
    by_cases h3 : i + (i + len) = 3 * k
    · simp only [h3, ↓reduceIte]
      rw [ih]
      split <;> split <;> omega
    · simp only [h3, ↓reduceIte, List.length_cons, ih]
      split <;> split <;> omega

private theorem mem_mobiusRows_iff (k r : Nat) (hr : r ≤ k + 1) (p : Nat × Nat) :
    p ∈ mobiusRows k r ↔ k ≤ p.1 ∧ p.1 < k + r ∧ p.1 ≤ p.2 ∧ p.2 ≤ 2 * k ∧ p.1 + p.2 ≠ 3 * k := by
  induction r with
  | zero => simp [mobiusRows]; omega
  | succ r ih =>
    simp only [mobiusRows, List.mem_append, mem_mobiusRow_iff, ih (by omega)]
    constructor
    · intro h
      cases h with
      | inl h1 => exact ⟨by omega, by omega, by omega, by omega, h1.2.2.2⟩
      | inr h2 => exact ⟨h2.1, by omega, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2⟩
    · intro ⟨h1, h2, h3, h4, h5⟩
      by_cases heq : p.1 = k + r
      · left; exact ⟨heq, by omega, by omega, h5⟩
      · right; exact ⟨h1, by omega, h3, h4, h5⟩

private theorem pairwise_append {α : Type} {R : α → α → Prop} {l1 l2 : List α}
    (h1 : List.Pairwise R l1) (h2 : List.Pairwise R l2)
    (h12 : ∀ a ∈ l1, ∀ b ∈ l2, R a b) : List.Pairwise R (l1 ++ l2) := by
  induction h1 with
  | nil => exact h2
  | cons ha _ ih =>
    apply List.Pairwise.cons _ (ih (fun a' ha' => h12 a' (List.Mem.tail _ ha')))
    intro b hb
    rcases List.mem_append.1 hb with hb1 | hb2
    · exact ha b hb1
    · exact h12 _ (List.Mem.head _) b hb2

private theorem pairwise_mobiusRows (k r : Nat) (hr : r ≤ k + 1) :
    List.Pairwise (· ≠ ·) (mobiusRows k r) := by
  induction r with
  | zero => exact List.Pairwise.nil
  | succ r ih =>
    dsimp [mobiusRows]
    apply pairwise_append (pairwise_mobiusRow k (k + r) (k + 1 - r)) (ih (by omega))
    intro a ha b hb heq
    rw [mem_mobiusRow_iff] at ha
    rw [mem_mobiusRows_iff k r (by omega)] at hb
    subst heq; omega

private theorem len_mobiusRows (k r : Nat) (hr : r ≤ k + 1) :
    (mobiusRows k r).length =
      r * (k + 1) - r * (r - 1) / 2 - min r (k / 2 + 1) := by
  induction r with
  | zero => simp [mobiusRows]
  | succ r ih =>
    simp only [mobiusRows, List.length_append, len_mobiusRow, ih (by omega)]
    -- Check whether `(k + r) + (k + r) ≤ 3*k < (k + r) + (k + r) + (k + 1 - r)`, i.e. `2*r ≤ k` (`r ≤ k / 2`)
    have hcond : ((k + r) + (k + r) ≤ 3 * k ∧ 3 * k < (k + r) + (k + r) + (k + 1 - r)) ↔ r ≤ k / 2 := by
      omega
    have htri : (r + 1) * r / 2 = r * (r - 1) / 2 + r := by
      cases r with
      | zero => rfl
      | succ r' =>
        have h1 : (r' + 1 + 1) * (r' + 1) = (r' + 1) * r' + 2 * (r' + 1) := by
          rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_comm (r' + 1) r']; omega
        rw [h1, Nat.add_mul_div_left _ _ (by omega)]; simp
    have htri_le : r * (r - 1) / 2 ≤ r * (k + 1) := by
      have h1 : r * (r - 1) ≤ r * (k + 1) := Nat.mul_le_mul_left r (by omega)
      have h2 : r * (r - 1) / 2 ≤ r * (r - 1) := Nat.div_le_self ..
      omega
    have htri_le2 : (r + 1) * r / 2 ≤ (r + 1) * (k + 1) := by
      have h1 : (r + 1) * r ≤ (r + 1) * (k + 1) := Nat.mul_le_mul_left (r + 1) (by omega)
      have h2 : (r + 1) * r / 2 ≤ (r + 1) * r := Nat.div_le_self ..
      omega
    have hmin_le : min r (k / 2 + 1) ≤ r * (k + 1) - r * (r - 1) / 2 := by
      have : r ≤ r * (k + 1) - r * (r - 1) / 2 := by
        cases r with
        | zero => omega
        | succ r' =>
          have h1 : (r' + 1) * r' / 2 ≤ (r' + 1) * k := by
            have : (r' + 1) * r' ≤ (r' + 1) * k := Nat.mul_le_mul_left (r' + 1) (by omega)
            have := Nat.div_le_self ((r' + 1) * r') 2
            omega
          have h2 : (r' + 1) * (k + 1) = (r' + 1) * k + (r' + 1) := by rw [Nat.mul_add, Nat.mul_one]
          simp only [Nat.add_sub_cancel] at *; omega
      omega
    by_cases hle : r ≤ k / 2
    · split
      · have hm1 : min r (k / 2 + 1) = r := by omega
        have hm2 : min (r + 1) (k / 2 + 1) = r + 1 := by omega
        rw [hm1, hm2, Nat.add_sub_cancel, htri, Nat.add_mul, Nat.one_mul]
        omega
      · next hnc => exact False.elim (hnc (hcond.2 hle))
    · split
      · next hc => exact False.elim (hle (hcond.1 hc))
      · have hm1 : min r (k / 2 + 1) = k / 2 + 1 := by omega
        have hm2 : min (r + 1) (k / 2 + 1) = k / 2 + 1 := by omega
        rw [hm1, hm2, Nat.add_sub_cancel, htri, Nat.add_mul, Nat.one_mul]
        omega

/-- `(O4d)` **Exact All-`k ≥ 1` Quadratic Cardinality of `φ_u(A_k) · φ_u(A_k)`**:
    For EVERY `k ≥ 1`, we construct an explicit duplicate-free list `L : List Q` equal to the
    exact product set `{φ_u(2^i) * φ_u(2^j) : k ≤ i, j ≤ 2k}` (`u = 2^(3k)`), with exact length
    `L.length = (k + 2) * (k + 1) / 2 - k / 2`, proving quadratic expansion in ordered `Q`
    simultaneously with the linear `2k + 1` flattening under `v_2` (`obs4_padic2_flattening`). -/
theorem obs4_mobius_exact_quadratic_count {k : Nat} (hk : 1 ≤ k) :
    ∃ L : List Q,
      List.Pairwise (· ≠ ·) L ∧
      (∀ x : Q, x ∈ L ↔ ∃ i j : Nat, k ≤ i ∧ i ≤ 2 * k ∧ k ≤ j ∧ j ≤ 2 * k ∧
        x = Q.mul (mobiusQ (2 ^ (3 * k)) (2 ^ i)) (mobiusQ (2 ^ (3 * k)) (2 ^ j))) ∧
      L.length = (k + 2) * (k + 1) / 2 - k / 2 := by
  let f : Nat × Nat → Q := fun p => Q.mul (mobiusQ (2 ^ (3 * k)) (2 ^ p.1)) (mobiusQ (2 ^ (3 * k)) (2 ^ p.2))
  refine ⟨(mobiusCanonDom k).map f, ?_, ?_, ?_⟩
  · -- Pairwise distinct in `Q` via `obs4_mobius_collision_iff`
    have hdom_pw : List.Pairwise (· ≠ ·) (mobiusCanonDom k) := by
      dsimp [mobiusCanonDom]
      apply List.Pairwise.cons _ (pairwise_mobiusRows k (k + 1) (Nat.le_refl _))
      intro q hq heq
      rw [mem_mobiusRows_iff k (k + 1) (Nat.le_refl _)] at hq
      subst heq; dsimp at hq; omega
    have hdom_mem : ∀ p ∈ mobiusCanonDom k,
        (k ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 2 * k) ∧ (p.1 + p.2 = 3 * k → p = (k, 2 * k)) := by
      intro p hp
      simp only [mobiusCanonDom, List.mem_cons, mem_mobiusRows_iff k (k + 1) (Nat.le_refl _)] at hp
      cases hp with
      | inl heq => subst heq; exact ⟨⟨by omega, by omega, by omega⟩, fun _ => rfl⟩
      | inr hm => exact ⟨⟨hm.1, hm.2.2.1, hm.2.2.2.1⟩, fun h3 => False.elim (hm.2.2.2.2 h3)⟩
    have map_pw : ∀ (xs : List (Nat × Nat)),
        List.Pairwise (· ≠ ·) xs →
        (∀ p ∈ xs, (k ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 2 * k) ∧ (p.1 + p.2 = 3 * k → p = (k, 2 * k))) →
        List.Pairwise (· ≠ ·) (xs.map f) := by
      intro xs hpw hmem
      induction hpw with
      | nil => exact List.Pairwise.nil
      | @cons a as ha _ ih =>
        simp only [List.map_cons]
        apply List.Pairwise.cons _ (ih (fun p hp => hmem p (List.Mem.tail a hp)))
        intro y hy
        rcases List.mem_map.1 hy with ⟨b, hb, rfl⟩
        intro hfeq
        have hma := hmem a (List.Mem.head as)
        have hmb := hmem b (List.Mem.tail a hb)
        have hcoll := (obs4_mobius_collision_iff hk hma.1 hmb.1).1 hfeq
        cases hcoll with
        | inl heq =>
          have hab : a = b := by cases a; cases b; dsimp at heq; rw [heq.1, heq.2]
          exact ha b hb hab
        | inr h3 =>
          exact ha b hb ((hma.2 h3.1).trans (hmb.2 h3.2).symm)
    exact map_pw (mobiusCanonDom k) hdom_pw hdom_mem
  · -- Exact image equality
    intro x
    constructor
    · intro hx
      rcases List.mem_map.1 hx with ⟨p, hp, rfl⟩
      simp only [mobiusCanonDom, List.mem_cons, mem_mobiusRows_iff k (k + 1) (Nat.le_refl _)] at hp
      cases hp with
      | inl heq => subst heq; exact ⟨k, 2 * k, by omega, by omega, by omega, by omega, rfl⟩
      | inr hm => exact ⟨p.1, p.2, hm.1, by omega, by omega, hm.2.2.2.1, rfl⟩
    · intro ⟨i, j, hi1, hi2, hj1, hj2, hx⟩
      rw [List.mem_map]
      -- Order `(i, j)` to `(lo, hi)` using commutativity of `Q.mul`
      let lo := min i j
      let hi := max i j
      have hcomm : x = f (lo, hi) := by
        dsimp [f, lo, hi]
        by_cases hle : i ≤ j
        · have h1 : min i j = i := by omega
          have h2 : max i j = j := by omega
          rw [h1, h2]; exact hx
        · have h1 : min i j = j := by omega
          have h2 : max i j = i := by omega
          rw [h1, h2, Q.mul_comm]; exact hx
      by_cases h3 : lo + hi = 3 * k
      · refine ⟨(k, 2 * k), List.Mem.head _, ?_⟩
        rw [hcomm]
        exact ((obs4_mobius_collision_iff hk ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩).2
          (Or.inr ⟨by omega, h3⟩))
      · refine ⟨(lo, hi), ?_, hcomm.symm⟩
        simp only [mobiusCanonDom, List.mem_cons, mem_mobiusRows_iff k (k + 1) (Nat.le_refl _)]
        right; exact ⟨by omega, by omega, by omega, by omega, h3⟩
  · -- Exact length `(k + 2) * (k + 1) / 2 - k / 2`
    rw [List.length_map]
    dsimp [mobiusCanonDom]
    rw [len_mobiusRows k (k + 1) (Nat.le_refl _)]
    have hmin : min (k + 1) (k / 2 + 1) = k / 2 + 1 := by omega
    rw [hmin, Nat.add_sub_cancel]
    have hnum : (k + 1) * (k + 1) - (k + 1) * k / 2 = (k + 2) * (k + 1) / 2 := by
      have heven : 2 ∣ (k + 1) * k := by
        by_cases hk2 : k % 2 = 0
        · exact ⟨(k + 1) * (k / 2), by rw [← Nat.mul_assoc, Nat.mul_comm 2 (k + 1), Nat.mul_assoc]; congr 1; omega⟩
        · exact ⟨((k + 1) / 2) * k, by rw [← Nat.mul_assoc]; congr 1; omega⟩
      rcases heven with ⟨t, ht⟩
      have hdiv1 : (k + 1) * k / 2 = t := by
        rw [ht, Nat.mul_div_cancel_left t (by omega)]
      have hdiv2 : (k + 2) * (k + 1) / 2 = t + (k + 1) := by
        have h2 : (k + 2) * (k + 1) = 2 * (t + (k + 1)) := by
          have hstep : (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by
            rw [Nat.add_mul, Nat.mul_comm (k + 1) k, Nat.mul_add, Nat.mul_one]
          rw [hstep, ht, ← Nat.mul_add]
        rw [h2, Nat.mul_div_cancel_left _ (by omega)]
      rw [hdiv1, hdiv2]
      have hsq : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
      omega
    have hge : k / 2 + 1 ≤ (k + 1) * (k + 1) - (k + 1) * k / 2 := by
      rw [hnum]
      have : 2 * (k / 2 + 1) ≤ (k + 2) * (k + 1) := by
        have h1 : 2 ≤ k + 1 := by omega
        have h2 : 2 * (k / 2 + 1) ≤ (k + 2) * 2 := by omega
        have h3 : (k + 2) * 2 ≤ (k + 2) * (k + 1) := Nat.mul_le_mul_left (k + 2) h1
        omega
      omega
    omega

end UnivCurvRigidity
