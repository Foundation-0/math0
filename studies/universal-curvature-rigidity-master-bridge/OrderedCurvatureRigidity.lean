import Init
import RigiditySemiring

/-!
# Regime I: Coordinate-Free Ordered-Domain Curvature & Spectral Rigidity

Formalises the ordered-domain (Archimedean / quadratic-positivity) half of the
Universal Curvature–Rigidity Master Theorem over an arbitrary linearly ordered
commutative integral domain `OrderedDomain R` (zero division, zero coordinates
at the abstract layer):

1. `OrderedGramSpace`: division-free Cauchy–Schwarz (`gram_cauchy_schwarz`),
   radical = isotropic cone, anisotropic equality law, CAT(0) four-point defect,
   Schoenberg negative-type identity, and the two-regime box-and-energy centered
   Gram ceiling (`box_energy_centered_trace_master`).
2. `StarAlgebroid`: coordinate-free rectangular dyadic Schatten-`2^m` cycle lock
   (`dyadic_cycle_lock`), non-commutative faithful Gram square-root uniqueness
   (`abstract_gram_root`, `abstract_dyadic_root`), exact dyadic power and Gram-pair
   equality laws (`abstract_power_equality`, `abstract_pair_equality`), exact typed
   homomorphism to rectangular matrices (`matrixAlgebroid`), and the non-normal
   nilpotent 4-cycle equality negative control (`nilpotent_4cycle_equality_not_normal`).
3. `SelfAdjointShift`: pure-ring Hankel symmetry, distinct-eigenvalue orthogonality,
   and symmetric affine pencil identity (`affine_pencil_symm`), plus definite-layer
   kernel rigidity, recursive generation, and Stieltjes shift positivity.
4. `BinaryConeForm` & geometric/combinatorial specialisations: division-free
   `binary_cone_nonneg_iff` over any `OrderedDomain`, Floquet `SL₂` shear trace,
   Bézoutian circle test, escaping pair census, Cayley rotation band, warped-helicoid
   Fibonacci norm recovery, prime-phase Euler minimum, and Belyi multipuncture slack.
5. Regime-I sharp wall: `archimedean_isometry_forces_affine` (quadratic polarization
   forces every global shifted isometry on an ordered domain to be affine).
-/

namespace UnivCurvRigidity

/-! ## Section 1: `R`-modules and coordinate-free `OrderedGramSpace` -/

structure RModule {R : Type u} (C : CommRing R) (M : Type v) where
  zero : M
  add : M → M → M
  neg : M → M
  smul : R → M → M
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_left_neg : ∀ x, add (neg x) x = zero
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ r s x, smul (C.add r s) x = add (smul r x) (smul s x)
  mul_smul : ∀ r s x, smul (C.mul r s) x = smul r (smul s x)
  one_smul : ∀ x, smul C.one x = x

namespace RModule

variable {R : Type u} {M : Type v} {C : CommRing R} (Mod : RModule C M)

def sub (x y : M) : M := Mod.add x (Mod.neg y)

theorem add_zero (x : M) : Mod.add x Mod.zero = x := by
  rw [Mod.add_comm, Mod.zero_add]

theorem add_right_neg (x : M) : Mod.add x (Mod.neg x) = Mod.zero := by
  rw [Mod.add_comm, Mod.add_left_neg]

theorem add_left_cancel {x y z : M} (h : Mod.add z x = Mod.add z y) : x = y := by
  have h1 := congrArg (Mod.add (Mod.neg z)) h
  rw [← Mod.add_assoc, ← Mod.add_assoc, Mod.add_left_neg, Mod.zero_add, Mod.zero_add] at h1
  exact h1

theorem zero_smul (x : M) : Mod.smul C.zero x = Mod.zero := by
  have h : Mod.add (Mod.smul C.zero x) (Mod.smul C.zero x) = Mod.add (Mod.smul C.zero x) Mod.zero := by
    rw [← Mod.add_smul, C.zero_add, Mod.add_zero]
  exact Mod.add_left_cancel h

theorem smul_zero (r : R) : Mod.smul r Mod.zero = Mod.zero := by
  have h : Mod.add (Mod.smul r Mod.zero) (Mod.smul r Mod.zero) = Mod.add (Mod.smul r Mod.zero) Mod.zero := by
    rw [← Mod.smul_add, Mod.zero_add, Mod.add_zero]
  exact Mod.add_left_cancel h

theorem neg_eq_of_add_eq_zero {x y : M} (h : Mod.add x y = Mod.zero) : y = Mod.neg x := by
  have h1 : Mod.add x y = Mod.add x (Mod.neg x) := by rw [h, Mod.add_right_neg]
  exact Mod.add_left_cancel h1

theorem neg_smul (r : R) (x : M) : Mod.smul (C.neg r) x = Mod.neg (Mod.smul r x) := by
  apply Mod.neg_eq_of_add_eq_zero
  rw [← Mod.add_smul, C.add_right_neg, Mod.zero_smul]

theorem smul_neg (r : R) (x : M) : Mod.smul r (Mod.neg x) = Mod.neg (Mod.smul r x) := by
  apply Mod.neg_eq_of_add_eq_zero
  rw [← Mod.smul_add, Mod.add_right_neg, Mod.smul_zero]

theorem neg_one_smul (x : M) : Mod.smul (C.neg C.one) x = Mod.neg x := by
  rw [Mod.neg_smul, Mod.one_smul]

theorem sub_eq_zero_iff (x y : M) : Mod.sub x y = Mod.zero ↔ x = y := by
  constructor
  · intro h
    have h1 := congrArg (fun z => Mod.add z y) h
    unfold sub at h1
    rw [Mod.add_assoc, Mod.add_left_neg, Mod.add_zero, Mod.zero_add] at h1
    exact h1
  · intro h; rw [h]; exact Mod.add_right_neg y

def msum (Mod : RModule C M) : (n : Nat) → (Nat → M) → M
  | 0, _ => Mod.zero
  | n + 1, f => Mod.add (msum Mod n f) (f n)

end RModule

structure SymBilinear {R : Type u} {M : Type v} (C : CommRing R) (Mod : RModule C M) where
  B : M → M → R
  symm : ∀ x y, B x y = B y x
  add_left : ∀ x y z, B (Mod.add x y) z = C.add (B x z) (B y z)
  smul_left : ∀ r x y, B (Mod.smul r x) y = C.mul r (B x y)

namespace SymBilinear

variable {R : Type u} {M : Type v} {C : CommRing R} {Mod : RModule C M} (SB : SymBilinear C Mod)

theorem add_right (x y z : M) : SB.B x (Mod.add y z) = C.add (SB.B x y) (SB.B x z) := by
  rw [SB.symm, SB.add_left, SB.symm y x, SB.symm z x]

theorem smul_right (r : R) (x y : M) : SB.B x (Mod.smul r y) = C.mul r (SB.B x y) := by
  rw [SB.symm, SB.smul_left, SB.symm]

theorem zero_left (y : M) : SB.B Mod.zero y = C.zero := by
  rw [← Mod.zero_smul y, SB.smul_left, C.zero_mul]

theorem zero_right (x : M) : SB.B x Mod.zero = C.zero := by
  rw [SB.symm, SB.zero_left]

theorem neg_left (x y : M) : SB.B (Mod.neg x) y = C.neg (SB.B x y) := by
  rw [← Mod.neg_one_smul x, SB.smul_left, C.neg_mul, C.one_mul]

theorem neg_right (x y : M) : SB.B x (Mod.neg y) = C.neg (SB.B x y) := by
  rw [SB.symm, SB.neg_left, SB.symm]

theorem sub_left (x y z : M) : SB.B (Mod.sub x y) z = C.sub (SB.B x z) (SB.B y z) := by
  unfold RModule.sub CommRing.sub
  rw [SB.add_left, SB.neg_left]

theorem sub_right (x y z : M) : SB.B x (Mod.sub y z) = C.sub (SB.B x y) (SB.B x z) := by
  unfold RModule.sub CommRing.sub
  rw [SB.add_right, SB.neg_right]

def Q (x : M) : R := SB.B x x

theorem Q_add (x y : M) :
    SB.Q (Mod.add x y) = C.add (C.add (SB.Q x) (C.add (SB.B x y) (SB.B x y))) (SB.Q y) := by
  unfold Q
  rw [SB.add_left, SB.add_right, SB.add_right, SB.symm y x, ← C.add_assoc, ← C.add_assoc]

theorem Q_sub (x y : M) :
    SB.Q (Mod.sub x y) = C.add (C.sub (SB.Q x) (C.add (SB.B x y) (SB.B x y))) (SB.Q y) := by
  unfold Q RModule.sub CommRing.sub
  rw [SB.add_left, SB.add_right, SB.add_right, SB.neg_left, SB.neg_right, SB.neg_left,
      SB.neg_right, C.neg_neg, SB.symm y x, C.neg_add, ← C.add_assoc, ← C.add_assoc]

theorem Q_linear_comb (r s : R) (x y : M) :
    SB.Q (Mod.add (Mod.smul r x) (Mod.smul s y)) =
      C.add (C.add (C.mul (C.mul r r) (SB.Q x))
                   (C.mul (C.add C.one C.one) (C.mul (C.mul r s) (SB.B x y))))
            (C.mul (C.mul s s) (SB.Q y)) := by
  unfold Q
  rw [SB.add_left, SB.add_right, SB.add_right]
  rw [SB.smul_left, SB.smul_right, SB.smul_left, SB.smul_right,
      SB.smul_left, SB.smul_right, SB.smul_left, SB.smul_right]
  rw [SB.symm y x]
  have h1 : C.mul r (C.mul r (SB.B x x)) = C.mul (C.mul r r) (SB.B x x) := (C.mul_assoc ..).symm
  have h2 : C.mul s (C.mul s (SB.B y y)) = C.mul (C.mul s s) (SB.B y y) := (C.mul_assoc ..).symm
  have h3 : C.mul r (C.mul s (SB.B x y)) = C.mul (C.mul r s) (SB.B x y) := (C.mul_assoc ..).symm
  have h4 : C.mul s (C.mul r (SB.B x y)) = C.mul (C.mul r s) (SB.B x y) := by
    rw [← C.mul_assoc, C.mul_comm s r]
  have htwo : C.add (C.mul (C.mul r s) (SB.B x y)) (C.mul (C.mul r s) (SB.B x y)) =
              C.mul (C.add C.one C.one) (C.mul (C.mul r s) (SB.B x y)) := by
    rw [C.right_distrib, C.one_mul]
  rw [h1, h2, h3, h4, ← C.add_assoc, C.add_assoc (C.mul (C.mul r r) (SB.B x x)), htwo]

theorem B_msum_left (n : Nat) (f : Nat → M) (y : M) :
    SB.B (Mod.msum n f) y = C.finSum n (fun k => SB.B (f k) y) := by
  induction n with
  | zero => exact SB.zero_left y
  | succ n ih =>
    simp only [RModule.msum, CommRing.finSum]
    rw [SB.add_left, ih]

theorem B_msum_right (x : M) (n : Nat) (f : Nat → M) :
    SB.B x (Mod.msum n f) = C.finSum n (fun k => SB.B x (f k)) := by
  rw [SB.symm, SB.B_msum_left]
  exact C.finSum_congr (fun k _ => SB.symm (f k) x)

/-! ### Pure-ring CAT(0) four-point defect and Schoenberg negative-type identities -/

theorem cat0_four_point_identity (a b c d : M) :
    C.sub
      (C.add (C.add (SB.Q (Mod.sub a b)) (SB.Q (Mod.sub b c)))
             (C.add (SB.Q (Mod.sub c d)) (SB.Q (Mod.sub d a))))
      (C.add (SB.Q (Mod.sub a c)) (SB.Q (Mod.sub b d)))
    = SB.Q (Mod.add (Mod.sub a b) (Mod.sub c d)) := by
  -- Set u = a - b, v = b - c, w = c - d. Then d - a = -(u+v+w), a - c = u+v, b - d = v+w.
  let u := Mod.sub a b
  let v := Mod.sub b c
  let w := Mod.sub c d
  have hac : Mod.sub a c = Mod.add u v := by
    unfold u v RModule.sub
    rw [Mod.add_assoc a (Mod.neg b), ← Mod.add_assoc (Mod.neg b) b, Mod.add_left_neg, Mod.zero_add]
  have hbd : Mod.sub b d = Mod.add v w := by
    unfold v w RModule.sub
    rw [Mod.add_assoc b (Mod.neg c), ← Mod.add_assoc (Mod.neg c) c, Mod.add_left_neg, Mod.zero_add]
  have hda : Mod.sub d a = Mod.neg (Mod.add (Mod.add u v) w) := by
    apply Mod.neg_eq_of_add_eq_zero
    have had : Mod.add (Mod.add u v) w = Mod.sub a d := by
      rw [← hac]
      unfold w RModule.sub
      rw [Mod.add_assoc a (Mod.neg c), ← Mod.add_assoc (Mod.neg c) c, Mod.add_left_neg, Mod.zero_add]
    rw [had]
    unfold RModule.sub
    rw [Mod.add_assoc a (Mod.neg d), ← Mod.add_assoc (Mod.neg d) d, Mod.add_left_neg, Mod.zero_add, Mod.add_right_neg]
  change C.sub
    (C.add (C.add (SB.Q u) (SB.Q v)) (C.add (SB.Q w) (SB.Q (Mod.sub d a))))
    (C.add (SB.Q (Mod.sub a c)) (SB.Q (Mod.sub b d)))
    = SB.Q (Mod.add u w)
  rw [hac, hbd, hda]
  have hQneg : ∀ z, SB.Q (Mod.neg z) = SB.Q z := fun z => by
    unfold Q; rw [SB.neg_left, SB.neg_right, C.neg_neg]
  rw [hQneg]
  -- Expand both sides in terms of Qu, Qv, Qw, Buv, Bvw, Buw
  have hQ3 : SB.Q (Mod.add (Mod.add u v) w) =
      C.add (C.add (C.add (SB.Q u) (SB.Q v)) (SB.Q w))
            (C.add (C.add (C.add (SB.B u v) (SB.B u v)) (C.add (SB.B u w) (SB.B u w)))
                   (C.add (SB.B v w) (SB.B v w))) := by
    rw [SB.Q_add, SB.Q_add, SB.add_left]
    -- Rearrange purely by add_assoc/add_comm
    let qu := SB.Q u; let qv := SB.Q v; let qw := SB.Q w
    let buv := SB.B u v; let buw := SB.B u w; let bvw := SB.B v w
    change C.add (C.add (C.add (C.add qu (C.add buv buv)) qv)
                        (C.add (C.add buw bvw) (C.add buw bvw))) qw
         = C.add (C.add (C.add qu qv) qw)
                 (C.add (C.add (C.add buv buv) (C.add buw buw)) (C.add bvw bvw))
    have e1 : C.add (C.add buw bvw) (C.add buw bvw) = C.add (C.add buw buw) (C.add bvw bvw) := by
      rw [C.add_assoc, ← C.add_assoc bvw buw bvw, C.add_comm bvw buw, C.add_assoc buw bvw bvw, ← C.add_assoc]
    rw [e1]
    have e2 : C.add (C.add qu (C.add buv buv)) qv = C.add (C.add qu qv) (C.add buv buv) := by
      rw [C.add_assoc, C.add_comm (C.add buv buv) qv, ← C.add_assoc]
    rw [e2]
    let X := C.add qu qv
    let Y := C.add buv buv
    let Z := C.add (C.add buw buw) (C.add bvw bvw)
    change C.add (C.add (C.add X Y) Z) qw = C.add (C.add X qw) (C.add (C.add Y (C.add buw buw)) (C.add bvw bvw))
    have eZ : C.add Y Z = C.add (C.add Y (C.add buw buw)) (C.add bvw bvw) := (C.add_assoc ..).symm
    rw [← eZ, C.add_assoc X Y Z, C.add_assoc X (C.add Y Z) qw, C.add_comm (C.add Y Z) qw, ← C.add_assoc X qw]
  rw [hQ3, SB.Q_add u v, SB.Q_add v w, SB.Q_add u w]
  -- Now verify `LHS_pos - LHS_neg = RHS` by adding `LHS_neg` to both sides
  apply (C.sub_eq_zero_iff _ _).1
  -- Equivalently prove `A - B = C` via `A = B + C`
  -- Wait: rewrite using `sub_eq_of_eq_add` directly:
  have hsub_eq : ∀ p q r : R, p = C.add q r → C.sub p q = r := fun p q r hp => by
    unfold CommRing.sub
    rw [hp, C.add_comm q r, C.add_assoc, C.add_right_neg, C.add_zero]
  suffices hmain :
      C.add (C.add (SB.Q u) (SB.Q v))
            (C.add (SB.Q w)
              (C.add (C.add (C.add (SB.Q u) (SB.Q v)) (SB.Q w))
                     (C.add (C.add (C.add (SB.B u v) (SB.B u v)) (C.add (SB.B u w) (SB.B u w)))
                            (C.add (SB.B v w) (SB.B v w)))))
      = C.add (C.add (C.add (C.add (SB.Q u) (C.add (SB.B u v) (SB.B u v))) (SB.Q v))
                     (C.add (C.add (SB.Q v) (C.add (SB.B v w) (SB.B v w))) (SB.Q w)))
              (C.add (C.add (SB.Q u) (C.add (SB.B u w) (SB.B u w))) (SB.Q w)) by
    rw [hsub_eq _ _ _ hmain, C.sub_self]
  let qu := SB.Q u; let qv := SB.Q v; let qw := SB.Q w
  let buv := C.add (SB.B u v) (SB.B u v)
  let buw := C.add (SB.B u w) (SB.B u w)
  let bvw := C.add (SB.B v w) (SB.B v w)
  change C.add (C.add qu qv) (C.add qw (C.add (C.add (C.add qu qv) qw) (C.add (C.add buv buw) bvw)))
       = C.add (C.add (C.add (C.add qu buv) qv) (C.add (C.add qv bvw) qw)) (C.add (C.add qu buw) qw)
  have r1 : C.add (C.add qu buv) qv = C.add (C.add qu qv) buv := by
    rw [C.add_assoc, C.add_comm buv qv, ← C.add_assoc]
  have r2 : C.add (C.add qv bvw) qw = C.add (C.add qv qw) bvw := by
    rw [C.add_assoc, C.add_comm bvw qw, ← C.add_assoc]
  have r3 : C.add (C.add qu buw) qw = C.add (C.add qu qw) buw := by
    rw [C.add_assoc, C.add_comm buw qw, ← C.add_assoc]
  rw [r1, r2, r3]
  have pull : ∀ p1 q1 p2 q2 : R,
      C.add (C.add p1 q1) (C.add p2 q2) = C.add (C.add p1 p2) (C.add q1 q2) := fun p1 q1 p2 q2 => by
    rw [C.add_assoc p1 q1, ← C.add_assoc q1 p2 q2, C.add_comm q1 p2, C.add_assoc p2 q1 q2, ← C.add_assoc]
  rw [pull (C.add qu qv) buv (C.add qv qw) bvw,
      pull (C.add (C.add qu qv) (C.add qv qw)) (C.add buv bvw) (C.add qu qw) buw]
  have hL : C.add (C.add qu qv) (C.add qw (C.add (C.add (C.add qu qv) qw) (C.add (C.add buv buw) bvw)))
          = C.add (C.add (C.add qu qv) (C.add qw (C.add (C.add qu qv) qw))) (C.add (C.add buv buw) bvw) := by
    rw [← C.add_assoc qw, ← C.add_assoc (C.add qu qv)]
  rw [hL]
  congr 1
  · have lhs_q : C.add (C.add qu qv) (C.add qw (C.add (C.add qu qv) qw))
               = C.add (C.add (C.add qu qv) (C.add qu qv)) (C.add qw qw) := by
      rw [C.add_comm qw (C.add (C.add qu qv) qw), C.add_assoc (C.add qu qv) qw qw,
          ← C.add_assoc (C.add qu qv) (C.add qu qv)]
    have rhs_q : C.add (C.add (C.add qu qv) (C.add qv qw)) (C.add qu qw)
               = C.add (C.add (C.add qu qv) (C.add qu qv)) (C.add qw qw) := by
      rw [C.add_assoc (C.add qu qv) (C.add qv qw) (C.add qu qw),
          pull qv qw qu qw, C.add_comm qv qu, ← C.add_assoc]
    rw [lhs_q, rhs_q]
  · rw [C.add_assoc buv bvw buw, C.add_comm bvw buw, ← C.add_assoc buv buw bvw]

theorem schoenberg_zero_sum_identity (n : Nat) (w : Nat → R) (u : Nat → M)
    (hw : C.finSum n w = C.zero) :
    C.neg (C.finSum n (fun i => C.finSum n (fun j =>
      C.mul (C.mul (w i) (w j)) (SB.Q (Mod.sub (u i) (u j))))))
    = C.mul (C.add C.one C.one) (SB.Q (Mod.msum n (fun i => Mod.smul (w i) (u i)))) := by
  have hterm : ∀ i j,
      C.mul (C.mul (w i) (w j)) (SB.Q (Mod.sub (u i) (u j))) =
        C.add (C.add (C.mul (C.mul (w i) (SB.Q (u i))) (w j))
                     (C.mul (w i) (C.mul (w j) (SB.Q (u j)))))
              (C.neg (C.mul (C.add C.one C.one) (C.mul (w i) (C.mul (w j) (SB.B (u i) (u j)))))) := by
    intro i j
    rw [SB.Q_sub]
    unfold CommRing.sub
    rw [C.left_distrib, C.left_distrib, C.mul_neg]
    have t1 : C.mul (C.mul (w i) (w j)) (SB.Q (u i)) = C.mul (C.mul (w i) (SB.Q (u i))) (w j) := by
      rw [C.mul_assoc, C.mul_comm (w j) (SB.Q (u i)), ← C.mul_assoc]
    have t2 : C.mul (C.mul (w i) (w j)) (SB.Q (u j)) = C.mul (w i) (C.mul (w j) (SB.Q (u j))) :=
      C.mul_assoc ..
    have t3 : C.mul (C.mul (w i) (w j)) (C.add (SB.B (u i) (u j)) (SB.B (u i) (u j))) =
              C.mul (C.add C.one C.one) (C.mul (w i) (C.mul (w j) (SB.B (u i) (u j)))) := by
      rw [C.left_distrib, C.right_distrib, C.one_mul, C.mul_assoc]
    rw [t1, t2, t3, C.add_assoc, C.add_comm (C.neg _), ← C.add_assoc]
  have hfin_mul_left : ∀ (m : Nat) (c : R) (f : Nat → R),
      C.finSum m (fun j => C.mul c (f j)) = C.mul c (C.finSum m f) := fun m c f => by
    have h1 := C.finSum_mul_right m f c
    rw [C.mul_comm] at h1
    rw [h1]
    exact C.finSum_congr (fun k _ => C.mul_comm c (f k))
  have hfin_neg : ∀ (m : Nat) (f : Nat → R),
      C.finSum m (fun j => C.neg (f j)) = C.neg (C.finSum m f) := fun m f => by
    induction m with
    | zero => exact C.neg_zero.symm
    | succ k ih => simp only [CommRing.finSum]; rw [ih, C.neg_add]
  have hinner : ∀ i,
      C.finSum n (fun j => C.mul (C.mul (w i) (w j)) (SB.Q (Mod.sub (u i) (u j)))) =
        C.add (C.mul (w i) (C.finSum n (fun j => C.mul (w j) (SB.Q (u j)))))
              (C.neg (C.mul (C.add C.one C.one)
                (C.mul (w i) (C.finSum n (fun j => C.mul (w j) (SB.B (u i) (u j))))))) := by
    intro i
    calc C.finSum n (fun j => C.mul (C.mul (w i) (w j)) (SB.Q (Mod.sub (u i) (u j))))
        = C.finSum n (fun j =>
            C.add (C.add (C.mul (C.mul (w i) (SB.Q (u i))) (w j))
                         (C.mul (w i) (C.mul (w j) (SB.Q (u j)))))
                  (C.neg (C.mul (C.add C.one C.one) (C.mul (w i) (C.mul (w j) (SB.B (u i) (u j))))))) :=
          C.finSum_congr (fun j _ => hterm i j)
      _ = C.add (C.add (C.finSum n (fun j => C.mul (C.mul (w i) (SB.Q (u i))) (w j)))
                       (C.finSum n (fun j => C.mul (w i) (C.mul (w j) (SB.Q (u j))))))
                (C.finSum n (fun j => C.neg (C.mul (C.add C.one C.one) (C.mul (w i) (C.mul (w j) (SB.B (u i) (u j))))))) := by
          rw [C.finSum_add, C.finSum_add]
      _ = C.add (C.mul (w i) (C.finSum n (fun j => C.mul (w j) (SB.Q (u j)))))
                (C.neg (C.mul (C.add C.one C.one)
                  (C.mul (w i) (C.finSum n (fun j => C.mul (w j) (SB.B (u i) (u j))))))) := by
          rw [hfin_mul_left n, hw, C.mul_zero, C.zero_add, hfin_mul_left n, hfin_neg n,
              hfin_mul_left n, hfin_mul_left n]
  have houter :
      C.finSum n (fun i => C.finSum n (fun j =>
        C.mul (C.mul (w i) (w j)) (SB.Q (Mod.sub (u i) (u j))))) =
      C.neg (C.mul (C.add C.one C.one)
        (C.finSum n (fun i => C.mul (w i) (C.finSum n (fun j => C.mul (w j) (SB.B (u i) (u j))))))) := by
    calc C.finSum n (fun i => C.finSum n (fun j =>
            C.mul (C.mul (w i) (w j)) (SB.Q (Mod.sub (u i) (u j)))))
        = C.finSum n (fun i =>
            C.add (C.mul (w i) (C.finSum n (fun j => C.mul (w j) (SB.Q (u j)))))
                  (C.neg (C.mul (C.add C.one C.one)
                    (C.mul (w i) (C.finSum n (fun j => C.mul (w j) (SB.B (u i) (u j)))))))) :=
          C.finSum_congr (fun i _ => hinner i)
      _ = C.add (C.finSum n (fun i => C.mul (w i) (C.finSum n (fun j => C.mul (w j) (SB.Q (u j))))))
                (C.finSum n (fun i => C.neg (C.mul (C.add C.one C.one)
                    (C.mul (w i) (C.finSum n (fun j => C.mul (w j) (SB.B (u i) (u j)))))))) :=
          C.finSum_add ..
      _ = C.neg (C.mul (C.add C.one C.one)
            (C.finSum n (fun i => C.mul (w i) (C.finSum n (fun j => C.mul (w j) (SB.B (u i) (u j))))))) := by
          rw [← C.finSum_mul_right, hw, C.zero_mul, C.zero_add, hfin_neg n, hfin_mul_left n]
  rw [houter, C.neg_neg]
  congr 1
  unfold Q
  rw [SB.B_msum_left]
  apply C.finSum_congr
  intro i _
  rw [SB.smul_left, SB.B_msum_right]
  congr 1
  apply C.finSum_congr
  intro j _
  exact (SB.smul_right (w j) (u i) (u j)).symm

end SymBilinear

structure OrderedGramSpace {R : Type u} (O : OrderedDomain R) (M : Type v) where
  mod : RModule O.toCommRing M
  form : SymBilinear O.toCommRing mod
  psd : ∀ x, O.le O.zero (form.B x x)

namespace OrderedGramSpace

variable {R : Type u} {M : Type v} {O : OrderedDomain R} (G : OrderedGramSpace O M)

def Anisotropic : Prop := ∀ x, G.form.B x x = O.zero → x = G.mod.zero

/-! ### Division-free universal Cauchy–Schwarz over any `OrderedDomain` -/

theorem gram_cauchy_schwarz (u v : M) :
    O.le (O.mul (G.form.B u v) (G.form.B u v)) (O.mul (G.form.B u u) (G.form.B v v)) := by
  by_cases hu0 : G.form.B u u = O.zero
  · -- Division-free witness `w = -(B v v + 1) • u + (2 * B u v) • v`, giving `B w w = -4 * B u v ^ 2 ≥ 0`
    let r := O.neg (O.add (G.form.B v v) O.one)
    let s := O.mul (O.add O.one O.one) (G.form.B u v)
    let w := G.mod.add (G.mod.smul r u) (G.mod.smul s v)
    have hw_nonneg : O.le O.zero (G.form.Q w) := G.psd w
    rw [G.form.Q_linear_comb] at hw_nonneg
    have hQu : G.form.Q u = O.zero := hu0
    rw [hQu, O.toCommRing.mul_zero, O.zero_add] at hw_nonneg
    -- Compute `2 * (r * s) * B u v + s^2 * B v v = -4 * (B u v)^2`
    let b := G.form.B u v
    let qv := G.form.B v v
    let two := O.add O.one O.one
    let four := O.mul two two
    have hval : O.add (O.mul two (O.mul (O.mul r s) b)) (O.mul (O.mul s s) qv) =
                O.neg (O.mul four (O.mul b b)) := by
      change O.add (O.mul two (O.mul (O.mul (O.neg (O.add qv O.one)) (O.mul two b)) b))
                   (O.mul (O.mul (O.mul two b) (O.mul two b)) qv) =
             O.neg (O.mul (O.mul two two) (O.mul b b))
      have t1 : O.mul two (O.mul (O.mul (O.neg (O.add qv O.one)) (O.mul two b)) b) =
                O.neg (O.add (O.mul (O.mul (O.mul two two) (O.mul b b)) qv)
                             (O.mul (O.mul two two) (O.mul b b))) := by
        rw [O.toCommRing.neg_mul, O.toCommRing.neg_mul, O.toCommRing.mul_neg]
        congr 1
        have hre : O.mul two (O.mul (O.mul (O.add qv O.one) (O.mul two b)) b) =
                   O.mul (O.mul (O.mul two two) (O.mul b b)) (O.add qv O.one) := by
          calc O.mul two (O.mul (O.mul (O.add qv O.one) (O.mul two b)) b)
              = O.mul two (O.mul (O.add qv O.one) (O.mul (O.mul two b) b)) := by rw [O.mul_assoc]
            _ = O.mul (O.add qv O.one) (O.mul two (O.mul (O.mul two b) b)) := by
                rw [← O.mul_assoc, O.mul_comm two (O.add qv O.one), O.mul_assoc]
            _ = O.mul (O.mul two (O.mul (O.mul two b) b)) (O.add qv O.one) := O.mul_comm ..
            _ = O.mul (O.mul (O.mul two two) (O.mul b b)) (O.add qv O.one) := by
                congr 1
                rw [← O.mul_assoc two (O.mul two b) b, ← O.mul_assoc two two b, O.mul_assoc]
        rw [hre, O.left_distrib, O.toCommRing.mul_one]
      have t2 : O.mul (O.mul (O.mul two b) (O.mul two b)) qv =
                O.mul (O.mul (O.mul two two) (O.mul b b)) qv := by
        congr 1
        calc O.mul (O.mul two b) (O.mul two b)
            = O.mul two (O.mul b (O.mul two b)) := O.mul_assoc ..
          _ = O.mul two (O.mul two (O.mul b b)) := by
              congr 1; rw [← O.mul_assoc, O.mul_comm b two, O.mul_assoc]
          _ = O.mul (O.mul two two) (O.mul b b) := (O.mul_assoc ..).symm
      rw [t1, t2, O.toCommRing.neg_add, O.add_comm (O.neg (O.mul (O.mul (O.mul two two) (O.mul b b)) qv)),
          O.add_assoc, O.add_left_neg, O.toCommRing.add_zero]
    have hw_nonneg' : O.le O.zero (O.add (O.mul two (O.mul (O.mul r s) b)) (O.mul (O.mul s s) qv)) := hw_nonneg
    rw [hval] at hw_nonneg'
    have hfour_pos : O.lt O.zero four := O.mul_pos O.two_pos O.two_pos
    have h4b2_nonpos : O.le (O.mul four (O.mul b b)) O.zero := by
      have := O.neg_le_neg hw_nonneg'
      rw [O.toCommRing.neg_neg, O.toCommRing.neg_zero] at this
      exact this
    have h4b2_nonneg : O.le O.zero (O.mul four (O.mul b b)) :=
      O.mul_nonneg hfour_pos.1 (O.sq_nonneg b)
    have h4b2_zero : O.mul four (O.mul b b) = O.zero := O.le_antisymm h4b2_nonpos h4b2_nonneg
    have hb2_zero : O.mul b b = O.zero := by
      cases O.eq_zero_of_mul_eq_zero h4b2_zero with
      | inl h => exact False.elim (hfour_pos.2 h.symm)
      | inr h => exact h
    rw [hu0, O.toCommRing.zero_mul]
    change O.le (O.mul b b) O.zero
    rw [hb2_zero]
    exact O.le_refl O.zero
  · -- `B u u > 0`: use `w = B u u • v - B u v • u`, giving `B w w = B u u * (B u u * B v v - B u v ^ 2)`
    have hu_pos : O.lt O.zero (G.form.B u u) := ⟨G.psd u, fun e => hu0 e.symm⟩
    let a := G.form.B u u
    let b := G.form.B u v
    let c := G.form.B v v
    let w := G.mod.add (G.mod.smul (O.neg b) u) (G.mod.smul a v)
    have hw_nonneg : O.le O.zero (G.form.Q w) := G.psd w
    rw [G.form.Q_linear_comb] at hw_nonneg
    have hval : O.add (O.add (O.mul (O.mul (O.neg b) (O.neg b)) a)
                             (O.mul (O.add O.one O.one) (O.mul (O.mul (O.neg b) a) b)))
                      (O.mul (O.mul a a) c) =
                O.mul a (O.toCommRing.sub (O.mul a c) (O.mul b b)) := by
      rw [O.toCommRing.neg_mul_neg, O.toCommRing.neg_mul, O.toCommRing.neg_mul,
          O.toCommRing.mul_neg, O.toCommRing.right_distrib, O.one_mul, O.toCommRing.neg_add]
      have h1 : O.mul (O.mul b b) a = O.mul a (O.mul b b) := O.mul_comm ..
      have h2 : O.mul (O.mul b a) b = O.mul a (O.mul b b) := by
        rw [O.mul_comm b a, O.mul_assoc]
      have h3 : O.mul (O.mul a a) c = O.mul a (O.mul a c) := O.mul_assoc ..
      rw [h1, h2, h3]
      let x := O.mul a (O.mul b b)
      let y := O.mul a (O.mul a c)
      change O.add (O.add x (O.add (O.neg x) (O.neg x))) y = O.mul a (O.toCommRing.sub (O.mul a c) (O.mul b b))
      rw [← O.add_assoc x (O.neg x), O.toCommRing.add_right_neg, O.zero_add, O.add_comm (O.neg x) y]
      unfold CommRing.sub
      rw [O.left_distrib, O.toCommRing.mul_neg]
    have hw_nonneg' : O.le O.zero
        (O.add (O.add (O.mul (O.mul (O.neg b) (O.neg b)) a)
                      (O.mul (O.add O.one O.one) (O.mul (O.mul (O.neg b) a) b)))
               (O.mul (O.mul a a) c)) := hw_nonneg
    rw [hval] at hw_nonneg'
    exact (O.sub_nonneg_iff (O.mul a c) (O.mul b b)).1 (O.nonneg_of_mul_pos_nonneg hu_pos hw_nonneg')

theorem gram_radical_eq_isotropic (u : M) :
    G.form.B u u = O.zero ↔ ∀ v, G.form.B u v = O.zero := by
  constructor
  · intro hu0 v
    have hcs := G.gram_cauchy_schwarz u v
    rw [hu0, O.toCommRing.zero_mul] at hcs
    have hsq := O.le_antisymm hcs (O.sq_nonneg (G.form.B u v))
    cases O.eq_zero_of_mul_eq_zero hsq with
    | inl h => exact h
    | inr h => exact h
  · intro hall; exact hall u

theorem gram_anisotropic_equality_iff (hani : G.Anisotropic) {u : M} (hu : u ≠ G.mod.zero) (v : M) :
    O.mul (G.form.B u u) (G.form.B v v) = O.mul (G.form.B u v) (G.form.B u v) ↔
    G.mod.smul (G.form.B u u) v = G.mod.smul (G.form.B u v) u := by
  have hu_pos : O.lt O.zero (G.form.B u u) :=
    ⟨G.psd u, fun e => hu (hani u e.symm)⟩
  let a := G.form.B u u
  let b := G.form.B u v
  let c := G.form.B v v
  let w := G.mod.add (G.mod.smul (O.neg b) u) (G.mod.smul a v)
  have hw_eq : G.form.Q w = O.mul a (O.toCommRing.sub (O.mul a c) (O.mul b b)) := by
    rw [G.form.Q_linear_comb]
    change O.add (O.add (O.mul (O.mul (O.neg b) (O.neg b)) a)
                        (O.mul (O.add O.one O.one) (O.mul (O.mul (O.neg b) a) b)))
                 (O.mul (O.mul a a) c) =
           O.mul a (O.toCommRing.sub (O.mul a c) (O.mul b b))
    rw [O.toCommRing.neg_mul_neg, O.toCommRing.neg_mul, O.toCommRing.neg_mul,
        O.toCommRing.mul_neg, O.toCommRing.right_distrib, O.one_mul, O.toCommRing.neg_add]
    have h1 : O.mul (O.mul b b) a = O.mul a (O.mul b b) := O.mul_comm ..
    have h2 : O.mul (O.mul b a) b = O.mul a (O.mul b b) := by rw [O.mul_comm b a, O.mul_assoc]
    have h3 : O.mul (O.mul a a) c = O.mul a (O.mul a c) := O.mul_assoc ..
    rw [h1, h2, h3, ← O.add_assoc (O.mul a (O.mul b b)), O.toCommRing.add_right_neg,
        O.zero_add, O.add_comm (O.neg _)]
    unfold CommRing.sub
    rw [O.left_distrib, O.toCommRing.mul_neg]
  have hw_sub : w = G.mod.sub (G.mod.smul a v) (G.mod.smul b u) := by
    unfold w RModule.sub
    rw [G.mod.add_comm, G.mod.neg_smul]
  constructor
  · intro heq
    have hQw0 : G.form.B w w = O.zero := by
      change G.form.Q w = O.zero
      rw [hw_eq, heq, O.toCommRing.sub_self, O.toCommRing.mul_zero]
    have hw0 := hani w hQw0
    rw [hw_sub] at hw0
    exact (G.mod.sub_eq_zero_iff ..).1 hw0
  · intro hdep
    have hw0 : w = G.mod.zero := by
      rw [hw_sub]; exact (G.mod.sub_eq_zero_iff ..).2 hdep
    have hQw0 : G.form.Q w = O.zero := by
      rw [hw0]; exact G.form.zero_left _
    rw [hw_eq] at hQw0
    cases O.eq_zero_of_mul_eq_zero hQw0 with
    | inl ha0 => exact False.elim (hu_pos.2 ha0.symm)
    | inr hsub0 => exact (O.toCommRing.sub_eq_zero_iff ..).1 hsub0

theorem cat0_four_point_nonneg (a b c d : M) :
    O.le O.zero (O.toCommRing.sub
      (O.add (O.add (G.form.Q (G.mod.sub a b)) (G.form.Q (G.mod.sub b c)))
             (O.add (G.form.Q (G.mod.sub c d)) (G.form.Q (G.mod.sub d a))))
      (O.add (G.form.Q (G.mod.sub a c)) (G.form.Q (G.mod.sub b d)))) := by
  rw [G.form.cat0_four_point_identity]
  exact G.psd _

theorem cat0_four_point_eq_zero_iff (hani : G.Anisotropic) (a b c d : M) :
    O.toCommRing.sub
      (O.add (O.add (G.form.Q (G.mod.sub a b)) (G.form.Q (G.mod.sub b c)))
             (O.add (G.form.Q (G.mod.sub c d)) (G.form.Q (G.mod.sub d a))))
      (O.add (G.form.Q (G.mod.sub a c)) (G.form.Q (G.mod.sub b d))) = O.zero ↔
    G.mod.add a c = G.mod.add b d := by
  rw [G.form.cat0_four_point_identity]
  constructor
  · intro h0
    have hw := hani _ h0
    have hre : G.mod.add (G.mod.sub a b) (G.mod.sub c d) =
               G.mod.sub (G.mod.add a c) (G.mod.add b d) := by
      unfold RModule.sub
      have hneg : G.mod.neg (G.mod.add b d) = G.mod.add (G.mod.neg b) (G.mod.neg d) := by
        symm; apply G.mod.neg_eq_of_add_eq_zero
        calc G.mod.add (G.mod.add b d) (G.mod.add (G.mod.neg b) (G.mod.neg d))
            = G.mod.add (G.mod.add b (G.mod.neg b)) (G.mod.add d (G.mod.neg d)) := by
              rw [G.mod.add_assoc, ← G.mod.add_assoc d (G.mod.neg b), G.mod.add_comm d (G.mod.neg b),
                  G.mod.add_assoc (G.mod.neg b) d, ← G.mod.add_assoc]
          _ = G.mod.zero := by rw [G.mod.add_right_neg, G.mod.add_right_neg, G.mod.zero_add]
      rw [hneg, G.mod.add_assoc a (G.mod.neg b), ← G.mod.add_assoc (G.mod.neg b) c,
          G.mod.add_comm (G.mod.neg b) c, G.mod.add_assoc c (G.mod.neg b), ← G.mod.add_assoc]
    rw [hre] at hw
    exact (G.mod.sub_eq_zero_iff ..).1 hw
  · intro heq
    have hre : G.mod.add (G.mod.sub a b) (G.mod.sub c d) = G.mod.zero := by
      unfold RModule.sub
      have h1 : G.mod.add (G.mod.add a (G.mod.neg b)) (G.mod.add c (G.mod.neg d)) =
                G.mod.add (G.mod.add a c) (G.mod.add (G.mod.neg b) (G.mod.neg d)) := by
        rw [G.mod.add_assoc a (G.mod.neg b), ← G.mod.add_assoc (G.mod.neg b) c,
            G.mod.add_comm (G.mod.neg b) c, G.mod.add_assoc c (G.mod.neg b), ← G.mod.add_assoc]
      rw [h1, heq, G.mod.add_assoc b d, ← G.mod.add_assoc d (G.mod.neg b),
          G.mod.add_comm d (G.mod.neg b), G.mod.add_assoc (G.mod.neg b) d,
          G.mod.add_right_neg, G.mod.add_zero, G.mod.add_right_neg]
    rw [hre]; exact G.form.zero_left _

theorem schoenberg_negative_type (n : Nat) (w : Nat → R) (u : Nat → M)
    (hw : O.toCommRing.finSum n w = O.zero) :
    O.le O.zero (O.neg (O.toCommRing.finSum n (fun i => O.toCommRing.finSum n (fun j =>
      O.mul (O.mul (w i) (w j)) (G.form.Q (G.mod.sub (u i) (u j))))))) := by
  rw [G.form.schoenberg_zero_sum_identity n w u hw]
  exact O.mul_nonneg O.two_pos.1 (G.psd _)

end OrderedGramSpace

/-! ### Box-and-energy centered-Gram master ceiling (`#231`) -/

def intFinSum : (n : Nat) → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => intFinSum n f + f n

theorem intFinSum_congr {n : Nat} {f g : Nat → Int} (h : ∀ k, k < n → f k = g k) :
    intFinSum n f = intFinSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [intFinSum]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

theorem intFinSum_nonneg {n : Nat} {f : Nat → Int} (h : ∀ k, k < n → 0 ≤ f k) :
    0 ≤ intFinSum n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    simp only [intFinSum]
    exact Int.add_nonneg (ih (fun k hk => h k (Nat.lt_succ_of_lt hk))) (h n (Nat.lt_succ_self n))

theorem intFinSum_le {n : Nat} {f g : Nat → Int} (h : ∀ k, k < n → f k ≤ g k) :
    intFinSum n f ≤ intFinSum n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    simp only [intFinSum]
    exact Int.add_le_add (ih (fun k hk => h k (Nat.lt_succ_of_lt hk))) (h n (Nat.lt_succ_self n))

theorem intFinSum_add (n : Nat) (f g : Nat → Int) :
    intFinSum n (fun k => f k + g k) = intFinSum n f + intFinSum n g := by
  induction n with
  | zero => simp [intFinSum]
  | succ n ih => simp only [intFinSum, ih]; omega

theorem intFinSum_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    intFinSum n (fun k => c * f k) = c * intFinSum n f := by
  induction n with
  | zero => simp [intFinSum]
  | succ n ih => simp only [intFinSum, ih, Int.mul_add]

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := intOrderedDomain.sq_nonneg x

theorem intFinSum_cs (n : Nat) (f : Nat → Int) :
    intFinSum n f * intFinSum n f ≤ (n : Int) * intFinSum n (fun k => f k * f k) := by
  induction n with
  | zero => simp [intFinSum]
  | succ n ih =>
    simp only [intFinSum]
    have hdiff : 0 ≤ intFinSum n (fun k => (f k - f n) * (f k - f n)) :=
      intFinSum_nonneg (fun k _ => int_sq_nonneg _)
    have hexp : intFinSum n (fun k => (f k - f n) * (f k - f n)) =
        intFinSum n (fun k => f k * f k) - 2 * f n * intFinSum n f + (n : Int) * (f n * f n) := by
      have hc : ∀ k, (f k - f n) * (f k - f n) = f k * f k + (-2 * f n) * f k + f n * f n := by
        intro k
        have h1 : (f k - f n) * (f k - f n) = f k * f k - f k * f n - f n * f k + f n * f n := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
          omega
        rw [h1, Int.mul_comm (f k) (f n)]
        have h2 : (-2 * f n) * f k = -(f n * f k) - (f n * f k) := by
          rw [Int.mul_assoc]; omega
        rw [h2]; omega
      rw [intFinSum_congr (fun k _ => hc k), intFinSum_add, intFinSum_add, intFinSum_mul_left]
      have hconst : ∀ m : Nat, intFinSum m (fun _ => f n * f n) = (m : Int) * (f n * f n) := by
        intro m
        induction m with
        | zero => simp [intFinSum]
        | succ m ihm =>
          simp only [intFinSum, ihm]
          have : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
          rw [this, Int.add_mul, Int.one_mul]
      rw [hconst n]
      have h2 : (-2 * f n) * intFinSum n f = -(2 * f n * intFinSum n f) := by
        have : (-2 : Int) * f n = -(2 * f n) := by omega
        rw [this, Int.neg_mul]
      rw [h2]; omega
    rw [hexp] at hdiff
    have hcast : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    have hsq : (intFinSum n f + f n) * (intFinSum n f + f n) =
        intFinSum n f * intFinSum n f + 2 * f n * intFinSum n f + f n * f n := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm (intFinSum n f) (f n)]
      have : f n * intFinSum n f + f n * intFinSum n f = 2 * f n * intFinSum n f := by
        rw [Int.mul_assoc]; omega
      omega
    have hrhs : ((n + 1 : Nat) : Int) * (intFinSum n (fun k => f k * f k) + f n * f n) =
        (n : Int) * intFinSum n (fun k => f k * f k) + (n : Int) * (f n * f n) +
        intFinSum n (fun k => f k * f k) + f n * f n := by
      rw [hcast, Int.add_mul, Int.mul_add, Int.one_mul]
      omega
    rw [hsq, hrhs]
    omega

private theorem intFinSum_swap (a b : Nat) (g : Nat → Nat → Int) :
    intFinSum a (fun i => intFinSum b (fun j => g i j)) =
    intFinSum b (fun j => intFinSum a (fun i => g i j)) := by
  induction a with
  | zero =>
    simp only [intFinSum]
    symm
    induction b with
    | zero => rfl
    | succ b ihb => simp [intFinSum, ihb]
  | succ a iha =>
    simp only [intFinSum, intFinSum_add, iha]

private theorem intFinSum_sub (a : Nat) (f g : Nat → Int) :
    intFinSum a (fun j => f j - g j) = intFinSum a f - intFinSum a g := by
  induction a with
  | zero => simp [intFinSum]
  | succ a ih => simp only [intFinSum, ih]; omega

theorem box_energy_centered_trace_master (n r : Nat) (B : Int) (_hB : 0 ≤ B)
    (X : Nat → Nat → Int) (hlo : ∀ i j, i < n → j < r → 0 ≤ X i j)
    (hhi : ∀ i j, i < n → j < r → X i j ≤ B) :
    let Q := intFinSum n (fun i => intFinSum r (fun j => X i j * X i j))
    let T2 := intFinSum r (fun j =>
      (n : Int) * intFinSum n (fun i => X i j * X i j) -
      intFinSum n (fun i => X i j) * intFinSum n (fun i => X i j))
    (r : Int) * (B * B) * T2 ≤ Q * ((n : Int) * (r : Int) * (B * B) - Q) := by
  intro Q T2
  let S := intFinSum r (fun j => intFinSum n (fun i => X i j))
  have hQ_le_BS : Q ≤ B * S := by
    have hrow : ∀ i, i < n →
        intFinSum r (fun j => X i j * X i j) ≤ B * intFinSum r (fun j => X i j) := by
      intro i hi
      rw [← intFinSum_mul_left]
      exact intFinSum_le (fun j hj => Int.mul_le_mul_of_nonneg_right (hhi i j hi hj) (hlo i j hi hj))
    have hsum := intFinSum_le hrow
    rw [intFinSum_mul_left, intFinSum_swap n r X] at hsum
    exact hsum
  have hQ_nonneg : 0 ≤ Q :=
    intFinSum_nonneg (fun _ _ => intFinSum_nonneg (fun _ _ => int_sq_nonneg _))
  have hS_cs : S * S ≤ (r : Int) * intFinSum r (fun j =>
      intFinSum n (fun i => X i j) * intFinSum n (fun i => X i j)) :=
    intFinSum_cs r (fun j => intFinSum n (fun i => X i j))
  have hT2_eq : T2 = (n : Int) * Q - intFinSum r (fun j =>
      intFinSum n (fun i => X i j) * intFinSum n (fun i => X i j)) := by
    dsimp only [T2]
    rw [intFinSum_sub, intFinSum_mul_left, intFinSum_swap r n (fun j i => X i j * X i j)]
  have hQ2_le : Q * Q ≤ (B * B) * (S * S) := by
    have h1 := Int.mul_le_mul hQ_le_BS hQ_le_BS hQ_nonneg (Int.le_trans hQ_nonneg hQ_le_BS)
    have h2 : (B * S) * (B * S) = (B * B) * (S * S) := by ac_rfl
    rw [h2] at h1
    exact h1
  have hB2_nonneg : 0 ≤ B * B := int_sq_nonneg B
  have hQ2_le_r : Q * Q ≤ (r : Int) * (B * B) * intFinSum r (fun j =>
      intFinSum n (fun i => X i j) * intFinSum n (fun i => X i j)) := by
    have h1 := Int.mul_le_mul_of_nonneg_left hS_cs hB2_nonneg
    have h2 : (B * B) * ((r : Int) * intFinSum r (fun j =>
        intFinSum n (fun i => X i j) * intFinSum n (fun i => X i j))) =
        (r : Int) * (B * B) * intFinSum r (fun j =>
        intFinSum n (fun i => X i j) * intFinSum n (fun i => X i j)) := by ac_rfl
    rw [h2] at h1
    exact Int.le_trans hQ2_le h1
  rw [hT2_eq, Int.mul_sub, Int.mul_sub]
  have hterm_eq : (r : Int) * (B * B) * ((n : Int) * Q) = Q * ((n : Int) * (r : Int) * (B * B)) := by
    ac_rfl
  rw [hterm_eq]
  omega

/-! ## Section 2: Coordinate-Free `StarAlgebroid` (Dyadic Schatten-`2^m` Lock, Gram Roots & Equality Laws) -/

structure StarAlgebroid {R : Type u} (O : OrderedDomain R) (Obj : Type w) (Hom : Obj → Obj → Type v) where
  mod : ∀ i j, RModule O.toCommRing (Hom i j)
  mul : ∀ {i j k}, Hom i j → Hom j k → Hom i k
  adj : ∀ {i j}, Hom i j → Hom j i
  tr : ∀ {i}, Hom i i → R
  mul_assoc : ∀ {i j k l} (a : Hom i j) (b : Hom j k) (c : Hom k l),
      mul (mul a b) c = mul a (mul b c)
  mul_add_left : ∀ {i j k} (a b : Hom i j) (c : Hom j k),
      mul ((mod i j).add a b) c = (mod i k).add (mul a c) (mul b c)
  mul_add_right : ∀ {i j k} (a : Hom i j) (b c : Hom j k),
      mul a ((mod j k).add b c) = (mod i k).add (mul a b) (mul a c)
  mul_smul_left : ∀ {i j k} (r : R) (a : Hom i j) (b : Hom j k),
      mul ((mod i j).smul r a) b = (mod i k).smul r (mul a b)
  mul_smul_right : ∀ {i j k} (r : R) (a : Hom i j) (b : Hom j k),
      mul a ((mod j k).smul r b) = (mod i k).smul r (mul a b)
  adj_adj : ∀ {i j} (a : Hom i j), adj (adj a) = a
  adj_mul : ∀ {i j k} (a : Hom i j) (b : Hom j k), adj (mul a b) = mul (adj b) (adj a)
  adj_add : ∀ {i j} (a b : Hom i j), adj ((mod i j).add a b) = (mod j i).add (adj a) (adj b)
  adj_smul : ∀ {i j} (r : R) (a : Hom i j), adj ((mod i j).smul r a) = (mod j i).smul r (adj a)
  tr_add : ∀ {i} (a b : Hom i i), tr ((mod i i).add a b) = O.add (tr a) (tr b)
  tr_smul : ∀ {i} (r : R) (a : Hom i i), tr ((mod i i).smul r a) = O.mul r (tr a)
  tr_cyc : ∀ {i j} (a : Hom i j) (b : Hom j i), tr (mul a b) = tr (mul b a)
  tr_adj : ∀ {i} (a : Hom i i), tr (adj a) = tr a
  tr_pos : ∀ {i j} (a : Hom i j), O.le O.zero (tr (mul (adj a) a))

namespace StarAlgebroid

variable {R : Type u} {Obj : Type w} {Hom : Obj → Obj → Type v}
variable {O : OrderedDomain R} (A : StarAlgebroid O Obj Hom)

def Faithful : Prop := ∀ {i j} (X : Hom i j), A.tr (A.mul (A.adj X) X) = O.zero → X = (A.mod i j).zero

theorem mul_zero_left {i j k : Obj} (b : Hom j k) :
    A.mul (A.mod i j).zero b = (A.mod i k).zero := by
  have h := A.mul_smul_left O.zero (A.mod i j).zero b
  rw [(A.mod i j).zero_smul, (A.mod i k).zero_smul] at h
  exact h

theorem mul_zero_right {i j k : Obj} (a : Hom i j) :
    A.mul a (A.mod j k).zero = (A.mod i k).zero := by
  have h := A.mul_smul_right O.zero a (A.mod j k).zero
  rw [(A.mod j k).zero_smul, (A.mod i k).zero_smul] at h
  exact h

theorem mul_neg_left {i j k : Obj} (a : Hom i j) (b : Hom j k) :
    A.mul ((A.mod i j).neg a) b = (A.mod i k).neg (A.mul a b) := by
  rw [← (A.mod i j).neg_one_smul, A.mul_smul_left, (A.mod i k).neg_one_smul]

theorem mul_neg_right {i j k : Obj} (a : Hom i j) (b : Hom j k) :
    A.mul a ((A.mod j k).neg b) = (A.mod i k).neg (A.mul a b) := by
  rw [← (A.mod j k).neg_one_smul, A.mul_smul_right, (A.mod i k).neg_one_smul]

theorem adj_neg {i j : Obj} (a : Hom i j) :
    A.adj ((A.mod i j).neg a) = (A.mod j i).neg (A.adj a) := by
  rw [← (A.mod i j).neg_one_smul, A.adj_smul, (A.mod j i).neg_one_smul]

theorem tr_neg {i : Obj} (a : Hom i i) : A.tr ((A.mod i i).neg a) = O.neg (A.tr a) := by
  rw [← (A.mod i i).neg_one_smul, A.tr_smul, O.toCommRing.neg_mul, O.one_mul]

theorem tr_sub {i : Obj} (a b : Hom i i) :
    A.tr ((A.mod i i).sub a b) = O.toCommRing.sub (A.tr a) (A.tr b) := by
  unfold RModule.sub CommRing.sub
  rw [A.tr_add, A.tr_neg]

/-! ### Exact typed homomorphism `StarAlgebroid → OrderedGramSpace` -/

def toGramSpace (i j : Obj) : OrderedGramSpace O (Hom i j) where
  mod := A.mod i j
  form := {
    B := fun X Y => A.tr (A.mul (A.adj X) Y)
    symm := fun X Y => by
      have h := A.tr_adj (A.mul (A.adj X) Y)
      rw [A.adj_mul, A.adj_adj] at h
      exact h.symm
    add_left := fun X Y Z => by
      rw [A.adj_add, A.mul_add_left, A.tr_add]
    smul_left := fun r X Y => by
      rw [A.adj_smul, A.mul_smul_left, A.tr_smul]
  }
  psd := fun X => A.tr_pos X

theorem tr_cauchy_schwarz {i j : Obj} (X : Hom i j) (Y : Hom j i) :
    O.le (O.mul (A.tr (A.mul X Y)) (A.tr (A.mul X Y)))
         (O.mul (A.tr (A.mul (A.adj X) X)) (A.tr (A.mul (A.adj Y) Y))) := by
  have h := (A.toGramSpace j i).gram_cauchy_schwarz (A.adj X) Y
  dsimp [toGramSpace] at h
  rw [A.adj_adj] at h
  rw [A.tr_cyc X (A.adj X)] at h
  exact h

/-! ### Endomorphism powers `epow` (exponent `k + 1` so no identity morphism is needed!) -/

def epow (A : StarAlgebroid O Obj Hom) {i : Obj} (X : Hom i i) : Nat → Hom i i
  | 0 => X
  | k + 1 => A.mul (epow A X k) X

theorem epow_zero {i : Obj} (X : Hom i i) : A.epow X 0 = X := rfl

theorem epow_succ {i : Obj} (X : Hom i i) (k : Nat) : A.epow X (k + 1) = A.mul (A.epow X k) X := rfl

theorem epow_add {i : Obj} (X : Hom i i) (a b : Nat) :
    A.mul (A.epow X a) (A.epow X b) = A.epow X (a + b + 1) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [epow_succ, ← A.mul_assoc, ih]
    have hidx : a + (b + 1) + 1 = (a + b + 1) + 1 := by omega
    rw [hidx]; rfl

theorem adj_epow {i : Obj} (X : Hom i i) (k : Nat) :
    A.adj (A.epow X k) = A.epow (A.adj X) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [epow_succ, A.adj_mul, ih]
    have hcomm : ∀ m, A.mul (A.adj X) (A.epow (A.adj X) m) = A.epow (A.adj X) (m + 1) := by
      intro m
      induction m with
      | zero => rfl
      | succ m ihm => rw [epow_succ, ← A.mul_assoc, ihm]; rfl
    exact hcomm k

theorem epow_mul_epow_self {i : Obj} (X : Hom i i) (k : Nat) :
    A.epow (A.mul X X) k = A.epow X (2 * k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [epow_succ, ih, ← A.mul_assoc]
    have hidx : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
    rw [hidx]; rfl

theorem tr_epow_conj_shift {i j : Obj} (X : Hom j i) (Y : Hom i j) (k : Nat) :
    A.tr (A.epow (A.mul X Y) k) = A.tr (A.epow (A.mul Y X) k) := by
  have hhelper : ∀ m, A.mul (A.epow (A.mul X Y) m) X = A.mul X (A.epow (A.mul Y X) m) := by
    intro m
    induction m with
    | zero => exact A.mul_assoc X Y X
    | succ m ihm =>
      rw [epow_succ, ← A.mul_assoc, A.mul_assoc (A.epow (A.mul X Y) m) X Y,
          ← A.mul_assoc (A.epow (A.mul X Y) m) X Y,
          A.mul_assoc (A.mul (A.epow (A.mul X Y) m) X) Y X, ihm,
          A.mul_assoc X (A.epow (A.mul Y X) m) (A.mul Y X)]
      rfl
  cases k with
  | zero => exact A.tr_cyc X Y
  | succ k =>
    rw [epow_succ, ← A.mul_assoc, hhelper k, A.mul_assoc, A.tr_cyc, A.mul_assoc]
    rfl

theorem tr_epow_sandwich {i j : Obj} (B : Hom i j) (X : Hom i i) (k : Nat) :
    A.tr (A.epow (A.mul (A.adj B) (A.mul X B)) k) = A.tr (A.epow (A.mul X (A.mul B (A.adj B))) k) := by
  have h1 : A.mul (A.adj B) (A.mul X B) = A.mul (A.mul (A.adj B) X) B := (A.mul_assoc ..).symm
  have h2 := A.tr_epow_conj_shift (A.mul (A.adj B) X) B k
  rw [h1, h2]
  have h3 : A.mul B (A.mul (A.adj B) X) = A.mul (A.mul B (A.adj B)) X := (A.mul_assoc ..).symm
  rw [h3, A.tr_epow_conj_shift (A.mul B (A.adj B)) X k]

/-! ### Dyadic Schatten functional `S_{2^m}(X) = tr((X* X)^{2^{m-1}})` (`m ≥ 1`) -/

def schatten {i j : Obj} (m : Nat) (X : Hom i j) : R :=
  match m with
  | 0 => A.tr (A.mul (A.adj X) X)
  | m + 1 => A.tr (A.epow (A.mul (A.adj X) X) (2 ^ m - 1))

theorem schatten_one {i j : Obj} (X : Hom i j) :
    A.schatten 1 X = A.tr (A.mul (A.adj X) X) := rfl

theorem schatten_nonneg {i j : Obj} (m : Nat) (X : Hom i j) :
    O.le O.zero (A.schatten m X) := by
  cases m with
  | zero => exact A.tr_pos X
  | succ m =>
    cases m with
    | zero => exact A.tr_pos X
    | succ m =>
      dsimp [schatten]
      let G := A.mul (A.adj X) X
      have hG : A.adj G = G := by rw [A.adj_mul, A.adj_adj]
      let r := 2 ^ m - 1
      have hidx : 2 ^ (m + 1) - 1 = r + r + 1 := by
        have hp : 1 ≤ 2 ^ m := Nat.pow_pos (by omega)
        have h2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
        omega
      rw [hidx, ← A.epow_add G r r]
      have hadj : A.adj (A.epow G r) = A.epow G r := by rw [A.adj_epow, hG]
      have hpos := A.tr_pos (A.epow G r)
      rw [hadj] at hpos
      exact hpos

theorem faithful_schatten_zero_iff (hf : A.Faithful) {i j : Obj} (m : Nat) (hm : 1 ≤ m) (X : Hom i j) :
    A.schatten m X = O.zero ↔ X = (A.mod i j).zero := by
  have htr0 : A.tr (A.mod j j).zero = O.zero := by
    have := A.tr_smul O.zero (A.mod j j).zero
    rw [(A.mod j j).zero_smul, O.toCommRing.zero_mul] at this
    exact this
  have hdown : ∀ t (W : Hom j j), A.adj W = W → A.epow W (2 ^ t - 1) = (A.mod j j).zero → W = (A.mod j j).zero := by
    intro t
    induction t with
    | zero => intro W _ hw; exact hw
    | succ t iht =>
      intro W hW hw
      have hpt : 1 ≤ 2 ^ t := Nat.pow_pos (by omega)
      have h2t : 2 ^ (t + 1) - 1 = (2 ^ t - 1) + (2 ^ t - 1) + 1 := by
        have hpow : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by rw [Nat.pow_succ]; omega
        omega
      rw [h2t, ← A.epow_add] at hw
      let U := A.epow W (2 ^ t - 1)
      have hUadj : A.adj U = U := by rw [A.adj_epow, hW]
      have hU0 : U = (A.mod j j).zero := by
        apply hf U
        rw [hUadj, hw, htr0]
      exact iht W hW hU0
  constructor
  · intro h0
    cases m with
    | zero => omega
    | succ m =>
      cases m with
      | zero => exact hf X h0
      | succ m =>
        dsimp [schatten] at h0
        have hGadj : A.adj (A.mul (A.adj X) X) = A.mul (A.adj X) X := by rw [A.adj_mul, A.adj_adj]
        have hpm : 1 ≤ 2 ^ m := Nat.pow_pos (by omega)
        have h2m : 2 ^ (m + 1) - 1 = (2 ^ m - 1) + (2 ^ m - 1) + 1 := by
          have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
          omega
        rw [h2m, ← A.epow_add] at h0
        let Z := A.epow (A.mul (A.adj X) X) (2 ^ m - 1)
        have hZadj : A.adj Z = Z := by rw [A.adj_epow, hGadj]
        have hZ0 : Z = (A.mod j j).zero := by
          apply hf Z
          rw [hZadj]; exact h0
        have hG0 := hdown m (A.mul (A.adj X) X) hGadj hZ0
        apply hf X
        rw [hG0, htr0]
  · intro hx
    rw [hx]
    cases m with
    | zero => omega
    | succ m =>
      dsimp [schatten]
      rw [A.mul_zero_right]
      have hzpow : ∀ k, A.epow (A.mod j j).zero k = (A.mod j j).zero := by
        intro k; induction k with
        | zero => rfl
        | succ k ih => rw [epow_succ, ih, A.mul_zero_left]
      rw [hzpow, htr0]

/-! ### Ordered-domain power monotonicity and root cancellation -/

private theorem domain_pow_nonneg {x : R} (hx : O.le O.zero x) (n : Nat) :
    O.le O.zero (O.toCommRing.pow x n) := by
  induction n with
  | zero => exact O.zero_lt_one.1
  | succ n ih => exact O.mul_nonneg ih hx

private theorem domain_pow_le_pow {x y : R} (hx : O.le O.zero x) (hxy : O.le x y) (n : Nat) :
    O.le (O.toCommRing.pow x n) (O.toCommRing.pow y n) := by
  induction n with
  | zero => exact O.le_refl O.one
  | succ n ih =>
    have hy : O.le O.zero y := O.le_trans hx hxy
    have h1 := O.mul_le_mul_of_nonneg_left (domain_pow_nonneg hx n) hxy
    have h2 : O.le (O.mul (O.toCommRing.pow x n) y) (O.mul (O.toCommRing.pow y n) y) := by
      rw [O.mul_comm (O.toCommRing.pow x n) y, O.mul_comm (O.toCommRing.pow y n) y]
      exact O.mul_le_mul_of_nonneg_left hy ih
    exact O.le_trans h1 h2

theorem domain_pow_lt_pow {x y : R} (hx : O.le O.zero x) (hxy : O.lt x y) (n : Nat) (hn : 1 ≤ n) :
    O.lt (O.toCommRing.pow x n) (O.toCommRing.pow y n) := by
  cases n with
  | zero => omega
  | succ n =>
    induction n with
    | zero => simpa [CommRing.pow, O.one_mul] using hxy
    | succ n ih =>
      have ihn := ih (by omega)
      have hy_pos : O.lt O.zero y := O.lt_of_le_of_lt hx hxy
      have h1 : O.le (O.mul (O.toCommRing.pow x (n + 1)) x) (O.mul (O.toCommRing.pow x (n + 1)) y) :=
        O.mul_le_mul_of_nonneg_left (domain_pow_nonneg hx (n + 1)) hxy.1
      have hdiff_pos : O.lt O.zero (O.toCommRing.sub (O.toCommRing.pow y (n + 1)) (O.toCommRing.pow x (n + 1))) := by
        refine ⟨(O.sub_nonneg_iff ..).2 ihn.1, fun e => ihn.2 ((O.toCommRing.sub_eq_zero_iff ..).1 e.symm).symm⟩
      have h2_pos := O.mul_pos hy_pos hdiff_pos
      have h2_lt : O.lt (O.mul (O.toCommRing.pow x (n + 1)) y) (O.mul (O.toCommRing.pow y (n + 1)) y) := by
        have heq : O.mul y (O.toCommRing.sub (O.toCommRing.pow y (n + 1)) (O.toCommRing.pow x (n + 1))) =
                   O.toCommRing.sub (O.mul (O.toCommRing.pow y (n + 1)) y) (O.mul (O.toCommRing.pow x (n + 1)) y) := by
          unfold CommRing.sub
          rw [O.left_distrib, O.toCommRing.mul_neg, O.mul_comm y, O.mul_comm y]
        rw [heq] at h2_pos
        exact ⟨(O.sub_nonneg_iff ..).1 h2_pos.1,
               fun e => h2_pos.2 ((O.toCommRing.sub_eq_zero_iff ..).2 e.symm).symm⟩
      exact O.lt_of_le_of_lt h1 h2_lt

private theorem domain_le_of_pow_le {x y : R} (_hx : O.le O.zero x) (hy : O.le O.zero y)
    {n : Nat} (hn : 1 ≤ n) (h : O.le (O.toCommRing.pow x n) (O.toCommRing.pow y n)) : O.le x y := by
  cases O.le_total x y with
  | inl hle => exact hle
  | inr hge =>
    by_cases heq : x = y
    · exact heq ▸ O.le_refl y
    · have hlt : O.lt y x := ⟨hge, fun e => heq e.symm⟩
      have hplt := domain_pow_lt_pow hy hlt n hn
      exact False.elim (hplt.2 (O.le_antisymm hplt.1 h))

private theorem domain_pow_mul (x y : R) (n : Nat) :
    O.toCommRing.pow (O.mul x y) n = O.mul (O.toCommRing.pow x n) (O.toCommRing.pow y n) := by
  induction n with
  | zero => exact (O.one_mul O.one).symm
  | succ n ih =>
    rw [CommRing.pow_succ, ih, CommRing.pow_succ, CommRing.pow_succ]
    calc O.mul (O.mul (O.toCommRing.pow x n) (O.toCommRing.pow y n)) (O.mul x y)
        = O.mul (O.toCommRing.pow x n) (O.mul (O.toCommRing.pow y n) (O.mul x y)) := O.mul_assoc ..
      _ = O.mul (O.toCommRing.pow x n) (O.mul x (O.mul (O.toCommRing.pow y n) y)) := by
          congr 1; rw [← O.mul_assoc, O.mul_comm (O.toCommRing.pow y n) x, O.mul_assoc]
      _ = O.mul (O.mul (O.toCommRing.pow x n) x) (O.mul (O.toCommRing.pow y n) y) := (O.mul_assoc ..).symm

private theorem domain_pow_pow (x : R) (a b : Nat) :
    O.toCommRing.pow (O.toCommRing.pow x a) b = O.toCommRing.pow x (a * b) := by
  induction b with
  | zero => simp [CommRing.pow]
  | succ b ih =>
    rw [CommRing.pow_succ, ih, Nat.mul_succ, O.toCommRing.pow_add]

private theorem domain_pow_even_nonneg (x : R) (k : Nat) :
    O.le O.zero (O.toCommRing.pow x (2 * k)) := by
  have hx2 : O.toCommRing.pow x 2 = O.mul x x := by simp [CommRing.pow, O.one_mul]
  have h : O.toCommRing.pow x (2 * k) = O.toCommRing.pow (O.mul x x) k := by
    rw [← hx2, domain_pow_pow]
  rw [h]
  exact domain_pow_nonneg (O.sq_nonneg x) k

/-! ### Typed composable chains and coordinate-free rectangular dyadic Schatten-`2^m` cycle lock -/

inductive CycleChain : Obj → Obj → Nat → Type (max w v) where
  | single : ∀ {i j}, Hom i j → CycleChain i j 1
  | cons : ∀ {i j k n}, Hom i j → CycleChain j k (n + 1) → CycleChain i k (n + 2)

def castChain {n m : Nat} {i' j' : Obj} (h : n = m) (c : CycleChain (Hom := Hom) i' j' n) :
    CycleChain (Hom := Hom) i' j' m := h ▸ c

def chainProd (A : StarAlgebroid O Obj Hom) : ∀ {i j n}, CycleChain (Hom := Hom) i j n → Hom i j
  | _, _, _, CycleChain.single X => X
  | _, _, _, CycleChain.cons X rest => A.mul X (chainProd A rest)

def chainSchattenProd (A : StarAlgebroid O Obj Hom) (m : Nat) :
    ∀ {i j n}, CycleChain (Hom := Hom) i j n → R
  | _, _, _, CycleChain.single X => A.schatten m X
  | _, _, _, CycleChain.cons X rest => O.mul (A.schatten m X) (chainSchattenProd A m rest)

theorem castChain_prod {i j : Obj} {n m : Nat} (h : n = m) (c : CycleChain (Hom := Hom) i j n) :
    A.chainProd (h ▸ c) = A.chainProd c := by
  subst h; rfl

theorem castChain_schattenProd (q : Nat) {i j : Obj} {n m : Nat} (h : n = m)
    (c : CycleChain (Hom := Hom) i j n) :
    A.chainSchattenProd q (h ▸ c) = A.chainSchattenProd q c := by
  subst h; rfl

theorem chainSchattenProd_nonneg (A : StarAlgebroid O Obj Hom) (m : Nat) :
    ∀ {i j n} (c : CycleChain (Hom := Hom) i j n), O.le O.zero (A.chainSchattenProd m c)
  | _, _, _, CycleChain.single X => A.schatten_nonneg m X
  | _, _, _, CycleChain.cons X rest =>
      O.mul_nonneg (A.schatten_nonneg m X) (chainSchattenProd_nonneg A m rest)

def altChain {i : Obj} (X Y : Hom i i) : (k : Nat) → CycleChain (Hom := Hom) i i (2 * (k + 1))
  | 0 => CycleChain.cons X (CycleChain.single Y)
  | k + 1 => CycleChain.cons X (CycleChain.cons Y (altChain X Y k))

theorem altChain_prod {i : Obj} (X Y : Hom i i) (k : Nat) :
    A.chainProd (altChain X Y k) = A.epow (A.mul X Y) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp [altChain, chainProd]
    rw [ih, ← A.mul_assoc]
    have hcomm : ∀ (Z : Hom i i) m, A.mul Z (A.epow Z m) = A.epow Z (m + 1) := by
      intro Z m
      induction m with
      | zero => rfl
      | succ m ihm => rw [epow_succ, ← A.mul_assoc, ihm]; rfl
    exact hcomm (A.mul X Y) k

theorem altChain_schattenProd (m : Nat) {i : Obj} (X Y : Hom i i) (k : Nat) :
    A.chainSchattenProd m (altChain X Y k) =
      O.mul (O.toCommRing.pow (A.schatten m X) (k + 1)) (O.toCommRing.pow (A.schatten m Y) (k + 1)) := by
  induction k with
  | zero =>
    dsimp [altChain, chainSchattenProd, CommRing.pow]
    rw [O.one_mul, O.one_mul]
  | succ k ih =>
    dsimp [altChain, chainSchattenProd]
    rw [ih, CommRing.pow_succ, CommRing.pow_succ]
    calc O.mul (A.schatten m X) (O.mul (A.schatten m Y)
            (O.mul (O.toCommRing.pow (A.schatten m X) (k + 1)) (O.toCommRing.pow (A.schatten m Y) (k + 1))))
        = O.mul (O.mul (A.schatten m X) (O.toCommRing.pow (A.schatten m X) (k + 1)))
                (O.mul (A.schatten m Y) (O.toCommRing.pow (A.schatten m Y) (k + 1))) := by
          rw [O.mul_assoc, ← O.mul_assoc (A.schatten m Y), O.mul_comm (A.schatten m Y) (O.toCommRing.pow (A.schatten m X) (k + 1)),
              O.mul_assoc (O.toCommRing.pow (A.schatten m X) (k + 1)), ← O.mul_assoc]
      _ = O.mul (O.mul (O.toCommRing.pow (A.schatten m X) (k + 1)) (A.schatten m X))
                (O.mul (O.toCommRing.pow (A.schatten m Y) (k + 1)) (A.schatten m Y)) := by
          rw [O.mul_comm (A.schatten m X), O.mul_comm (A.schatten m Y)]

def pairChain (A : StarAlgebroid O Obj Hom) :
    ∀ {i j k}, CycleChain (Hom := Hom) i j (2 * (k + 1)) → CycleChain (Hom := Hom) i j (k + 1)
  | _, _, 0, CycleChain.cons X (CycleChain.single Y) => CycleChain.single (A.mul X Y)
  | _, _, _ + 1, CycleChain.cons X (CycleChain.cons Y rest) => CycleChain.cons (A.mul X Y) (pairChain A rest)

theorem pairChain_prod (A : StarAlgebroid O Obj Hom) :
    ∀ {i j k} (c : CycleChain (Hom := Hom) i j (2 * (k + 1))),
    A.chainProd (A.pairChain c) = A.chainProd c
  | _, _, 0, CycleChain.cons _ (CycleChain.single _) => rfl
  | _, _, _ + 1, CycleChain.cons X (CycleChain.cons Y rest) => by
      change A.mul (A.mul X Y) (A.chainProd (A.pairChain rest)) = A.mul X (A.mul Y (A.chainProd rest))
      rw [pairChain_prod A rest, A.mul_assoc]

theorem schatten_mul_bound {m : Nat} (hm : 1 ≤ m)
    (ih : ∀ {i} (c : CycleChain (Hom := Hom) i i (2 ^ m)),
      O.le (O.toCommRing.pow (A.tr (A.chainProd c)) (2 ^ m)) (A.chainSchattenProd m c))
    {i j k : Obj} (X : Hom i j) (Y : Hom j k) :
    O.le (O.toCommRing.pow (A.schatten m (A.mul X Y)) (2 ^ m))
         (O.mul (O.toCommRing.pow (A.schatten (m + 1) X) (2 ^ (m - 1)))
                (O.toCommRing.pow (A.schatten (m + 1) Y) (2 ^ (m - 1)))) := by
  cases m with
  | zero => omega
  | succ m =>
    have hhalf_pos : 1 ≤ 2 ^ m := Nat.pow_pos (by omega)
    let h := 2 ^ m - 1
    have h2 : 2 * (h + 1) = 2 ^ (m + 1) := by
      have : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    have hS_eq : A.schatten (m + 1) (A.mul X Y) =
        A.tr (A.epow (A.mul (A.mul (A.adj X) X) (A.mul Y (A.adj Y))) h) := by
      dsimp [schatten]
      rw [A.adj_mul, A.mul_assoc (A.adj Y), ← A.mul_assoc (A.adj X) X Y]
      exact A.tr_epow_sandwich Y (A.mul (A.adj X) X) h
    let c := altChain (A.mul (A.adj X) X) (A.mul Y (A.adj Y)) h
    have hc := ih (h2 ▸ c)
    have hprod_eq : A.chainProd (h2 ▸ c) = A.epow (A.mul (A.mul (A.adj X) X) (A.mul Y (A.adj Y))) h := by
      rw [A.castChain_prod h2 c]
      exact A.altChain_prod _ _ h
    have hsp_eq : A.chainSchattenProd (m + 1) (h2 ▸ c) =
        O.mul (O.toCommRing.pow (A.schatten (m + 1) (A.mul (A.adj X) X)) (2 ^ m))
              (O.toCommRing.pow (A.schatten (m + 1) (A.mul Y (A.adj Y))) (2 ^ m)) := by
      rw [A.castChain_schattenProd (m + 1) h2 c]
      have h1 := A.altChain_schattenProd (m + 1) (A.mul (A.adj X) X) (A.mul Y (A.adj Y)) h
      have hh1 : h + 1 = 2 ^ m := by omega
      exact h1.trans (by rw [hh1])
    rw [hprod_eq, hsp_eq, ← hS_eq] at hc
    have hSX : A.schatten (m + 1) (A.mul (A.adj X) X) = A.schatten (m + 2) X := by
      dsimp [schatten]
      have hadj : A.adj (A.mul (A.adj X) X) = A.mul (A.adj X) X := by rw [A.adj_mul, A.adj_adj]
      rw [hadj, A.epow_mul_epow_self]
      congr 2
      have : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    have hSY : A.schatten (m + 1) (A.mul Y (A.adj Y)) = A.schatten (m + 2) Y := by
      dsimp [schatten]
      have hadj : A.adj (A.mul Y (A.adj Y)) = A.mul Y (A.adj Y) := by rw [A.adj_mul, A.adj_adj]
      rw [hadj, A.epow_mul_epow_self]
      have hidx : 2 * (2 ^ m - 1) + 1 = 2 ^ (m + 1) - 1 := by
        have : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      rw [hidx]
      exact A.tr_epow_conj_shift Y (A.adj Y) (2 ^ (m + 1) - 1)
    rw [hSX, hSY] at hc
    simpa using hc

private theorem pairChain_schatten_bound (A : StarAlgebroid O Obj Hom) {m : Nat} (hm : 1 ≤ m)
    (ih : ∀ {i} (c : CycleChain (Hom := Hom) i i (2 ^ m)),
      O.le (O.toCommRing.pow (A.tr (A.chainProd c)) (2 ^ m)) (A.chainSchattenProd m c)) :
    ∀ {i j k} (c : CycleChain (Hom := Hom) i j (2 * (k + 1))),
      O.le (O.toCommRing.pow (A.chainSchattenProd m (A.pairChain c)) (2 ^ m))
           (O.toCommRing.pow (A.chainSchattenProd (m + 1) c) (2 ^ (m - 1)))
  | _, _, 0, CycleChain.cons X (CycleChain.single Y) => by
      dsimp [pairChain, chainSchattenProd]
      rw [domain_pow_mul]
      exact A.schatten_mul_bound hm ih X Y
  | _, _, _ + 1, CycleChain.cons X (CycleChain.cons Y rest) => by
      change O.le (O.toCommRing.pow (O.mul (A.schatten m (A.mul X Y)) (A.chainSchattenProd m (A.pairChain rest))) (2 ^ m))
                  (O.toCommRing.pow (O.mul (A.schatten (m + 1) X) (O.mul (A.schatten (m + 1) Y) (A.chainSchattenProd (m + 1) rest))) (2 ^ (m - 1)))
      rw [domain_pow_mul, domain_pow_mul, domain_pow_mul]
      have h1 := A.schatten_mul_bound hm ih X Y
      have h2 := pairChain_schatten_bound A hm ih rest
      have hnon1 := domain_pow_nonneg (A.schatten_nonneg m (A.mul X Y)) (2 ^ m)
      have hm1 := O.mul_le_mul_of_nonneg_left hnon1 h2
      have hm2 : O.le (O.mul (O.toCommRing.pow (A.schatten m (A.mul X Y)) (2 ^ m))
                             (O.toCommRing.pow (A.chainSchattenProd (m + 1) rest) (2 ^ (m - 1))))
                      (O.mul (O.mul (O.toCommRing.pow (A.schatten (m + 1) X) (2 ^ (m - 1)))
                                    (O.toCommRing.pow (A.schatten (m + 1) Y) (2 ^ (m - 1))))
                             (O.toCommRing.pow (A.chainSchattenProd (m + 1) rest) (2 ^ (m - 1)))) := by
        rw [O.mul_comm (O.toCommRing.pow (A.schatten m (A.mul X Y)) (2 ^ m)),
            O.mul_comm (O.mul _ _)]
        exact O.mul_le_mul_of_nonneg_left
          (domain_pow_nonneg (A.chainSchattenProd_nonneg (m + 1) rest) (2 ^ (m - 1))) h1
      have hcomb := O.le_trans hm1 hm2
      rw [O.mul_assoc] at hcomb
      exact hcomb

theorem dyadic_cycle_lock : ∀ (m : Nat), 1 ≤ m →
    ∀ {i} (c : CycleChain (Hom := Hom) i i (2 ^ m)),
      O.le (O.toCommRing.pow (A.tr (A.chainProd c)) (2 ^ m)) (A.chainSchattenProd m c) := by
  intro m
  induction m with
  | zero => intro hm; omega
  | succ m ih =>
    intro _
    cases m with
    | zero =>
      intro i c
      cases c with
      | cons X rest =>
        cases rest with
        | single Y =>
          dsimp [chainProd, chainSchattenProd, CommRing.pow]
          rw [O.one_mul, A.schatten_one, A.schatten_one]
          exact A.tr_cauchy_schwarz X Y
    | succ m =>
      intro i c
      have hm1 : 1 ≤ m + 1 := by omega
      have hih : ∀ {j} (c0 : CycleChain (Hom := Hom) j j (2 ^ (m + 1))),
          O.le (O.toCommRing.pow (A.tr (A.chainProd c0)) (2 ^ (m + 1))) (A.chainSchattenProd (m + 1) c0) :=
        fun c0 => ih hm1 c0
      have hp : 1 ≤ 2 ^ (m + 1) := Nat.pow_pos (by omega)
      let k := 2 ^ (m + 1) - 1
      have h2k : 2 * (k + 1) = 2 ^ (m + 2) := by
        have : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      let c' : CycleChain (Hom := Hom) i i (2 * (k + 1)) := h2k.symm ▸ c
      have hprod_c' : A.chainProd c' = A.chainProd c := A.castChain_prod h2k.symm c
      have hsp_c' : A.chainSchattenProd (m + 2) c' = A.chainSchattenProd (m + 2) c :=
        A.castChain_schattenProd (m + 2) h2k.symm c
      have hk1 : k + 1 = 2 ^ (m + 1) := by omega
      let pc : CycleChain (Hom := Hom) i i (2 ^ (m + 1)) := hk1 ▸ A.pairChain c'
      have hpc_prod : A.chainProd pc = A.chainProd c := by
        rw [A.castChain_prod hk1 (A.pairChain c'), A.pairChain_prod, hprod_c']
      have hpc_sp : A.chainSchattenProd (m + 1) pc = A.chainSchattenProd (m + 1) (A.pairChain c') :=
        A.castChain_schattenProd (m + 1) hk1 (A.pairChain c')
      have hstep1 := hih pc
      rw [hpc_prod, hpc_sp] at hstep1
      have hstep2 := A.pairChain_schatten_bound hm1 hih c'
      rw [hsp_c'] at hstep2
      have hq_even : 2 ^ (m + 1) = 2 * (2 ^ m) := by rw [Nat.pow_succ, Nat.mul_comm]
      have hlhs_nonneg : O.le O.zero (O.toCommRing.pow (A.tr (A.chainProd c)) (2 ^ (m + 1))) := by
        rw [hq_even]; exact domain_pow_even_nonneg (A.tr (A.chainProd c)) (2 ^ m)
      have hpow_step := domain_pow_le_pow hlhs_nonneg hstep1 (2 ^ (m + 1))
      have hcomb := O.le_trans hpow_step hstep2
      rw [domain_pow_pow] at hcomb
      have hexp : 2 ^ (m + 1) * 2 ^ (m + 1) = 2 ^ (m + 2) * 2 ^ m := by
        have h1 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
        have h2 : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        calc 2 ^ (m + 1) * 2 ^ (m + 1)
            = 2 ^ (m + 1) * (2 * 2 ^ m) := by rw [← h1]
          _ = (2 * 2 ^ (m + 1)) * 2 ^ m := by rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ (m + 1)) 2]
          _ = 2 ^ (m + 2) * 2 ^ m := by rw [h2]
      rw [hexp, ← domain_pow_pow] at hcomb
      have h2m_pos : 1 ≤ 2 ^ m := Nat.pow_pos (by omega)
      have h2m2_even : 2 ^ (m + 2) = 2 * (2 ^ (m + 1)) := by rw [Nat.pow_succ, Nat.mul_comm]
      have hbase_nonneg : O.le O.zero (O.toCommRing.pow (A.tr (A.chainProd c)) (2 ^ (m + 2))) := by
        have he := domain_pow_even_nonneg (O := O) (A.tr (A.chainProd c)) (2 ^ (m + 1))
        rw [← h2m2_even] at he
        exact he
      exact domain_le_of_pow_le hbase_nonneg (A.chainSchattenProd_nonneg (m + 2) c) h2m_pos hcomb

/-! ### Non-commutative coordinate-free Gram square-root uniqueness and dyadic power/pair equality -/

theorem abstract_gram_root (hf : A.Faithful) {i j k : Obj}
    (X : Hom j i) (Z : Hom k i)
    (hsq : A.mul (A.mul (A.adj X) X) (A.mul (A.adj X) X) =
           A.mul (A.mul (A.adj Z) Z) (A.mul (A.adj Z) Z)) :
    A.mul (A.adj X) X = A.mul (A.adj Z) Z := by
  let U := A.mul (A.adj X) X
  let V := A.mul (A.adj Z) Z
  have hU : A.adj U = U := by rw [A.adj_mul, A.adj_adj]
  have hV : A.adj V = V := by rw [A.adj_mul, A.adj_adj]
  let D := (A.mod i i).sub U V
  have hD : A.adj D = D := by
    unfold D RModule.sub
    rw [A.adj_add, A.adj_neg, hU, hV]
  -- 1. `tr(D U D) = tr((X D)* (X D)) ≥ 0` and `tr(D V D) = tr((Z D)* (Z D)) ≥ 0`
  have hDUD : A.tr (A.mul D (A.mul U D)) = A.tr (A.mul (A.adj (A.mul X D)) (A.mul X D)) := by
    rw [A.adj_mul, hD, A.mul_assoc D (A.adj X) (A.mul X D), ← A.mul_assoc (A.adj X) X D]
  have hDVD : A.tr (A.mul D (A.mul V D)) = A.tr (A.mul (A.adj (A.mul Z D)) (A.mul Z D)) := by
    rw [A.adj_mul, hD, A.mul_assoc D (A.adj Z) (A.mul Z D), ← A.mul_assoc (A.adj Z) Z D]
  have hzero_sum : O.add (A.tr (A.mul D (A.mul U D))) (A.tr (A.mul D (A.mul V D))) = O.zero := by
    have expD : ∀ W : Hom i i,
        A.tr (A.mul D (A.mul W D)) =
          O.add (O.add (A.tr (A.mul U (A.mul W U))) (O.neg (A.tr (A.mul U (A.mul W V)))))
                (O.add (O.neg (A.tr (A.mul V (A.mul W U)))) (A.tr (A.mul V (A.mul W V)))) := by
      intro W
      unfold D RModule.sub
      rw [A.mul_add_right, A.mul_neg_right, A.mul_add_left,
          A.mul_add_right, A.mul_add_right,
          A.mul_neg_left, A.mul_neg_left, A.mul_neg_right, A.mul_neg_right]
      have hneg_neg : ∀ x : Hom i i, (A.mod i i).neg ((A.mod i i).neg x) = x := fun x => by
        symm; exact (A.mod i i).neg_eq_of_add_eq_zero ((A.mod i i).add_left_neg x)
      rw [hneg_neg, A.tr_add, A.tr_add, A.tr_add, A.tr_neg, A.tr_neg]
    rw [expD U, expD V]
    let tA := A.tr (A.mul U (A.mul V V))
    let tB := A.tr (A.mul (A.mul U U) V)
    have c1 : A.tr (A.mul U (A.mul U U)) = tA := by rw [hsq]
    have c2 : A.tr (A.mul U (A.mul U V)) = tB := by rw [← A.mul_assoc]
    have c3 : A.tr (A.mul V (A.mul U U)) = tB := by rw [A.tr_cyc]
    have c4 : A.tr (A.mul V (A.mul U V)) = tA := by rw [A.tr_cyc, A.mul_assoc]
    have c5 : A.tr (A.mul U (A.mul V U)) = tB := by
      rw [A.tr_cyc U (A.mul V U), A.mul_assoc V U U, A.tr_cyc V (A.mul U U)]
    have c6 : A.tr (A.mul U (A.mul V V)) = tA := rfl
    have c7 : A.tr (A.mul V (A.mul V U)) = tA := by
      rw [A.tr_cyc V (A.mul V U), A.mul_assoc V U V, A.tr_cyc V (A.mul U V), A.mul_assoc U V V]
    have c8 : A.tr (A.mul V (A.mul V V)) = tB := by rw [← hsq, A.tr_cyc]
    rw [c1, c2, c3, c4, c5, c6, c7, c8]
    -- `((tA - tB) + (-tB + tA)) + ((tB - tA) + (-tA + tB)) = 0`
    have hpair : ∀ x y : R,
        O.add (O.add (O.add x (O.neg y)) (O.add (O.neg y) x))
              (O.add (O.add y (O.neg x)) (O.add (O.neg x) y)) = O.zero := fun x y => by
      have p1 : O.add (O.add x (O.neg y)) (O.add y (O.neg x)) = O.zero := by
        rw [O.add_assoc x (O.neg y), ← O.add_assoc (O.neg y) y, O.add_left_neg, O.zero_add, O.toCommRing.add_right_neg]
      have p2 : O.add (O.add (O.neg y) x) (O.add (O.neg x) y) = O.zero := by
        rw [O.add_comm (O.neg y) x, O.add_comm (O.neg x) y]; exact p1
      calc O.add (O.add (O.add x (O.neg y)) (O.add (O.neg y) x))
                 (O.add (O.add y (O.neg x)) (O.add (O.neg x) y))
          = O.add (O.add (O.add x (O.neg y)) (O.add y (O.neg x)))
                  (O.add (O.add (O.neg y) x) (O.add (O.neg x) y)) := by
            rw [O.add_assoc (O.add x (O.neg y)), ← O.add_assoc (O.add (O.neg y) x) (O.add y (O.neg x)),
                O.add_comm (O.add (O.neg y) x) (O.add y (O.neg x)),
                O.add_assoc (O.add y (O.neg x)) (O.add (O.neg y) x), ← O.add_assoc]
        _ = O.zero := by rw [p1, p2, O.zero_add]
    exact hpair tA tB
  rw [hDUD, hDVD] at hzero_sum
  have ⟨hXD0, hZD0⟩ := O.eq_zero_of_add_nonneg (A.tr_pos (A.mul X D)) (A.tr_pos (A.mul Z D)) hzero_sum
  have hXD : A.mul X D = (A.mod j i).zero := hf (A.mul X D) hXD0
  have hZD : A.mul Z D = (A.mod k i).zero := hf (A.mul Z D) hZD0
  have hUD : A.mul U D = (A.mod i i).zero := by
    unfold U; rw [A.mul_assoc, hXD, A.mul_zero_right]
  have hVD : A.mul V D = (A.mod i i).zero := by
    unfold V; rw [A.mul_assoc, hZD, A.mul_zero_right]
  have hD2 : A.mul D D = (A.mod i i).zero := by
    change A.mul ((A.mod i i).sub U V) D = (A.mod i i).zero
    unfold RModule.sub
    rw [A.mul_add_left, A.mul_neg_left, hUD, hVD]
    have hzneg : (A.mod i i).neg (A.mod i i).zero = (A.mod i i).zero := by
      symm; exact (A.mod i i).neg_eq_of_add_eq_zero ((A.mod i i).zero_add _)
    rw [hzneg, (A.mod i i).zero_add]
  have hD0 : D = (A.mod i i).zero := by
    apply hf D
    rw [hD, hD2]
    have := A.tr_smul O.zero (A.mod i i).zero
    rw [(A.mod i i).zero_smul, O.toCommRing.zero_mul] at this
    exact this
  exact (A.mod i i).sub_eq_zero_iff U V |>.1 hD0

theorem abstract_dyadic_root (hf : A.Faithful) {i j k : Obj}
    (X : Hom j i) (Z : Hom k i) :
    ∀ m : Nat,
      A.epow (A.mul (A.adj X) X) (2 ^ m - 1) = A.epow (A.mul (A.adj Z) Z) (2 ^ m - 1) →
      A.mul (A.adj X) X = A.mul (A.adj Z) Z := by
  intro m
  induction m with
  | zero => intro h; exact h
  | succ m ih =>
    intro h
    apply ih
    have hUadj : A.adj (A.mul (A.adj X) X) = A.mul (A.adj X) X := by rw [A.adj_mul, A.adj_adj]
    have hVadj : A.adj (A.mul (A.adj Z) Z) = A.mul (A.adj Z) Z := by rw [A.adj_mul, A.adj_adj]
    have hp : 1 ≤ 2 ^ m := Nat.pow_pos (by omega)
    have h2 : 2 ^ (m + 1) - 1 = (2 ^ m - 1) + (2 ^ m - 1) + 1 := by
      have : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
      omega
    rw [h2, ← A.epow_add, ← A.epow_add] at h
    cases m with
    | zero =>
      exact A.abstract_gram_root hf X Z h
    | succ m =>
      have hpm : 1 ≤ 2 ^ m := Nat.pow_pos (by omega)
      have h2m : 2 ^ (m + 1) - 1 = (2 ^ m - 1) + (2 ^ m - 1) + 1 := by
        have : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
        omega
      let X' := A.epow (A.mul (A.adj X) X) (2 ^ m - 1)
      let Z' := A.epow (A.mul (A.adj Z) Z) (2 ^ m - 1)
      have hX'adj : A.adj X' = X' := by rw [A.adj_epow, hUadj]
      have hZ'adj : A.adj Z' = Z' := by rw [A.adj_epow, hVadj]
      have hUX : A.epow (A.mul (A.adj X) X) (2 ^ (m + 1) - 1) = A.mul (A.adj X') X' := by
        rw [h2m, ← A.epow_add, hX'adj]
      have hVZ : A.epow (A.mul (A.adj Z) Z) (2 ^ (m + 1) - 1) = A.mul (A.adj Z') Z' := by
        rw [h2m, ← A.epow_add, hZ'adj]
      rw [hUX, hVZ] at h ⊢
      exact A.abstract_gram_root hf X' Z' h

/-! ### Coupled dyadic power & pair ladder (`power_equality` & `pair_equality`, division-free!) -/

theorem sym_diff_identity {i : Obj} (X : Hom i i) :
    O.mul (O.add O.one O.one) (O.toCommRing.sub (A.tr (A.mul (A.adj X) X)) (A.tr (A.mul X X))) =
      A.tr (A.mul (A.adj ((A.mod i i).sub X (A.adj X))) ((A.mod i i).sub X (A.adj X))) := by
  unfold RModule.sub
  rw [A.adj_add, A.adj_neg, A.adj_adj, A.mul_add_left, A.mul_add_right, A.mul_add_right,
      A.mul_neg_left, A.mul_neg_right, A.mul_neg_left, A.mul_neg_right]
  have hneg_neg : ∀ w : Hom i i, (A.mod i i).neg ((A.mod i i).neg w) = w := fun w => by
    symm; exact (A.mod i i).neg_eq_of_add_eq_zero ((A.mod i i).add_left_neg w)
  rw [hneg_neg, A.tr_add, A.tr_add, A.tr_add, A.tr_neg, A.tr_neg]
  have h1 : A.tr (A.mul X (A.adj X)) = A.tr (A.mul (A.adj X) X) := A.tr_cyc X (A.adj X)
  have h2 : A.tr (A.mul (A.adj X) (A.adj X)) = A.tr (A.mul X X) := by
    have := A.tr_adj (A.mul X X); rw [A.adj_mul] at this; exact this
  rw [h1, h2]
  unfold CommRing.sub
  rw [O.toCommRing.right_distrib, O.one_mul]
  let a := A.tr (A.mul (A.adj X) X)
  let b := A.tr (A.mul X X)
  change O.add (O.add a (O.neg b)) (O.add a (O.neg b)) =
         O.add (O.add a (O.neg b)) (O.add (O.neg b) a)
  rw [O.add_comm (O.neg b) a]

theorem pair_diff_identity {i : Obj} (Y W : Hom i i) (hY : A.adj Y = Y) (hW : A.adj W = W) :
    O.toCommRing.sub
      (O.add (A.tr (A.mul Y Y)) (A.tr (A.mul W W)))
      (O.mul (O.add O.one O.one) (A.tr (A.mul Y W))) =
      A.tr (A.mul (A.adj ((A.mod i i).sub Y W)) ((A.mod i i).sub Y W)) := by
  unfold RModule.sub
  rw [A.adj_add, A.adj_neg, hY, hW, A.mul_add_left, A.mul_add_right, A.mul_add_right,
      A.mul_neg_left, A.mul_neg_right, A.mul_neg_left, A.mul_neg_right]
  have hneg_neg : ∀ z : Hom i i, (A.mod i i).neg ((A.mod i i).neg z) = z := fun z => by
    symm; exact (A.mod i i).neg_eq_of_add_eq_zero ((A.mod i i).add_left_neg z)
  rw [hneg_neg, A.tr_add, A.tr_add, A.tr_add, A.tr_neg, A.tr_neg, A.tr_cyc W Y]
  unfold CommRing.sub
  rw [O.toCommRing.right_distrib, O.one_mul, O.toCommRing.neg_add]
  let a := A.tr (A.mul Y Y)
  let b := A.tr (A.mul W W)
  let c := A.tr (A.mul Y W)
  change O.add (O.add a b) (O.add (O.neg c) (O.neg c)) =
         O.add (O.add a (O.neg c)) (O.add (O.neg c) b)
  rw [O.add_assoc a b, ← O.add_assoc b (O.neg c) (O.neg c), O.add_comm b (O.neg c),
      O.add_assoc (O.neg c) b (O.neg c), O.add_comm b (O.neg c), ← O.add_assoc a (O.neg c)]

private theorem epow_double {i : Obj} (X : Hom i i) (m : Nat) :
    A.epow (A.mul X X) (2 ^ m - 1) = A.epow X (2 ^ (m + 1) - 1) := by
  rw [A.epow_mul_epow_self]
  congr 1
  have hp : 1 ≤ 2 ^ m := Nat.pow_pos (by omega)
  have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
  omega

theorem power_and_pair_lock : ∀ (m : Nat) {i : Obj},
    (∀ X : Hom i i,
      O.le (A.tr (A.epow X (2 ^ (m + 1) - 1))) (A.tr (A.epow (A.mul (A.adj X) X) (2 ^ m - 1)))) ∧
    (∀ Y W : Hom i i, A.adj Y = Y → A.adj W = W →
      O.le (O.mul (O.add O.one O.one) (A.tr (A.epow (A.mul Y W) (2 ^ m - 1))))
           (O.add (A.tr (A.epow Y (2 ^ (m + 1) - 1))) (A.tr (A.epow W (2 ^ (m + 1) - 1))))) := by
  intro m
  induction m with
  | zero =>
    intro i
    constructor
    · intro X
      have hdiff := A.sym_diff_identity X
      have hpos : O.le O.zero (O.mul (O.add O.one O.one) (O.toCommRing.sub (A.tr (A.mul (A.adj X) X)) (A.tr (A.mul X X)))) := by
        rw [hdiff]; exact A.tr_pos _
      exact (O.sub_nonneg_iff ..).1 (O.nonneg_of_mul_pos_nonneg O.two_pos hpos)
    · intro Y W hY hW
      have hdiff := A.pair_diff_identity Y W hY hW
      have hpos : O.le O.zero (O.toCommRing.sub (O.add (A.tr (A.mul Y Y)) (A.tr (A.mul W W)))
                                                (O.mul (O.add O.one O.one) (A.tr (A.mul Y W)))) := by
        rw [hdiff]; exact A.tr_pos _
      exact (O.sub_nonneg_iff ..).1 hpos
  | succ m ih =>
    intro i
    have ⟨ihP, ihQ⟩ := ih (i := i)
    constructor
    · intro X
      let N := A.mul (A.adj X) X
      let M := A.mul X (A.adj X)
      have hN : A.adj N = N := by rw [A.adj_mul, A.adj_adj]
      have hM : A.adj M = M := by rw [A.adj_mul, A.adj_adj]
      have hstep1 := ihP (A.mul X X)
      rw [A.epow_double X (m + 1)] at hstep1
      have hrot : A.tr (A.epow (A.mul (A.adj (A.mul X X)) (A.mul X X)) (2 ^ m - 1)) =
                  A.tr (A.epow (A.mul N M) (2 ^ m - 1)) := by
        rw [A.adj_mul, A.mul_assoc (A.adj X), ← A.mul_assoc (A.adj X) X X]
        exact A.tr_epow_sandwich X N (2 ^ m - 1)
      rw [hrot] at hstep1
      have hstep2 := ihQ N M hN hM
      have hMN : A.tr (A.epow M (2 ^ (m + 1) - 1)) = A.tr (A.epow N (2 ^ (m + 1) - 1)) :=
        A.tr_epow_conj_shift X (A.adj X) (2 ^ (m + 1) - 1)
      rw [hMN] at hstep2
      have h2eq : O.add (A.tr (A.epow N (2 ^ (m + 1) - 1))) (A.tr (A.epow N (2 ^ (m + 1) - 1))) =
                  O.mul (O.add O.one O.one) (A.tr (A.epow N (2 ^ (m + 1) - 1))) := by
        rw [O.toCommRing.right_distrib, O.one_mul]
      rw [h2eq] at hstep2
      have hle2 := O.le_of_mul_pos_le O.two_pos hstep2
      exact O.le_trans hstep1 hle2
    · intro Y W hY hW
      have hY2 : A.adj (A.mul Y Y) = A.mul Y Y := by rw [A.adj_mul, hY]
      have hW2 : A.adj (A.mul W W) = A.mul W W := by rw [A.adj_mul, hW]
      have hstep1 := ihP (A.mul Y W)
      have hrot : A.tr (A.epow (A.mul (A.adj (A.mul Y W)) (A.mul Y W)) (2 ^ m - 1)) =
                  A.tr (A.epow (A.mul (A.mul Y Y) (A.mul W W)) (2 ^ m - 1)) := by
        rw [A.adj_mul, hY, hW, A.mul_assoc W]
        have h1 : A.mul W (A.mul Y (A.mul Y W)) = A.mul (A.adj W) (A.mul (A.mul Y Y) W) := by
          rw [hW, A.mul_assoc Y Y W]
        rw [h1]
        have h2 := A.tr_epow_sandwich W (A.mul Y Y) (2 ^ m - 1)
        rw [hW] at h2
        rw [hW]
        exact h2
      rw [hrot] at hstep1
      have hstep2 := ihQ (A.mul Y Y) (A.mul W W) hY2 hW2
      rw [A.epow_double Y (m + 1), A.epow_double W (m + 1)] at hstep2
      have h2step1 := O.mul_le_mul_of_nonneg_left O.two_pos.1 hstep1
      exact O.le_trans h2step1 hstep2

theorem abstract_power_lock (m : Nat) {i : Obj} (X : Hom i i) :
    O.le (A.tr (A.epow X (2 ^ (m + 1) - 1))) (A.tr (A.epow (A.mul (A.adj X) X) (2 ^ m - 1))) :=
  (A.power_and_pair_lock m).1 X

theorem abstract_pair_lock (m : Nat) {i : Obj} (Y W : Hom i i) (hY : A.adj Y = Y) (hW : A.adj W = W) :
    O.le (O.mul (O.add O.one O.one) (A.tr (A.epow (A.mul Y W) (2 ^ m - 1))))
         (O.add (A.tr (A.epow Y (2 ^ (m + 1) - 1))) (A.tr (A.epow W (2 ^ (m + 1) - 1)))) :=
  (A.power_and_pair_lock m).2 Y W hY hW

theorem power_and_pair_equality (hf : A.Faithful) : ∀ (m : Nat) {i : Obj},
    (∀ X : Hom i i,
      A.tr (A.epow X (2 ^ (m + 1) - 1)) = A.tr (A.epow (A.mul (A.adj X) X) (2 ^ m - 1)) ↔
      (A.mul (A.adj X) X = A.mul X (A.adj X) ∧ A.adj (A.epow X (2 ^ m - 1)) = A.epow X (2 ^ m - 1))) ∧
    (∀ {j k} (B : Hom j i) (C : Hom k i),
      O.mul (O.add O.one O.one) (A.tr (A.epow (A.mul (A.mul (A.adj B) B) (A.mul (A.adj C) C)) (2 ^ m - 1))) =
      O.add (A.tr (A.epow (A.mul (A.adj B) B) (2 ^ (m + 1) - 1)))
            (A.tr (A.epow (A.mul (A.adj C) C) (2 ^ (m + 1) - 1))) ↔
      A.mul (A.adj B) B = A.mul (A.adj C) C) := by
  intro m
  induction m with
  | zero =>
    intro i
    constructor
    · intro X
      constructor
      · intro heq
        have heq' : A.tr (A.mul X X) = A.tr (A.mul (A.adj X) X) := heq
        have hdiff := A.sym_diff_identity X
        rw [heq', O.toCommRing.sub_self, O.toCommRing.mul_zero] at hdiff
        have hsym : X = A.adj X := (A.mod i i).sub_eq_zero_iff X (A.adj X) |>.1 (hf _ hdiff.symm)
        exact ⟨by rw [← hsym], hsym.symm⟩
      · intro ⟨_, hsym⟩
        dsimp [epow] at hsym ⊢
        rw [hsym]
    · intro j k B C
      let Y := A.mul (A.adj B) B
      let W := A.mul (A.adj C) C
      have hY : A.adj Y = Y := by rw [A.adj_mul, A.adj_adj]
      have hW : A.adj W = W := by rw [A.adj_mul, A.adj_adj]
      constructor
      · intro heq
        have heq' : O.mul (O.add O.one O.one) (A.tr (A.mul Y W)) =
                    O.add (A.tr (A.mul Y Y)) (A.tr (A.mul W W)) := heq
        have hdiff := A.pair_diff_identity Y W hY hW
        rw [heq', O.toCommRing.sub_self] at hdiff
        exact (A.mod i i).sub_eq_zero_iff Y W |>.1 (hf _ hdiff.symm)
      · intro heq
        dsimp [epow]
        rw [heq, O.toCommRing.right_distrib, O.one_mul]
  | succ m ih =>
    intro i
    have ⟨ihP, ihQ⟩ := ih (i := i)
    have normal_epow : ∀ (X : Hom i i), A.mul (A.adj X) X = A.mul X (A.adj X) →
        ∀ k, A.epow (A.mul (A.adj X) X) k = A.mul (A.adj (A.epow X k)) (A.epow X k) := by
      intro X hnorm k
      have hcomm_adj : ∀ t, A.mul (A.epow X t) (A.adj X) = A.mul (A.adj X) (A.epow X t) := by
        intro t; induction t with
        | zero => exact hnorm.symm
        | succ t iht =>
          rw [epow_succ, A.mul_assoc, hnorm.symm, ← A.mul_assoc, iht, A.mul_assoc]
      have hcomm_adj2 : ∀ t, A.mul (A.adj (A.epow X t)) (A.adj X) = A.mul (A.adj X) (A.adj (A.epow X t)) := by
        intro t
        rw [← A.adj_mul, ← A.adj_mul]
        congr 1
        have hmove : ∀ s, A.mul X (A.epow X s) = A.epow X (s + 1) := by
          intro s; induction s with | zero => rfl | succ s ihs => rw [epow_succ, ← A.mul_assoc, ihs]; rfl
        rw [hmove t, epow_succ]
      induction k with
      | zero => rfl
      | succ k ihk =>
        rw [epow_succ, epow_succ, A.adj_mul, ihk]
        calc A.mul (A.mul (A.adj (A.epow X k)) (A.epow X k)) (A.mul (A.adj X) X)
            = A.mul (A.adj (A.epow X k)) (A.mul (A.epow X k) (A.mul (A.adj X) X)) := A.mul_assoc ..
          _ = A.mul (A.adj (A.epow X k)) (A.mul (A.mul (A.epow X k) (A.adj X)) X) := by
              congr 1; rw [← A.mul_assoc]
          _ = A.mul (A.adj (A.epow X k)) (A.mul (A.mul (A.adj X) (A.epow X k)) X) := by
              rw [hcomm_adj k]
          _ = A.mul (A.mul (A.adj (A.epow X k)) (A.adj X)) (A.mul (A.epow X k) X) := by
              rw [A.mul_assoc (A.adj X), ← A.mul_assoc]
          _ = A.mul (A.mul (A.adj X) (A.adj (A.epow X k))) (A.mul (A.epow X k) X) := by
              rw [hcomm_adj2 k]
    constructor
    · intro X
      let N := A.mul (A.adj X) X
      let M := A.mul X (A.adj X)
      have hN : A.adj N = N := by rw [A.adj_mul, A.adj_adj]
      have hM : A.adj M = M := by rw [A.adj_mul, A.adj_adj]
      constructor
      · intro heq
        have h1 := A.abstract_power_lock m (A.mul X X)
        rw [A.epow_double X (m + 1)] at h1
        have hrot : A.tr (A.epow (A.mul (A.adj (A.mul X X)) (A.mul X X)) (2 ^ m - 1)) =
                    A.tr (A.epow (A.mul N M) (2 ^ m - 1)) := by
          rw [A.adj_mul, A.mul_assoc (A.adj X), ← A.mul_assoc (A.adj X) X X]
          exact A.tr_epow_sandwich X N (2 ^ m - 1)
        rw [hrot] at h1
        have h2 := A.abstract_pair_lock m N M hN hM
        have hMN : A.tr (A.epow M (2 ^ (m + 1) - 1)) = A.tr (A.epow N (2 ^ (m + 1) - 1)) :=
          A.tr_epow_conj_shift X (A.adj X) (2 ^ (m + 1) - 1)
        rw [hMN] at h2
        have h2eq : O.add (A.tr (A.epow N (2 ^ (m + 1) - 1))) (A.tr (A.epow N (2 ^ (m + 1) - 1))) =
                    O.mul (O.add O.one O.one) (A.tr (A.epow N (2 ^ (m + 1) - 1))) := by
          rw [O.toCommRing.right_distrib, O.one_mul]
        rw [h2eq] at h2
        have h2' := O.le_of_mul_pos_le O.two_pos h2
        have hmid_eq : A.tr (A.epow (A.mul N M) (2 ^ m - 1)) = A.tr (A.epow N (2 ^ (m + 1) - 1)) :=
          O.le_antisymm h2' (heq ▸ h1)
        have h1_eq : A.tr (A.epow (A.mul X X) (2 ^ (m + 1) - 1)) =
                     A.tr (A.epow (A.mul (A.adj (A.mul X X)) (A.mul X X)) (2 ^ m - 1)) := by
          rw [A.epow_double X (m + 1), hrot, hmid_eq, heq]
        have h2_eq : O.mul (O.add O.one O.one) (A.tr (A.epow (A.mul N M) (2 ^ m - 1))) =
                     O.add (A.tr (A.epow N (2 ^ (m + 1) - 1))) (A.tr (A.epow M (2 ^ (m + 1) - 1))) := by
          rw [hmid_eq, hMN, h2eq]
        have hM_gram : M = A.mul (A.adj (A.adj X)) (A.adj X) := by rw [A.adj_adj]
        rw [hM_gram] at h2_eq
        have hnorm : N = M := by
          have := (ihQ X (A.adj X)).1 h2_eq
          rw [← hM_gram] at this; exact this
        have ⟨_, hsym2⟩ := (ihP (A.mul X X)).1 h1_eq
        rw [A.epow_double X m] at hsym2
        exact ⟨hnorm, hsym2⟩
      · intro ⟨hnorm, hsym⟩
        have hp : 1 ≤ 2 ^ (m + 1) := Nat.pow_pos (by omega)
        have h2 : 2 ^ (m + 2) - 1 = (2 ^ (m + 1) - 1) + (2 ^ (m + 1) - 1) + 1 := by
          have : 2 ^ (m + 2) = 2 ^ (m + 1) + 2 ^ (m + 1) := by rw [Nat.pow_succ]; omega
          omega
        rw [h2, ← A.epow_add, normal_epow X hnorm (2 ^ (m + 1) - 1), hsym]
    · intro j k B C
      let Y := A.mul (A.adj B) B
      let W := A.mul (A.adj C) C
      have hY : A.adj Y = Y := by rw [A.adj_mul, A.adj_adj]
      have hW : A.adj W = W := by rw [A.adj_mul, A.adj_adj]
      constructor
      · intro heq
        have h1 := A.abstract_power_lock m (A.mul Y W)
        have hrot : A.tr (A.epow (A.mul (A.adj (A.mul Y W)) (A.mul Y W)) (2 ^ m - 1)) =
                    A.tr (A.epow (A.mul (A.mul Y Y) (A.mul W W)) (2 ^ m - 1)) := by
          rw [A.adj_mul, hY, hW, A.mul_assoc W]
          have h1' : A.mul W (A.mul Y (A.mul Y W)) = A.mul (A.adj W) (A.mul (A.mul Y Y) W) := by
            rw [hW, A.mul_assoc Y Y W]
          rw [h1']
          have h2' := A.tr_epow_sandwich W (A.mul Y Y) (2 ^ m - 1)
          rw [hW] at h2'
          rw [hW]
          exact h2'
        rw [hrot] at h1
        have hY2 : A.adj (A.mul Y Y) = A.mul Y Y := by rw [A.adj_mul, hY]
        have hW2 : A.adj (A.mul W W) = A.mul W W := by rw [A.adj_mul, hW]
        have h2 := A.abstract_pair_lock m (A.mul Y Y) (A.mul W W) hY2 hW2
        rw [A.epow_double Y (m + 1), A.epow_double W (m + 1)] at h2
        have h2step1 := O.mul_le_mul_of_nonneg_left O.two_pos.1 h1
        have h2_eq : O.mul (O.add O.one O.one) (A.tr (A.epow (A.mul (A.mul Y Y) (A.mul W W)) (2 ^ m - 1))) =
                     O.add (A.tr (A.epow (A.mul Y Y) (2 ^ (m + 1) - 1)))
                           (A.tr (A.epow (A.mul W W) (2 ^ (m + 1) - 1))) := by
          rw [A.epow_double Y (m + 1), A.epow_double W (m + 1)]
          exact O.le_antisymm h2 (heq ▸ h2step1)
        have hYsq : A.mul Y Y = A.mul (A.adj Y) Y := by rw [hY]
        have hWsq : A.mul W W = A.mul (A.adj W) W := by rw [hW]
        rw [hYsq, hWsq] at h2_eq
        have hsq_eq := (ihQ Y W).1 h2_eq
        rw [← hYsq, ← hWsq] at hsq_eq
        exact A.abstract_gram_root hf B C hsq_eq
      · intro heq
        rw [heq, A.epow_double W (m + 1), O.toCommRing.right_distrib, O.one_mul]

theorem abstract_power_equality (hf : A.Faithful) (m : Nat) {i : Obj} (X : Hom i i) :
    A.tr (A.epow X (2 ^ (m + 1) - 1)) = A.tr (A.epow (A.mul (A.adj X) X) (2 ^ m - 1)) ↔
    (A.mul (A.adj X) X = A.mul X (A.adj X) ∧ A.adj (A.epow X (2 ^ m - 1)) = A.epow X (2 ^ m - 1)) :=
  (A.power_and_pair_equality hf m).1 X

theorem abstract_pair_equality (hf : A.Faithful) (m : Nat) {i j k : Obj} (B : Hom j i) (C : Hom k i) :
    O.mul (O.add O.one O.one) (A.tr (A.epow (A.mul (A.mul (A.adj B) B) (A.mul (A.adj C) C)) (2 ^ m - 1))) =
    O.add (A.tr (A.epow (A.mul (A.adj B) B) (2 ^ (m + 1) - 1)))
          (A.tr (A.epow (A.mul (A.adj C) C) (2 ^ (m + 1) - 1))) ↔
    A.mul (A.adj B) B = A.mul (A.adj C) C :=
  (A.power_and_pair_equality hf m).2 B C

end StarAlgebroid

/-! ### Exact typed homomorphism: rectangular matrices over any `OrderedDomain R` instantiate `StarAlgebroid` + `Faithful` -/

abbrev Mat (R : Type u) (m n : Nat) := Fin m → Fin n → R

namespace Mat

variable {R : Type u} (O : OrderedDomain R)

def finSumF {n : Nat} (f : Fin n → R) : R :=
  O.toCommRing.finSum n (fun k => if hk : k < n then f ⟨k, hk⟩ else O.zero)

theorem finSumF_congr {n : Nat} {f g : Fin n → R} (h : ∀ i, f i = g i) :
    finSumF O f = finSumF O g := by
  apply O.toCommRing.finSum_congr
  intro k hk
  simp only [hk, ↓reduceDIte, h]

theorem finSumF_add {n : Nat} (f g : Fin n → R) :
    finSumF O (fun i => O.add (f i) (g i)) = O.add (finSumF O f) (finSumF O g) := by
  unfold finSumF
  rw [← O.toCommRing.finSum_add]
  apply O.toCommRing.finSum_congr
  intro k hk; simp [hk]

theorem finSumF_smul {n : Nat} (r : R) (f : Fin n → R) :
    finSumF O (fun i => O.mul r (f i)) = O.mul r (finSumF O f) := by
  unfold finSumF
  have h1 := O.toCommRing.finSum_mul_right n (fun k => if hk : k < n then f ⟨k, hk⟩ else O.zero) r
  rw [O.mul_comm] at h1
  rw [h1]
  apply O.toCommRing.finSum_congr
  intro k hk
  simp only [hk, ↓reduceDIte, O.mul_comm]

theorem finSumF_swap {m n : Nat} (f : Fin m → Fin n → R) :
    finSumF O (fun i => finSumF O (fun j => f i j)) =
    finSumF O (fun j => finSumF O (fun i => f i j)) := by
  unfold finSumF
  have hgen : ∀ (a b : Nat) (g : Nat → Nat → R),
      O.toCommRing.finSum a (fun i => O.toCommRing.finSum b (fun j => g i j)) =
      O.toCommRing.finSum b (fun j => O.toCommRing.finSum a (fun i => g i j)) := by
    intro a b g
    induction a with
    | zero =>
      simp only [CommRing.finSum]
      symm
      induction b with
      | zero => rfl
      | succ b ihb => simp [CommRing.finSum, ihb, O.zero_add]
    | succ a iha =>
      simp only [CommRing.finSum, O.toCommRing.finSum_add, iha]
  let g : Nat → Nat → R := fun i j =>
    if hi : i < m then if hj : j < n then f ⟨i, hi⟩ ⟨j, hj⟩ else O.zero else O.zero
  have hL : O.toCommRing.finSum m (fun k => if hk : k < m then
      O.toCommRing.finSum n (fun j => if hj : j < n then f ⟨k, hk⟩ ⟨j, hj⟩ else O.zero) else O.zero) =
      O.toCommRing.finSum m (fun i => O.toCommRing.finSum n (fun j => g i j)) := by
    apply O.toCommRing.finSum_congr; intro i hi
    simp only [hi, ↓reduceDIte]
    apply O.toCommRing.finSum_congr; intro j hj
    simp only [g, hi, hj, ↓reduceDIte]
  have hR : O.toCommRing.finSum n (fun j => if hj : j < n then
      O.toCommRing.finSum m (fun i => if hi : i < m then f ⟨i, hi⟩ ⟨j, hj⟩ else O.zero) else O.zero) =
      O.toCommRing.finSum n (fun j => O.toCommRing.finSum m (fun i => g i j)) := by
    apply O.toCommRing.finSum_congr; intro j hj
    simp only [hj, ↓reduceDIte]
    apply O.toCommRing.finSum_congr; intro i hi
    simp only [g, hi, hj, ↓reduceDIte]
  rw [hL, hR, hgen m n g]

theorem finSumF_nonneg {n : Nat} {f : Fin n → R} (h : ∀ i, O.le O.zero (f i)) :
    O.le O.zero (finSumF O f) := by
  unfold finSumF
  have hgen : ∀ k (g : Nat → R), (∀ t, t < k → O.le O.zero (g t)) → O.le O.zero (O.toCommRing.finSum k g) := by
    intro k g hg
    induction k with
    | zero => exact O.le_refl O.zero
    | succ k ih =>
      exact O.add_nonneg (ih (fun t ht => hg t (Nat.lt_succ_of_lt ht))) (hg k (Nat.lt_succ_self k))
  exact hgen n _ (fun t ht => by simp only [ht, ↓reduceDIte]; exact h ⟨t, ht⟩)

theorem finSumF_eq_zero_iff_all {n : Nat} {f : Fin n → R} (h : ∀ i, O.le O.zero (f i)) :
    finSumF O f = O.zero → ∀ i, f i = O.zero := by
  unfold finSumF
  have hgen : ∀ k (g : Nat → R), (∀ t, t < k → O.le O.zero (g t)) →
      O.toCommRing.finSum k g = O.zero → ∀ t, t < k → g t = O.zero := by
    intro k g hg h0
    induction k with
    | zero => intro t ht; omega
    | succ k ih =>
      simp only [CommRing.finSum] at h0
      have hsum_nn : O.le O.zero (O.toCommRing.finSum k g) := by
        clear ih h0
        induction k with
        | zero => exact O.le_refl O.zero
        | succ k' ih' =>
          exact O.add_nonneg (ih' (fun t ht => hg t (by omega))) (hg k' (by omega))
      have ⟨hL, hR⟩ := O.eq_zero_of_add_nonneg hsum_nn (hg k (Nat.lt_succ_self k)) h0
      intro t ht
      by_cases htk : t = k
      · subst htk; exact hR
      · exact ih (fun s hs => hg s (Nat.lt_succ_of_lt hs)) hL t (by omega)
  intro h0 i
  have := hgen n _ (fun t ht => by simp only [ht, ↓reduceDIte]; exact h ⟨t, ht⟩) h0 i.1 i.2
  simpa [i.2] using this

def mmul {m n p : Nat} (A : Mat R m n) (B : Mat R n p) : Mat R m p :=
  fun i k => finSumF O (fun j => O.mul (A i j) (B j k))

def madj {m n : Nat} (A : Mat R m n) : Mat R n m := fun j i => A i j

def mtr {n : Nat} (A : Mat R n n) : R := finSumF O (fun i => A i i)

def matrixAlgebroid : StarAlgebroid O Nat (Mat R) where
  mod := fun m n => {
    zero := fun _ _ => O.zero
    add := fun A B i j => O.add (A i j) (B i j)
    neg := fun A i j => O.neg (A i j)
    smul := fun r A i j => O.mul r (A i j)
    add_assoc := fun A B C => funext fun i => funext fun j => O.add_assoc ..
    add_comm := fun A B => funext fun i => funext fun j => O.add_comm ..
    zero_add := fun A => funext fun i => funext fun j => O.zero_add ..
    add_left_neg := fun A => funext fun i => funext fun j => O.add_left_neg ..
    smul_add := fun r A B => funext fun i => funext fun j => O.left_distrib ..
    add_smul := fun r s A => funext fun i => funext fun j => O.toCommRing.right_distrib ..
    mul_smul := fun r s A => funext fun i => funext fun j => O.mul_assoc ..
    one_smul := fun A => funext fun i => funext fun j => O.one_mul ..
  }
  mul := fun A B => mmul O A B
  adj := fun A => madj A
  tr := fun A => mtr O A
  mul_assoc := fun A B C => funext fun i => funext fun l => by
    dsimp [mmul]
    have hL : finSumF O (fun k => O.mul (finSumF O (fun j => O.mul (A i j) (B j k))) (C k l)) =
              finSumF O (fun k => finSumF O (fun j => O.mul (O.mul (A i j) (B j k)) (C k l))) := by
      apply finSumF_congr
      intro k
      rw [O.mul_comm, ← finSumF_smul]
      exact finSumF_congr O (fun j => O.mul_comm (C k l) _)
    have hR : finSumF O (fun j => O.mul (A i j) (finSumF O (fun k => O.mul (B j k) (C k l)))) =
              finSumF O (fun j => finSumF O (fun k => O.mul (A i j) (O.mul (B j k) (C k l)))) := by
      apply finSumF_congr
      intro j
      exact (finSumF_smul O (A i j) _).symm
    rw [hL, hR, finSumF_swap]
    apply finSumF_congr; intro j
    apply finSumF_congr; intro k
    exact O.mul_assoc ..
  mul_add_left := fun A B C => funext fun i => funext fun k => by
    dsimp [mmul]
    rw [← finSumF_add]
    exact finSumF_congr O (fun j => O.toCommRing.right_distrib ..)
  mul_add_right := fun A B C => funext fun i => funext fun k => by
    dsimp [mmul]
    rw [← finSumF_add]
    exact finSumF_congr O (fun j => O.left_distrib ..)
  mul_smul_left := fun r A B => funext fun i => funext fun k => by
    dsimp [mmul]
    rw [← finSumF_smul]
    exact finSumF_congr O (fun j => O.mul_assoc ..)
  mul_smul_right := fun r A B => funext fun i => funext fun k => by
    dsimp [mmul]
    rw [← finSumF_smul]
    exact finSumF_congr O (fun j => by rw [← O.mul_assoc, O.mul_comm (A i j) r, O.mul_assoc])
  adj_adj := fun _ => rfl
  adj_mul := fun A B => funext fun k => funext fun i => by
    dsimp [mmul, madj]
    exact finSumF_congr O (fun j => O.mul_comm ..)
  adj_add := fun _ _ => rfl
  adj_smul := fun _ _ => rfl
  tr_add := fun A B => finSumF_add O _ _
  tr_smul := fun r A => finSumF_smul O r _
  tr_cyc := fun A B => by
    dsimp [mtr, mmul]
    rw [finSumF_swap]
    apply finSumF_congr; intro j
    apply finSumF_congr; intro i
    exact O.mul_comm ..
  tr_adj := fun _ => rfl
  tr_pos := fun A => by
    dsimp [mtr, mmul, madj]
    exact finSumF_nonneg O (fun j => finSumF_nonneg O (fun i => O.sq_nonneg (A i j)))

theorem matrixAlgebroid_faithful : (matrixAlgebroid O).Faithful := by
  intro m n A h0
  dsimp [matrixAlgebroid, mtr, mmul, madj] at h0
  have hj := finSumF_eq_zero_iff_all O (fun j => finSumF_nonneg O (fun i => O.sq_nonneg (A i j))) h0
  funext i; funext j
  have hi := finSumF_eq_zero_iff_all O (fun i' => O.sq_nonneg (A i' j)) (hj j) i
  cases O.eq_zero_of_mul_eq_zero hi with
  | inl h => exact h
  | inr h => exact h

end Mat

/-! ### Negative control: non-normal nilpotent 4-cycle attaining exact Schatten-4 equality -/

def nilpE12 : Mat Int 2 2 := fun i j => if i.1 = 0 ∧ j.1 = 1 then 1 else 0
def nilpE21 : Mat Int 2 2 := fun i j => if i.1 = 1 ∧ j.1 = 0 then 1 else 0

theorem nilpotent_4cycle_equality_not_normal :
    let Alg := Mat.matrixAlgebroid intOrderedDomain
    let c : StarAlgebroid.CycleChain (Hom := Mat Int) 2 2 4 :=
      StarAlgebroid.CycleChain.cons nilpE12
        (StarAlgebroid.CycleChain.cons nilpE21
          (StarAlgebroid.CycleChain.cons nilpE12
            (StarAlgebroid.CycleChain.single nilpE21)))
    intOrderedDomain.toCommRing.pow (Alg.tr (Alg.chainProd c)) 4 = Alg.chainSchattenProd 2 c ∧
    Alg.mul (Alg.adj nilpE12) nilpE12 ≠ Alg.mul nilpE12 (Alg.adj nilpE12) := by
  constructor
  · rfl
  · intro h
    have h00 := congrFun (congrFun h ⟨0, by omega⟩) ⟨0, by omega⟩
    change (0 : Int) = 1 at h00
    omega

/-! ## Section 3: Coordinate-Free `SelfAdjointShift` (Laurent-Jet Pencil & Block Hankel Kernels, `#248`) -/

structure SelfAdjointShift {R : Type u} {M : Type v} (C : CommRing R) (Mod : RModule C M)
    (SB : SymBilinear C Mod) where
  T : M → M
  map_add : ∀ x y, T (Mod.add x y) = Mod.add (T x) (T y)
  map_smul : ∀ r x, T (Mod.smul r x) = Mod.smul r (T x)
  selfAdj : ∀ x y, SB.B (T x) y = SB.B x (T y)

namespace SelfAdjointShift

variable {R : Type u} {M : Type v} {C : CommRing R} {Mod : RModule C M} {SB : SymBilinear C Mod}
variable (S : SelfAdjointShift C Mod SB)

def iterT : Nat → M → M
  | 0, x => x
  | k + 1, x => S.T (iterT k x)

theorem iterT_add (k : Nat) (x y : M) :
    S.iterT k (Mod.add x y) = Mod.add (S.iterT k x) (S.iterT k y) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [iterT, ih, S.map_add]

theorem iterT_smul (k : Nat) (r : R) (x : M) :
    S.iterT k (Mod.smul r x) = Mod.smul r (S.iterT k x) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [iterT, ih, S.map_smul]

theorem iterT_selfAdj (k : Nat) (x y : M) : SB.B (S.iterT k x) y = SB.B x (S.iterT k y) := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih =>
    simp only [iterT]
    rw [S.selfAdj, ih]
    have hshift : ∀ m z, S.iterT m (S.T z) = S.T (S.iterT m z) := by
      intro m z; induction m with | zero => rfl | succ m ihm => simp only [iterT, ihm]
    rw [hshift]

def krylov (d : Nat) (b : M) (v : Nat → R) : M :=
  Mod.msum (d + 1) (fun j => Mod.smul (v j) (S.iterT j b))

def hankelForm (d : Nat) (b : M) (v w : Nat → R) : R :=
  SB.B (S.krylov d b v) (S.krylov d b w)

theorem hankel_symm (d : Nat) (b : M) (v w : Nat → R) :
    S.hankelForm d b v w = S.hankelForm d b w v := SB.symm _ _

theorem distinct_eigenspace_orthogonal {O : OrderedDomain R}
    {Mod' : RModule O.toCommRing M} {SB' : SymBilinear O.toCommRing Mod'}
    (S' : SelfAdjointShift O.toCommRing Mod' SB')
    {u v : M} {p q : R} (hu : S'.T u = Mod'.smul p u) (hv : S'.T v = Mod'.smul q v)
    (hpq : p ≠ q) : SB'.B u v = O.zero := by
  have h1 : SB'.B (S'.T u) v = O.mul p (SB'.B u v) := by rw [hu, SB'.smul_left]
  have h2 : SB'.B u (S'.T v) = O.mul q (SB'.B u v) := by rw [hv, SB'.smul_right]
  have heq : O.mul p (SB'.B u v) = O.mul q (SB'.B u v) := by rw [← h1, ← h2, S'.selfAdj]
  have hsub : O.mul (O.toCommRing.sub p q) (SB'.B u v) = O.zero := by
    unfold CommRing.sub
    rw [O.toCommRing.right_distrib, O.toCommRing.neg_mul, heq, O.toCommRing.add_right_neg]
  cases O.eq_zero_of_mul_eq_zero hsub with
  | inl hpq0 => exact False.elim (hpq ((O.toCommRing.sub_eq_zero_iff p q).1 hpq0))
  | inr hb0 => exact hb0

/-! ### Pure-ring symmetric affine Laurent-jet pencil identity (`#248`) -/

theorem affine_pencil_symm {ι : Type u} (p : ι → R) (H Hplus : ι → ι → R)
    (hHsym : ∀ i j, H i j = H j i)
    (hshift : ∀ i j, C.add (Hplus i j) (C.mul (p i) (H i j)) = C.add (Hplus j i) (C.mul (p j) (H i j)))
    (x : R) (i j : ι) :
    C.sub (C.mul (C.sub x (p i)) (H i j)) (Hplus i j) =
    C.sub (C.mul (C.sub x (p j)) (H j i)) (Hplus j i) := by
  rw [hHsym j i]
  unfold CommRing.sub
  rw [C.right_distrib, C.right_distrib, C.neg_mul, C.neg_mul,
      C.add_assoc, C.add_assoc, ← C.neg_add, ← C.neg_add]
  congr 2
  rw [C.add_comm (C.mul (p i) (H i j)), C.add_comm (C.mul (p j) (H i j))]
  exact hshift i j

/-! ### Definite-layer Block Hankel kernel law, recursive generation, and Stieltjes shift -/

def shiftCoeff (v : Nat → R) : Nat → R
  | 0 => C.zero
  | j + 1 => v j

theorem krylov_shift (d : Nat) (b : M) (v : Nat → R) :
    S.krylov (d + 1) b (shiftCoeff (C := C) v) = S.T (S.krylov d b v) := by
  unfold krylov
  have hmsum_shift : ∀ n (f : Nat → M),
      Mod.msum (n + 1) (fun j => match j with | 0 => Mod.zero | k + 1 => f k) = Mod.msum n f := by
    intro n f
    induction n with
    | zero => simp [RModule.msum, Mod.zero_add]
    | succ n ih =>
      simp only [RModule.msum] at ih ⊢
      rw [ih]
  have h0 : Mod.smul C.zero (S.iterT 0 b) = Mod.zero := Mod.zero_smul _
  have h1 : ∀ n (f : Nat → M), S.T (Mod.msum n f) = Mod.msum n (fun j => S.T (f j)) := by
    intro n f
    induction n with
    | zero =>
      have hz := S.map_smul C.zero Mod.zero
      rw [Mod.zero_smul, Mod.zero_smul] at hz
      exact hz
    | succ n ih => simp only [RModule.msum, S.map_add, ih]
  rw [h1]
  have hstep : (fun j => Mod.smul (shiftCoeff (C := C) v j) (S.iterT j b)) =
      (fun j => match j with
        | 0 => Mod.zero
        | k + 1 => S.T (Mod.smul (v k) (S.iterT k b))) := by
    funext j
    cases j with
    | zero => exact h0
    | succ k => dsimp [shiftCoeff, iterT]; rw [S.map_smul]
  rw [hstep, hmsum_shift]

theorem hankel_psd {O : OrderedDomain R} (G : OrderedGramSpace O M)
    (S' : SelfAdjointShift O.toCommRing G.mod G.form) (d : Nat) (b : M) (v : Nat → R) :
    O.le O.zero (S'.hankelForm d b v v) := G.psd _

theorem hankel_kernel_law {O : OrderedDomain R} (G : OrderedGramSpace O M) (hani : G.Anisotropic)
    (S' : SelfAdjointShift O.toCommRing G.mod G.form) (d : Nat) (b : M) (v : Nat → R) :
    (S'.hankelForm d b v v = O.zero ↔ S'.krylov d b v = G.mod.zero) ∧
    (S'.krylov d b v = G.mod.zero ↔ ∀ w, S'.hankelForm d b v w = O.zero) := by
  constructor
  · constructor
    · intro h0; exact hani _ h0
    · intro hk; unfold hankelForm; rw [hk]; exact G.form.zero_left _
  · constructor
    · intro hk w; unfold hankelForm; rw [hk]; exact G.form.zero_left _
    · intro hall; exact hani _ (hall v)

theorem hankel_recursively_generated {O : OrderedDomain R} (G : OrderedGramSpace O M)
    (S' : SelfAdjointShift O.toCommRing G.mod G.form) (d : Nat) (b : M) (v : Nat → R)
    (hk : S'.krylov d b v = G.mod.zero) :
    S'.krylov (d + 1) b (shiftCoeff (C := O.toCommRing) v) = G.mod.zero := by
  rw [S'.krylov_shift, hk]
  have hz := S'.map_smul O.zero G.mod.zero
  rw [G.mod.zero_smul, G.mod.zero_smul] at hz
  exact hz

theorem stieltjes_shift_psd {O : OrderedDomain R} {M' : Type w}
    (G : OrderedGramSpace O M) (G' : OrderedGramSpace O M')
    (S' : SelfAdjointShift O.toCommRing G.mod G.form)
    (X : M → M') (hfact : ∀ u v, G.form.B (S'.T u) v = G'.form.B (X u) (X v))
    (d : Nat) (b : M) (v : Nat → R) :
    O.le O.zero (G.form.B (S'.T (S'.krylov d b v)) (S'.krylov d b v)) := by
  rw [hfact]
  exact G'.psd _

end SelfAdjointShift

/-! ## Section 4: Binary Quadratic Cone (`#258`), Floquet/Helicoid/Euler, Belyi Slack (`#240`), & Regime-I Wall -/

theorem binary_cone_nonneg_iff {R : Type u} (O : OrderedDomain R) (α β γ : R) :
    (∀ u v : R, O.le O.zero u → O.le O.zero v →
      O.le O.zero (O.add (O.add (O.mul α (O.mul u u)) (O.mul β (O.mul u v))) (O.mul γ (O.mul v v)))) ↔
    (O.le O.zero α ∧ O.le O.zero γ ∧
      (O.le O.zero β ∨ O.le (O.mul β β) (O.mul (O.mul (O.add O.one O.one) (O.add O.one O.one)) (O.mul α γ)))) := by
  let two := O.add O.one O.one
  let four := O.mul two two
  constructor
  · intro hall
    have hα : O.le O.zero α := by
      have h := hall O.one O.zero O.zero_lt_one.1 (O.le_refl O.zero)
      rw [O.one_mul, O.toCommRing.mul_one, O.toCommRing.mul_zero, O.toCommRing.mul_zero,
          O.toCommRing.mul_zero, O.toCommRing.add_zero, O.toCommRing.mul_zero, O.toCommRing.add_zero] at h
      exact h
    have hγ : O.le O.zero γ := by
      have h := hall O.zero O.one (O.le_refl O.zero) O.zero_lt_one.1
      rw [O.toCommRing.zero_mul, O.toCommRing.mul_zero, O.toCommRing.zero_mul, O.toCommRing.mul_zero,
          O.zero_add, O.zero_add, O.one_mul, O.toCommRing.mul_one] at h
      exact h
    refine ⟨hα, hγ, ?_⟩
    cases O.le_total O.zero β with
    | inl hβ => exact Or.inl hβ
    | inr hβ =>
      by_cases hβ0 : β = O.zero
      · exact Or.inl (hβ0 ▸ O.le_refl O.zero)
      · right
        have hnb_pos : O.lt O.zero (O.neg β) := O.neg_pos_of_neg ⟨hβ, hβ0⟩
        -- Evaluate at `u = 2γ - β > 0`, `v = 2α - β > 0` (entirely in `R`, zero division!)
        let u := O.add (O.mul two γ) (O.neg β)
        let v := O.add (O.mul two α) (O.neg β)
        have hu_pos : O.lt O.zero u :=
          O.add_pos_of_pos_of_nonneg hnb_pos (O.mul_nonneg O.two_pos.1 hγ) |> fun h => by
            rw [O.add_comm] at h; exact h
        have hv_pos : O.lt O.zero v :=
          O.add_pos_of_pos_of_nonneg hnb_pos (O.mul_nonneg O.two_pos.1 hα) |> fun h => by
            rw [O.add_comm] at h; exact h
        have hQ := hall u v hu_pos.1 hv_pos.1
        -- Exact ring identity: `Q(2γ-β, 2α-β) = (α + γ - β) * (4αγ - β^2)`
        have hsum_pos : O.lt O.zero (O.add (O.add α γ) (O.neg β)) :=
          O.add_pos_of_pos_of_nonneg hnb_pos (O.add_nonneg hα hγ) |> fun h => by
            rw [O.add_comm] at h; exact h
        have hident :
            O.add (O.add (O.mul α (O.mul u u)) (O.mul β (O.mul u v))) (O.mul γ (O.mul v v)) =
            O.mul (O.add (O.add α γ) (O.neg β)) (O.toCommRing.sub (O.mul four (O.mul α γ)) (O.mul β β)) := by
          -- Pure commutative ring expansion over `O.toCommRing`
          let nb := O.neg β
          have h2a : O.mul two α = O.add α α := by rw [O.toCommRing.right_distrib, O.one_mul]
          have h2g : O.mul two γ = O.add γ γ := by rw [O.toCommRing.right_distrib, O.one_mul]
          -- Expand `(x + y) * (z + w)`
          have expand2 : ∀ x y z w : R,
              O.mul (O.add x y) (O.add z w) =
                O.add (O.add (O.mul x z) (O.mul x w)) (O.add (O.mul y z) (O.mul y w)) := fun x y z w => by
            rw [O.toCommRing.right_distrib, O.left_distrib, O.left_distrib]
          have h1 : O.mul α (O.mul u u) =
              O.add (O.add (O.mul four (O.mul α (O.mul γ γ))) (O.mul four (O.mul α (O.mul γ nb))))
                    (O.mul α (O.mul nb nb)) := by
            unfold u
            rw [expand2, O.left_distrib, O.left_distrib, O.left_distrib]
            have t1 : O.mul α (O.mul (O.mul two γ) (O.mul two γ)) = O.mul four (O.mul α (O.mul γ γ)) := by
              calc O.mul α (O.mul (O.mul two γ) (O.mul two γ))
                  = O.mul α (O.mul (O.mul two two) (O.mul γ γ)) := by
                    congr 1; rw [O.mul_assoc, ← O.mul_assoc γ two γ, O.mul_comm γ two, O.mul_assoc two γ γ, ← O.mul_assoc]
                _ = O.mul four (O.mul α (O.mul γ γ)) := by
                    rw [← O.mul_assoc, O.mul_comm α four, O.mul_assoc]
            have t2 : O.add (O.mul α (O.mul (O.mul two γ) nb)) (O.mul α (O.mul nb (O.mul two γ))) =
                      O.mul four (O.mul α (O.mul γ nb)) := by
              rw [O.mul_comm nb (O.mul two γ)]
              have ha1 : O.mul α (O.mul (O.mul two γ) nb) = O.mul two (O.mul α (O.mul γ nb)) := by
                rw [O.mul_assoc two γ nb, ← O.mul_assoc α two, O.mul_comm α two, O.mul_assoc]
              rw [ha1]
              have h22 : O.add two two = four := by
                change O.add two two = O.mul two two
                rw [O.toCommRing.right_distrib, O.one_mul]
              rw [← O.toCommRing.right_distrib, h22]
            rw [t1, O.add_assoc (O.mul four _), ← O.add_assoc (O.mul α (O.mul (O.mul two γ) nb)), t2, ← O.add_assoc]
          have h3 : O.mul γ (O.mul v v) =
              O.add (O.add (O.mul four (O.mul γ (O.mul α α))) (O.mul four (O.mul γ (O.mul α nb))))
                    (O.mul γ (O.mul nb nb)) := by
            unfold v
            rw [expand2, O.left_distrib, O.left_distrib, O.left_distrib]
            have t1 : O.mul γ (O.mul (O.mul two α) (O.mul two α)) = O.mul four (O.mul γ (O.mul α α)) := by
              calc O.mul γ (O.mul (O.mul two α) (O.mul two α))
                  = O.mul γ (O.mul (O.mul two two) (O.mul α α)) := by
                    congr 1; rw [O.mul_assoc, ← O.mul_assoc α two α, O.mul_comm α two, O.mul_assoc two α α, ← O.mul_assoc]
                _ = O.mul four (O.mul γ (O.mul α α)) := by
                    rw [← O.mul_assoc, O.mul_comm γ four, O.mul_assoc]
            have t2 : O.add (O.mul γ (O.mul (O.mul two α) nb)) (O.mul γ (O.mul nb (O.mul two α))) =
                      O.mul four (O.mul γ (O.mul α nb)) := by
              rw [O.mul_comm nb (O.mul two α)]
              have ha1 : O.mul γ (O.mul (O.mul two α) nb) = O.mul two (O.mul γ (O.mul α nb)) := by
                rw [O.mul_assoc two α nb, ← O.mul_assoc γ two, O.mul_comm γ two, O.mul_assoc]
              rw [ha1]
              have h22 : O.add two two = four := by
                change O.add two two = O.mul two two
                rw [O.toCommRing.right_distrib, O.one_mul]
              rw [← O.toCommRing.right_distrib, h22]
            rw [t1, O.add_assoc (O.mul four _), ← O.add_assoc (O.mul γ (O.mul (O.mul two α) nb)), t2, ← O.add_assoc]
          have h2 : O.mul β (O.mul u v) =
              O.add (O.add (O.neg (O.mul four (O.mul α (O.mul γ nb))))
                           (O.neg (O.mul two (O.mul γ (O.mul nb nb)))))
                    (O.add (O.neg (O.mul two (O.mul α (O.mul nb nb))))
                           (O.neg (O.mul nb (O.mul nb nb)))) := by
            have hb_neg : β = O.neg nb := (O.toCommRing.neg_neg β).symm
            rw [hb_neg, O.toCommRing.neg_mul]
            unfold u v
            rw [expand2, O.left_distrib, O.left_distrib, O.left_distrib,
                O.toCommRing.neg_add, O.toCommRing.neg_add, O.toCommRing.neg_add]
            congr 1 <;> congr 1
            · congr 1
              calc O.mul nb (O.mul (O.mul two γ) (O.mul two α))
                  = O.mul nb (O.mul four (O.mul α γ)) := by
                    congr 1; rw [O.mul_assoc, ← O.mul_assoc γ two α, O.mul_comm γ two, O.mul_assoc two γ α,
                                 O.mul_comm γ α, ← O.mul_assoc]
                _ = O.mul four (O.mul α (O.mul γ nb)) := by
                    rw [O.mul_comm nb, O.mul_assoc four, O.mul_assoc α γ nb]
            · congr 1
              rw [O.mul_comm nb (O.mul (O.mul two γ) nb), O.mul_assoc (O.mul two γ) nb nb,
                  O.mul_assoc two γ (O.mul nb nb)]
            · congr 1
              rw [← O.mul_assoc nb nb (O.mul two α), O.mul_comm (O.mul nb nb) (O.mul two α),
                  O.mul_assoc two α (O.mul nb nb)]
          rw [h1, h2, h3]
          have hnb2 : O.mul nb nb = O.mul β β := O.toCommRing.neg_mul_neg β β
          have h4eq : O.mul four (O.mul γ (O.mul α nb)) = O.mul four (O.mul α (O.mul γ nb)) := by
            congr 1; rw [← O.mul_assoc, O.mul_comm γ α, O.mul_assoc]
          have h4gg' : O.mul four (O.mul α (O.mul γ γ)) = O.mul γ (O.mul four (O.mul α γ)) := by
            calc O.mul four (O.mul α (O.mul γ γ))
                = O.mul four (O.mul γ (O.mul α γ)) := by
                  congr 1; rw [← O.mul_assoc, O.mul_comm α γ, O.mul_assoc, O.mul_comm γ α]
              _ = O.mul γ (O.mul four (O.mul α γ)) := by
                  rw [← O.mul_assoc, O.mul_comm four γ, O.mul_assoc]
          have h4aa' : O.mul four (O.mul γ (O.mul α α)) = O.mul α (O.mul four (O.mul α γ)) := by
            calc O.mul four (O.mul γ (O.mul α α))
                = O.mul four (O.mul α (O.mul α γ)) := by
                  congr 1; rw [← O.mul_assoc, O.mul_comm γ α, O.mul_assoc, O.mul_comm γ α]
              _ = O.mul α (O.mul four (O.mul α γ)) := by
                  rw [← O.mul_assoc, O.mul_comm four α, O.mul_assoc]
          have h4nb' : O.mul four (O.mul α (O.mul γ nb)) = O.mul nb (O.mul four (O.mul α γ)) := by
            calc O.mul four (O.mul α (O.mul γ nb))
                = O.mul four (O.mul (O.mul α γ) nb) := by rw [O.mul_assoc α γ nb]
              _ = O.mul nb (O.mul four (O.mul α γ)) := by
                  rw [O.mul_comm (O.mul α γ) nb, ← O.mul_assoc four nb, O.mul_comm four nb, O.mul_assoc]
          rw [h4eq, h4gg', h4aa', h4nb', hnb2]
          -- Expand RHS `(α + γ + nb) * (4αγ - β^2)`
          let P := O.mul four (O.mul α γ)
          let Q2 := O.mul β β
          change O.add
            (O.add
              (O.add (O.add (O.mul γ P) (O.mul nb P)) (O.mul α Q2))
              (O.add (O.add (O.neg (O.mul nb P)) (O.neg (O.mul two (O.mul γ Q2))))
                     (O.add (O.neg (O.mul two (O.mul α Q2))) (O.neg (O.mul nb Q2)))))
            (O.add (O.add (O.mul α P) (O.mul nb P)) (O.mul γ Q2))
            = O.mul (O.add (O.add α γ) nb) (O.toCommRing.sub P Q2)
          have hrhs : O.mul (O.add (O.add α γ) nb) (O.toCommRing.sub P Q2) =
              O.add (O.add (O.add (O.mul α P) (O.mul γ P)) (O.mul nb P))
                    (O.add (O.add (O.neg (O.mul α Q2)) (O.neg (O.mul γ Q2))) (O.neg (O.mul nb Q2))) := by
            unfold CommRing.sub
            rw [O.left_distrib, O.toCommRing.mul_neg,
                O.toCommRing.right_distrib, O.toCommRing.right_distrib,
                O.toCommRing.right_distrib, O.toCommRing.right_distrib,
                O.toCommRing.neg_add, O.toCommRing.neg_add]
          rw [hrhs]
          -- Cancel `+ nb*P` with `- nb*P`, and simplify `α*Q2 - 2α*Q2 = -α*Q2` and `γ*Q2 - 2γ*Q2 = -γ*Q2`
          have hsub2 : ∀ x : R, O.add x (O.neg (O.mul two x)) = O.neg x := fun x => by
            have : O.mul two x = O.add x x := by rw [O.toCommRing.right_distrib, O.one_mul]
            rw [this, O.toCommRing.neg_add, ← O.add_assoc, O.toCommRing.add_right_neg, O.zero_add]
          -- Use `A = B ↔ A + (-B) = 0` or direct regrouping of 9 terms:
          let gP := O.mul γ P; let aP := O.mul α P; let nP := O.mul nb P
          let aQ := O.mul α Q2; let gQ := O.mul γ Q2; let nQ := O.mul nb Q2
          change O.add
            (O.add
              (O.add (O.add gP nP) aQ)
              (O.add (O.add (O.neg nP) (O.neg (O.mul two gQ)))
                     (O.add (O.neg (O.mul two aQ)) (O.neg nQ))))
            (O.add (O.add aP nP) gQ)
            = O.add (O.add (O.add aP gP) nP) (O.add (O.add (O.neg aQ) (O.neg gQ)) (O.neg nQ))
          have hmerge1 : O.add (O.add (O.add gP nP) aQ)
                               (O.add (O.add (O.neg nP) (O.neg (O.mul two gQ)))
                                      (O.add (O.neg (O.mul two aQ)) (O.neg nQ))) =
                         O.add (O.add gP (O.neg aQ)) (O.add (O.neg (O.mul two gQ)) (O.neg nQ)) := by
            have s1 : O.add (O.add gP nP) (O.add (O.neg nP) (O.neg (O.mul two gQ))) =
                      O.add gP (O.neg (O.mul two gQ)) := by
              rw [O.add_assoc gP nP, ← O.add_assoc nP (O.neg nP), O.toCommRing.add_right_neg, O.zero_add]
            have s2 : O.add aQ (O.add (O.neg (O.mul two aQ)) (O.neg nQ)) =
                      O.add (O.neg aQ) (O.neg nQ) := by
              rw [← O.add_assoc, hsub2 aQ]
            calc O.add (O.add (O.add gP nP) aQ)
                       (O.add (O.add (O.neg nP) (O.neg (O.mul two gQ)))
                              (O.add (O.neg (O.mul two aQ)) (O.neg nQ)))
                = O.add (O.add (O.add gP nP) (O.add (O.neg nP) (O.neg (O.mul two gQ))))
                        (O.add aQ (O.add (O.neg (O.mul two aQ)) (O.neg nQ))) := by
                  rw [O.add_assoc (O.add gP nP) aQ, ← O.add_assoc aQ (O.add (O.neg nP) _),
                      O.add_comm aQ (O.add (O.neg nP) _), O.add_assoc (O.add (O.neg nP) _) aQ, ← O.add_assoc]
              _ = O.add (O.add gP (O.neg (O.mul two gQ))) (O.add (O.neg aQ) (O.neg nQ)) := by
                  rw [s1, s2]
              _ = O.add (O.add gP (O.neg aQ)) (O.add (O.neg (O.mul two gQ)) (O.neg nQ)) := by
                  rw [O.add_assoc gP, ← O.add_assoc (O.neg (O.mul two gQ)) (O.neg aQ),
                      O.add_comm (O.neg (O.mul two gQ)) (O.neg aQ), O.add_assoc (O.neg aQ), ← O.add_assoc]
          rw [hmerge1]
          have s3 : O.add (O.add (O.neg (O.mul two gQ)) (O.neg nQ)) gQ =
                    O.add (O.neg gQ) (O.neg nQ) := by
            rw [O.add_comm (O.neg (O.mul two gQ)) (O.neg nQ), O.add_assoc,
                O.add_comm (O.neg (O.mul two gQ)) gQ, hsub2 gQ, O.add_comm]
          calc O.add (O.add (O.add gP (O.neg aQ)) (O.add (O.neg (O.mul two gQ)) (O.neg nQ)))
                     (O.add (O.add aP nP) gQ)
              = O.add (O.add (O.add gP (O.neg aQ)) (O.add aP nP))
                      (O.add (O.add (O.neg (O.mul two gQ)) (O.neg nQ)) gQ) := by
                rw [O.add_assoc (O.add gP (O.neg aQ)), ← O.add_assoc (O.add (O.neg (O.mul two gQ)) (O.neg nQ)) (O.add aP nP),
                    O.add_comm (O.add (O.neg (O.mul two gQ)) (O.neg nQ)) (O.add aP nP),
                    O.add_assoc (O.add aP nP), ← O.add_assoc]
            _ = O.add (O.add (O.add gP (O.neg aQ)) (O.add aP nP))
                      (O.add (O.neg gQ) (O.neg nQ)) := by rw [s3]
            _ = O.add (O.add (O.add aP gP) nP) (O.add (O.add (O.neg aQ) (O.neg gQ)) (O.neg nQ)) := by
                have e1 : O.add (O.add gP (O.neg aQ)) (O.add aP nP) =
                          O.add (O.add (O.add aP gP) nP) (O.neg aQ) := by
                  rw [O.add_comm gP (O.neg aQ), O.add_assoc (O.neg aQ) gP,
                      ← O.add_assoc gP aP nP, O.add_comm gP aP, O.add_comm (O.neg aQ)]
                rw [e1, O.add_assoc, ← O.add_assoc (O.neg aQ) (O.neg gQ) (O.neg nQ)]
        rw [hident] at hQ
        exact (O.sub_nonneg_iff (O.mul four (O.mul α γ)) (O.mul β β)).1
          (O.nonneg_of_mul_pos_nonneg hsum_pos hQ)
  · intro ⟨hα, hγ, hβ⟩ u v hu hv
    cases hβ with
    | inl hβ0 =>
      exact O.add_nonneg
        (O.add_nonneg (O.mul_nonneg hα (O.sq_nonneg u)) (O.mul_nonneg hβ0 (O.mul_nonneg hu hv)))
        (O.mul_nonneg hγ (O.sq_nonneg v))
    | inr hdisc =>
      by_cases hα0 : α = O.zero
      · subst hα0
        rw [O.toCommRing.zero_mul, O.toCommRing.mul_zero] at hdisc
        have hβ20 := O.le_antisymm hdisc (O.sq_nonneg β)
        have hβ0 : β = O.zero := by
          cases O.eq_zero_of_mul_eq_zero hβ20 with | inl h => exact h | inr h => exact h
        rw [hβ0, O.toCommRing.zero_mul, O.toCommRing.zero_mul, O.zero_add, O.zero_add]
        exact O.mul_nonneg hγ (O.sq_nonneg v)
      · have hα_pos : O.lt O.zero α := ⟨hα, fun e => hα0 e.symm⟩
        have h4α_pos : O.lt O.zero (O.mul four α) := O.mul_pos (O.mul_pos O.two_pos O.two_pos) hα_pos
        apply O.nonneg_of_mul_pos_nonneg h4α_pos
        -- Polarization: `4α (α u^2 + β u v + γ v^2) = (2α u + β v)^2 + (4αγ - β^2) v^2 ≥ 0`
        have hpol :
            O.mul (O.mul four α) (O.add (O.add (O.mul α (O.mul u u)) (O.mul β (O.mul u v))) (O.mul γ (O.mul v v))) =
            O.add (O.mul (O.add (O.mul two (O.mul α u)) (O.mul β v)) (O.add (O.mul two (O.mul α u)) (O.mul β v)))
                  (O.mul (O.toCommRing.sub (O.mul four (O.mul α γ)) (O.mul β β)) (O.mul v v)) := by
          unfold CommRing.sub
          have hL1 : O.mul (O.mul four α) (O.add (O.add (O.mul α (O.mul u u)) (O.mul β (O.mul u v))) (O.mul γ (O.mul v v))) =
              O.add (O.add (O.mul (O.mul four α) (O.mul α (O.mul u u))) (O.mul (O.mul four α) (O.mul β (O.mul u v))))
                    (O.mul (O.mul four α) (O.mul γ (O.mul v v))) := by
            rw [O.left_distrib, O.left_distrib]
          have hR1 : O.mul (O.add (O.mul two (O.mul α u)) (O.mul β v)) (O.add (O.mul two (O.mul α u)) (O.mul β v)) =
              O.add (O.add (O.mul (O.mul two (O.mul α u)) (O.mul two (O.mul α u)))
                           (O.mul (O.mul two (O.mul α u)) (O.mul β v)))
                    (O.add (O.mul (O.mul β v) (O.mul two (O.mul α u)))
                           (O.mul (O.mul β v) (O.mul β v))) := by
            rw [O.toCommRing.right_distrib, O.left_distrib, O.left_distrib]
          have hR2 : O.mul (O.add (O.mul four (O.mul α γ)) (O.neg (O.mul β β))) (O.mul v v) =
              O.add (O.mul (O.mul four (O.mul α γ)) (O.mul v v)) (O.neg (O.mul (O.mul β β) (O.mul v v))) := by
            rw [O.toCommRing.right_distrib, O.toCommRing.neg_mul]
          rw [hL1, hR1, hR2]
          have t1 : O.mul (O.mul four α) (O.mul α (O.mul u u)) =
                    O.mul (O.mul two (O.mul α u)) (O.mul two (O.mul α u)) := by
            have m4 : ∀ x y : R, O.mul (O.mul x x) (O.mul y y) = O.mul (O.mul x y) (O.mul x y) := fun x y => by
              calc O.mul (O.mul x x) (O.mul y y)
                  = O.mul x (O.mul x (O.mul y y)) := O.mul_assoc ..
                _ = O.mul x (O.mul (O.mul x y) y) := by rw [← O.mul_assoc x y y]
                _ = O.mul x (O.mul y (O.mul x y)) := by rw [O.mul_comm (O.mul x y) y]
                _ = O.mul (O.mul x y) (O.mul x y) := (O.mul_assoc ..).symm
            calc O.mul (O.mul four α) (O.mul α (O.mul u u))
                = O.mul four (O.mul (O.mul α α) (O.mul u u)) := by rw [O.mul_assoc, ← O.mul_assoc α α]
              _ = O.mul (O.mul two two) (O.mul (O.mul α u) (O.mul α u)) := by rw [m4 α u]
              _ = O.mul (O.mul two (O.mul α u)) (O.mul two (O.mul α u)) := m4 two (O.mul α u)
          have t2 : O.mul (O.mul four α) (O.mul β (O.mul u v)) =
                    O.add (O.mul (O.mul two (O.mul α u)) (O.mul β v))
                          (O.mul (O.mul β v) (O.mul two (O.mul α u))) := by
            rw [O.mul_comm (O.mul β v) (O.mul two (O.mul α u))]
            have hm : O.mul (O.mul two (O.mul α u)) (O.mul β v) = O.mul two (O.mul α (O.mul β (O.mul u v))) := by
              rw [O.mul_assoc two, O.mul_assoc α u, ← O.mul_assoc u β v, O.mul_comm u β, O.mul_assoc β u v]
            rw [hm]
            have h22 : O.add two two = four := by
              change O.add two two = O.mul two two; rw [O.toCommRing.right_distrib, O.one_mul]
            rw [← O.toCommRing.right_distrib, h22, O.mul_assoc]
          have t3 : O.mul (O.mul four α) (O.mul γ (O.mul v v)) =
                    O.mul (O.mul four (O.mul α γ)) (O.mul v v) := by
            rw [O.mul_assoc four α, ← O.mul_assoc α γ, ← O.mul_assoc four]
          have t4 : O.mul (O.mul β v) (O.mul β v) = O.mul (O.mul β β) (O.mul v v) := by
            rw [O.mul_assoc, ← O.mul_assoc v β v, O.mul_comm v β, O.mul_assoc β v v, ← O.mul_assoc]
          rw [t1, t2, t3, t4]
          let A1 := O.mul (O.mul two (O.mul α u)) (O.mul two (O.mul α u))
          let A2 := O.mul (O.mul two (O.mul α u)) (O.mul β v)
          let A3 := O.mul (O.mul β v) (O.mul two (O.mul α u))
          let B1 := O.mul (O.mul four (O.mul α γ)) (O.mul v v)
          let B2 := O.mul (O.mul β β) (O.mul v v)
          change O.add (O.add A1 (O.add A2 A3)) B1 =
                 O.add (O.add (O.add A1 A2) (O.add A3 B2)) (O.add B1 (O.neg B2))
          rw [O.add_assoc (O.add A1 A2) (O.add A3 B2), O.add_assoc A3 B2,
              O.add_comm B1 (O.neg B2), ← O.add_assoc B2 (O.neg B2), O.toCommRing.add_right_neg,
              O.zero_add, ← O.add_assoc (O.add A1 A2) A3 B1, O.add_assoc A1 A2 A3]
        rw [hpol]
        exact O.add_nonneg (O.sq_nonneg _)
          (O.mul_nonneg ((O.sub_nonneg_iff ..).2 hdisc) (O.sq_nonneg v))

/-! ### Floquet `SL₂` shear trace, Bézoutian circle test, escaping pair census, Cayley rotation band (`#258`) -/

structure Mat2 (R : Type u) where
  a11 : R
  a12 : R
  a21 : R
  a22 : R

def mat2Mul {R : Type u} (C : CommRing R) (A B : Mat2 R) : Mat2 R where
  a11 := C.add (C.mul A.a11 B.a11) (C.mul A.a12 B.a21)
  a12 := C.add (C.mul A.a11 B.a12) (C.mul A.a12 B.a22)
  a21 := C.add (C.mul A.a21 B.a11) (C.mul A.a22 B.a21)
  a22 := C.add (C.mul A.a21 B.a12) (C.mul A.a22 B.a22)

def mat2Tr {R : Type u} (C : CommRing R) (A : Mat2 R) : R := C.add A.a11 A.a22

def shearH {R : Type u} (C : CommRing R) (s : R) : Mat2 R := ⟨C.one, C.zero, s, C.one⟩

theorem floquet_shear_trace_identity (A B : Mat2 Int) (s : Int) :
    let C := intOrderedDomain.toCommRing
    let Ms := mat2Mul C (mat2Mul C (shearH C (-s)) A) (mat2Mul C (shearH C s) B)
    mat2Tr C Ms =
      mat2Tr C (mat2Mul C A B) +
      (A.a12 * (B.a11 - B.a22) + (A.a22 - A.a11) * B.a12) * s -
      A.a12 * B.a12 * (s * s) := by
  dsimp [mat2Mul, mat2Tr, shearH, intOrderedDomain]
  simp only [Int.one_mul, Int.zero_mul, Int.add_zero,
             Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.neg_mul]
  have e2 : s * A.a11 * B.a12 = A.a11 * B.a12 * s := by ac_rfl
  have e3 : s * A.a12 * B.a22 = A.a12 * B.a22 * s := by ac_rfl
  have e4 : A.a12 * (s * B.a11) = A.a12 * B.a11 * s := by ac_rfl
  have e5 : A.a22 * (s * B.a12) = A.a22 * B.a12 * s := by ac_rfl
  have e6 : s * A.a12 * (s * B.a12) = A.a12 * B.a12 * (s * s) := by ac_rfl
  rw [e2, e3, e4, e5, e6]
  omega

theorem floquet_bezoutian_circle_iff {R : Type u} (O : OrderedDomain R) (T : R) :
    let two := O.add O.one O.one
    (O.le O.zero (O.add two T) ∧ O.le O.zero (O.toCommRing.sub two T)) ↔
    O.le (O.mul T T) (O.mul two two) := by
  intro two
  have hfact : O.mul (O.add two T) (O.toCommRing.sub two T) =
               O.toCommRing.sub (O.mul two two) (O.mul T T) := by
    have hgen : ∀ x y : R, O.mul (O.add x y) (O.toCommRing.sub x y) =
        O.toCommRing.sub (O.mul x x) (O.mul y y) := fun x y => by
      unfold CommRing.sub
      rw [O.toCommRing.right_distrib, O.left_distrib, O.left_distrib, O.toCommRing.mul_neg,
          O.toCommRing.mul_neg, O.mul_comm y x, O.add_assoc, ← O.add_assoc (O.neg (O.mul x y)),
          O.add_left_neg, O.zero_add]
    exact hgen two T
  have hsq_lt : ∀ x y : R, O.le O.zero x → O.lt x y → O.lt (O.mul x x) (O.mul y y) := fun x y hx hxy => by
    have hsum : O.lt O.zero (O.add y x) :=
      O.add_pos_of_pos_of_nonneg (O.lt_of_le_of_lt hx hxy) hx
    have hdiff : O.lt O.zero (O.toCommRing.sub y x) :=
      ⟨(O.sub_nonneg_iff y x).2 hxy.1, fun e => hxy.2 ((O.toCommRing.sub_eq_zero_iff y x).1 e.symm).symm⟩
    have hm := O.mul_pos hsum hdiff
    have hfd : O.mul (O.add y x) (O.toCommRing.sub y x) = O.toCommRing.sub (O.mul y y) (O.mul x x) := by
      unfold CommRing.sub
      rw [O.toCommRing.right_distrib, O.left_distrib, O.left_distrib, O.toCommRing.mul_neg,
          O.toCommRing.mul_neg, O.mul_comm x y, O.add_assoc, ← O.add_assoc (O.neg (O.mul y x)),
          O.add_left_neg, O.zero_add]
    rw [hfd] at hm
    exact ⟨(O.sub_nonneg_iff ..).1 hm.1, fun e => hm.2 ((O.toCommRing.sub_eq_zero_iff ..).2 e.symm).symm⟩
  constructor
  · intro ⟨h1, h2⟩
    have hm := O.mul_nonneg h1 h2
    rw [hfact] at hm
    exact (O.sub_nonneg_iff ..).1 hm
  · intro hle
    have h4_pos : O.lt O.zero two := O.two_pos
    constructor
    · cases O.le_total O.zero (O.add two T) with
      | inl h => exact h
      | inr hneg =>
        by_cases h0 : O.add two T = O.zero
        · rw [h0]; exact O.le_refl O.zero
        · have hnt_gt : O.lt two (O.neg T) := by
            have h1 := O.add_le_add_right (O.neg T) hneg
            rw [O.zero_add, O.add_assoc, O.toCommRing.add_right_neg, O.toCommRing.add_zero] at h1
            refine ⟨h1, fun e => h0 ?_⟩
            have := congrArg (O.add T) e
            rw [O.toCommRing.add_right_neg, O.add_comm] at this
            exact this
          have hsq := hsq_lt two (O.neg T) h4_pos.1 hnt_gt
          rw [O.toCommRing.neg_mul_neg] at hsq
          exact False.elim (hsq.2 (O.le_antisymm hsq.1 hle))
    · cases O.le_total O.zero (O.toCommRing.sub two T) with
      | inl h => exact h
      | inr hneg =>
        by_cases h0 : O.toCommRing.sub two T = O.zero
        · rw [h0]; exact O.le_refl O.zero
        · have hlt : O.lt two T := by
            have h1 := O.add_le_add_right T hneg
            unfold CommRing.sub at h1
            rw [O.add_assoc, O.add_left_neg, O.toCommRing.add_zero, O.zero_add] at h1
            exact ⟨h1, fun e => h0 ((O.toCommRing.sub_eq_zero_iff two T).2 e)⟩
          have hsq := hsq_lt two T h4_pos.1 hlt
          exact False.elim (hsq.2 (O.le_antisymm hsq.1 hle))

theorem floquet_escaping_pair_census (traces : List Int) :
    let offCount := traces.foldl (fun acc T => acc + if 4 < T * T then 2 else 0) 0
    offCount = 2 * (traces.filter (fun T => decide (4 < T * T))).length := by
  have hgen : ∀ (l : List Int) (acc : Nat),
      l.foldl (fun a T => a + if 4 < T * T then 2 else 0) acc =
      acc + 2 * (l.filter (fun T => decide (4 < T * T))).length := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons T rest ih =>
      intro acc
      simp only [List.foldl_cons, List.filter_cons, ih]
      by_cases h : 4 < T * T
      · simp [h]; omega
      · simp [h]
  simpa using hgen traces 0

theorem cayley_two_rotation_band (p q s : Int) :
    0 ≤ 4 * ((p * q - 1) * (p * q - 1) - p * q * (s * s)) ↔
    p * q * (s * s) ≤ (p * q - 1) * (p * q - 1) := by
  omega

/-! ### Warped-helicoid Fibonacci norm recovery & Prime-phase Euler minimum (`#258`) -/

def fib : Nat → Int
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

theorem fib_add (m n : Nat) : fib (m + n + 1) = fib (m + 1) * fib (n + 1) + fib m * fib n := by
  induction n generalizing m with
  | zero => simp [fib]
  | succ n ih =>
    have hidx : m + (n + 1) + 1 = (m + 1) + n + 1 := by omega
    rw [hidx, ih (m + 1)]
    have hf2 : fib (m + 2) = fib (m + 1) + fib m := rfl
    have hfn : fib (n + 2) = fib (n + 1) + fib n := rfl
    rw [hf2, hfn, Int.add_mul, Int.mul_add]
    omega

theorem fib_sq_sum (m : Nat) : fib (m + 1) * fib (m + 1) + fib m * fib m = fib (2 * m + 1) := by
  have h := fib_add m m
  have h2m : m + m + 1 = 2 * m + 1 := by omega
  rw [h2m] at h
  exact h.symm

theorem warped_helicoid_norm_defect (R a x w b : Int) :
    let D := R * R + a * a
    let E0 := x * x + w * w
    let Ea_num := D * D * (x * x) + (w * D + b * (a * a)) * (w * D + b * (a * a))
    Ea_num - D * D * E0 = (a * a) * (2 * w * b * D + (a * a) * (b * b)) := by
  intro D E0 Ea_num
  dsimp only [Ea_num, E0]
  simp only [Int.add_mul, Int.mul_add]
  have t1 : (w * D) * (w * D) = D * D * (w * w) := by ac_rfl
  have t2 : (w * D) * (b * (a * a)) = (a * a) * (w * b * D) := by ac_rfl
  have t3 : (b * (a * a)) * (w * D) = (a * a) * (w * b * D) := by ac_rfl
  have t4 : (b * (a * a)) * (b * (a * a)) = (a * a) * ((a * a) * (b * b)) := by ac_rfl
  have t5 : (a * a) * (2 * w * b * D) = (a * a) * (w * b * D) + (a * a) * (w * b * D) := by
    have h2 : 2 * w * b * D = w * b * D + w * b * D := by
      have : 2 * w = w + w := by omega
      rw [this, Int.add_mul, Int.add_mul]
    rw [h2, Int.mul_add]
  rw [t1, t2, t3, t4, t5]
  omega

theorem warped_helicoid_fibonacci_recovery (R a b : Int) (m : Nat) :
    let D := R * R + a * a
    let Ea_num := D * D * (fib (m + 1) * fib (m + 1)) +
                  (fib m * D + b * (a * a)) * (fib m * D + b * (a * a))
    Ea_num - D * D * fib (2 * m + 1) = (a * a) * (2 * fib m * b * D + (a * a) * (b * b)) := by
  intro D Ea_num
  rw [← fib_sq_sum m]
  exact warped_helicoid_norm_defect R a (fib (m + 1)) (fib m) b

theorem prime_phase_euler_minimum {R : Type u} (O : OrderedDomain R)
    (r u v : R) (hr : O.lt O.zero r) (hunit : O.add (O.mul u u) (O.mul v v) = O.one) :
    O.toCommRing.sub
      (O.add (O.mul (O.toCommRing.sub O.one (O.mul r u)) (O.toCommRing.sub O.one (O.mul r u)))
             (O.mul (O.mul r v) (O.mul r v)))
      (O.mul (O.toCommRing.sub O.one r) (O.toCommRing.sub O.one r))
    = O.mul r (O.add (O.mul (O.toCommRing.sub O.one u) (O.toCommRing.sub O.one u)) (O.mul v v)) ∧
    (O.toCommRing.sub
      (O.add (O.mul (O.toCommRing.sub O.one (O.mul r u)) (O.toCommRing.sub O.one (O.mul r u)))
             (O.mul (O.mul r v) (O.mul r v)))
      (O.mul (O.toCommRing.sub O.one r) (O.toCommRing.sub O.one r)) = O.zero ↔
     u = O.one ∧ v = O.zero) := by
  -- Expand `(1 - ru)^2 + r^2 v^2 = 1 - 2ru + r^2(u^2+v^2) = 1 - 2ru + r^2`
  -- Subtract `(1 - r)^2 = 1 - 2r + r^2` to get `2r(1 - u) = r((1 - u)^2 + v^2)`!
  have hsq_sub : ∀ x y : R,
      O.mul (O.toCommRing.sub x y) (O.toCommRing.sub x y) =
      O.add (O.add (O.mul x x) (O.neg (O.add (O.mul x y) (O.mul x y)))) (O.mul y y) := fun x y => by
    unfold CommRing.sub
    rw [O.toCommRing.right_distrib, O.left_distrib, O.left_distrib,
        O.toCommRing.mul_neg, O.toCommRing.neg_mul, O.toCommRing.neg_mul_neg,
        O.mul_comm y x, O.toCommRing.neg_add, ← O.add_assoc, ← O.add_assoc]
  have h1 : O.add (O.mul (O.toCommRing.sub O.one (O.mul r u)) (O.toCommRing.sub O.one (O.mul r u)))
                  (O.mul (O.mul r v) (O.mul r v)) =
            O.add (O.add O.one (O.neg (O.add (O.mul r u) (O.mul r u)))) (O.mul r r) := by
    rw [hsq_sub, O.one_mul, O.one_mul]
    have hr2 : O.add (O.mul (O.mul r u) (O.mul r u)) (O.mul (O.mul r v) (O.mul r v)) = O.mul r r := by
      have e1 : O.mul (O.mul r u) (O.mul r u) = O.mul (O.mul r r) (O.mul u u) := by
        rw [O.mul_assoc, ← O.mul_assoc u r u, O.mul_comm u r, O.mul_assoc r u u, ← O.mul_assoc]
      have e2 : O.mul (O.mul r v) (O.mul r v) = O.mul (O.mul r r) (O.mul v v) := by
        rw [O.mul_assoc, ← O.mul_assoc v r v, O.mul_comm v r, O.mul_assoc r v v, ← O.mul_assoc]
      rw [e1, e2, ← O.left_distrib, hunit, O.toCommRing.mul_one]
    rw [O.add_assoc, hr2]
  have h2 : O.mul (O.toCommRing.sub O.one r) (O.toCommRing.sub O.one r) =
            O.add (O.add O.one (O.neg (O.add r r))) (O.mul r r) := by
    rw [hsq_sub, O.one_mul, O.one_mul]
  have h3 : O.add (O.mul (O.toCommRing.sub O.one u) (O.toCommRing.sub O.one u)) (O.mul v v) =
            O.add (O.add O.one O.one) (O.neg (O.add u u)) := by
    rw [hsq_sub, O.one_mul, O.one_mul, O.add_assoc, hunit, O.add_assoc,
        O.add_comm (O.neg (O.add u u)) O.one, ← O.add_assoc]
  have hid :
      O.toCommRing.sub
        (O.add (O.mul (O.toCommRing.sub O.one (O.mul r u)) (O.toCommRing.sub O.one (O.mul r u)))
               (O.mul (O.mul r v) (O.mul r v)))
        (O.mul (O.toCommRing.sub O.one r) (O.toCommRing.sub O.one r))
      = O.mul r (O.add (O.mul (O.toCommRing.sub O.one u) (O.toCommRing.sub O.one u)) (O.mul v v)) := by
    rw [h1, h2, h3]
    unfold CommRing.sub
    let x := O.add O.one (O.mul r r)
    let a := O.add (O.mul r u) (O.mul r u)
    let b := O.add r r
    have hL : O.add (O.add O.one (O.neg a)) (O.mul r r) = O.add x (O.neg a) := by
      unfold x; rw [O.add_assoc, O.add_comm (O.neg a), ← O.add_assoc]
    have hR : O.neg (O.add (O.add O.one (O.neg b)) (O.mul r r)) = O.add (O.neg x) b := by
      have hR0 : O.add (O.add O.one (O.neg b)) (O.mul r r) = O.add x (O.neg b) := by
        unfold x; rw [O.add_assoc, O.add_comm (O.neg b), ← O.add_assoc]
      rw [hR0, O.toCommRing.neg_add, O.toCommRing.neg_neg]
    have hRHS : O.mul r (O.add (O.add O.one O.one) (O.neg (O.add u u))) = O.add b (O.neg a) := by
      rw [O.left_distrib, O.left_distrib, O.toCommRing.mul_one, O.toCommRing.mul_neg, O.left_distrib]
    rw [hL, hR, hRHS, O.add_assoc x (O.neg a), ← O.add_assoc (O.neg a) (O.neg x),
        O.add_comm (O.neg a) (O.neg x), O.add_assoc (O.neg x) (O.neg a),
        ← O.add_assoc x (O.neg x), O.toCommRing.add_right_neg, O.zero_add, O.add_comm (O.neg a) b]
  refine ⟨hid, ?_⟩
  rw [hid]
  constructor
  · intro h0
    cases O.eq_zero_of_mul_eq_zero h0 with
    | inl hr0 => exact False.elim (hr.2 hr0.symm)
    | inr hsq0 =>
      have ⟨h1u, hv2⟩ := O.eq_zero_of_add_nonneg (O.sq_nonneg _) (O.sq_nonneg _) hsq0
      have hu1 : u = O.one := by
        cases O.eq_zero_of_mul_eq_zero h1u with
        | inl h => exact ((O.toCommRing.sub_eq_zero_iff O.one u).1 h).symm
        | inr h => exact ((O.toCommRing.sub_eq_zero_iff O.one u).1 h).symm
      have hv0 : v = O.zero := by
        cases O.eq_zero_of_mul_eq_zero hv2 with | inl h => exact h | inr h => exact h
      exact ⟨hu1, hv0⟩
  · intro ⟨hu1, hv0⟩
    rw [hu1, hv0, O.toCommRing.sub_self, O.toCommRing.zero_mul, O.zero_add, O.toCommRing.mul_zero]

/-! ### Belyi multipuncture nonnegative slack rigidity (`#240`) -/

def belyiPairSlack (e m : Nat) : Nat :=
  (e - Nat.gcd e m) + (if m ∣ e then 0 else m - Nat.gcd e m)

theorem belyiPairSlack_eq_zero_iff {e m : Nat} (he : 0 < e) (hm : 0 < m) :
    belyiPairSlack e m = 0 ↔ e = m := by
  unfold belyiPairSlack
  have hgle_e : Nat.gcd e m ≤ e := Nat.gcd_le_left m he
  have hgle_m : Nat.gcd e m ≤ m := Nat.gcd_le_right e hm
  constructor
  · intro h0
    have h1 : e - Nat.gcd e m = 0 := by omega
    have h2 : (if m ∣ e then 0 else m - Nat.gcd e m) = 0 := by omega
    have he_eq : Nat.gcd e m = e := by omega
    have hed : e ∣ m := by rw [← he_eq]; exact Nat.gcd_dvd_right e m
    have hmd : m ∣ e := by
      by_cases hdiv : m ∣ e
      · exact hdiv
      · simp only [hdiv, ↓reduceIte] at h2
        have hm_eq : Nat.gcd e m = m := by omega
        rw [← hm_eq]; exact Nat.gcd_dvd_left e m
    exact Nat.dvd_antisymm hed hmd
  · intro heq
    subst heq
    simp [Nat.gcd_self, Nat.dvd_refl]

def belyiTotalSlack (pairs : List (Nat × Nat)) : Nat :=
  pairs.foldl (fun acc p => acc + belyiPairSlack p.1 p.2) 0

theorem belyi_multipuncture_slack_rigidity (pairs : List (Nat × Nat))
    (hpos : ∀ p ∈ pairs, 0 < p.1 ∧ 0 < p.2) :
    belyiTotalSlack pairs = 0 ↔ ∀ p ∈ pairs, p.1 = p.2 := by
  have hfold : ∀ (l : List (Nat × Nat)) (acc : Nat),
      l.foldl (fun a p => a + belyiPairSlack p.1 p.2) acc =
      acc + l.foldl (fun a p => a + belyiPairSlack p.1 p.2) 0 := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons p rest ih =>
      intro acc
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (acc + belyiPairSlack p.1 p.2), ih (belyiPairSlack p.1 p.2)]
      omega
  unfold belyiTotalSlack
  induction pairs with
  | nil => simp
  | cons p rest ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [hfold rest (belyiPairSlack p.1 p.2)]
    have hp := hpos p (List.mem_cons_self ..)
    have hrest := fun q hq => hpos q (List.mem_cons_of_mem p hq)
    constructor
    · intro h0
      have h1 : belyiPairSlack p.1 p.2 = 0 := by omega
      have h2 : rest.foldl (fun a q => a + belyiPairSlack q.1 q.2) 0 = 0 := by omega
      intro q hq
      cases List.mem_cons.1 hq with
      | inl heq => subst heq; exact (belyiPairSlack_eq_zero_iff hp.1 hp.2).1 h1
      | inr hmem => exact (ih hrest).1 h2 q hmem
    · intro hall
      have h1 : belyiPairSlack p.1 p.2 = 0 :=
        (belyiPairSlack_eq_zero_iff hp.1 hp.2).2 (hall p (List.mem_cons_self ..))
      have h2 : rest.foldl (fun a q => a + belyiPairSlack q.1 q.2) 0 = 0 :=
        (ih hrest).2 (fun q hq => hall q (List.mem_cons_of_mem p hq))
      omega

/-! ### Regime-I Sharp Wall: quadratic polarization forces every global shifted isometry to be affine -/

theorem archimedean_isometry_forces_affine {R : Type u} (O : OrderedDomain R)
    (c : R) (hc : O.lt O.zero c) (f : R → R)
    (hiso : ∀ x y : R,
      O.mul (O.toCommRing.sub (f x) (f y)) (O.toCommRing.sub (f x) (f y)) =
      O.mul (O.mul c c) (O.mul (O.toCommRing.sub x y) (O.toCommRing.sub x y))) :
    ∃ s : R, (s = O.one ∨ s = O.neg O.one) ∧
      ∀ x : R, f x = O.add (f O.zero) (O.mul (O.mul s c) x) := by
  let g : R → R := fun x => O.toCommRing.sub (f x) (f O.zero)
  have hg_sub : ∀ x y, O.toCommRing.sub (g x) (g y) = O.toCommRing.sub (f x) (f y) := by
    intro x y
    unfold g CommRing.sub
    rw [O.toCommRing.neg_add, O.toCommRing.neg_neg, O.add_assoc,
        ← O.add_assoc (O.neg (f O.zero)), O.add_comm (O.neg (f O.zero)) (O.neg (f y)),
        O.add_assoc (O.neg (f y)), O.add_left_neg, O.toCommRing.add_zero]
  have hg_sq : ∀ x, O.mul (g x) (g x) = O.mul (O.mul c c) (O.mul x x) := by
    intro x
    have h := hiso x O.zero
    rw [O.toCommRing.sub_zero] at h
    exact h
  -- Polarize `(g x - g y)^2 = c^2 (x - y)^2` to obtain `2 g(x) g(y) = 2 c^2 x y`
  have hpol : ∀ x y, O.mul (g x) (g y) = O.mul (O.mul c c) (O.mul x y) := by
    intro x y
    have h := hiso x y
    rw [← hg_sub x y] at h
    have hexp : ∀ a b : R, O.mul (O.toCommRing.sub a b) (O.toCommRing.sub a b) =
        O.add (O.add (O.mul a a) (O.mul b b)) (O.neg (O.mul (O.add O.one O.one) (O.mul a b))) := by
      intro a b
      unfold CommRing.sub
      rw [O.toCommRing.right_distrib, O.left_distrib, O.left_distrib,
          O.toCommRing.mul_neg, O.toCommRing.neg_mul, O.toCommRing.neg_mul_neg,
          O.mul_comm b a, O.toCommRing.right_distrib, O.one_mul, O.toCommRing.neg_add]
      let p := O.mul a a; let q := O.mul b b; let m := O.neg (O.mul a b)
      change O.add (O.add p m) (O.add m q) = O.add (O.add p q) (O.add m m)
      rw [O.add_comm m q, O.add_assoc p m, ← O.add_assoc m q m, O.add_comm m q,
          O.add_assoc q m m, ← O.add_assoc p q]
    rw [hexp (g x) (g y), hexp x y, hg_sq x, hg_sq y, O.left_distrib, O.left_distrib,
        O.toCommRing.mul_neg] at h
    have hcancel := O.toCommRing.add_left_cancel h
    have hneg := congrArg O.neg hcancel
    rw [O.toCommRing.neg_neg, O.toCommRing.neg_neg] at hneg
    have h2move : O.mul (O.mul c c) (O.mul (O.add O.one O.one) (O.mul x y)) =
                  O.mul (O.add O.one O.one) (O.mul (O.mul c c) (O.mul x y)) := by
      rw [← O.mul_assoc, O.mul_comm (O.mul c c) (O.add O.one O.one), O.mul_assoc]
    rw [h2move] at hneg
    exact O.mul_left_cancel O.two_pos.2.symm hneg
  -- Put `y = 1`: `g(1)^2 = c^2`, so `g(1) = c` or `g(1) = -c`
  have hg1_sq : O.mul (g O.one) (g O.one) = O.mul c c := by
    have h := hg_sq O.one
    rw [O.one_mul, O.toCommRing.mul_one] at h
    exact h
  have hfac : O.mul (O.toCommRing.sub (g O.one) c) (O.add (g O.one) c) = O.zero := by
    unfold CommRing.sub
    rw [O.toCommRing.right_distrib, O.left_distrib, O.left_distrib,
        O.toCommRing.neg_mul, O.toCommRing.neg_mul, O.mul_comm c (g O.one),
        O.add_assoc, ← O.add_assoc (O.mul (g O.one) c) (O.neg (O.mul (g O.one) c)),
        O.toCommRing.add_right_neg, O.zero_add, hg1_sq, O.toCommRing.add_right_neg]
  cases O.eq_zero_of_mul_eq_zero hfac with
  | inl hpos =>
    have hg1 : g O.one = c := (O.toCommRing.sub_eq_zero_iff ..).1 hpos
    refine ⟨O.one, Or.inl rfl, fun x => ?_⟩
    have hpx := hpol x O.one
    rw [hg1, O.toCommRing.mul_one, O.mul_comm (g x) c, O.mul_assoc c c x] at hpx
    have hgx := O.mul_left_cancel hc.2.symm hpx
    have hfx : f x = O.add (f O.zero) (g x) := by
      unfold g CommRing.sub
      rw [O.add_comm (f O.zero), O.add_assoc, O.add_left_neg, O.toCommRing.add_zero]
    rw [hfx, hgx, O.one_mul]
  | inr hneg =>
    have hg1 : g O.one = O.neg c := O.toCommRing.neg_eq_of_add_eq_zero (O.add_comm (g O.one) c ▸ hneg)
    refine ⟨O.neg O.one, Or.inr rfl, fun x => ?_⟩
    have hpx := hpol x O.one
    rw [hg1, O.toCommRing.mul_one, O.toCommRing.mul_neg, O.mul_comm (g x) c,
        O.mul_assoc c c x] at hpx
    have hneg2 : O.mul c (O.neg (g x)) = O.mul c (O.mul c x) := by
      rw [O.toCommRing.mul_neg]; exact hpx
    have hngx := O.mul_left_cancel hc.2.symm hneg2
    have hgx : g x = O.neg (O.mul c x) := by
      have := congrArg O.neg hngx; rw [O.toCommRing.neg_neg] at this; exact this
    have hfx : f x = O.add (f O.zero) (g x) := by
      unfold g CommRing.sub
      rw [O.add_comm (f O.zero), O.add_assoc, O.add_left_neg, O.toCommRing.add_zero]
    rw [hfx, hgx, O.toCommRing.neg_mul, O.one_mul, O.toCommRing.neg_mul]

end UnivCurvRigidity
