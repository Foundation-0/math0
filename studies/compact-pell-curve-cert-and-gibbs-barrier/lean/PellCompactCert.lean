/-!
# Squaring-chain certificates for `x ^ 2 - D y ^ 2 = N` (Pure `Init`)

An element `a + b √D` of `ℤ[√D]` is a pair `(a, b)`. A certificate is a list of steps. The verifier
keeps a lattice basis `(u, v)` (start `(1, 0), (0, 1)`), an integer `n` (start `1`) and residues
`(sr, tr)` modulo `M` (start `(1, 0)`). A step supplies the next basis `(U, V)`, a multiplier `β`, a
divisor `d > 0`, the coordinates `c_xy` of `x * y * β / d` in `(U, V)` for `x, y ∈ {u, v}`, and the
next norm `n'`. It checks `x * y * β = d * (c_xy • (U, V))` and `n' d ^ 2 = n ^ 2 N(β)`.

Soundness (`exists_of_verifyRes`): if all checks pass and the last norm is `N`, there are integers
`x, y` with `x * x - D * (y * y) = N`, and `x % M`, `y % M` are the residues the verifier computed.
The solution itself is never written down: its size can be exponential in the certificate's.
Every step is plain integer arithmetic, so the verifier runs in time polynomial in the certificate.
-/

namespace PellCompactCert

/-- Multiplication in `ℤ[√D]`. -/
def mulD (D : Int) (x y : Int × Int) : Int × Int :=
  (x.1 * y.1 + D * (x.2 * y.2), x.1 * y.2 + x.2 * y.1)

/-- The norm `a ^ 2 - D b ^ 2`. -/
def normD (D : Int) (x : Int × Int) : Int := x.1 * x.1 - D * (x.2 * x.2)

/-- The integer combination `c.1 • U + c.2 • V`. -/
def comb (c U V : Int × Int) : Int × Int := (c.1 * U.1 + c.2 * V.1, c.1 * U.2 + c.2 * V.2)

/-- Scalar multiple. -/
def smul (d : Int) (x : Int × Int) : Int × Int := (d * x.1, d * x.2)

/-- One step of a squaring chain. -/
structure Step where
  U : Int × Int
  V : Int × Int
  beta : Int × Int
  d : Int
  cuu : Int × Int
  cuv : Int × Int
  cvv : Int × Int
  n : Int
  deriving Repr

/-- The coordinates of `α ^ 2 β / d` in the next basis when `α = s u + t v`. -/
def nextCoef (st : Step) (s t : Int) : Int × Int :=
  (s * s * st.cuu.1 + 2 * s * t * st.cuv.1 + t * t * st.cvv.1,
   s * s * st.cuu.2 + 2 * s * t * st.cuv.2 + t * t * st.cvv.2)

/-- The checks of one step. -/
def stepOK (D : Int) (u v : Int × Int) (n : Int) (st : Step) : Bool :=
  decide (0 < st.d) &&
  decide (mulD D (mulD D u u) st.beta = smul st.d (comb st.cuu st.U st.V)) &&
  decide (mulD D (mulD D u v) st.beta = smul st.d (comb st.cuv st.U st.V)) &&
  decide (mulD D (mulD D v v) st.beta = smul st.d (comb st.cvv st.U st.V)) &&
  decide (st.n * (st.d * st.d) = n * n * normD D st.beta)

/-- The chain verifier with residues modulo `M`; `(X, Y)` are the claimed residues. -/
def checkChain (D N M X Y : Int) :
    (Int × Int) → (Int × Int) → Int → Int → Int → List Step → Bool
  | u, v, n, sr, tr, [] =>
      decide (n = N) && decide ((sr * u.1 + tr * v.1) % M = X) &&
        decide ((sr * u.2 + tr * v.2) % M = Y)
  | u, v, n, sr, tr, st :: rest =>
      stepOK D u v n st &&
        checkChain D N M X Y st.U st.V st.n ((nextCoef st sr tr).1 % M)
          ((nextCoef st sr tr).2 % M) rest

/-- The verifier: start from the basis `1, √D`, the norm `1` and `α = 1`. -/
def verifyRes (D N M X Y : Int) (cert : List Step) : Bool :=
  checkChain D N M X Y (1, 0) (0, 1) 1 1 0 cert

theorem normD_mulD (D : Int) (x y : Int × Int) :
    normD D (mulD D x y) = normD D x * normD D y := by
  simp only [normD, mulD]
  grind

theorem normD_smul (D d : Int) (x : Int × Int) :
    normD D (smul d x) = d * d * normD D x := by
  simp only [normD, smul]
  grind

/-- Bilinear expansion of `(s u + t v) ^ 2 β`. -/
theorem expand (D : Int) (u v beta : Int × Int) (s t : Int) :
    mulD D (mulD D (comb (s, t) u v) (comb (s, t) u v)) beta =
      (s * s * (mulD D (mulD D u u) beta).1 + 2 * s * t * (mulD D (mulD D u v) beta).1 +
          t * t * (mulD D (mulD D v v) beta).1,
        s * s * (mulD D (mulD D u u) beta).2 + 2 * s * t * (mulD D (mulD D u v) beta).2 +
          t * t * (mulD D (mulD D v v) beta).2) := by
  simp only [mulD, comb, Prod.mk.injEq]
  constructor <;> grind

theorem recombine (d : Int) (U V cuu cuv cvv : Int × Int) (s t : Int) :
    (s * s * (smul d (comb cuu U V)).1 + 2 * s * t * (smul d (comb cuv U V)).1 +
        t * t * (smul d (comb cvv U V)).1,
      s * s * (smul d (comb cuu U V)).2 + 2 * s * t * (smul d (comb cuv U V)).2 +
        t * t * (smul d (comb cvv U V)).2) =
      smul d (comb (s * s * cuu.1 + 2 * s * t * cuv.1 + t * t * cvv.1,
        s * s * cuu.2 + 2 * s * t * cuv.2 + t * t * cvv.2) U V) := by
  simp only [smul, comb, Prod.mk.injEq]
  constructor <;> grind

/-- **One step is sound.** If `α = s u + t v` has norm `n` and the step checks pass, then
`α' = s' U + t' V` with `(s', t') = nextCoef` satisfies `d α' = α ^ 2 β` and has norm `n'`. -/
theorem step_sound (D : Int) (u v : Int × Int) (n : Int) (st : Step)
    (h : stepOK D u v n st = true) (s t : Int) (hn : normD D (comb (s, t) u v) = n) :
    normD D (comb (nextCoef st s t) st.U st.V) = st.n := by
  simp only [stepOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hd, e1⟩, e2⟩, e3⟩, en⟩ := h
  have key : smul st.d (comb (nextCoef st s t) st.U st.V) =
      mulD D (mulD D (comb (s, t) u v) (comb (s, t) u v)) st.beta := by
    rw [expand, e1, e2, e3, recombine]
    rfl
  have hnorm := congrArg (normD D) key
  rw [normD_smul, normD_mulD, normD_mulD, hn] at hnorm
  have hdd : st.d * st.d ≠ 0 := Int.ne_of_gt (Int.mul_pos hd hd)
  apply Int.eq_of_mul_eq_mul_left hdd
  rw [hnorm, Int.mul_comm (st.d * st.d) st.n, en]

/-- Residues propagate: `nextCoef` is an integer polynomial map, so it commutes with
reduction modulo `M`. -/
theorem nextCoef_dvd (st : Step) (M s t sr tr : Int) (hs : M ∣ s - sr) (ht : M ∣ t - tr) :
    M ∣ (nextCoef st s t).1 - (nextCoef st sr tr).1 % M ∧
      M ∣ (nextCoef st s t).2 - (nextCoef st sr tr).2 % M := by
  obtain ⟨k, hk⟩ := hs
  obtain ⟨j, hj⟩ := ht
  have hs' : s = sr + M * k := by grind
  have ht' : t = tr + M * j := by grind
  subst hs' ht'
  simp only [nextCoef]
  constructor
  · refine ⟨k * (2 * sr + M * k) * st.cuu.1 + 2 * (k * tr + sr * j + M * k * j) * st.cuv.1 +
        j * (2 * tr + M * j) * st.cvv.1 +
        (sr * sr * st.cuu.1 + 2 * sr * tr * st.cuv.1 + tr * tr * st.cvv.1) / M, ?_⟩
    have := Int.emod_def (sr * sr * st.cuu.1 + 2 * sr * tr * st.cuv.1 + tr * tr * st.cvv.1) M
    grind
  · refine ⟨k * (2 * sr + M * k) * st.cuu.2 + 2 * (k * tr + sr * j + M * k * j) * st.cuv.2 +
        j * (2 * tr + M * j) * st.cvv.2 +
        (sr * sr * st.cuu.2 + 2 * sr * tr * st.cuv.2 + tr * tr * st.cvv.2) / M, ?_⟩
    have := Int.emod_def (sr * sr * st.cuu.2 + 2 * sr * tr * st.cuv.2 + tr * tr * st.cvv.2) M
    grind

theorem emod_of_dvd_sub {M x w : Int} (h : M ∣ x - w) : x % M = w % M :=
  Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h)

theorem chain_sound (D N M X Y : Int) : ∀ (cert : List Step) (u v : Int × Int) (n s t sr tr : Int),
    normD D (comb (s, t) u v) = n → M ∣ s - sr → M ∣ t - tr →
    checkChain D N M X Y u v n sr tr cert = true →
    ∃ x y : Int, x * x - D * (y * y) = N ∧ x % M = X ∧ y % M = Y
  | [], u, v, n, s, t, sr, tr, hn, hs, ht, h => by
    simp only [checkChain, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hN, hX⟩, hY⟩ := h
    refine ⟨(comb (s, t) u v).1, (comb (s, t) u v).2, ?_, ?_, ?_⟩
    · rw [← hN, ← hn]; rfl
    · rw [← hX]
      apply emod_of_dvd_sub
      obtain ⟨k, hk⟩ := hs
      obtain ⟨j, hj⟩ := ht
      exact ⟨k * u.1 + j * v.1, by simp only [comb]; grind⟩
    · rw [← hY]
      apply emod_of_dvd_sub
      obtain ⟨k, hk⟩ := hs
      obtain ⟨j, hj⟩ := ht
      exact ⟨k * u.2 + j * v.2, by simp only [comb]; grind⟩
  | st :: rest, u, v, n, s, t, sr, tr, hn, hs, ht, h => by
    simp only [checkChain, Bool.and_eq_true] at h
    obtain ⟨hstep, hrest⟩ := h
    have hdv := nextCoef_dvd st M s t sr tr hs ht
    exact chain_sound D N M X Y rest st.U st.V st.n (nextCoef st s t).1 (nextCoef st s t).2
      _ _ (step_sound D u v n st hstep s t hn) hdv.1 hdv.2 hrest

/-- **Soundness of the squaring-chain verifier.** -/
theorem exists_of_verifyRes (D N M X Y : Int) (cert : List Step)
    (h : verifyRes D N M X Y cert = true) :
    ∃ x y : Int, x * x - D * (y * y) = N ∧ x % M = X ∧ y % M = Y :=
  chain_sound D N M X Y cert (1, 0) (0, 1) 1 1 0 1 0 (by simp [normD, comb])
    ⟨0, by simp⟩ ⟨0, by simp⟩ h

/-- Without side conditions: take `M = 1`. -/
theorem exists_of_verify (D N : Int) (cert : List Step) (h : verifyRes D N 1 0 0 cert = true) :
    ∃ x y : Int, x * x - D * (y * y) = N := by
  obtain ⟨x, y, hxy, -, -⟩ := exists_of_verifyRes D N 1 0 0 cert h
  exact ⟨x, y, hxy⟩

end PellCompactCert
