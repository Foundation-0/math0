import Init

/-
  ShtukaJugendtraumBedrock.lean  —  pure `Init` only; no Mathlib, no proof holes, no custom axiom declarations.

  Finite, exact skeleton of the bedrock theorems in SHTUKA_JUGENDTRAUM_REPORT.md.

  Modelling conventions (stated, not hidden):
  * Two jet filtrations A, B of D = (K^n)^∨ always have a common adapted basis (Bruhat).
    A common adapted basis is recorded as a list of cells (i, j) : Nat × Nat, the A-level and
    B-level of each basis vector.  In that basis Alpoge's `pos A B` (Defs.lean l.66-67) is the
    multiset of the differences j - i; see Theorems T1/T2 of the report for the reduction.
    `posL` below is that list, so the statements here are about the contingency-table model,
    not about Mathlib submodules.
  * A ShtukaCondition is reduced (report §3) to a chain 0 = V₀, V₁, …, V_m = 0;
    leg types are pos(V_{r-1}, V_r) and only their degrees c(V_r) - c(V_{r-1}) enter here.
-/

namespace ShtukaJugendtraumBedrock

/-! ## 1. Contingency-table model of `pos` -/

def isum : List Int → Int
  | [] => 0
  | x :: t => x + isum t

/-- jump list of a common adapted basis: entries j - i -/
def posL (L : List (Nat × Nat)) : List Int := L.map (fun p => (p.2 : Int) - (p.1 : Int))

def swapL (L : List (Nat × Nat)) : List (Nat × Nat) := L.map (fun p => (p.2, p.1))

/-- c(A) = Σ A-levels (= Σ_{j≥1} dim A_j), c(B) = Σ B-levels -/
def cA (L : List (Nat × Nat)) : Int := isum (L.map (fun p => (p.1 : Int)))
def cB (L : List (Nat × Nat)) : Int := isum (L.map (fun p => (p.2 : Int)))

/-- T2 antisymmetry: pos(B,A) = - pos(A,B). -/
theorem pos_antisymm (L : List (Nat × Nat)) : posL (swapL L) = (posL L).map (fun x => -x) := by
  induction L with
  | nil => rfl
  | cons p t ih =>
    simp only [posL, swapL, List.map] at *
    rw [ih]
    congr 1
    omega

/-- T3 degree identity: typeDeg pos(A,B) = c(B) - c(A). -/
theorem pos_deg (L : List (Nat × Nat)) : isum (posL L) = cB L - cA L := by
  induction L with
  | nil => rfl
  | cons p t ih =>
    simp only [posL, cA, cB, List.map, isum] at *
    rw [ih]
    omega

/-- T2 pos(A,B) = 0^n iff the two level functions agree on the common basis (i.e. A = B). -/
theorem pos_zero_iff (L : List (Nat × Nat)) :
    (∀ x ∈ posL L, x = 0) ↔ (∀ p ∈ L, p.1 = p.2) := by
  induction L with
  | nil => simp [posL]
  | cons q t ih =>
    simp only [posL, List.map, List.mem_cons, forall_eq_or_imp] at *
    constructor
    · intro ⟨h1, h2⟩
      exact ⟨by omega, ih.mp h2⟩
    · intro ⟨h1, h2⟩
      exact ⟨by omega, ih.mpr h2⟩

/-- pos(A,A) = 0^n. -/
theorem pos_self (l : List Nat) : ∀ x ∈ posL (l.map (fun i => (i, i))), x = 0 :=
  (pos_zero_iff _).mpr (by intro p hp; simp at hp; obtain ⟨a, _, rfl⟩ := hp; rfl)

/-- First leg: pos(0, V) has only nonnegative entries (0 has every vector at level 0). -/
theorem first_leg_nonneg (l : List Nat) : ∀ x ∈ posL (l.map (fun j => (0, j))), 0 ≤ x := by
  intro x hx
  simp [posL] at hx
  obtain ⟨a, _, rfl⟩ := hx
  omega

/-- Two legs: the chain 0 → V → 0 has l₂ = -l₁. -/
theorem two_legs (l : List Nat) :
    posL (swapL (l.map (fun j => (0, j)))) = (posL (l.map (fun j => (0, j)))).map (fun x => -x) :=
  pos_antisymm _

/-! ## 2. Leg balance (telescoping) and its blindness to a Frobenius twist -/

def diffs : Int → List Int → List Int
  | _, [] => []
  | a, b :: t => (b - a) :: diffs b t

def lastD : Int → List Int → Int
  | a, [] => a
  | _, b :: t => lastD b t

theorem telescope (a : Int) (l : List Int) : isum (diffs a l) = lastD a l - a := by
  induction l generalizing a with
  | nil => simp [diffs, lastD, isum]
  | cons b t ih =>
    simp only [diffs, lastD, isum]
    rw [ih b]
    omega

/-- Leg balance: for a chain of c-values starting and ending at c(0) = 0, Σ typeDeg l_r = 0. -/
theorem leg_balance (l : List Int) (h : lastD 0 l = 0) : isum (diffs 0 l) = 0 := by
  rw [telescope]; omega

/-- S2 (degree blindness): if the chain closes up to any degree-preserving twist σ
    (c(σ V₀) = c(V₀)), the same balance holds.  So Σ deg = 0 cannot distinguish a closed chain
    (ShtukaCondition: V_m = V₀) from a Frobenius-twisted one (Jugendtraum Rem. 2.6(a): E_m ≅ F*E₁). -/
theorem balance_blind_to_twist (a : Int) (l : List Int) (σc : Int)
    (hσ : σc = a) (h : lastD a l = σc) : isum (diffs a l) = 0 := by
  rw [telescope]; omega

/-- One leg is impossible: a chain 0 → 0 has the zero type, violating `type_ne`. -/
theorem no_one_leg (l : List Nat) :
    ∀ x ∈ posL (l.map (fun _ => ((0 : Nat), (0 : Nat)))), x = 0 := by
  intro x hx
  simp [posL] at hx
  omega

/-! ## 3. Triangle / Ky-Fan dominance for composed relative positions (leg fusion) -/

/-- T4a max-triangle, abstract form: ν_B - ν_A ≤ M₁ and ν_C - ν_B ≤ M₂ pointwise give
    ν_C - ν_A ≤ M₁ + M₂ (max pos(X,Y) = max_v (ν_Y v - ν_X v), report Lemma 4.1). -/
theorem max_triangle {α : Type} (νA νB νC : α → Int) (M₁ M₂ : Int)
    (h₁ : ∀ v, νB v - νA v ≤ M₁) (h₂ : ∀ v, νC v - νB v ≤ M₂) : ∀ v, νC v - νA v ≤ M₁ + M₂ := by
  intro v; have := h₁ v; have := h₂ v; omega

theorem min_triangle {α : Type} (νA νB νC : α → Int) (m₁ m₂ : Int)
    (h₁ : ∀ v, m₁ ≤ νB v - νA v) (h₂ : ∀ v, m₂ ≤ νC v - νB v) : ∀ v, m₁ + m₂ ≤ νC v - νA v := by
  intro v; have := h₁ v; have := h₂ v; omega

/-- T4 top-(n-1) inequality from degree additivity and min-superadditivity. -/
theorem top_nminus1 (dAC dAB dBC mAC mAB mBC : Int)
    (hd : dAC = dAB + dBC) (hm : mAB + mBC ≤ mAC) :
    dAC - mAC ≤ (dAB - mAB) + (dBC - mBC) := by omega

/-- Dominance for n = 3 (sorted descending triples x₁ ≥ x₂ ≥ x₃): top-1, top-2 and total
    reduce to max, (deg - min) and deg, so the three proven laws give full dominance. -/
theorem dominance_rank3 (a1 a2 a3 b1 b2 b3 c1 c2 c3 : Int)
    (hmax : a1 ≤ b1 + c1) (hmin : b3 + c3 ≤ a3) (hdeg : a1 + a2 + a3 = (b1 + b2 + b3) + (c1 + c2 + c3)) :
    a1 ≤ b1 + c1 ∧ a1 + a2 ≤ (b1 + c1) + (b2 + c2) ∧
      a1 + a2 + a3 = (b1 + c1) + (b2 + c2) + (b3 + c3) := by
  refine ⟨hmax, ?_, ?_⟩ <;> omega

/-- Naive sharpening is false: entrywise ascending inequality fails on the F₂ witness
    pos(A,B) = (0,1), pos(B,C) = (-1,0), pos(A,C) = (0,0) found by the verifier. -/
theorem naive_entrywise_fails : ¬ ((0 : Int) ≤ 0 + (-1) ∧ (0 : Int) ≤ 1 + 0) := by decide

/-! ## 4. ShtukaOf finite-rank abstraction: rigidity, trace duality, counterexamples -/

structure M2 where
  a : Int
  b : Int
  c : Int
  d : Int

def M2.mul (X Y : M2) : M2 :=
  ⟨X.a * Y.a + X.b * Y.c, X.a * Y.b + X.b * Y.d, X.c * Y.a + X.d * Y.c, X.c * Y.b + X.d * Y.d⟩

def M2.tr (X : M2) : Int := X.a + X.d

/-- Eichler order of level N: lower-left entry divisible by N. -/
def Eich (N : Int) (X : M2) : Prop := N ∣ X.c

theorem eich_mul (N : Int) (X Y : M2) (hX : Eich N X) (hY : Eich N Y) : Eich N (X.mul Y) := by
  unfold Eich M2.mul at *
  exact Int.dvd_add (Int.dvd_trans hX (Int.dvd_mul_right _ _)) (Int.dvd_trans hY (Int.dvd_mul_left _ _))

theorem eich_one (N : Int) : Eich N ⟨1, 0, 0, 1⟩ := by unfold Eich; exact ⟨0, by simp⟩

/-- The conjugate maximal order O' = diag(1,N)^{-1} M₂(ℤ) diag(1,N) written in integer
    coordinates (a, b', c', d) ↦ [[a, b'/N], [N c', d]]; its multiplication is integral. -/
structure O' where
  a : Int
  b : Int
  c : Int
  d : Int

/-- product in O'-coordinates: [[a,b/N],[Nc,d]]·[[a',b'/N],[Nc',d']] -/
def O'.mul (X Y : O') : O' :=
  ⟨X.a * Y.a + X.b * Y.c, X.a * Y.b + X.b * Y.d, X.c * Y.a + X.d * Y.c, X.c * Y.b + X.d * Y.d⟩

/-- R_N embeds in O': [[a,b],[N c,d]] ↦ (a, N b, c, d). -/
theorem RN_in_both (N : Int) (X : M2) (hX : Eich N X) :
    ∃ Y : O', Y.a = X.a ∧ Y.b = N * X.b ∧ N * Y.c = X.c ∧ Y.d = X.d := by
  obtain ⟨k, hk⟩ := hX
  exact ⟨⟨X.a, N * X.b, k, X.d⟩, rfl, rfl, hk.symm, rfl⟩

/-- O' ≠ M₂(ℤ) once N > 1: the O'-element [[0,1/N],[0,0]] has a non-integral entry. -/
theorem Oprime_not_integral (N : Int) (hN : 1 < N) : ¬ (N ∣ 1) := by
  intro ⟨k, hk⟩
  have h1 : 0 < k := by
    rcases Int.lt_or_le 0 k with h | h
    · exact h
    · have : N * k ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) h
      omega
  have : N ≤ N * k := by
    have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) (show 0 ≤ N by omega)
    simpa using this
  omega

/-- Trace duality index arithmetic: [O:R]² · |disc O| = |disc R| with |disc O| ≥ 1
    forces [O:R]² ≤ |disc R|  (so every order over R is pinned in the finite interval [R, R^∨]). -/
theorem index_sq_le (i dO dR : Nat) (h : i * i * dO = dR) (hO : 1 ≤ dO) : i * i ≤ dR := by
  rw [← h]; exact Nat.le_mul_of_pos_right _ hO

/-- disc R = ±1 ⇒ [O:R] = 1 (uniqueness; matrix-unit generators, R = M₂(ℤ)). -/
theorem unique_of_unit_disc (i dO : Nat) (h : i * i * dO = 1) (hi : 1 ≤ i) : i = 1 := by
  have h2 : i * i ≤ 1 := index_sq_le i dO 1 h (by
    rcases Nat.eq_zero_or_pos dO with h0 | h0
    · subst h0; simp at h
    · exact h0)
  have : i ≤ i * i := Nat.le_mul_of_pos_right _ hi
  omega

/-- Axiom 1 weakened (n = 1): every cℤ is stable under all integer operators. -/
theorem drop_height_family (c r x : Int) (hx : c ∣ x) : c ∣ r * x :=
  Int.dvd_trans hx (Int.dvd_mul_left _ _)

/-- Axiom 5 weakened (n = 2, short set {E₁₁}): every diagonal lattice aℤ ⊕ dℤ is E₁₁-stable. -/
theorem drop_short_family (a d x y : Int) (hx : a ∣ x) (_hy : d ∣ y) : a ∣ x ∧ d ∣ (0 : Int) :=
  ⟨hx, Int.dvd_zero d⟩

/-- … but the full short set (here 2·E₂₁, N = 2) rejects ℤ ⊕ 4ℤ: (1,0) ↦ (0,2), 4 ∤ 2. -/
theorem full_short_rejects : ¬ ((4 : Int) ∣ 2 * 1) := by decide

/-! ## 5. S3: real place, quaternionic parity, normalization dichotomy -/

def gmul (z w : Int × Int) : Int × Int := (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)
def gconj (z : Int × Int) : Int × Int := (z.1, -z.2)

theorem norm_real (z : Int × Int) : gmul z (gconj z) = (z.1 * z.1 + z.2 * z.2, 0) := by
  simp only [gmul, gconj, Int.mul_neg, Int.sub_neg, Prod.mk.injEq, true_and]
  rw [Int.mul_comm z.2 z.1]; omega

theorem sq_nonneg' (x : Int) : 0 ≤ x * x := by
  rw [← Int.natAbs_mul_self']; exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)

/-- d = 1: there is no antilinear α(v) = a·v̄ on ℂ with α² = -1  (a·ā = |a|² ≠ -1). -/
theorem no_quaternionic_line (z : Int × Int) : gmul z (gconj z) ≠ (-1, 0) := by
  rw [norm_real]
  intro h
  have h1 := congrArg Prod.fst h
  simp at h1
  have := sq_nonneg' z.1; have := sq_nonneg' z.2
  omega

/-- d = 2: the quaternionic j = [[0,-1],[1,0]] satisfies j·j̄ = -I (it is real). -/
theorem quaternionic_plane :
    ((0 : Int) * 0 + (-1) * 1, (0 : Int) * (-1) + (-1) * 0, (1 : Int) * 0 + 0 * 1, (1 : Int) * (-1) + 0 * 0)
      = (-1, 0, 0, -1) := by decide

/-- Normalization dichotomy (twice-slope s = k·j):
    k even ⇒ no half-integral slope is ever reached;
    k odd ⇒ the bar's grade-1 line gets a half-integral slope, i.e. needs D = ℍ on ℂ¹. -/
theorem normalization_even (k j : Int) (hk : k % 2 = 0) : (k * j) % 2 = 0 := by
  rw [Int.mul_emod, hk]; simp

theorem normalization_odd (k : Int) (hk : k % 2 = 1) : (k * 1) % 2 = 1 := by
  simpa using hk

/-- Alpoge's bar type 1 :: 0^{n-1} (Defs.lean IsSimple) has a grade-1 piece of dimension 1. -/
theorem bar_grade_one_dim (m : Nat) : (1 :: List.replicate m 0).count 1 = 1 := by
  simp [List.count_replicate]

/-- ℝ_{>0} is torsion-free (log coordinates): any character W_ℝ → ℝ_{>0} kills j, since
    j² = -1 and (-1)² = 1 give 4·log χ(j) = 0. -/
theorem torsion_free (x : Int) (h : x + x + x + x = 0) : x = 0 := by omega

/-! ## 6. Concrete certificates (kernel-checked by `decide`) -/

/-- bar in rank 3: 0 → V → 0 with V of type (1,0,0): legs (1,0,0) and (-1,0,0), Σ deg = 0. -/
theorem bar_rank3_legs :
    posL [(0, 1), (0, 0), (0, 0)] = [1, 0, 0] ∧ posL (swapL [(0, 1), (0, 0), (0, 0)]) = [-1, 0, 0] ∧
      isum (posL [(0, 1), (0, 0), (0, 0)]) + isum (posL (swapL [(0, 1), (0, 0), (0, 0)])) = 0 := by
  decide

/-- degree bookkeeping of a 3-leg chain 0 → V₁ → V₂ → 0 with c(V₁) = c(V₂) = 1:
    leg degrees 1, 0, -1 balance (e.g. rank 2: types (0,1), (-1,1), (-1,0), L¹-weight 4). -/
theorem three_leg_example :
    isum (diffs 0 [1, 1, 0]) = 0 ∧ diffs 0 [1, 1, 0] = [1, 0, -1] := by decide

end ShtukaJugendtraumBedrock
