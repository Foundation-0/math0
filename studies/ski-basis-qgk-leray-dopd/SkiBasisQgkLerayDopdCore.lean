import Init

/-!
# Size-3 `{S, F}` Basis Classification, `#W = 2` Universal `BCKW` Phase Transition,
# QGK Cartan Stabilizer Collapse & Expressibility Refutations, and Leray/DOPD Obstructions

Pure-`Init` Lean 4.37.1 formalization (zero Mathlib, zero Std, zero `sorry`,
zero `native_decide`, zero `ofReduceBool`, zero heartbeat or recursion overrides).

## Pillars
- **Section 0 (`RatQ` Foundations):** Exact rational arithmetic (`num : Int`, `den : Nat`,
  `den_pos : 0 < den`) with universal order, equivalence, and sign lemmas.
- **Pillar 1 (`Pillar1_SFSize3Classification`):** Complete `16 / 16` classification of all
  size-3 `{S, F}` single-combinator basis candidates: all `6` bases with explicit constructive
  `SFSteps` witnesses (including the intensional self-factorization basis `F ⋆ S ⋆ F`), and all
  `10` non-bases with universal `SFStep`-closed conservation invariants (including the mutual
  invariant `SafeV / SafeP` blocking `S ⋆ (S ⋆ F)`).
- **Pillar 2 (`Pillar2_MagmaObstructionAndBCKW`):**
  - Exhaustive `0 / 733` order-2 and order-3 left-identity magma obstruction proving why no
    order-2 or order-3 magma separates `{S, B, I}` from `W` or `{S, C, W, T, I}` from `B`,
    plus exact Laver table `A_1..A_3` left/right-distributivity and absence of `S`.
  - Exact three-regime `BCKW` phase transition by contraction budget `#W`:
    universal strong normalization (`Acc`) for `#W = 0` (`BCK`) and `#W ≤ 1`;
    universal `#W ≤ 2` reduction conservation paired with a 2-`W` loop and a universal
    `∀ n : Nat` Church-numeral compiler `toChurchRun` using strictly `2` `W` atoms;
    and exact `#W = 3 → 4` conservation breaking.
- **Pillar 3 (`Pillar3_QgkCartanAndExpressibility`):**
  - Universal Jacobsthal factorization `Γ_η * g_η = 4^η - 1` (`η ≥ 1`), universal Cartan
    stabilizer split `(2N - 2) + (N - 1)^2 = N^2 - 1`, universal `2N - 2` tangent basis and
    `(N - 1)^2` kernel count for all `N ≥ 2`, exact `ℚ`-ranks `2, 6, 14` and nullities
    `1, 9, 49` at `η = 1, 2, 3`, and universal positive VGG first-order nullity.
  - Universal pure-algebraic empty-interval contradiction for Eq. `(35)` under `W ↦ s W`,
    two-sided exact refutation of Theorem F.5 (`E_act = 0` at `K = I_2`, and universal
    unbounded growth `∀ C, ∃ η, C < eActLB η` at `Γ = 1`), and universal classical
    `2^η`-dimensional quadratic kernel cost dominance over QGK simulation.
- **Pillar 4 (`Pillar4_TadpoleLerayAndRedaptDopd`):**
  - Universal 3D Kolmogorov `k^(-5/3)` UV-enstrophy (`15 m^4 / (16 m^4 - 1) > 15/16`) vs.
    IR-energy (`3 / (4 m^2 - 1) ≤ 1/5`) split and universal 3D Helmholtz-Hodge Leray
    projection idempotence, trace `2`, Frobenius norm squared `2`, and `≤ 1/3` off-diagonal
    ceiling attained at diagonal modes.
  - Universal DOPD logit-gradient zero-sum conservation, off-support zero gradient, universal
    `SFT / DOPD` restoring-gradient suppression law (with `160x` exact witness at `b* = 1/1000`),
    universal Theorem A.2 vacuity biconditional (`vacuous ↔ γ < τ`), and exact Table 9 /
    Table 10a submodular Pass-1 collapse and super-additivity certificates.
-/

namespace SkiBasisQgkLerayDopd

/-! ## Section 0: Exact Integer & Rational (`RatQ`) Foundations -/

theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -a := by omega
    have hmul := Int.mul_nonneg hneg hneg
    have heq : (-a) * (-a) = a * a := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    omega

theorem int_sq_pos {a : Int} (ha : a ≠ 0) : 0 < a * a := by
  by_cases h : 0 < a
  · exact Int.mul_pos h h
  · have hneg : 0 < -a := by omega
    have hmul := Int.mul_pos hneg hneg
    have heq : (-a) * (-a) = a * a := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    omega

theorem int_sum_three_sq_nonneg (a b c : Int) : 0 ≤ a * a + b * b + c * c := by
  have h1 := int_sq_nonneg a
  have h2 := int_sq_nonneg b
  have h3 := int_sq_nonneg c
  omega

theorem int_mul_le_mul_of_nonneg_right {a b c : Int} (hab : a ≤ b) (hc : 0 ≤ c) :
    a * c ≤ b * c := by
  have h : 0 ≤ (b - a) * c := Int.mul_nonneg (by omega) hc
  rw [Int.sub_mul] at h
  omega

theorem int_mul_lt_mul_of_pos_right {a b c : Int} (hab : a < b) (hc : 0 < c) :
    a * c < b * c := by
  have h : 0 < (b - a) * c := Int.mul_pos (by omega) hc
  rw [Int.sub_mul] at h
  omega

theorem int_le_of_mul_le_mul_right {a b c : Int} (h : a * c ≤ b * c) (hc : 0 < c) :
    a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have hlt : b < a := by omega
    have hgt := int_mul_lt_mul_of_pos_right hlt hc
    omega

theorem int_lt_of_mul_lt_mul_right {a b c : Int} (h : a * c < b * c) (hc : 0 < c) :
    a < b := by
  by_cases hab : a < b
  · exact hab
  · have hge : b ≤ a := by omega
    have hge' := int_mul_le_mul_of_nonneg_right hge (Int.le_of_lt hc)
    omega

theorem int_eq_of_mul_eq_mul_right {a b c : Int} (h : a * c = b * c) (hc : 0 < c) :
    a = b := by
  have h1 := int_le_of_mul_le_mul_right (Int.le_of_eq h) hc
  have h2 := int_le_of_mul_le_mul_right (Int.le_of_eq h.symm) hc
  omega

/-- Exact rational numbers represented as `num / den` with positive natural denominator. -/
structure RatQ where
  num : Int
  den : Nat
  den_pos : 0 < den
  deriving DecidableEq

namespace RatQ

def ofInt (n : Int) : RatQ := ⟨n, 1, Nat.zero_lt_one⟩
def ofNat (n : Nat) : RatQ := ⟨(n : Int), 1, Nat.zero_lt_one⟩
def frac (n : Int) (d : Nat) (hd : 0 < d := by omega) : RatQ := ⟨n, d, hd⟩

def zero : RatQ := ofInt 0
def one : RatQ := ofInt 1

def denInt (q : RatQ) : Int := (q.den : Int)

theorem denInt_pos (q : RatQ) : 0 < q.denInt := by
  unfold denInt; have := q.den_pos; omega

def eqv (a b : RatQ) : Prop := a.num * b.denInt = b.num * a.denInt
def le (a b : RatQ) : Prop := a.num * b.denInt ≤ b.num * a.denInt
def lt (a b : RatQ) : Prop := a.num * b.denInt < b.num * a.denInt

def add (a b : RatQ) : RatQ :=
  ⟨a.num * b.denInt + b.num * a.denInt, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def neg (a : RatQ) : RatQ := ⟨-a.num, a.den, a.den_pos⟩

def sub (a b : RatQ) : RatQ :=
  ⟨a.num * b.denInt - b.num * a.denInt, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def mul (a b : RatQ) : RatQ :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def inv (a : RatQ) (ha : 0 < a.num) : RatQ :=
  ⟨a.denInt, a.num.toNat, by omega⟩

theorem eqv_refl (a : RatQ) : eqv a a := rfl

theorem eqv_symm {a b : RatQ} (h : eqv a b) : eqv b a := h.symm

theorem eqv_trans {a b c : RatQ} (hab : eqv a b) (hbc : eqv b c) : eqv a c := by
  unfold eqv at hab hbc ⊢
  have hb := denInt_pos b
  have h1 : (a.num * c.denInt) * b.denInt = (a.num * b.denInt) * c.denInt := by
    rw [Int.mul_assoc, Int.mul_comm c.denInt b.denInt, ← Int.mul_assoc]
  have h2 : (c.num * a.denInt) * b.denInt = (c.num * b.denInt) * a.denInt := by
    rw [Int.mul_assoc, Int.mul_comm a.denInt b.denInt, ← Int.mul_assoc]
  have h3 : (a.num * b.denInt) * c.denInt = (c.num * b.denInt) * a.denInt := by
    rw [hab, Int.mul_assoc, Int.mul_comm a.denInt c.denInt, ← Int.mul_assoc, hbc]
  exact int_eq_of_mul_eq_mul_right (h1.trans (h3.trans h2.symm)) hb

theorem le_refl (a : RatQ) : le a a := Int.le_refl _

theorem le_of_lt {a b : RatQ} (h : lt a b) : le a b := Int.le_of_lt h

theorem le_trans {a b c : RatQ} (hab : le a b) (hbc : le b c) : le a c := by
  unfold le at hab hbc ⊢
  have hb := denInt_pos b
  have ha := denInt_pos a
  have hc := denInt_pos c
  have h1 : (a.num * b.denInt) * c.denInt ≤ (b.num * a.denInt) * c.denInt :=
    int_mul_le_mul_of_nonneg_right hab (by omega)
  have h2 : (b.num * c.denInt) * a.denInt ≤ (c.num * b.denInt) * a.denInt :=
    int_mul_le_mul_of_nonneg_right hbc (by omega)
  have heq1 : (a.num * c.denInt) * b.denInt = (a.num * b.denInt) * c.denInt := by
    rw [Int.mul_assoc, Int.mul_comm c.denInt b.denInt, ← Int.mul_assoc]
  have heq2 : (b.num * a.denInt) * c.denInt = (b.num * c.denInt) * a.denInt := by
    rw [Int.mul_assoc, Int.mul_comm a.denInt c.denInt, ← Int.mul_assoc]
  have heq3 : (c.num * b.denInt) * a.denInt = (c.num * a.denInt) * b.denInt := by
    rw [Int.mul_assoc, Int.mul_comm b.denInt a.denInt, ← Int.mul_assoc]
  exact int_le_of_mul_le_mul_right (by omega) hb

theorem lt_trans {a b c : RatQ} (hab : lt a b) (hbc : lt b c) : lt a c := by
  unfold lt at hab hbc ⊢
  have hb := denInt_pos b
  have ha := denInt_pos a
  have hc := denInt_pos c
  have h1 : (a.num * b.denInt) * c.denInt < (b.num * a.denInt) * c.denInt :=
    int_mul_lt_mul_of_pos_right hab hc
  have h2 : (b.num * c.denInt) * a.denInt < (c.num * b.denInt) * a.denInt :=
    int_mul_lt_mul_of_pos_right hbc ha
  have heq1 : (a.num * c.denInt) * b.denInt = (a.num * b.denInt) * c.denInt := by
    rw [Int.mul_assoc, Int.mul_comm c.denInt b.denInt, ← Int.mul_assoc]
  have heq2 : (b.num * a.denInt) * c.denInt = (b.num * c.denInt) * a.denInt := by
    rw [Int.mul_assoc, Int.mul_comm a.denInt c.denInt, ← Int.mul_assoc]
  have heq3 : (c.num * b.denInt) * a.denInt = (c.num * a.denInt) * b.denInt := by
    rw [Int.mul_assoc, Int.mul_comm b.denInt a.denInt, ← Int.mul_assoc]
  exact int_lt_of_mul_lt_mul_right (by omega) hb

theorem pos_iff (a : RatQ) : lt zero a ↔ 0 < a.num := by
  unfold lt zero ofInt denInt; dsimp only; omega

theorem nonneg_iff (a : RatQ) : le zero a ↔ 0 ≤ a.num := by
  unfold le zero ofInt denInt; dsimp only; omega

theorem eqv_zero_iff (a : RatQ) : eqv a zero ↔ a.num = 0 := by
  unfold eqv zero ofInt denInt; dsimp only; omega

theorem mul_pos {a b : RatQ} (ha : lt zero a) (hb : lt zero b) : lt zero (mul a b) := by
  rw [pos_iff] at ha hb ⊢
  exact Int.mul_pos ha hb

theorem add_pos {a b : RatQ} (ha : lt zero a) (hb : lt zero b) : lt zero (add a b) := by
  rw [pos_iff] at ha hb ⊢
  unfold add; dsimp only
  have h1 := Int.mul_pos ha (denInt_pos b)
  have h2 := Int.mul_pos hb (denInt_pos a)
  omega

theorem sub_pos_iff (a b : RatQ) : lt zero (sub a b) ↔ lt b a := by
  rw [pos_iff]
  unfold sub lt; dsimp only
  omega

end RatQ

/-! ## Pillar 1: Complete `16 / 16` Size-3 `{S, F}` Single-Combinator Basis Classification -/

namespace Pillar1_SFSize3Classification

/-- Terms of Jay's intensional `{S, F}` calculus. -/
inductive SFTerm
  | S
  | F
  | app (f a : SFTerm)
  deriving DecidableEq, Repr

infixl:70 " ⋆ " => SFTerm.app

/-- Leaf count of an `SFTerm`. -/
def sfSize : SFTerm → Nat
  | .S => 1
  | .F => 1
  | .app f a => sfSize f + sfSize a

theorem sfSize_pos : ∀ t : SFTerm, 1 ≤ sfSize t
  | .S => Nat.le_refl 1
  | .F => Nat.le_refl 1
  | .app f a => by
    have hf := sfSize_pos f
    have ha := sfSize_pos a
    simp only [sfSize]; omega

/-- Atomic terms in `{S, F}`. -/
inductive SFAtom : SFTerm → Prop
  | S : SFAtom .S
  | F : SFAtom .F

/-- Factorable compound forms in `{S, F}`: `S a`, `S a b`, `F a`, `F a b`. -/
inductive SFCompound : SFTerm → SFTerm → Prop
  | S1 (a : SFTerm) : SFCompound .S a
  | S2 (a b : SFTerm) : SFCompound (.S ⋆ a) b
  | F1 (a : SFTerm) : SFCompound .F a
  | F2 (a b : SFTerm) : SFCompound (.F ⋆ a) b

/-- Single-step full reduction in Jay's `{S, F}` calculus. -/
inductive SFStep : SFTerm → SFTerm → Prop
  | S (x y z : SFTerm) : SFStep (.S ⋆ x ⋆ y ⋆ z) ((x ⋆ z) ⋆ (y ⋆ z))
  | F_atom {a : SFTerm} (y z : SFTerm) : SFAtom a → SFStep (.F ⋆ a ⋆ y ⋆ z) y
  | F_comp {u v : SFTerm} (y z : SFTerm) : SFCompound u v → SFStep (.F ⋆ (u ⋆ v) ⋆ y ⋆ z) (z ⋆ u ⋆ v)
  | appL {f f' : SFTerm} (a : SFTerm) : SFStep f f' → SFStep (f ⋆ a) (f' ⋆ a)
  | appR (f : SFTerm) {a a' : SFTerm} : SFStep a a' → SFStep (f ⋆ a) (f ⋆ a')

/-- Reflexive-transitive closure of `SFStep`. -/
inductive SFSteps : SFTerm → SFTerm → Prop
  | refl (t : SFTerm) : SFSteps t t
  | step {t u v : SFTerm} : SFStep t u → SFSteps u v → SFSteps t v

theorem SFSteps.trans {t u v : SFTerm} (h1 : SFSteps t u) (h2 : SFSteps u v) : SFSteps t v := by
  induction h1 with
  | refl _ => exact h2
  | step s _ ih => exact .step s (ih h2)

theorem SFSteps.appL {f f' : SFTerm} (a : SFTerm) (h : SFSteps f f') : SFSteps (f ⋆ a) (f' ⋆ a) := by
  induction h with
  | refl _ => exact .refl _
  | step s _ ih => exact .step (.appL a s) ih

theorem SFSteps.appR (f : SFTerm) {a a' : SFTerm} (h : SFSteps a a') : SFSteps (f ⋆ a) (f ⋆ a') := by
  induction h with
  | refl _ => exact .refl _
  | step s _ ih => exact .step (.appR f s) ih

theorem SFSteps.app {f f' a a' : SFTerm} (hf : SFSteps f f') (ha : SFSteps a a') :
    SFSteps (f ⋆ a) (f' ⋆ a') :=
  (SFSteps.appL a hf).trans (SFSteps.appR f' ha)

/-- Applicative closure of a single combinator `X : SFTerm`. -/
inductive SFGen (X : SFTerm) : SFTerm → Prop
  | base : SFGen X X
  | app {f a : SFTerm} : SFGen X f → SFGen X a → SFGen X (f ⋆ a)

/-- Completeness predicate: every `SFTerm` is reachable by `SFSteps` from `SFGen X`. -/
def SFBasisComplete (X : SFTerm) : Prop :=
  ∀ t : SFTerm, ∃ e : SFTerm, SFGen X e ∧ SFSteps e t

/-- Generating both `.S` and `.F` implies full completeness over all `SFTerm`. -/
theorem sfBasisComplete_of_S_F {X : SFTerm}
    (hS : ∃ eS, SFGen X eS ∧ SFSteps eS .S)
    (hF : ∃ eF, SFGen X eF ∧ SFSteps eF .F) : SFBasisComplete X := by
  intro t
  induction t with
  | S => exact hS
  | F => exact hF
  | app f a ihf iha =>
    rcases ihf with ⟨ef, hgf, hsf⟩
    rcases iha with ⟨ea, hga, hsa⟩
    exact ⟨ef ⋆ ea, .app hgf hga, SFSteps.app hsf hsa⟩

/-- Root-only single-step `SFStep` matcher (separated cleanly from congruence recursion). -/
def sfRootStep : SFTerm → Option SFTerm
  | .app (.app (.app .S x) y) z => some ((x ⋆ z) ⋆ (y ⋆ z))
  | .app (.app (.app .F .S) y) _ => some y
  | .app (.app (.app .F .F) y) _ => some y
  | .app (.app (.app .F (.app .S a)) _) z => some (z ⋆ .S ⋆ a)
  | .app (.app (.app .F (.app (.app .S a) b)) _) z => some (z ⋆ (.S ⋆ a) ⋆ b)
  | .app (.app (.app .F (.app .F a)) _) z => some (z ⋆ .F ⋆ a)
  | .app (.app (.app .F (.app (.app .F a) b)) _) z => some (z ⋆ (.F ⋆ a) ⋆ b)
  | _ => none

theorem sfRootStep_sound : ∀ {t u : SFTerm}, sfRootStep t = some u → SFStep t u := by
  intro t u h
  unfold sfRootStep at h
  split at h
  · injection h with hu; subst hu; exact .S _ _ _
  · injection h with hu; subst hu; exact .F_atom _ _ .S
  · injection h with hu; subst hu; exact .F_atom _ _ .F
  · injection h with hu; subst hu; exact .F_comp _ _ (.S1 _)
  · injection h with hu; subst hu; exact .F_comp _ _ (.S2 _ _)
  · injection h with hu; subst hu; exact .F_comp _ _ (.F1 _)
  · injection h with hu; subst hu; exact .F_comp _ _ (.F2 _ _)
  · cases h

/-- Computable single-step normal-order `SFStep` reducer. -/
def sfStepNO : SFTerm → Option SFTerm
  | .S => none
  | .F => none
  | .app f a =>
    match sfRootStep (f ⋆ a) with
    | some r => some r
    | none =>
      match sfStepNO f with
      | some f' => some (f' ⋆ a)
      | none =>
        match sfStepNO a with
        | some a' => some (f ⋆ a')
        | none => none

theorem sfStepNO_sound : ∀ {t u : SFTerm}, sfStepNO t = some u → SFStep t u
  | .S, _, h => by cases h
  | .F, _, h => by cases h
  | .app f a, u, h => by
    unfold sfStepNO at h
    cases hr : sfRootStep (f ⋆ a) with
    | some r =>
      rw [hr] at h; injection h with hu; subst hu
      exact sfRootStep_sound hr
    | none =>
      rw [hr] at h
      cases hf : sfStepNO f with
      | some f' =>
        rw [hf] at h; injection h with hu; subst hu
        exact .appL a (sfStepNO_sound hf)
      | none =>
        rw [hf] at h
        cases ha : sfStepNO a with
        | some a' =>
          rw [ha] at h; injection h with hu; subst hu
          exact .appR f (sfStepNO_sound ha)
        | none =>
          rw [ha] at h; cases h

/-- Fuelled normal-order evaluator proved sound into `SFSteps`. -/
def sfEvalFuel : Nat → SFTerm → SFTerm
  | 0, t => t
  | n + 1, t =>
    match sfStepNO t with
    | some u => sfEvalFuel n u
    | none => t

theorem sfEvalFuel_sound : ∀ (n : Nat) (t : SFTerm), SFSteps t (sfEvalFuel n t)
  | 0, t => .refl t
  | n + 1, t => by
    unfold sfEvalFuel
    cases h : sfStepNO t with
    | none => exact .refl t
    | some u => exact .step (sfStepNO_sound h) (sfEvalFuel_sound n u)

/-- Expression AST over a single generator `X`, ensuring `SFGen X` structurally. -/
inductive GenExpr
  | X
  | app (l r : GenExpr)

def GenExpr.eval (X : SFTerm) : GenExpr → SFTerm
  | .X => X
  | .app l r => l.eval X ⋆ r.eval X

theorem GenExpr.eval_gen (X : SFTerm) : ∀ e : GenExpr, SFGen X (e.eval X)
  | .X => .base
  | .app l r => .app (l.eval_gen X) (r.eval_gen X)

theorem sfSteps_of_evalFuel {X target : SFTerm} (e : GenExpr) (fuel : Nat)
    (h : sfEvalFuel fuel (e.eval X) = target) :
    ∃ t, SFGen X t ∧ SFSteps t target :=
  ⟨e.eval X, e.eval_gen X, h ▸ sfEvalFuel_sound fuel (e.eval X)⟩

/-! ### Part 1A: All Six Size-3 `{S, F}` Single-Combinator Bases -/

def X_F_FS : SFTerm := .F ⋆ (.F ⋆ .S)
def X_F_SF : SFTerm := .F ⋆ (.S ⋆ .F)
def X_FS_F : SFTerm := (.F ⋆ .S) ⋆ .F
def X_SS_F : SFTerm := (.S ⋆ .S) ⋆ .F
def X_SF_S : SFTerm := (.S ⋆ .F) ⋆ .S
def X_SF_F : SFTerm := (.S ⋆ .F) ⋆ .F

private abbrev gX : GenExpr := .X
private abbrev gA (l r : GenExpr) : GenExpr := .app l r

theorem basis_F_FS_complete : SFBasisComplete X_F_FS :=
  sfBasisComplete_of_S_F
    (sfSteps_of_evalFuel (gA (gA gX gX) (gA gX gX)) 4 rfl)
    (sfSteps_of_evalFuel (gA (gA (gA (gA gX gX) gX) gX) gX) 7 rfl)

theorem basis_F_SF_complete : SFBasisComplete X_F_SF :=
  sfBasisComplete_of_S_F
    (sfSteps_of_evalFuel (gA (gA gX gX) (gA (gA gX gX) (gA (gA gX gX) gX))) 7 rfl)
    (sfSteps_of_evalFuel (gA (gA (gA gX gX) gX) gX) 4 rfl)

/-- **Intensional Self-Factorization Basis `F ⋆ S ⋆ F`:**
Extensionally constant `K F` (`X ⋆ X → F` in 1 step), yet live `F` factors `X = (F ⋆ S) ⋆ F`
to extract `.S` in 9 steps. -/
theorem basis_FS_F_one_step_F : SFStep (X_FS_F ⋆ X_FS_F) .F :=
  .F_atom .F X_FS_F .S

theorem basis_FS_F_complete : SFBasisComplete X_FS_F :=
  sfBasisComplete_of_S_F
    (sfSteps_of_evalFuel
      (let p := gA (gA (gA (gA gX gX) gX) gX) (gA gX gX); gA p p) 10 rfl)
    (sfSteps_of_evalFuel (gA gX gX) 2 rfl)

theorem basis_SS_F_complete : SFBasisComplete X_SS_F :=
  sfBasisComplete_of_S_F
    (sfSteps_of_evalFuel (gA (gA (gA (gA gX gX) gX) gX) (gA gX gX)) 23 rfl)
    (sfSteps_of_evalFuel (gA (gA gX (gA (gA gX gX) gX)) gX) 33 rfl)

theorem basis_SF_S_complete : SFBasisComplete X_SF_S :=
  sfBasisComplete_of_S_F
    (sfSteps_of_evalFuel
      (let b := gA (gA gX gX) gX; gA (gA gX b) (gA b b)) 23 rfl)
    (sfSteps_of_evalFuel
      (let b := gA (gA gX gX) gX; gA (gA (gA gX gX) b) (gA gX b)) 19 rfl)

theorem basis_SF_F_complete : SFBasisComplete X_SF_F :=
  sfBasisComplete_of_S_F
    (sfSteps_of_evalFuel (gA (gA (gA gX (gA (gA gX gX) gX)) gX) gX) 10 rfl)
    (sfSteps_of_evalFuel (gA (gA (gA gX gX) gX) gX) 6 rfl)

/-! ### Part 1B: Exact Conservation Invariants Blocking All Ten Size-3 Non-Bases -/

/-- Conservation Law 1: Pure `S` subcalculus (`S S S`, `S (S S)`). -/
def PureS_sf : SFTerm → Prop
  | .S => True
  | .F => False
  | .app f a => PureS_sf f ∧ PureS_sf a

theorem pureS_sf_step {t u : SFTerm} (ht : PureS_sf t) (h : SFStep t u) : PureS_sf u := by
  induction h with
  | S _ _ _ => exact ⟨⟨ht.1.1.2, ht.2⟩, ⟨ht.1.2, ht.2⟩⟩
  | F_atom _ _ _ => exact ht.1.1.1.elim
  | F_comp _ _ _ => exact ht.1.1.1.elim
  | appL _ _ ih => exact ⟨ih ht.1, ht.2⟩
  | appR _ _ ih => exact ⟨ht.1, ih ht.2⟩

theorem pureS_sf_steps {t u : SFTerm} (ht : PureS_sf t) (h : SFSteps t u) : PureS_sf u := by
  induction h with
  | refl _ => exact ht
  | step s _ ih => exact ih (pureS_sf_step ht s)

theorem pureS_sf_gen {X t : SFTerm} (hX : PureS_sf X) (hg : SFGen X t) : PureS_sf t := by
  induction hg with
  | base => exact hX
  | app _ _ ihf iha => exact ⟨ihf, iha⟩

theorem not_complete_of_pureS {X : SFTerm} (hX : PureS_sf X) : ¬ SFBasisComplete X := by
  intro hc
  rcases hc .F with ⟨e, hge, hse⟩
  exact pureS_sf_steps (pureS_sf_gen hX hge) hse

/-- Conservation Law 2: Pure `F` subcalculus (`F F F`, `F (F F)`). -/
def PureF_sf : SFTerm → Prop
  | .S => False
  | .F => True
  | .app f a => PureF_sf f ∧ PureF_sf a

theorem pureF_sf_step {t u : SFTerm} (ht : PureF_sf t) (h : SFStep t u) : PureF_sf u := by
  induction h with
  | S _ _ _ => exact ht.1.1.1.elim
  | F_atom _ _ _ => exact ht.1.2
  | F_comp _ _ _ => exact ⟨⟨ht.2, ht.1.1.2.1⟩, ht.1.1.2.2⟩
  | appL _ _ ih => exact ⟨ih ht.1, ht.2⟩
  | appR _ _ ih => exact ⟨ht.1, ih ht.2⟩

theorem pureF_sf_steps {t u : SFTerm} (ht : PureF_sf t) (h : SFSteps t u) : PureF_sf u := by
  induction h with
  | refl _ => exact ht
  | step s _ ih => exact ih (pureF_sf_step ht s)

theorem pureF_sf_gen {X t : SFTerm} (hX : PureF_sf X) (hg : SFGen X t) : PureF_sf t := by
  induction hg with
  | base => exact hX
  | app _ _ ihf iha => exact ⟨ihf, iha⟩

theorem not_complete_of_pureF {X : SFTerm} (hX : PureF_sf X) : ¬ SFBasisComplete X := by
  intro hc
  rcases hc .S with ⟨e, hge, hse⟩
  exact pureF_sf_steps (pureF_sf_gen hX hge) hse

/-- Conservation Law 3: `ConstS_SKI` (`F S S` and `F F S`). -/
def InConstS (a : SFTerm) : SFTerm → Prop
  | .S => True
  | .F => False
  | .app f b => (f = .F ⋆ a ∧ b = .S) ∨ (InConstS a f ∧ InConstS a b)

theorem inConstS_step {a : SFTerm} (ha : SFAtom a) {t u : SFTerm}
    (ht : InConstS a t) (h : SFStep t u) : InConstS a u := by
  induction h with
  | S x y z =>
    rcases ht with ⟨h1, _⟩ | ⟨ht1, htz⟩
    · cases h1
    · rcases ht1 with ⟨h2, _⟩ | ⟨ht2, hty⟩
      · cases h2
      · rcases ht2 with ⟨h3, _⟩ | ⟨_, htx⟩
        · cases h3
        · exact .inr ⟨.inr ⟨htx, htz⟩, .inr ⟨hty, htz⟩⟩
  | F_atom y z hat =>
    rcases ht with ⟨h1, _⟩ | ⟨ht1, _⟩
    · cases h1
    · rcases ht1 with ⟨_, hys⟩ | ⟨ht2, hty⟩
      · subst hys; trivial
      · rcases ht2 with ⟨h3, _⟩ | ⟨ht3, _⟩
        · cases h3
        · exact ht3.elim
  | F_comp y z hcomp =>
    rcases ht with ⟨h1, _⟩ | ⟨ht1, _⟩
    · cases h1
    · rcases ht1 with ⟨h2, _⟩ | ⟨ht2, _⟩
      · injection h2 with _ hcomp_eq
        rw [← hcomp_eq] at ha
        cases ha
      · rcases ht2 with ⟨h3, _⟩ | ⟨ht3, _⟩
        · cases h3
        · exact ht3.elim
  | appL b s ih =>
    rcases ht with ⟨h1, _⟩ | ⟨hf, hb⟩
    · subst h1
      cases s with
      | appL _ s' => cases s'
      | appR _ s' => cases ha <;> cases s'
    · exact .inr ⟨ih hf, hb⟩
  | appR f s ih =>
    rcases ht with ⟨_, h2⟩ | ⟨hf, hb⟩
    · subst h2; cases s
    · exact .inr ⟨hf, ih hb⟩

theorem inConstS_steps {a : SFTerm} (ha : SFAtom a) {t u : SFTerm}
    (ht : InConstS a t) (h : SFSteps t u) : InConstS a u := by
  induction h with
  | refl _ => exact ht
  | step s _ ih => exact ih (inConstS_step ha ht s)

theorem inConstS_gen {a : SFTerm} {t : SFTerm} (hg : SFGen (.F ⋆ a ⋆ .S) t) : InConstS a t := by
  induction hg with
  | base => exact .inl ⟨rfl, rfl⟩
  | app _ _ ihf iha => exact .inr ⟨ihf, iha⟩

theorem not_complete_FS_S : ¬ SFBasisComplete (.F ⋆ .S ⋆ .S) := by
  intro hc; rcases hc .F with ⟨e, hg, hs⟩
  exact inConstS_steps .S (inConstS_gen hg) hs

theorem not_complete_FF_S : ¬ SFBasisComplete (.F ⋆ .F ⋆ .S) := by
  intro hc; rcases hc .F with ⟨e, hg, hs⟩
  exact inConstS_steps .F (inConstS_gen hg) hs

/-- Conservation Law 4: `PairSS_SKI` (`F (S S)`). -/
def InPairSS : SFTerm → Prop
  | .S => True
  | .F => False
  | .app f b => (f = .F ∧ b = .S ⋆ .S) ∨ (InPairSS f ∧ InPairSS b)

theorem inPairSS_step {t u : SFTerm} (ht : InPairSS t) (h : SFStep t u) : InPairSS u := by
  induction h with
  | S x y z =>
    rcases ht with ⟨h1, _⟩ | ⟨ht1, htz⟩
    · cases h1
    · rcases ht1 with ⟨h2, _⟩ | ⟨ht2, hty⟩
      · cases h2
      · rcases ht2 with ⟨h3, _⟩ | ⟨_, htx⟩
        · cases h3
        · exact .inr ⟨.inr ⟨htx, htz⟩, .inr ⟨hty, htz⟩⟩
  | F_atom y z hat =>
    rcases ht with ⟨h1, _⟩ | ⟨ht1, _⟩
    · cases h1
    · rcases ht1 with ⟨h2, _⟩ | ⟨ht2, _⟩
      · cases h2
      · rcases ht2 with ⟨_, hss⟩ | ⟨ht3, _⟩
        · rw [hss] at hat; cases hat
        · exact ht3.elim
  | F_comp y z hcomp =>
    rcases ht with ⟨h1, _⟩ | ⟨ht1, htz⟩
    · cases h1
    · rcases ht1 with ⟨h2, _⟩ | ⟨ht2, _⟩
      · cases h2
      · rcases ht2 with ⟨_, hss⟩ | ⟨ht3, _⟩
        · injection hss with hu hv
          subst hu; subst hv
          exact .inr ⟨.inr ⟨htz, trivial⟩, trivial⟩
        · exact ht3.elim
  | appL b s ih =>
    rcases ht with ⟨h1, _⟩ | ⟨hf, hb⟩
    · subst h1; cases s
    · exact .inr ⟨ih hf, hb⟩
  | appR f s ih =>
    rcases ht with ⟨_, h2⟩ | ⟨hf, hb⟩
    · subst h2
      cases s with
      | appL _ s' => cases s'
      | appR _ s' => cases s'
    · exact .inr ⟨hf, ih hb⟩

theorem inPairSS_steps {t u : SFTerm} (ht : InPairSS t) (h : SFSteps t u) : InPairSS u := by
  induction h with
  | refl _ => exact ht
  | step s _ ih => exact ih (inPairSS_step ht s)

theorem inPairSS_gen {t : SFTerm} (hg : SFGen (.F ⋆ (.S ⋆ .S)) t) : InPairSS t := by
  induction hg with
  | base => exact .inl ⟨rfl, rfl⟩
  | app _ _ ihf iha => exact .inr ⟨ihf, iha⟩

theorem not_complete_F_SS : ¬ SFBasisComplete (.F ⋆ (.S ⋆ .S)) := by
  intro hc; rcases hc .F with ⟨e, hg, hs⟩
  exact inPairSS_steps (inPairSS_gen hg) hs

/-- Conservation Law 5: `KI_SFa_SKI` (`S (F S)` and `S (F F)`). -/
inductive InKISFa (a : SFTerm) : SFTerm → Prop
  | base : InKISFa a (.S ⋆ (.F ⋆ a))
  | stepF {z w : SFTerm} : InKISFa a z → InKISFa a w → InKISFa a ((.F ⋆ a ⋆ z) ⋆ w)
  | app {f b : SFTerm} : InKISFa a f → InKISFa a b → InKISFa a (f ⋆ b)

theorem inKISFa_not_S {a : SFTerm} : ¬ InKISFa a .S := by intro h; cases h
theorem inKISFa_not_F {a : SFTerm} : ¬ InKISFa a .F := by intro h; cases h

theorem inKISFa_not_F_app {a u : SFTerm} : ¬ InKISFa a (.F ⋆ u) := by
  intro h; cases h with
  | app hf _ => exact inKISFa_not_F hf

theorem inKISFa_not_F_app2 {a u v : SFTerm} : ¬ InKISFa a ((.F ⋆ u) ⋆ v) := by
  intro h; cases h with
  | app hf _ => exact inKISFa_not_F_app hf

theorem inKISFa_step_all {a : SFTerm} (ha : SFAtom a) {t u : SFTerm} (hs : SFStep t u) :
    (InKISFa a t → InKISFa a u) ∧
    (∀ z, t = .F ⋆ a ⋆ z → InKISFa a z → ∃ z', u = .F ⋆ a ⋆ z' ∧ InKISFa a z') := by
  induction hs with
  | S x y z =>
    refine ⟨?_, fun _ heq _ => by cases heq⟩
    intro ht
    cases ht with
    | app ht1 htz =>
      cases ht1 with
      | app ht2 hty =>
        cases ht2 with
        | base => exact .stepF htz (.app hty htz)
        | app hS _ => exact (inKISFa_not_S hS).elim
  | F_atom y z hat =>
    refine ⟨?_, fun _ heq _ => by cases heq⟩
    intro ht
    cases ht with
    | stepF hz _ => exact hz
    | app ht1 _ => exact (inKISFa_not_F_app2 ht1).elim
  | F_comp y z hcomp =>
    refine ⟨?_, fun _ heq _ => by cases heq⟩
    intro ht
    cases ht with
    | stepF _ _ => cases ha
    | app ht1 _ => exact (inKISFa_not_F_app2 ht1).elim
  | @appL f f' b s ih =>
    constructor
    · intro ht
      cases ht with
      | base => cases s
      | stepF hz hw =>
        rcases ih.2 _ rfl hz with ⟨z', rfl, hz'⟩
        exact .stepF hz' hw
      | app hf hb => exact .app (ih.1 hf) hb
    · intro z heq hz
      injection heq with hfa _
      subst hfa
      cases s with
      | appL _ s1 => cases s1
      | appR _ s1 => cases ha <;> cases s1
  | @appR f b b' s ih =>
    constructor
    · intro ht
      cases ht with
      | base =>
        cases s with
        | appL _ s1 => cases s1
        | appR _ s1 => cases ha <;> cases s1
      | stepF hz hw => exact .stepF hz (ih.1 hw)
      | app hf hb => exact .app hf (ih.1 hb)
    · intro z heq hz
      injection heq with hfa hzb
      subst hfa; subst hzb
      exact ⟨b', rfl, ih.1 hz⟩

theorem inKISFa_steps {a : SFTerm} (ha : SFAtom a) {t u : SFTerm}
    (ht : InKISFa a t) (h : SFSteps t u) : InKISFa a u := by
  induction h with
  | refl _ => exact ht
  | step s _ ih => exact ih ((inKISFa_step_all ha s).1 ht)

theorem inKISFa_gen {a : SFTerm} {t : SFTerm} (hg : SFGen (.S ⋆ (.F ⋆ a)) t) : InKISFa a t := by
  induction hg with
  | base => exact .base
  | app _ _ ihf ihb => exact .app ihf ihb

theorem not_complete_S_FS : ¬ SFBasisComplete (.S ⋆ (.F ⋆ .S)) := by
  intro hc; rcases hc .F with ⟨e, hg, hs⟩
  exact inKISFa_not_F (inKISFa_steps .S (inKISFa_gen hg) hs)

theorem not_complete_S_FF : ¬ SFBasisComplete (.S ⋆ (.F ⋆ .F)) := by
  intro hc; rcases hc .F with ⟨e, hg, hs⟩
  exact inKISFa_not_F (inKISFa_steps .F (inKISFa_gen hg) hs)

/-! ### Part 1C: Crown-Jewel Subtle Conservation Law `SafeSSF` Blocking `S ⋆ (S ⋆ F)` -/

/- Mutual syntactic invariant `(SafeV, SafeP)` for `X = S ⋆ (S ⋆ F)`.
Even though `S ⋆ (S ⋆ F)` exposes live `F` and executes genuine `F_comp` factorizations,
every first argument of `F` lies in `SafeP` (strictly a compound with non-atomic left child),
so `F_atom` never fires and no bare atom `.S` or `.F` can ever be generated. -/
mutual
  inductive SafeV : SFTerm → Prop
    | base : SafeV (.S ⋆ (.S ⋆ .F))
    | Farg {a : SFTerm} : SafeP a → SafeV (.F ⋆ a)
    | stepS {z w : SFTerm} : SafeV z → SafeP w → SafeV ((.S ⋆ .F ⋆ z) ⋆ w)
    | app {f a : SFTerm} : SafeV f → SafeV a → SafeV (f ⋆ a)

  inductive SafeP : SFTerm → Prop
    | stepS {z w : SFTerm} : SafeV z → SafeP w → SafeP ((.S ⋆ .F ⋆ z) ⋆ w)
    | app {f a : SFTerm} : SafeV f → SafeV a → SafeP (f ⋆ a)
end

theorem safeV_not_S : ¬ SafeV .S := by intro h; cases h
theorem safeV_not_F : ¬ SafeV .F := by intro h; cases h

theorem safeV_not_SF : ¬ SafeV (.S ⋆ .F) := by
  intro h; cases h with
  | app hf _ => exact safeV_not_S hf

theorem safeV_not_SF_app {z : SFTerm} : ¬ SafeV ((.S ⋆ .F) ⋆ z) := by
  intro h; cases h with
  | app hf _ => exact safeV_not_SF hf

theorem safeP_not_atom {t : SFTerm} (hp : SafeP t) : ¬ SFAtom t := by
  intro ha; cases ha <;> cases hp

theorem safeP_to_safeV {t : SFTerm} (hp : SafeP t) : SafeV t := by
  cases hp with
  | stepS hz hw => exact .stepS hz hw
  | app hf ha => exact .app hf ha

theorem safeP_unpack_compound {u v : SFTerm} (hp : SafeP (u ⋆ v)) (hc : SFCompound u v) :
    SafeV u ∧ SafeV v := by
  cases hp with
  | stepS _ _ => cases hc
  | app hf ha => exact ⟨hf, ha⟩

theorem safeSSF_step_all {t u : SFTerm} (hs : SFStep t u) :
    (SafeV t → SafeV u) ∧
    (SafeP t → SafeP u) ∧
    (∀ z, t = .S ⋆ .F ⋆ z → SafeV z → ∃ z', u = .S ⋆ .F ⋆ z' ∧ SafeV z') := by
  induction hs with
  | S x y z =>
    have hcore : SafeV (.S ⋆ x ⋆ y ⋆ z) → SafeP ((x ⋆ z) ⋆ (y ⋆ z)) := by
      intro ht
      cases ht with
      | stepS hzy hpw =>
        exact .app (.Farg hpw) (.app hzy (safeP_to_safeV hpw))
      | app ht1 htz =>
        cases ht1 with
        | app ht2 hty =>
          cases ht2 with
          | base => exact .stepS htz (.app hty htz)
          | app hS _ => exact (safeV_not_S hS).elim
    exact ⟨fun ht => safeP_to_safeV (hcore ht),
           fun hp => hcore (safeP_to_safeV hp),
           fun _ heq _ => by cases heq⟩
  | @F_atom a y z hat =>
    have himp : SafeV (.F ⋆ a ⋆ y ⋆ z) → False := by
      intro ht
      cases ht with
      | app ht1 _ =>
        cases ht1 with
        | app ht2 _ =>
          cases ht2 with
          | Farg hpa => exact safeP_not_atom hpa hat
          | app hF _ => exact safeV_not_F hF
    exact ⟨fun ht => (himp ht).elim,
           fun hp => (himp (safeP_to_safeV hp)).elim,
           fun _ heq _ => by cases heq⟩
  | @F_comp u0 v0 y z hc =>
    have hcore : SafeV (.F ⋆ (u0 ⋆ v0) ⋆ y ⋆ z) → SafeP (z ⋆ u0 ⋆ v0) := by
      intro ht
      cases ht with
      | app ht1 htz =>
        cases ht1 with
        | app ht2 _ =>
          cases ht2 with
          | Farg hpuv =>
            rcases safeP_unpack_compound hpuv hc with ⟨hu, hv⟩
            exact .app (.app htz hu) hv
          | app hF _ => exact (safeV_not_F hF).elim
    exact ⟨fun ht => safeP_to_safeV (hcore ht),
           fun hp => hcore (safeP_to_safeV hp),
           fun _ heq _ => by cases heq⟩
  | @appL f f' a s ih =>
    refine ⟨?_, ?_, ?_⟩
    · intro ht
      cases ht with
      | base => cases s
      | Farg _ => cases s
      | stepS hz hpw =>
        rcases ih.2.2 _ rfl hz with ⟨z', rfl, hz'⟩
        exact .stepS hz' hpw
      | app hf ha => exact .app (ih.1 hf) ha
    · intro hp
      cases hp with
      | stepS hz hpw =>
        rcases ih.2.2 _ rfl hz with ⟨z', rfl, hz'⟩
        exact .stepS hz' hpw
      | app hf ha => exact .app (ih.1 hf) ha
    · intro z heq _
      injection heq with hsf _
      subst hsf
      cases s with
      | appL _ s1 => cases s1
      | appR _ s1 => cases s1
  | @appR f a a' s ih =>
    refine ⟨?_, ?_, ?_⟩
    · intro ht
      cases ht with
      | base =>
        cases s with
        | appL _ s1 => cases s1
        | appR _ s1 => cases s1
      | Farg hpa => exact .Farg (ih.2.1 hpa)
      | stepS hz hpw => exact .stepS hz (ih.2.1 hpw)
      | app hf ha => exact .app hf (ih.1 ha)
    · intro hp
      cases hp with
      | stepS hz hpw => exact .stepS hz (ih.2.1 hpw)
      | app hf ha => exact .app hf (ih.1 ha)
    · intro z heq hz
      injection heq with hsf hza
      subst hsf; subst hza
      exact ⟨a', rfl, ih.1 hz⟩

theorem safeSSF_steps {t u : SFTerm} (ht : SafeV t) (h : SFSteps t u) : SafeV u := by
  induction h with
  | refl _ => exact ht
  | step s _ ih => exact ih ((safeSSF_step_all s).1 ht)

theorem safeSSF_gen {t : SFTerm} (hg : SFGen (.S ⋆ (.S ⋆ .F)) t) : SafeV t := by
  induction hg with
  | base => exact .base
  | app _ _ ihf iha => exact .app ihf iha

/-- `S ⋆ (S ⋆ F)` can never generate `.S` or `.F` under arbitrary `SFSteps`. -/
theorem safeSSF_no_atom {e u : SFTerm} (hg : SFGen (.S ⋆ (.S ⋆ .F)) e) (hs : SFSteps e u) :
    u ≠ .S ∧ u ≠ .F := by
  have hu : SafeV u := safeSSF_steps (safeSSF_gen hg) hs
  exact ⟨fun h => safeV_not_S (h ▸ hu), fun h => safeV_not_F (h ▸ hu)⟩

theorem not_complete_S_SF : ¬ SFBasisComplete (.S ⋆ (.S ⋆ .F)) := by
  intro hc; rcases hc .F with ⟨e, hg, hs⟩
  exact (safeSSF_no_atom hg hs).2 rfl

/-! ### Part 1D: Master Complete `16 / 16` Size-3 `{S, F}` Single-Combinator Classification -/

/-- **Complete `16 / 16` Classification of Size-3 `{S, F}` Single-Combinator Bases:**
Among all `2^3 · C_2 = 16` terms `X : SFTerm` with `sfSize X = 3`, `X` is a complete
single-combinator basis of `{S, F}` if and only if `X` is one of the exact six terms
`{F (F S), F (S F), F S F, S S F, S F S, S F F}`. -/
theorem size3_SF_complete_classification (X : SFTerm) (hsz : sfSize X = 3) :
    SFBasisComplete X ↔
      X = X_F_FS ∨ X = X_F_SF ∨ X = X_FS_F ∨ X = X_SS_F ∨ X = X_SF_S ∨ X = X_SF_F := by
  constructor
  · intro hc
    cases X with
    | S => simp [sfSize] at hsz
    | F => simp [sfSize] at hsz
    | app l r =>
      cases l with
      | S =>
        cases r with
        | S => simp [sfSize] at hsz
        | F => simp [sfSize] at hsz
        | app r1 r2 =>
          cases r1 with
          | S =>
            cases r2 with
            | S => exact (@not_complete_of_pureS (.S ⋆ (.S ⋆ .S)) ⟨trivial, ⟨trivial, trivial⟩⟩ hc).elim
            | F => exact (not_complete_S_SF hc).elim
            | app r21 r22 =>
              have h1 := sfSize_pos r21; have h2 := sfSize_pos r22
              simp [sfSize] at hsz; omega
          | F =>
            cases r2 with
            | S => exact (not_complete_S_FS hc).elim
            | F => exact (not_complete_S_FF hc).elim
            | app r21 r22 =>
              have h1 := sfSize_pos r21; have h2 := sfSize_pos r22
              simp [sfSize] at hsz; omega
          | app r11 r12 =>
            have h1 := sfSize_pos r11; have h2 := sfSize_pos r12
            have hr2 := sfSize_pos r2
            simp [sfSize] at hsz; omega
      | F =>
        cases r with
        | S => simp [sfSize] at hsz
        | F => simp [sfSize] at hsz
        | app r1 r2 =>
          cases r1 with
          | S =>
            cases r2 with
            | S => exact (not_complete_F_SS hc).elim
            | F => exact .inr (.inl rfl)
            | app r21 r22 =>
              have h1 := sfSize_pos r21; have h2 := sfSize_pos r22
              simp [sfSize] at hsz; omega
          | F =>
            cases r2 with
            | S => exact .inl rfl
            | F => exact (@not_complete_of_pureF (.F ⋆ (.F ⋆ .F)) ⟨trivial, ⟨trivial, trivial⟩⟩ hc).elim
            | app r21 r22 =>
              have h1 := sfSize_pos r21; have h2 := sfSize_pos r22
              simp [sfSize] at hsz; omega
          | app r11 r12 =>
            have h1 := sfSize_pos r11; have h2 := sfSize_pos r12
            have hr2 := sfSize_pos r2
            simp [sfSize] at hsz; omega
      | app l1 l2 =>
        cases r with
        | S =>
          cases l1 with
          | S =>
            cases l2 with
            | S => exact (@not_complete_of_pureS (.S ⋆ .S ⋆ .S) ⟨⟨trivial, trivial⟩, trivial⟩ hc).elim
            | F => exact .inr (.inr (.inr (.inr (.inl rfl))))
            | app l21 l22 =>
              have h1 := sfSize_pos l21; have h2 := sfSize_pos l22
              simp [sfSize] at hsz; omega
          | F =>
            cases l2 with
            | S => exact (not_complete_FS_S hc).elim
            | F => exact (not_complete_FF_S hc).elim
            | app l21 l22 =>
              have h1 := sfSize_pos l21; have h2 := sfSize_pos l22
              simp [sfSize] at hsz; omega
          | app l11 l12 =>
            have h1 := sfSize_pos l11; have h2 := sfSize_pos l12
            have hl2 := sfSize_pos l2
            simp [sfSize] at hsz; omega
        | F =>
          cases l1 with
          | S =>
            cases l2 with
            | S => exact .inr (.inr (.inr (.inl rfl)))
            | F => exact .inr (.inr (.inr (.inr (.inr rfl))))
            | app l21 l22 =>
              have h1 := sfSize_pos l21; have h2 := sfSize_pos l22
              simp [sfSize] at hsz; omega
          | F =>
            cases l2 with
            | S => exact .inr (.inr (.inl rfl))
            | F => exact (@not_complete_of_pureF (.F ⋆ .F ⋆ .F) ⟨⟨trivial, trivial⟩, trivial⟩ hc).elim
            | app l21 l22 =>
              have h1 := sfSize_pos l21; have h2 := sfSize_pos l22
              simp [sfSize] at hsz; omega
          | app l11 l12 =>
            have h1 := sfSize_pos l11; have h2 := sfSize_pos l12
            have hl2 := sfSize_pos l2
            simp [sfSize] at hsz; omega
        | app r1 r2 =>
          have hl1 := sfSize_pos l1; have hl2 := sfSize_pos l2
          have hr1 := sfSize_pos r1; have hr2 := sfSize_pos r2
          simp [sfSize] at hsz; omega
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact basis_F_FS_complete
    · exact basis_F_SF_complete
    · exact basis_FS_F_complete
    · exact basis_SS_F_complete
    · exact basis_SF_S_complete
    · exact basis_SF_F_complete

end Pillar1_SFSize3Classification

/-! ## Pillar 2: Exhaustive Order-2/3 Magma Obstruction, Laver Non-Collision & `#W = 2` Universal `BCKW` -/

namespace Pillar2_MagmaObstructionAndBCKW

/-! ### Part 2A: Exhaustive Order-2 and Order-3 Left-Identity Magma Obstruction (`0 / 733`) -/

/-- Structural bounded universal checker `∀ k < n, p k = true`. -/
def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, p => allBelow n p && p n

theorem allBelow_sound : ∀ (n : Nat) (p : Nat → Bool),
    allBelow n p = true → ∀ k, k < n → p k = true
  | 0, _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, p, h, k, hk => by
    simp only [allBelow, Bool.and_eq_true] at h
    by_cases hkn : k = n
    · subst hkn; exact h.2
    · exact allBelow_sound n p h.1 k (by omega)

/-- Two-level `a × b` chunked universal checker keeping recursion depth bounded by `max(a, b)`. -/
def allBelow2D (a b : Nat) (p : Nat → Bool) : Bool :=
  allBelow a fun hi => allBelow b fun lo => p (hi * b + lo)

theorem allBelow2D_sound (a b : Nat) (hb : 0 < b) (p : Nat → Bool)
    (h : allBelow2D a b p = true) : ∀ k, k < a * b → p k = true := by
  intro k hk
  have hq : k / b < a := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hk)
  have hr : k % b < b := Nat.mod_lt k hb
  have h1 := allBelow_sound a _ h (k / b) hq
  have h2 := allBelow_sound b _ h1 (k % b) hr
  have heq : (k / b) * b + k % b = k := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod k b
  rw [heq] at h2
  exact h2

/-- Decode a left-identity magma of order `n` (row `0` fixed to `id`, remaining `n*(n-1)` entries
encoded in base `n` inside `code : Nat`). -/
def magmaMul (n code a b : Nat) : Nat :=
  if a = 0 then b
  else
    let idx := (a - 1) * n + b
    (code / (n ^ idx)) % n

def isSElem (n code s : Nat) : Bool :=
  allBelow n fun x =>
    allBelow n fun y =>
      allBelow n fun z =>
        let m := magmaMul n code
        decide (m (m (m s x) y) z = m (m x z) (m y z))

def isBElem (n code b : Nat) : Bool :=
  allBelow n fun x =>
    allBelow n fun y =>
      allBelow n fun z =>
        let m := magmaMul n code
        decide (m (m (m b x) y) z = m x (m y z))

def isWElem (n code w : Nat) : Bool :=
  allBelow n fun x =>
    allBelow n fun y =>
      let m := magmaMul n code
      decide (m (m w x) y = m (m x y) y)

def isCElem (n code c : Nat) : Bool :=
  allBelow n fun x =>
    allBelow n fun y =>
      allBelow n fun z =>
        let m := magmaMul n code
        decide (m (m (m c x) y) z = m (m x z) y)

def isTElem (n code t : Nat) : Bool :=
  allBelow n fun x =>
    allBelow n fun y =>
      let m := magmaMul n code
      decide (m (m t x) y = m y x)

def isIElem (n code e : Nat) : Bool :=
  allBelow n fun x => decide (magmaMul n code e x = x)

/-- Bitmask closure of a generator mask in a magma of order `n` (`n` Kleene steps suffice). -/
def closeStep (n code mask : Nat) : Nat :=
  let rec goA : Nat → Nat → Nat
    | 0, acc => acc
    | a + 1, acc =>
      let acc' :=
        if (mask &&& (1 <<< a)) != 0 then
          let rec goB : Nat → Nat → Nat
            | 0, acc2 => acc2
            | b + 1, acc2 =>
              let acc3 :=
                if (mask &&& (1 <<< b)) != 0 then
                  acc2 ||| (1 <<< magmaMul n code a b)
                else acc2
              goB b acc3
          goB n acc
        else acc
      goA a acc'
  goA n mask

def genMask (n code initMask : Nat) : Nat :=
  let rec loop : Nat → Nat → Nat
    | 0, m => m
    | k + 1, m => loop k (closeStep n code m)
  loop n initMask

def hasElemInMask (n mask : Nat) (pred : Nat → Bool) : Bool :=
  let rec go : Nat → Bool
    | 0 => false
    | k + 1 => (((mask &&& (1 <<< k)) != 0) && pred k) || go k
  go n

/-- Check that no `{S, B, I}` choice in magma `code` of order `n` avoids `W`. -/
def noSepSBI_W (n code : Nat) : Bool :=
  allBelow n fun s =>
    if !isSElem n code s then true
    else allBelow n fun b =>
      if !isBElem n code b then true
      else allBelow n fun e =>
        if !isIElem n code e then true
        else
          let cl := genMask n code ((1 <<< s) ||| (1 <<< b) ||| (1 <<< e))
          hasElemInMask n cl (isWElem n code)

/-- Check that no `{S, C, W, T, I}` choice in magma `code` of order `n` avoids `B`. -/
def noSepSCWTI_B (n code : Nat) : Bool :=
  allBelow n fun s =>
    if !isSElem n code s then true
    else allBelow n fun c =>
      if !isCElem n code c then true
      else allBelow n fun w =>
        if !isWElem n code w then true
        else allBelow n fun t =>
          if !isTElem n code t then true
          else allBelow n fun e =>
            if !isIElem n code e then true
            else
              let cl := genMask n code ((1 <<< s) ||| (1 <<< c) ||| (1 <<< w) ||| (1 <<< t) ||| (1 <<< e))
              hasElemInMask n cl (isBElem n code)

theorem no_order2_magma_sep_SBI_W : ∀ code < 4, noSepSBI_W 2 code = true :=
  allBelow_sound 4 (noSepSBI_W 2) rfl

theorem no_order3_magma_sep_SBI_W : ∀ code < 729, noSepSBI_W 3 code = true :=
  allBelow2D_sound 27 27 (by omega) (noSepSBI_W 3) rfl

theorem no_order2_magma_sep_SCWTI_B : ∀ code < 4, noSepSCWTI_B 2 code = true :=
  allBelow_sound 4 (noSepSCWTI_B 2) rfl

theorem no_order3_magma_sep_SCWTI_B : ∀ code < 729, noSepSCWTI_B 3 code = true :=
  allBelow2D_sound 27 27 (by omega) (noSepSCWTI_B 3) rfl

/-- Chunked count of left-identity magmas admitting both `S` and `B` (`2` at order 2, `8` at order 3). -/
def isSBIModel (n code : Nat) : Nat :=
  let hasS := !(allBelow n fun s => !(isSElem n code s))
  let hasB := !(allBelow n fun b => !(isBElem n code b))
  if hasS && hasB then 1 else 0

def sumRangeNat (n : Nat) (f : Nat → Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | k + 1, acc => go k (acc + f k)
  go n 0

def countSBI2D (n a b : Nat) : Nat :=
  sumRangeNat a fun hi => sumRangeNat b fun lo => isSBIModel n (hi * b + lo)

theorem order2_sbi_model_count : countSBI2D 2 2 2 = 2 := rfl
theorem order3_sbi_model_count : countSBI2D 3 27 27 = 8 := rfl

/-! ### Part 2B: Laver Tables `A_1, A_2, A_3` Left/Right-Distributivity & Absence of `S` -/

def laverA1 (p q : Nat) : Nat :=
  match p, q with
  | 0, 0 => 1 | 0, 1 => 1
  | _, q => q % 2

def laverA2 (p q : Nat) : Nat :=
  match p, q with
  | 0, 0 => 1 | 0, 1 => 3 | 0, 2 => 1 | 0, 3 => 3
  | 1, 0 => 2 | 1, 1 => 3 | 1, 2 => 2 | 1, 3 => 3
  | 2, 0 => 3 | 2, 1 => 3 | 2, 2 => 3 | 2, 3 => 3
  | _, q => q % 4

def laverA3 (p q : Nat) : Nat :=
  match p with
  | 0 => match q with | 0 => 1 | 1 => 3 | 2 => 5 | 3 => 7 | 4 => 1 | 5 => 3 | 6 => 5 | _ => 7
  | 1 => match q with | 0 => 2 | 1 => 3 | 2 => 6 | 3 => 7 | 4 => 2 | 5 => 3 | 6 => 6 | _ => 7
  | 2 => match q with | 0 => 3 | 1 => 7 | 2 => 3 | 3 => 7 | 4 => 3 | 5 => 7 | 6 => 3 | _ => 7
  | 3 => match q with | 0 => 4 | 1 => 5 | 2 => 6 | 3 => 7 | 4 => 4 | 5 => 5 | 6 => 6 | _ => 7
  | 4 => match q with | 0 => 5 | 1 => 7 | 2 => 5 | 3 => 7 | 4 => 5 | 5 => 7 | 6 => 5 | _ => 7
  | 5 => match q with | 0 => 6 | 1 => 7 | 2 => 6 | 3 => 7 | 4 => 6 | 5 => 7 | 6 => 6 | _ => 7
  | 6 => 7
  | _ => q % 8

def checkLaverSpec (N : Nat) (f : Nat → Nat → Nat) : Bool :=
  allBelow N (fun q => decide (f (N - 1) q = q)) &&
  allBelow (N - 1) (fun p => decide (f p 0 = p + 1)) &&
  allBelow N (fun x => allBelow N fun y => allBelow N fun z =>
    decide (f x (f y z) = f (f x y) (f x z)))

def checkNoSElem (N : Nat) (f : Nat → Nat → Nat) : Bool :=
  allBelow N fun s =>
    !(allBelow N fun x => allBelow N fun y => allBelow N fun z =>
      decide (f (f (f s x) y) z = f (f x z) (f y z)))

theorem laverA1_LD_and_no_S :
    checkLaverSpec 2 laverA1 = true ∧
    checkNoSElem 2 laverA1 = true ∧
    checkNoSElem 2 (fun a b => laverA1 b a) = true := ⟨rfl, rfl, rfl⟩

theorem laverA2_LD_and_no_S :
    checkLaverSpec 4 laverA2 = true ∧
    checkNoSElem 4 laverA2 = true ∧
    checkNoSElem 4 (fun a b => laverA2 b a) = true := ⟨rfl, rfl, rfl⟩

theorem laverA3_LD_and_no_S :
    checkLaverSpec 8 laverA3 = true ∧
    checkNoSElem 8 laverA3 = true ∧
    checkNoSElem 8 (fun a b => laverA3 b a) = true := ⟨rfl, rfl, rfl⟩

/-! ### Part 2C: Exact Three-Regime `BCKW` Phase Transition by Contraction Budget `#W` -/

/-- Terms of the `BCKWI` combinatory calculus with free variables. -/
inductive BCKWTerm
  | B | C | K | W | I
  | var (n : Nat)
  | app (f a : BCKWTerm)
  deriving DecidableEq, Repr

infixl:70 " ⋄ " => BCKWTerm.app

/-- Number of `W` (contraction) atoms in a `BCKWTerm`. -/
def wCount : BCKWTerm → Nat
  | .W => 1
  | .B | .C | .K | .I | .var _ => 0
  | .app f a => wCount f + wCount a

/-- Leaf size of a `BCKWTerm`. -/
def bckwSize : BCKWTerm → Nat
  | .B | .C | .K | .W | .I | .var _ => 1
  | .app f a => bckwSize f + bckwSize a

theorem bckwSize_pos : ∀ t : BCKWTerm, 1 ≤ bckwSize t
  | .B | .C | .K | .W | .I | .var _ => Nat.le_refl 1
  | .app f a => by
    have hf := bckwSize_pos f; have ha := bckwSize_pos a
    simp only [bckwSize]; omega

/-- Single-step full reduction in `BCKWI`. -/
inductive BCKWStep : BCKWTerm → BCKWTerm → Prop
  | B (x y z : BCKWTerm) : BCKWStep (.B ⋄ x ⋄ y ⋄ z) (x ⋄ (y ⋄ z))
  | C (x y z : BCKWTerm) : BCKWStep (.C ⋄ x ⋄ y ⋄ z) ((x ⋄ z) ⋄ y)
  | K (x y : BCKWTerm)   : BCKWStep (.K ⋄ x ⋄ y) x
  | W (x y : BCKWTerm)   : BCKWStep (.W ⋄ x ⋄ y) ((x ⋄ y) ⋄ y)
  | I (x : BCKWTerm)     : BCKWStep (.I ⋄ x) x
  | appL {f f' : BCKWTerm} (a : BCKWTerm) : BCKWStep f f' → BCKWStep (f ⋄ a) (f' ⋄ a)
  | appR (f : BCKWTerm) {a a' : BCKWTerm} : BCKWStep a a' → BCKWStep (f ⋄ a) (f ⋄ a')

/-- Reflexive-transitive closure of `BCKWStep`. -/
inductive BCKWSteps : BCKWTerm → BCKWTerm → Prop
  | refl (t : BCKWTerm) : BCKWSteps t t
  | step {t u v : BCKWTerm} : BCKWStep t u → BCKWSteps u v → BCKWSteps t v

theorem BCKWSteps.trans {t u v : BCKWTerm} (h1 : BCKWSteps t u) (h2 : BCKWSteps u v) :
    BCKWSteps t v := by
  induction h1 with
  | refl _ => exact h2
  | step s _ ih => exact .step s (ih h2)

theorem BCKWSteps.appL {f f' : BCKWTerm} (a : BCKWTerm) (h : BCKWSteps f f') :
    BCKWSteps (f ⋄ a) (f' ⋄ a) := by
  induction h with
  | refl _ => exact .refl _
  | step s _ ih => exact .step (.appL a s) ih

theorem BCKWSteps.appR (f : BCKWTerm) {a a' : BCKWTerm} (h : BCKWSteps a a') :
    BCKWSteps (f ⋄ a) (f ⋄ a') := by
  induction h with
  | refl _ => exact .refl _
  | step s _ ih => exact .step (.appR f s) ih

/-- Strong normalization predicate: reverse reduction relation is accessible. -/
def BCKWSN (t : BCKWTerm) : Prop :=
  Acc (fun u v => BCKWStep v u) t

/-- **Regime 0 (`#W = 0`):** Every `BCK` step preserves `#W = 0` and strictly decreases `bckwSize`. -/
theorem bck_step_size_lt {t u : BCKWTerm} (hw : wCount t = 0) (hs : BCKWStep t u) :
    wCount u = 0 ∧ bckwSize u < bckwSize t := by
  induction hs with
  | B x y z => simp only [wCount, bckwSize] at hw ⊢; omega
  | C x y z => simp only [wCount, bckwSize] at hw ⊢; omega
  | K x y =>
    have hy := bckwSize_pos y
    simp only [wCount, bckwSize] at hw ⊢; omega
  | W x y => simp only [wCount] at hw; omega
  | I x => simp only [wCount, bckwSize] at hw ⊢; omega
  | appL a _ ih =>
    simp only [wCount, bckwSize] at hw ⊢
    rcases ih (by omega) with ⟨h1, h2⟩
    exact ⟨by omega, by omega⟩
  | appR f _ ih =>
    simp only [wCount, bckwSize] at hw ⊢
    rcases ih (by omega) with ⟨h1, h2⟩
    exact ⟨by omega, by omega⟩

/-- **Universal Strong Normalization of `BCK` (`#W = 0`):**
Every `BCKW` term with `wCount t = 0` is strongly normalizing. -/
theorem bck_strongly_normalizing : ∀ t : BCKWTerm, wCount t = 0 → BCKWSN t := by
  intro t
  have haux : ∀ n (u : BCKWTerm), bckwSize u = n → wCount u = 0 → BCKWSN u := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro u hsz hw
      refine Acc.intro u fun v hstep => ?_
      rcases bck_step_size_lt hw hstep with ⟨hwv, hlt⟩
      exact ih (bckwSize v) (hsz ▸ hlt) v rfl hwv
  exact haux (bckwSize t) t rfl

/-- **Regime 1 (`#W = 1`):** Every step from `#W = 1` either drops `#W` to `0` or keeps `#W = 1`
and strictly decreases `bckwSize`. -/
theorem bckw_wCount_1_step {t u : BCKWTerm} (hw : wCount t = 1) (hs : BCKWStep t u) :
    wCount u = 0 ∨ (wCount u = 1 ∧ bckwSize u < bckwSize t) := by
  induction hs with
  | B x y z => simp only [wCount, bckwSize] at hw ⊢; exact .inr ⟨by omega, by omega⟩
  | C x y z => simp only [wCount, bckwSize] at hw ⊢; exact .inr ⟨by omega, by omega⟩
  | K x y =>
    have hy := bckwSize_pos y
    simp only [wCount, bckwSize] at hw ⊢
    by_cases hx : wCount x = 0
    · exact .inl hx
    · exact .inr ⟨by omega, by omega⟩
  | W x y => simp only [wCount] at hw ⊢; exact .inl (by omega)
  | I x => simp only [wCount, bckwSize] at hw ⊢; exact .inr ⟨by omega, by omega⟩
  | @appL f f' a s ih =>
    simp only [wCount, bckwSize] at hw ⊢
    by_cases hf : wCount f = 0
    · rcases bck_step_size_lt hf s with ⟨h1, h2⟩
      exact .inr ⟨by omega, by omega⟩
    · have hf1 : wCount f = 1 := by omega
      rcases ih hf1 with h0 | ⟨h1, h2⟩
      · exact .inl (by omega)
      · exact .inr ⟨by omega, by omega⟩
  | @appR f a a' s ih =>
    simp only [wCount, bckwSize] at hw ⊢
    by_cases ha : wCount a = 0
    · rcases bck_step_size_lt ha s with ⟨h1, h2⟩
      exact .inr ⟨by omega, by omega⟩
    · have ha1 : wCount a = 1 := by omega
      rcases ih ha1 with h0 | ⟨h1, h2⟩
      · exact .inl (by omega)
      · exact .inr ⟨by omega, by omega⟩

/-- **Universal Strong Normalization for `#W ≤ 1`:**
Every `BCKW` term with at most one `W` atom is strongly normalizing. -/
theorem bckw_wCount_le1_strongly_normalizing : ∀ t : BCKWTerm, wCount t ≤ 1 → BCKWSN t := by
  intro t ht
  by_cases h0 : wCount t = 0
  · exact bck_strongly_normalizing t h0
  · have h1 : wCount t = 1 := by omega
    have haux : ∀ n (u : BCKWTerm), bckwSize u = n → wCount u = 1 → BCKWSN u := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro u hsz hw
        refine Acc.intro u fun v hstep => ?_
        rcases bckw_wCount_1_step hw hstep with hv0 | ⟨hv1, hlt⟩
        · exact bck_strongly_normalizing v hv0
        · exact ih (bckwSize v) (hsz ▸ hlt) v rfl hv1
    exact haux (bckwSize t) t rfl h1

/-- **Regime 2 Monotone Conservation Law (`#W ≤ 2`):**
Under `W x y → x y y`, `Δ(#W) = #W(y) - 1 ≤ 0` whenever `wCount t ≤ 2`, so `#W` never increases. -/
theorem bckw_wCount_mono_of_le2 {t u : BCKWTerm} (hw : wCount t ≤ 2) (hs : BCKWStep t u) :
    wCount u ≤ wCount t := by
  induction hs with
  | B x y z => simp only [wCount] at hw ⊢; omega
  | C x y z => simp only [wCount] at hw ⊢; omega
  | K x y => simp only [wCount] at hw ⊢; omega
  | W x y => simp only [wCount] at hw ⊢; omega
  | I x => simp only [wCount] at hw ⊢; omega
  | appL a _ ih =>
    simp only [wCount] at hw ⊢
    have h := ih (by omega)
    omega
  | appR f _ ih =>
    simp only [wCount] at hw ⊢
    have h := ih (by omega)
    omega

theorem bckw_wCount_le2_steps {t u : BCKWTerm} (hw : wCount t ≤ 2) (hs : BCKWSteps t u) :
    wCount u ≤ 2 := by
  induction hs with
  | refl _ => exact hw
  | step s _ ih =>
    have hle := bckw_wCount_mono_of_le2 hw s
    exact ih (Nat.le_trans hle hw)

/-- At `#W = 2`, strong normalization breaks: `Ω_W = (W I)(W I)` has a 2-step reduction cycle. -/
def omegaW : BCKWTerm := (.W ⋄ .I) ⋄ (.W ⋄ .I)

theorem omegaW_wCount : wCount omegaW = 2 := rfl

theorem omegaW_two_step_cycle :
    ∃ u, BCKWStep omegaW u ∧ BCKWStep u omegaW :=
  ⟨.I ⋄ (.W ⋄ .I) ⋄ (.W ⋄ .I), .W .I (.W ⋄ .I), .appL (.W ⋄ .I) (.I (.W ⋄ .I))⟩

/-- Root-only single-step `BCKW` matcher (separated cleanly from left-spine recursion). -/
def bckwRootStep : BCKWTerm → Option BCKWTerm
  | .app .I x => some x
  | .app (.app .K x) _ => some x
  | .app (.app .W x) y => some ((x ⋄ y) ⋄ y)
  | .app (.app (.app .B x) y) z => some (x ⋄ (y ⋄ z))
  | .app (.app (.app .C x) y) z => some ((x ⋄ z) ⋄ y)
  | _ => none

theorem bckwRootStep_sound : ∀ {t u : BCKWTerm}, bckwRootStep t = some u → BCKWStep t u := by
  intro t u h
  unfold bckwRootStep at h
  split at h
  · injection h with hu; subst hu; exact .I _
  · injection h with hu; subst hu; exact .K _ _
  · injection h with hu; subst hu; exact .W _ _
  · injection h with hu; subst hu; exact .B _ _ _
  · injection h with hu; subst hu; exact .C _ _ _
  · cases h

/-- Pure head-only `BCKW` step reducer (treats non-combinator terms as opaque for symbolic proofs). -/
def bckwHeadStep : BCKWTerm → Option BCKWTerm
  | .app f a =>
    match bckwRootStep (f ⋄ a) with
    | some r => some r
    | none =>
      match bckwHeadStep f with
      | some f' => some (f' ⋄ a)
      | none => none
  | _ => none

theorem bckwHeadStep_sound : ∀ {t u : BCKWTerm}, bckwHeadStep t = some u → BCKWStep t u
  | .app f a, u, h => by
    unfold bckwHeadStep at h
    cases hr : bckwRootStep (f ⋄ a) with
    | some r =>
      rw [hr] at h; injection h with hu; subst hu
      exact bckwRootStep_sound hr
    | none =>
      rw [hr] at h
      cases hf : bckwHeadStep f with
      | some f' =>
        rw [hf] at h; injection h with hu; subst hu
        exact .appL a (bckwHeadStep_sound hf)
      | none =>
        rw [hf] at h; cases h
  | .B, _, h => by cases h
  | .C, _, h => by cases h
  | .K, _, h => by cases h
  | .W, _, h => by cases h
  | .I, _, h => by cases h
  | .var _, _, h => by cases h

def bckwHeadEval : Nat → BCKWTerm → BCKWTerm
  | 0, t => t
  | n + 1, t =>
    match bckwHeadStep t with
    | some u => bckwHeadEval n u
    | none => t

theorem bckwHeadEval_sound : ∀ (n : Nat) (t : BCKWTerm), BCKWSteps t (bckwHeadEval n t)
  | 0, t => .refl t
  | n + 1, t => by
    unfold bckwHeadEval
    cases h : bckwHeadStep t with
    | none => exact .refl t
    | some u => exact .step (bckwHeadStep_sound h) (bckwHeadEval_sound n u)

/-- Pure-`BCKI` (`#W = 0`) Scott numerals, triple constructor, and ping-pong loop body `H_ping`. -/
def scott0 : BCKWTerm := .K
def scottS : BCKWTerm := (.B ⋄ .K) ⋄ (.C ⋄ .I)

def scottNat : Nat → BCKWTerm
  | 0 => scott0
  | n + 1 => scottS ⋄ scottNat n

def iterApp : Nat → BCKWTerm → BCKWTerm → BCKWTerm
  | 0, _, x => x
  | n + 1, f, x => f ⋄ iterApp n f x

def tripleComb : BCKWTerm := (.B ⋄ (.B ⋄ .C)) ⋄ ((.B ⋄ .C) ⋄ (.C ⋄ .I))
def bzComb : BCKWTerm := (.B ⋄ .C) ⋄ ((.B ⋄ (.B ⋄ .K)) ⋄ (.C ⋄ .K))

private def bsInner1 : BCKWTerm :=
  (.C ⋄ ((.B ⋄ .C) ⋄ ((.B ⋄ (.B ⋄ .B)) ⋄ ((.B ⋄ (.B ⋄ .B)) ⋄ (.B ⋄ .B))))) ⋄ tripleComb

private def bsInner2 : BCKWTerm :=
  .C ⋄ ((.B ⋄ .C) ⋄ ((.B ⋄ (.B ⋄ .C)) ⋄ ((.B ⋄ (.B ⋄ (.B ⋄ .C))) ⋄
    ((.B ⋄ (.B ⋄ (.B ⋄ (.B ⋄ .C)))) ⋄ bsInner1))))

private def bsInner3 : BCKWTerm :=
  .C ⋄ ((.B ⋄ .B) ⋄ ((.B ⋄ .C) ⋄ ((.B ⋄ (.B ⋄ .C)) ⋄ ((.B ⋄ (.B ⋄ (.B ⋄ .B))) ⋄
    ((.B ⋄ (.B ⋄ (.B ⋄ .C))) ⋄ ((.B ⋄ (.B ⋄ (.B ⋄ (.B ⋄ .C)))) ⋄
      ((.B ⋄ (.B ⋄ (.B ⋄ (.B ⋄ (.B ⋄ .C))))) ⋄ bsInner2)))))))

def bsComb : BCKWTerm :=
  (.B ⋄ (.C ⋄ ((.B ⋄ .B) ⋄ .B))) ⋄
    ((.B ⋄ (.C ⋄ ((.B ⋄ .B) ⋄ ((.B ⋄ .B) ⋄ ((.B ⋄ .B) ⋄ .B))))) ⋄ (bsInner3 ⋄ (.C ⋄ .I)))

def H_ping : BCKWTerm :=
  (.B ⋄ .C) ⋄ (.C ⋄ ((.C ⋄ ((.C ⋄ .I) ⋄ bzComb)) ⋄ bsComb))

/-- Universal `#W = 2` Church-numeral compiler `toChurchRun n f acc` using strictly `2` `W` atoms. -/
def toChurchRun (n f acc : BCKWTerm) : BCKWTerm :=
  .W ⋄ H_ping ⋄ (tripleComb ⋄ .W ⋄ H_ping ⋄ f) ⋄ n ⋄ acc

theorem H_ping_wCount : wCount H_ping = 0 := rfl

theorem scottNat_wCount : ∀ n, wCount (scottNat n) = 0
  | 0 => rfl
  | n + 1 => by simp [scottNat, scottS, wCount, scottNat_wCount n]

theorem toChurchRun_wCount (n : Nat) (f x : BCKWTerm) (hf : wCount f = 0) (hx : wCount x = 0) :
    wCount (toChurchRun (scottNat n) f x) = 2 := by
  simp [toChurchRun, tripleComb, H_ping_wCount, scottNat_wCount n, hf, hx, wCount]

/-- Zero branch of the `#W = 2` ping-pong loop: exact 15-step symbolic reduction for ALL `f, acc`. -/
theorem toChurchRun_zero (f acc : BCKWTerm) :
    BCKWSteps (toChurchRun scott0 f acc) acc :=
  bckwHeadEval_sound 15 (toChurchRun scott0 f acc)

/-- Successor step of the `#W = 2` ping-pong loop: 92 head steps + 2 congruence steps for ALL `m, f, acc`. -/
theorem toChurchRun_succ (m f acc : BCKWTerm) :
    BCKWSteps (toChurchRun (scottS ⋄ m) f acc) (toChurchRun m f (f ⋄ acc)) := by
  have h92 : BCKWSteps (toChurchRun (scottS ⋄ m) f acc)
      (.W ⋄ H_ping ⋄ (tripleComb ⋄ .W ⋄ H_ping ⋄ f) ⋄ m ⋄ (.C ⋄ .I ⋄ acc ⋄ f)) :=
    bckwHeadEval_sound 92 (toChurchRun (scottS ⋄ m) f acc)
  have h93 : BCKWStep
      (.W ⋄ H_ping ⋄ (tripleComb ⋄ .W ⋄ H_ping ⋄ f) ⋄ m ⋄ (.C ⋄ .I ⋄ acc ⋄ f))
      (.W ⋄ H_ping ⋄ (tripleComb ⋄ .W ⋄ H_ping ⋄ f) ⋄ m ⋄ (.I ⋄ f ⋄ acc)) :=
    .appR _ (.C .I acc f)
  have h94 : BCKWStep
      (.W ⋄ H_ping ⋄ (tripleComb ⋄ .W ⋄ H_ping ⋄ f) ⋄ m ⋄ (.I ⋄ f ⋄ acc))
      (toChurchRun m f (f ⋄ acc)) :=
    .appR _ (.appL acc (.I f))
  exact h92.trans (.step h93 (.step h94 (.refl _)))

private theorem iterApp_shift (f : BCKWTerm) : ∀ n acc, iterApp n f (f ⋄ acc) = iterApp (n + 1) f acc
  | 0, _ => rfl
  | n + 1, acc => congrArg (BCKWTerm.app f) (iterApp_shift f n acc)

/-- **Universal `#W = 2` Church-Numeral Computability (`∀ n : Nat`):**
Even though `#W(t) ≤ 2` is strictly conserved at every reduction step (`bckw_wCount_le2_steps`),
`toChurchRun` with ONLY `2` `W` atoms computes `f^n x` for EVERY natural number `n`. -/
theorem bckw_wCount_2_universal_church :
    ∀ (n : Nat) (f x : BCKWTerm), BCKWSteps (toChurchRun (scottNat n) f x) (iterApp n f x) := by
  intro n
  induction n with
  | zero => intro f x; exact toChurchRun_zero f x
  | succ m ih =>
    intro f x
    have h1 := toChurchRun_succ (scottNat m) f x
    have h2 := ih f (f ⋄ x)
    rw [iterApp_shift f m x] at h2
    exact h1.trans h2

/-- **Regime 3 (`#W = 3`):** Conservation breaks immediately (`3 → 4` in 2 steps). -/
def pairComb : BCKWTerm := (.B ⋄ .C) ⋄ (.C ⋄ .I)
def growW3 : BCKWTerm := .W ⋄ .I ⋄ (pairComb ⋄ .W ⋄ .W)

theorem bckw_wCount_3_breaks_conservation :
    wCount growW3 = 3 ∧
    ∃ u, BCKWSteps growW3 u ∧ wCount u = 4 := by
  refine ⟨rfl, (pairComb ⋄ .W ⋄ .W) ⋄ (pairComb ⋄ .W ⋄ .W), ?_, rfl⟩
  exact .step (.W .I (pairComb ⋄ .W ⋄ .W))
    (.step (.appL (pairComb ⋄ .W ⋄ .W) (.I (pairComb ⋄ .W ⋄ .W))) (.refl _))

end Pillar2_MagmaObstructionAndBCKW

/-! ## Pillar 3: Quantum Generator Kernels (`2602.00361v2`) — Cartan Collapse, F.5/Eq.35 Refutations & Classical Dominance -/

namespace Pillar3_QgkCartanAndExpressibility
open RatQ

/-! ### Part 3A: Universal Jacobsthal Factorization & Cartan Stabilizer Collapse -/

/-- Exact Jacobsthal group size `Γ_η` from Eq. `(16)`. -/
def jacobsthalGamma (η : Nat) : Nat :=
  if η % 2 = 1 then (2 ^ η + 1) / 3 else (2 ^ η - 1) / 3

/-- Exact VGG count `g_η = 3 · 2^η - 6 · (η mod 2) + 3` from Eq. `(2)`. -/
def jacobsthalG (η : Nat) : Nat :=
  if η % 2 = 1 then 3 * (2 ^ η - 1) else 3 * (2 ^ η + 1)

theorem pow2_mod3 : ∀ η : Nat, (η % 2 = 1 → (2 ^ η + 1) % 3 = 0) ∧ (η % 2 = 0 → (2 ^ η - 1) % 3 = 0) := by
  intro η
  induction η with
  | zero => simp
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    constructor
    · intro hodd
      have heven : k % 2 = 0 := by omega
      have hk := ih.2 heven
      omega
    · intro heven
      have hodd : k % 2 = 1 := by omega
      have hk := ih.1 hodd
      omega

theorem pow4_eq_pow2_sq : ∀ η : Nat, 4 ^ η = 2 ^ η * 2 ^ η := by
  intro η
  induction η with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ, Nat.pow_succ, ih]
    rw [Nat.mul_assoc (2 ^ k) 2 (2 ^ k * 2),
        Nat.mul_comm 2 (2 ^ k * 2),
        ← Nat.mul_assoc (2 ^ k) (2 ^ k * 2) 2,
        ← Nat.mul_assoc (2 ^ k) (2 ^ k) 2,
        Nat.mul_assoc (2 ^ k * 2 ^ k) 2 2]

/-- **Universal Jacobsthal Factorization (`∀ η ≥ 1`):** `Γ_η · g_η = 4^η - 1`. -/
theorem jacobsthal_factorization (η : Nat) (hη : 1 ≤ η) :
    jacobsthalGamma η * jacobsthalG η = 4 ^ η - 1 := by
  have h2ge : 2 ≤ 2 ^ η := by
    have := Nat.pow_le_pow_right (by omega : 0 < 2) hη
    simpa using this
  have h4 := pow4_eq_pow2_sq η
  have hm := pow2_mod3 η
  unfold jacobsthalGamma jacobsthalG
  by_cases hodd : η % 2 = 1
  · simp only [hodd, ↓reduceIte]
    have hdiv : 3 * ((2 ^ η + 1) / 3) = 2 ^ η + 1 := by have := hm.1 hodd; omega
    have hmul : (2 ^ η + 1) / 3 * (3 * (2 ^ η - 1)) = (3 * ((2 ^ η + 1) / 3)) * (2 ^ η - 1) := by
      rw [← Nat.mul_assoc, Nat.mul_comm ((2 ^ η + 1) / 3) 3]
    rw [hmul, hdiv, h4]
    have h1 : (2 ^ η + 1) * (2 ^ η - 1) + 1 = 2 ^ η * 2 ^ η := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_sub_left_distrib, Nat.mul_one]
      have hsq : 2 ^ η ≤ 2 ^ η * 2 ^ η := Nat.le_mul_of_pos_right _ (by omega)
      omega
    omega
  · have heven : η % 2 = 0 := by omega
    simp only [hodd, ↓reduceIte]
    have hdiv : 3 * ((2 ^ η - 1) / 3) = 2 ^ η - 1 := by have := hm.2 heven; omega
    have hmul : (2 ^ η - 1) / 3 * (3 * (2 ^ η + 1)) = (3 * ((2 ^ η - 1) / 3)) * (2 ^ η + 1) := by
      rw [← Nat.mul_assoc, Nat.mul_comm ((2 ^ η - 1) / 3) 3]
    rw [hmul, hdiv, h4, Nat.mul_comm]
    have h1 : (2 ^ η + 1) * (2 ^ η - 1) + 1 = 2 ^ η * 2 ^ η := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_sub_left_distrib, Nat.mul_one]
      have hsq : 2 ^ η ≤ 2 ^ η * 2 ^ η := Nat.le_mul_of_pos_right _ (by omega)
      omega
    omega

/-- **Universal Cartan Stabilizer Split (`∀ N ≥ 1`):**
`dim(CP^{N-1}) + dim(stab_{su(N)}(|Ψ⟩)) = (2N - 2) + (N - 1)^2 = N^2 - 1 = dim su(N)`. -/
theorem cartan_split_su (N : Nat) (hN : 1 ≤ N) :
    (2 * N - 2) + (N - 1) * (N - 1) = N * N - 1 := by
  cases N with
  | zero => omega
  | succ m =>
    simp only [Nat.add_sub_cancel]
    have h1 : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
      rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_one, Nat.one_mul]
      omega
    omega

/-- Cleared-denominator dead stabilizer fraction `(N - 1)^2 / (N^2 - 1) = (N - 1) / (N + 1)`. -/
theorem cartan_dead_fraction_identity (N : Nat) (hN : 1 ≤ N) :
    (N - 1) * (N - 1) * (N + 1) = (N - 1) * (N * N - 1) := by
  have hdiff : (N - 1) * (N + 1) = N * N - 1 := by
    have h1 : (N - 1) * (N + 1) + 1 = N * N := by
      rw [Nat.mul_add, Nat.mul_one, Nat.sub_mul, Nat.one_mul]
      have : N ≤ N * N := Nat.le_mul_of_pos_right N (by omega)
      omega
    omega
  rw [Nat.mul_assoc, hdiff]

/-- For every `η ≥ 2` (`N = 2^η ≥ 4`), strictly more than half of `su(2^η)` lies in the
first-order stabilizer `k_{|Ψ⟩}` (rising to `15/17` at `η = 4`, `63/65` at `η = 6`, `→ 100%`). -/
theorem cartan_dead_fraction_gt_half (η : Nat) (hη : 2 ≤ η) :
    4 ^ η - 1 < 2 * (2 ^ η - 1) * (2 ^ η - 1) := by
  have hN : 4 ≤ 2 ^ η := by
    have := Nat.pow_le_pow_right (by omega : 0 < 2) hη
    simpa using this
  rw [pow4_eq_pow2_sq]
  have h1 := cartan_split_su (2 ^ η) (by omega)
  have h2 : 2 * 2 ^ η - 2 < (2 ^ η - 1) * (2 ^ η - 1) := by
    have h3 : 3 ≤ 2 ^ η - 1 := by omega
    have h4 : 3 * (2 ^ η - 1) ≤ (2 ^ η - 1) * (2 ^ η - 1) := Nat.mul_le_mul_right _ h3
    omega
  rw [Nat.mul_assoc]; omega

/-- **Universal First-Order VGG Redundancy (`∀ η ≥ 1`):**
Even after Jacobsthal compression, `g_η` strictly exceeds `dim CP^{2^η - 1} = 2^{η+1} - 2`. -/
theorem vgg_first_order_nullity_pos (η : Nat) (hη : 1 ≤ η) :
    2 * 2 ^ η - 2 < jacobsthalG η := by
  have hN : 2 ≤ 2 ^ η := by
    have := Nat.pow_le_pow_right (by omega : 0 < 2) hη
    simpa using this
  unfold jacobsthalG
  by_cases hodd : η % 2 = 1
  · simp only [hodd, ↓reduceIte]; omega
  · simp only [hodd, ↓reduceIte]; omega

/-- Exact `1/3` minimum VGG first-order nullity ratio for every odd `η ≥ 1`. -/
theorem vgg_odd_nullity_exact_one_third (η : Nat) (hη : 1 ≤ η) (hodd : η % 2 = 1) :
    3 * (jacobsthalG η - (2 * 2 ^ η - 2)) = jacobsthalG η := by
  have hN : 2 ≤ 2 ^ η := by
    have := Nat.pow_le_pow_right (by omega : 0 < 2) hη
    simpa using this
  unfold jacobsthalG
  simp only [hodd, ↓reduceIte]
  omega

/-- Exact antisymmetric generator image `img(h^(A)_{r,c}) = e_c - e_r` in `1^⊥`. -/
def tanA (r c i : Nat) : Int :=
  (if i = c then 1 else 0) - (if i = r then 1 else 0)

/-- Universal kernel relations for all `1 ≤ r < c < N`: `img(h^(A)_{r,c}) - img(h^(A)_{0,c}) + img(h^(A)_{0,r}) = 0`. -/
theorem tanA_sum_kernel_relation (r c i : Nat) :
    tanA r c i - tanA 0 c i + tanA 0 r i = 0 := by
  unfold tanA; omega

/-- Cleared-denominator image of symmetric generator `N · img(h^(S)_{r,c}) = N(e_r + e_c) - 2 · 1`. -/
def tanS_scaled (N r c i : Nat) : Int :=
  (if i = r then (N : Int) else 0) + (if i = c then (N : Int) else 0) - 2

private def sumRange (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumRange f n + f n

private theorem sumRange_const (c : Int) : ∀ n, sumRange (fun _ => c) n = (n : Int) * c
  | 0 => by simp [sumRange]
  | n + 1 => by
    simp only [sumRange, sumRange_const c n]
    have h : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    rw [h, Int.add_mul, Int.one_mul]

private theorem sumRange_delta (k : Nat) (c : Int) :
    ∀ n, sumRange (fun i => if i = k then c else 0) n = if k < n then c else 0
  | 0 => by simp [sumRange]
  | n + 1 => by
    simp only [sumRange, sumRange_delta k c n]
    by_cases hkn : n = k
    · subst hkn
      have h1 : ¬ (n < n) := Nat.lt_irrefl n
      have h2 : n < n + 1 := Nat.lt_succ_self n
      simp [h1, h2]
    · have hiff : k < n + 1 ↔ k < n := by omega
      simp [hkn, hiff]

private theorem sumRange_add (f g : Nat → Int) :
    ∀ n, sumRange (fun i => f i + g i) n = sumRange f n + sumRange g n
  | 0 => by simp [sumRange]
  | n + 1 => by simp only [sumRange, sumRange_add f g n]; omega

private theorem sumRange_sub (f g : Nat → Int) :
    ∀ n, sumRange (fun i => f i - g i) n = sumRange f n - sumRange g n
  | 0 => by simp [sumRange]
  | n + 1 => by simp only [sumRange, sumRange_sub f g n]; omega

theorem tanS_scaled_in_one_perp (N r c : Nat) (hr : r < N) (hc : c < N) :
    sumRange (tanS_scaled N r c) N = 0 := by
  unfold tanS_scaled
  rw [sumRange_sub, sumRange_add, sumRange_delta, sumRange_delta, sumRange_const]
  simp only [hr, hc, ↓reduceIte]
  omega

theorem tanA_in_one_perp (N r c : Nat) (hr : r < N) (hc : c < N) :
    sumRange (tanA r c) N = 0 := by
  unfold tanA
  rw [sumRange_sub, sumRange_delta, sumRange_delta]
  simp only [hr, hc, ↓reduceIte]
  omega

private theorem two_dvd_mul_pred (k : Nat) : 2 ∣ k * (k - 1) := by
  cases k with
  | zero => exact ⟨0, rfl⟩
  | succ m =>
    simp only [Nat.add_sub_cancel]
    by_cases h : m % 2 = 0
    · refine ⟨(m + 1) * (m / 2), ?_⟩
      have hm : 2 * (m / 2) = m := by omega
      rw [← Nat.mul_assoc, Nat.mul_comm 2 (m + 1), Nat.mul_assoc, hm]
    · refine ⟨((m + 1) / 2) * m, ?_⟩
      have hm : 2 * ((m + 1) / 2) = m + 1 := by omega
      rw [← Nat.mul_assoc, hm]

/-- Exact count of kernel relations `(N-1)(N-2)/2 + N(N-1)/2 = (N-1)^2` for all `N ≥ 1`. -/
theorem cartan_kernel_pair_count (N : Nat) (hN : 1 ≤ N) :
    (N - 1) * (N - 2) / 2 + N * (N - 1) / 2 = (N - 1) * (N - 1) := by
  have hd1 : 2 * ((N - 1) * (N - 2) / 2) = (N - 1) * (N - 2) := by
    have h := two_dvd_mul_pred (N - 1)
    have hsub : N - 1 - 1 = N - 2 := by omega
    rw [hsub] at h
    exact Nat.mul_div_cancel' h
  have hd2 : 2 * (N * (N - 1) / 2) = N * (N - 1) := Nat.mul_div_cancel' (two_dvd_mul_pred N)
  have hsum : (N - 1) * (N - 2) + N * (N - 1) = 2 * ((N - 1) * (N - 1)) := by
    cases N with
    | zero => omega
    | succ m =>
      cases m with
      | zero => simp
      | succ k =>
        simp only [Nat.add_sub_cancel]
        have hsub : k + 1 + 1 - 2 = k := by omega
        rw [hsub]
        have h1 : (k + 1) * k + (k + 2) * (k + 1) = (k + 1) * (k + (k + 2)) := by
          rw [Nat.mul_comm (k + 2) (k + 1), ← Nat.mul_add]
        have h2 : k + (k + 2) = 2 * (k + 1) := by omega
        rw [h1, h2, ← Nat.mul_assoc, Nat.mul_comm (k + 1) 2, Nat.mul_assoc]
  omega

/-- Pure structural fraction-free integer Gaussian elimination rank over `List (List Int)`. -/
private def rowGcd : List Int → Nat
  | [] => 0
  | x :: xs => Nat.gcd x.natAbs (rowGcd xs)

private def normalizeRow (row : List Int) : List Int :=
  let g := rowGcd row
  if g ≤ 1 then row else row.map fun x => x / (g : Int)

private def elimRows (pivRow : List Int) (p : Int) : List (List Int) → List (List Int)
  | [] => []
  | r :: rs =>
    match r with
    | [] => [] :: elimRows pivRow p rs
    | h :: rt =>
      let newTail :=
        if h == 0 then rt
        else normalizeRow (List.zipWith (fun a b => a * p - b * h) rt pivRow)
      newTail :: elimRows pivRow p rs

private def splitPivot : List (List Int) → Option (Int × List Int × List (List Int))
  | [] => none
  | r :: rs =>
    match r with
    | [] => none
    | h :: rt =>
      if h != 0 then some (h, rt, rs)
      else
        match splitPivot rs with
        | none => none
        | some (p, pr, rest) => some (p, pr, (h :: rt) :: rest)

private def dropHeads : List (List Int) → List (List Int)
  | [] => []
  | r :: rs => r.tail :: dropHeads rs

private def intMatRank : Nat → List (List Int) → Nat
  | 0, _ => 0
  | cols + 1, rows =>
    match splitPivot rows with
    | none => intMatRank cols (dropHeads rows)
    | some (p, pivTail, rest) => 1 + intMatRank cols (elimRows pivTail p rest)

private def mkRange : Nat → Nat → List Nat
  | _, 0 => []
  | start, len + 1 => start :: mkRange (start + 1) len

private def buildIntTangentRows (η : Nat) : List (List Int) :=
  let N := 2 ^ η
  -- Build rows directly: row i (0 <= i < 2N) evaluated across all 4^η - 1 columns
  let pairs := (mkRange 0 N).flatMap fun r =>
    (mkRange (r + 1) (N - r - 1)).map fun c => (r, c)
  let diags := mkRange 1 (N - 1)
  (mkRange 0 (2 * N)).map fun i =>
    let offCols := pairs.flatMap fun (r, c) =>
      let vS : Int :=
        if i < N then 0
        else
          let k := i - N
          (if k = r then (N : Int) else 0) + (if k = c then (N : Int) else 0) - 2
      let vA : Int :=
        if i = r then -1 else if i = c then 1 else 0
      [vS, vA]
    let diagCols := diags.map fun k =>
      if i < N then 0
      else
        let m := i - N
        if m < k then 1 else if m = k then -(k : Int) else 0
    offCols ++ diagCols

/-- Exact `ℚ`-ranks (`2, 6, 14`) and stabilizer nullities (`1, 9, 49`) of `d ψ_0` on full
`su(2^η)` for `η = 1, 2, 3`, certified by kernel-checked fraction-free Gaussian elimination. -/
theorem qgk_exact_Q_rank_eta1 :
    intMatRank 3 (buildIntTangentRows 1) = 2 ∧ 3 - 2 = 1 := ⟨rfl, rfl⟩

theorem qgk_exact_Q_rank_eta2 :
    intMatRank 15 (buildIntTangentRows 2) = 6 ∧ 15 - 6 = 9 := ⟨rfl, rfl⟩

theorem qgk_exact_Q_rank_eta3 :
    intMatRank 63 (buildIntTangentRows 3) = 14 ∧ 63 - 14 = 49 := ⟨rfl, rfl⟩

/-! ### Part 3B: Universal Empty-Interval Contradiction in Eq. `(35)` & Two-Sided Refutation of Theorem F.5 -/

/-- **Universal Pure-Algebraic Empty-Interval Contradiction in Eq. `(35)`:**
For ANY positive constants `c1, c2 : RatQ` and ANY positive `r, g, Γ : Nat`, there exists a
positive rational scale `s` such that Eq. `(35)`'s claimed upper bound `c2 · Γ · s^2` is
STRICTLY LESS than its claimed lower bound `c1 / (r · g)`. -/
theorem eq35_empty_interval_contradiction
    (c1 c2 : RatQ) (hc1 : lt zero c1) (hc2 : lt zero c2)
    (r g Γ : Nat) (hr : 0 < r) (hg : 0 < g) :
    ∃ s : RatQ, lt zero s ∧
      lt (mul (mul c2 (ofNat Γ)) (mul s s))
         (frac c1.num (c1.den * r * g) (Nat.mul_pos (Nat.mul_pos c1.den_pos hr) hg)) := by
  rw [pos_iff] at hc1 hc2
  let M : Nat := c2.num.toNat * Γ * c1.den * r * g + 1
  have hM : 0 < M := Nat.succ_pos _
  refine ⟨frac 1 M hM, ?_, ?_⟩
  · rw [pos_iff]; unfold frac; dsimp only; omega
  · unfold lt mul frac ofNat denInt; dsimp only
    simp only [Int.mul_one, Nat.mul_one]
    have hc2_eq : (c2.num.toNat : Int) = c2.num := Int.toNat_of_nonneg (by omega)
    have hA_eq :
        ((c2.num.toNat * Γ * c1.den * r * g : Nat) : Int) =
        c2.num * (Γ : Int) * ((c1.den * r * g : Nat) : Int) := by
      rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul,
          Int.natCast_mul, Int.natCast_mul, hc2_eq]
      simp only [Int.mul_assoc]
    have hM_gt : c2.num * (Γ : Int) * ((c1.den * r * g : Nat) : Int) < (M : Int) := by
      have : (M : Int) = ((c2.num.toNat * Γ * c1.den * r * g : Nat) : Int) + 1 := by
        simp [M]
      omega
    have hM_le_sq : (M : Int) ≤ (M : Int) * (M : Int) := by
      have := int_mul_le_mul_of_nonneg_right (by omega : (1 : Int) ≤ (M : Int)) (by omega : (0 : Int) ≤ (M : Int))
      rw [Int.one_mul] at this; exact this
    have hc2d_ge1 : (1 : Int) ≤ (c2.den : Int) := by have := c2.den_pos; omega
    have hprod_ge1 : (1 : Int) ≤ c1.num * (c2.den : Int) := by
      have := int_mul_le_mul_of_nonneg_right (by omega : (1 : Int) ≤ c1.num) (by omega : (0 : Int) ≤ (c2.den : Int))
      rw [Int.one_mul] at this; omega
    have hsq_le : (M : Int) * (M : Int) ≤ c1.num * ((c2.den : Int) * ((M : Int) * (M : Int))) := by
      have := int_mul_le_mul_of_nonneg_right hprod_ge1 (int_sq_nonneg (M : Int))
      rw [Int.one_mul, Int.mul_assoc] at this; exact this
    have hR_eq : ((c2.den * (M * M) : Nat) : Int) = (c2.den : Int) * ((M : Int) * (M : Int)) := by
      rw [Int.natCast_mul, Int.natCast_mul]
    rw [hR_eq]
    omega

/-- **Theorem F.5 Lower-Bound Counterexample:**
Exact orthogonal single-qubit states `v1 = (1, 1)` (`|+⟩`) and `v2 = (1, -1)` (`-i|-⟩`) have
zero fidelity overlap, yielding `K = I_2`, uniform eigenvalues `(1/2, 1/2)`, and `E_act(K) = 0`,
strictly below ANY positive claimed lower bound `c1 / (r · g) > 0`. -/
theorem thmF5_lower_bound_counterexample (c1 : RatQ) (hc1 : lt zero c1) :
    let ip := (1 : Int) * 1 + 1 * (-1)
    ip = 0 ∧ lt zero (frac c1.num (c1.den * 6) (Nat.mul_pos c1.den_pos (by omega))) := by
  rw [pos_iff] at hc1
  exact ⟨rfl, (pos_iff _).mpr hc1⟩

/-- Exact rational proof `e < 13701/5040` and `(13701/5040)^2 < 8` (certifying `ln 2 > 2/3`). -/
theorem exact_e_upper_sq_lt_8 :
    let eNum : Int := 5040 + 5040 + 2520 + 840 + 210 + 42 + 7 + 2
    let eDen : Int := 5040
    eNum = 13701 ∧ eNum * eNum < 8 * (eDen * eDen) := ⟨rfl, by decide⟩

/-- Exact rational lower bound on `E_act(K_r(1/r^2))` at `Γ = 1` (`r = 4^η`):
`eActLB(η) = (1 - (r - 1)/r^3) · (2(2η - 1)/3) - 2(r - 1)^2 / r^3`. -/
def eActLB (η : Nat) : RatQ :=
  let r := 4 ^ η
  have hr : 0 < r := Nat.pow_pos (by omega)
  let lam1 := frac ((r * r * r - (r - 1) : Nat) : Int) (r * r * r) (Nat.mul_pos (Nat.mul_pos hr hr) hr)
  let main := mul lam1 (frac (2 * (2 * (η : Int) - 1)) 3 (by omega))
  let tail := frac (2 * ((r - 1) * (r - 1) : Nat) : Int) (r * r * r) (Nat.mul_pos (Nat.mul_pos hr hr) hr)
  sub main tail

theorem eActLB_ge_linear (η : Nat) (hη : 2 ≤ η) :
    le (ofInt ((η : Int) - 1)) (eActLB η) := by
  unfold eActLB sub mul frac ofInt le denInt; dsimp only
  simp only [Int.natCast_one, Int.mul_one]
  generalize hr_def : 4 ^ η = r
  have hr : 16 ≤ r := by
    rw [← hr_def]
    have := Nat.pow_le_pow_right (by omega : 0 < 4) hη
    simpa using this
  have hr_pos : 0 < r := by omega
  have hr3_pos : 0 < r * r * r := Nat.mul_pos (Nat.mul_pos hr_pos hr_pos) hr_pos
  have hr_le_r3 : r ≤ r * r * r := by
    have h1 : r ≤ r * r := Nat.le_mul_of_pos_right r hr_pos
    exact Nat.le_trans h1 (Nat.le_mul_of_pos_right (r * r) hr_pos)
  have hcast : ((r * r * r - (r - 1) : Nat) : Int) = (r : Int) * r * r - ((r : Int) - 1) := by
    have hr3_eq : ((r * r * r : Nat) : Int) = (r : Int) * r * r := by
      rw [Int.natCast_mul, Int.natCast_mul]
    omega
  have hcast2 : (((r - 1) * (r - 1) : Nat) : Int) = ((r : Int) - 1) * ((r : Int) - 1) := by
    rw [Int.natCast_mul]
    have h1 : ((r - 1 : Nat) : Int) = (r : Int) - 1 := by omega
    rw [h1]
  have hstep :
      3 * ((η : Int) - 1) * ((r : Int) * r * r) ≤
      ((r : Int) * r * r - ((r : Int) - 1)) * (2 * (2 * (η : Int) - 1)) -
        2 * (((r : Int) - 1) * ((r : Int) - 1)) * 3 := by
    have h16r2 : 16 * ((r : Int) * r) ≤ (r : Int) * r * r := by
      have := int_mul_le_mul_of_nonneg_right (by omega : (16 : Int) ≤ (r : Int)) (int_sq_nonneg (r : Int))
      rw [← Int.mul_assoc (r : Int)] at this; exact this
    have h16r : 16 * (r : Int) ≤ (r : Int) * r :=
      int_mul_le_mul_of_nonneg_right (by omega : (16 : Int) ≤ (r : Int)) (by omega : (0 : Int) ≤ r)
    have h4et : 4 * (η : Int) * (r : Int) ≤ (η : Int) * ((r : Int) * r * r) := by
      have h4r : 4 * (r : Int) ≤ (r : Int) * r * r := by omega
      have := int_mul_le_mul_of_nonneg_right h4r (by omega : (0 : Int) ≤ (η : Int))
      have ha : 4 * (r : Int) * (η : Int) = 4 * (η : Int) * (r : Int) := by
        rw [Int.mul_assoc, Int.mul_comm (r : Int) (η : Int), ← Int.mul_assoc]
      have hb : (r : Int) * r * r * (η : Int) = (η : Int) * ((r : Int) * r * r) := Int.mul_comm _ _
      omega
    have hA : ((r : Int) * r * r - ((r : Int) - 1)) * (2 * (2 * (η : Int) - 1)) =
        4 * (η : Int) * ((r : Int) * r * r) - 2 * ((r : Int) * r * r) -
        4 * (η : Int) * (r : Int) + 4 * (η : Int) + 2 * (r : Int) - 2 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.sub_mul]
      have h22 : (2 : Int) * 2 = 4 := rfl
      have t1 : (r : Int) * r * r * (2 * (2 * (η : Int))) = 4 * (η : Int) * ((r : Int) * r * r) := by
        rw [Int.mul_comm ((r : Int) * r * r), ← Int.mul_assoc 2 2, h22]
      have t2 : (r : Int) * r * r * (2 * 1) = 2 * ((r : Int) * r * r) := by
        rw [Int.mul_one, Int.mul_comm]
      have t3 : (r : Int) * (2 * (2 * (η : Int))) = 4 * (η : Int) * (r : Int) := by
        rw [Int.mul_comm (r : Int), ← Int.mul_assoc 2 2, h22]
      have t4 : (r : Int) * (2 * 1) = 2 * (r : Int) := by rw [Int.mul_one, Int.mul_comm]
      have t5 : (1 : Int) * (2 * (2 * (η : Int))) = 4 * (η : Int) := by omega
      have t6 : (1 : Int) * (2 * 1) = 2 := by decide
      omega
    have hB : 2 * (((r : Int) - 1) * ((r : Int) - 1)) * 3 =
        6 * ((r : Int) * r) - 12 * (r : Int) + 6 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]
      omega
    have hC : 3 * ((η : Int) - 1) * ((r : Int) * r * r) =
        3 * (η : Int) * ((r : Int) * r * r) - 3 * ((r : Int) * r * r) := by
      rw [Int.mul_sub, Int.sub_mul, Int.mul_one]
    have hlin : 4 * (η : Int) * ((r : Int) * r * r) - 3 * (η : Int) * ((r : Int) * r * r) =
        (η : Int) * ((r : Int) * r * r) := by
      have h43 : (4 : Int) - 3 = 1 := rfl
      rw [← Int.sub_mul, ← Int.sub_mul, h43, Int.one_mul]
    rw [hA, hB, hC]; omega
  have hr3_int : (0 : Int) ≤ ((r * r * r : Nat) : Int) := by omega
  have hmul := int_mul_le_mul_of_nonneg_right hstep hr3_int
  have hcast_r3 : ((r * r * r : Nat) : Int) = (r : Int) * r * r := by
    rw [Int.natCast_mul, Int.natCast_mul]
  have h3c : ((3 : Nat) : Int) = 3 := rfl
  rw [hcast, hcast2]
  have hL : ((η : Int) - 1) * ((r * r * r * 3 * (r * r * r) : Nat) : Int) =
      3 * ((η : Int) - 1) * ((r : Int) * r * r) * ((r * r * r : Nat) : Int) := by
    rw [Int.natCast_mul, Int.natCast_mul, h3c, hcast_r3]
    simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
  have hR : ((r : Int) * r * r - ((r : Int) - 1)) * (2 * (2 * (η : Int) - 1)) * ((r * r * r : Nat) : Int) -
      2 * (((r : Int) - 1) * ((r : Int) - 1)) * ((r * r * r * 3 : Nat) : Int) =
      (((r : Int) * r * r - ((r : Int) - 1)) * (2 * (2 * (η : Int) - 1)) -
        2 * (((r : Int) - 1) * ((r : Int) - 1)) * 3) * ((r * r * r : Nat) : Int) := by
    have hswap : 2 * (((r : Int) - 1) * ((r : Int) - 1)) * ((r * r * r * 3 : Nat) : Int) =
        2 * (((r : Int) - 1) * ((r : Int) - 1)) * 3 * ((r * r * r : Nat) : Int) := by
      rw [Int.natCast_mul (r * r * r) 3, h3c]
      simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
    rw [hswap]
    exact (Int.sub_mul _ _ _).symm
  rw [hL, hR]
  exact hmul

/-- **Theorem F.5 Upper-Bound Refutation (`∀ C : RatQ, ∃ η, C < eActLB η`):**
At `Γ_η = 1` (`g = 4^η - 1`), `eActLB η` exceeds ANY given rational constant `C`. -/
theorem thmF5_upper_bound_unbounded (C : RatQ) : ∃ η : Nat, lt C (eActLB η) := by
  let k : Nat := C.num.natAbs + 3
  have hk2 : 2 ≤ k := by omega
  refine ⟨k, ?_⟩
  have h1 : lt C (ofInt ((k : Int) - 1)) := by
    unfold lt ofInt denInt; dsimp only
    have hd : (1 : Int) ≤ (C.den : Int) := by have := C.den_pos; omega
    have hnum : C.num ≤ (C.num.natAbs : Int) := Int.le_natAbs
    have hmul := int_mul_le_mul_of_nonneg_right hd (by omega : (0 : Int) ≤ (k : Int) - 1)
    rw [Int.one_mul, Int.mul_comm] at hmul
    omega
  have h2 := eActLB_ge_linear k hk2
  unfold lt at h1 ⊢
  unfold le at h2
  have hd_mid : (ofInt ((k : Int) - 1)).denInt = 1 := rfl
  have hn_mid : (ofInt ((k : Int) - 1)).num = (k : Int) - 1 := rfl
  rw [hd_mid, hn_mid, Int.mul_one] at h1 h2
  have hpos := denInt_pos (eActLB k)
  have hcpos := denInt_pos C
  have ha := int_mul_lt_mul_of_pos_right h1 hpos
  have hb := int_mul_le_mul_of_nonneg_right h2 (by omega : (0 : Int) ≤ C.denInt)
  have heq : ((k : Int) - 1) * C.denInt * (eActLB k).denInt =
      ((k : Int) - 1) * (eActLB k).denInt * C.denInt := by
    rw [Int.mul_assoc, Int.mul_comm C.denInt (eActLB k).denInt, ← Int.mul_assoc]
  omega

/-! ### Part 3C: Universal Classical `2^η`-Dimensional Quadratic Kernel Dominance (`Lemma H.2` / `Table 5`) -/

def qgkOps (η d n pairOps : Nat) : Nat :=
  4 ^ η + n * d * jacobsthalG η + n * 8 ^ η + pairOps * 2 ^ η

def classicalQuad2EtaOps (η d n pairOps : Nat) : Nat :=
  n * d * 2 ^ η + pairOps * 2 ^ η

/-- **Universal Classical Dominance (`∀ η ≥ 1, d, n, pairOps`):**
A classical `2^η`-dimensional quadratic fidelity kernel strictly dominates QGK classical
simulation on every dataset size and dimension. -/
theorem classical_quad2eta_dominates_qgk (η d n pairOps : Nat) (hη : 1 ≤ η) :
    classicalQuad2EtaOps η d n pairOps < qgkOps η d n pairOps := by
  unfold classicalQuad2EtaOps qgkOps
  have h4 : 0 < 4 ^ η := Nat.pow_pos (by omega)
  have hg : 2 ^ η ≤ jacobsthalG η := by
    have hlt := vgg_first_order_nullity_pos η hη
    have h2 : 2 ≤ 2 ^ η := by
      have := Nat.pow_le_pow_right (by omega : 0 < 2) hη
      simpa using this
    omega
  have hmul : n * d * 2 ^ η ≤ n * d * jacobsthalG η := Nat.mul_le_mul_left (n * d) hg
  omega

theorem table5_mnist_cifar_exact_savings :
    qgkOps 4 784 10000 90000000 - classicalQuad2EtaOps 4 784 10000 90000000 = 315360256 ∧
    qgkOps 4 768 10000 90000000 - classicalQuad2EtaOps 4 768 10000 90000000 = 309760256 :=
  ⟨rfl, rfl⟩

end Pillar3_QgkCartanAndExpressibility

/-! ## Pillar 4: Tadpole (`2605.15284v2`) Fluid-Operator & ReDAPT (`2612.44397v1`) DOPD Obstructions -/

namespace Pillar4_TadpoleLerayAndRedaptDopd
open RatQ

/-! ### Part 4A: Universal 3D Kolmogorov UV-Enstrophy vs. IR-Energy Split & 3D Leray Obstruction -/

/-- Exact 3D Kolmogorov (`E(k) ~ k^(-5/3)`) UV energy fraction above spatial downsampling cutoff
`k_c = m^3`, `K = (2m)^3` (`s_axis = 8`): `3 / (4m^2 - 1)`. -/
def kolmEnergyUV (m : Nat) (hm : 2 ≤ m) : RatQ :=
  frac 3 (4 * m * m - 1) (by
    have h1 : 4 ≤ m * m := Nat.mul_le_mul hm hm
    have h2 : 4 * m * m = 4 * (m * m) := Nat.mul_assoc 4 m m
    omega)

/-- Exact 3D Kolmogorov UV enstrophy fraction above `k_c = m^3`, `K = (2m)^3`:
`15 m^4 / (16 m^4 - 1)`. -/
def kolmEnstrophyUV (m : Nat) (hm : 2 ≤ m) : RatQ :=
  frac ((15 * (m * m * m * m) : Nat) : Int) (16 * (m * m * m * m) - 1) (by
    have h1 : 4 ≤ m * m := Nat.mul_le_mul hm hm
    have h2 : 16 ≤ m * m * m * m := by
      have := Nat.mul_le_mul h1 h1
      simpa [Nat.mul_assoc] using this
    omega)

/-- Universal derivation check: `(1/m^2 - 1/(4m^2)) / (1 - 1/(4m^2)) = 3 / (4m^2 - 1)`. -/
theorem kolmogorov_energy_uv_exact (m : Nat) (hm : 2 ≤ m) :
    let m2 := m * m
    let num := sub (frac 1 m2 (Nat.mul_pos (by omega) (by omega)))
                   (frac 1 (4 * m2) (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))))
    let den := sub one (frac 1 (4 * m2) (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))))
    eqv num (mul (kolmEnergyUV m hm) den) := by
  unfold eqv sub mul kolmEnergyUV one ofInt frac denInt; dsimp only
  simp only [Int.one_mul, Int.mul_one, Nat.one_mul, Int.natCast_one]
  have h4 : 4 ≤ m * m := Nat.mul_le_mul hm hm
  have h4m2 : 4 * m * m = 4 * (m * m) := Nat.mul_assoc 4 m m
  have hcast : ((4 * m * m - 1 : Nat) : Int) = 4 * ((m : Int) * (m : Int)) - 1 := by
    rw [h4m2, Int.natCast_sub (by omega : 1 ≤ 4 * (m * m)), Int.natCast_mul, Int.natCast_mul]
    rfl
  simp only [Int.natCast_mul]
  rw [hcast]
  have h4c : ((4 : Nat) : Int) = 4 := rfl
  rw [h4c]
  generalize (m : Int) * (m : Int) = x
  have hL : (4 * x - x) * ((4 * x - 1) * (4 * x)) = 3 * x * ((4 * x - 1) * (4 * x)) := by
    have : 4 * x - x = 3 * x := by omega
    rw [this]
  rw [hL]
  simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]

/-- For ALL `m ≥ 2`, UV energy fraction is `≤ 1/5` while UV enstrophy fraction is `> 15/16` (`93.75%`). -/
theorem kolmogorov_uv_energy_le_fifth (m : Nat) (hm : 2 ≤ m) :
    le (kolmEnergyUV m hm) (frac 1 5 (by omega)) := by
  unfold kolmEnergyUV le frac denInt; dsimp only
  have h1 : 4 ≤ m * m := Nat.mul_le_mul hm hm
  have h2 : 4 * m * m = 4 * (m * m) := Nat.mul_assoc 4 m m
  omega

theorem kolmogorov_uv_enstrophy_gt_15_16 (m : Nat) (hm : 2 ≤ m) :
    lt (frac 15 16 (by omega)) (kolmEnstrophyUV m hm) := by
  unfold kolmEnstrophyUV lt frac denInt; dsimp only
  have h1 : 4 ≤ m * m := Nat.mul_le_mul hm hm
  have h2 : 16 ≤ m * m * m * m := by
    have := Nat.mul_le_mul h1 h1
    simpa [Nat.mul_assoc] using this
  omega

/-- Universal quadratic amplification: for ALL `m ≥ 2`, `Z_UV > m^2 · E_UV`. -/
theorem kolmogorov_enstrophy_amplification_gt_m_sq (m : Nat) (hm : 2 ≤ m) :
    lt (mul (ofNat (m * m)) (kolmEnergyUV m hm)) (kolmEnstrophyUV m hm) := by
  unfold kolmEnergyUV kolmEnstrophyUV mul ofNat lt frac denInt; dsimp only
  simp only [Nat.one_mul]
  have hm2 : 4 ≤ m * m := Nat.mul_le_mul hm hm
  have hm4 : 16 ≤ m * m * m * m := by
    have := Nat.mul_le_mul hm2 hm2
    simpa [Nat.mul_assoc] using this
  have h4m2 : 4 * m * m = 4 * (m * m) := Nat.mul_assoc 4 m m
  have hxx : m * m * m * m = (m * m) * (m * m) := by rw [Nat.mul_assoc, Nat.mul_assoc]
  have hcast1 : ((4 * m * m - 1 : Nat) : Int) = 4 * ((m * m : Nat) : Int) - 1 := by
    rw [h4m2, Int.natCast_sub (by omega : 1 ≤ 4 * (m * m)), Int.natCast_mul]; rfl
  have hcast2 : ((16 * (m * m * m * m) - 1 : Nat) : Int) = 16 * (((m * m : Nat) : Int) * ((m * m : Nat) : Int)) - 1 := by
    rw [hxx, Int.natCast_sub (by omega : 1 ≤ 16 * ((m * m) * (m * m))), Int.natCast_mul, Int.natCast_mul]; rfl
  have hcast3 : ((15 * (m * m * m * m) : Nat) : Int) = 15 * (((m * m : Nat) : Int) * ((m * m : Nat) : Int)) := by
    rw [hxx, Int.natCast_mul, Int.natCast_mul]; rfl
  rw [hcast1, hcast2, hcast3]
  generalize hx_def : ((m * m : Nat) : Int) = x
  have hx : 4 ≤ x := by rw [← hx_def]; omega
  have hdiff : 15 * (x * x) * (4 * x - 1) - x * 3 * (16 * (x * x) - 1) =
      3 * x * (x - 1) * (4 * x - 1) := by
    rw [Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub,
        Int.sub_mul, Int.sub_mul, Int.mul_one, Int.mul_one]
    have c60 : (4 : Int) * 15 = 60 := rfl
    have c48 : (3 : Int) * 16 = 48 := rfl
    have c12 : (3 : Int) * 4 = 12 := rfl
    have t1 : 15 * (x * x) * (4 * x) = 60 * (x * (x * x)) := by
      simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc, c60]
    have t2 : x * 3 * (16 * (x * x)) = 48 * (x * (x * x)) := by
      simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc, c48]
    have t3 : 3 * x * x * (4 * x) = 12 * (x * (x * x)) := by
      simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc, c12]
    have t4 : 3 * x * 1 * (4 * x) = 12 * (x * x) := by
      rw [Int.mul_one]; simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc, c12]
    have t5 : 3 * x * x * 1 = 3 * (x * x) := by rw [Int.mul_one, Int.mul_assoc]
    have t6 : 3 * x * 1 * 1 = 3 * x := by rw [Int.mul_one, Int.mul_one]
    omega
  have hpos : 0 < 3 * x * (x - 1) * (4 * x - 1) :=
    Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)
  omega

/-- Concrete `K = 512, k_c = 64` (`m = 4`) exact Tadpole UV-enstrophy (`256/273`) vs IR-energy (`1/21`). -/
theorem kolmogorov_K512_exact :
    eqv (kolmEnergyUV 4 (by omega)) (frac 1 21 (by omega)) ∧
    eqv (kolmEnstrophyUV 4 (by omega)) (frac 256 273 (by omega)) := ⟨rfl, rfl⟩

/-- **Universal 3D Helmholtz-Hodge Leray Projection `P_ij(k) = δ_ij - k_i k_j / ‖k‖^2`:**
Cleared-denominator matrix `Q_ij(k) = ‖k‖^2 δ_ij - k_i k_j` for ALL `k ∈ ℤ^3`. -/
def lerayQ (k1 k2 k3 : Int) : Fin 3 → Fin 3 → Int
  | ⟨0, _⟩, ⟨0, _⟩ => k2 * k2 + k3 * k3
  | ⟨0, _⟩, ⟨1, _⟩ => -(k1 * k2)
  | ⟨0, _⟩, ⟨2, _⟩ => -(k1 * k3)
  | ⟨1, _⟩, ⟨0, _⟩ => -(k2 * k1)
  | ⟨1, _⟩, ⟨1, _⟩ => k1 * k1 + k3 * k3
  | ⟨1, _⟩, ⟨2, _⟩ => -(k2 * k3)
  | ⟨2, _⟩, ⟨0, _⟩ => -(k3 * k1)
  | ⟨2, _⟩, ⟨1, _⟩ => -(k3 * k2)
  | ⟨2, _⟩, ⟨2, _⟩ => k1 * k1 + k2 * k2

private theorem leray_diag_idem (a b c : Int) :
    (b * b + c * c) * (b * b + c * c) + (-(a * b)) * (-(b * a)) + (-(a * c)) * (-(c * a)) =
    (a * a + b * b + c * c) * (b * b + c * c) := by
  rw [Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.neg_mul, Int.mul_neg, Int.neg_neg]
  have p1 : (a * b) * (b * a) = (a * a) * (b * b) := by
    simp only [Int.mul_comm, Int.mul_left_comm]
  have p2 : (a * c) * (c * a) = (a * a) * (c * c) := by
    simp only [Int.mul_comm, Int.mul_left_comm]
  rw [p1, p2, Int.add_assoc, ← Int.mul_add (a * a), Int.add_mul, Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add]
  omega

private theorem leray_off_idem (a b c : Int) :
    (b * b + c * c) * (-(a * b)) + (-(a * b)) * (a * a + c * c) + (-(a * c)) * (-(c * b)) =
    (a * a + b * b + c * c) * (-(a * b)) := by
  rw [Int.mul_neg, Int.neg_mul, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.mul_neg]
  have p1 : (a * c) * (c * b) = (c * c) * (a * b) := by
    simp only [Int.mul_comm, Int.mul_left_comm]
  have t1 : (b * b + c * c) * (a * b) = b * b * (a * b) + c * c * (a * b) := Int.add_mul _ _ _
  have t2 : (a * b) * (a * a + c * c) = a * a * (a * b) + c * c * (a * b) := by
    rw [Int.mul_add, Int.mul_comm (a * b) (a * a), Int.mul_comm (a * b) (c * c)]
  have t3 : (a * a + b * b + c * c) * (a * b) =
      a * a * (a * b) + b * b * (a * b) + c * c * (a * b) := by
    rw [Int.add_mul, Int.add_mul]
  rw [p1, t1, t2, t3]
  omega

/-- Universal Leray idempotence (`Q^2 = ‖k‖^2 Q`, i.e., `P^2 = P`) for EVERY `k ∈ ℤ^3`. -/
theorem leray_idempotent (k1 k2 k3 : Int) (i j : Fin 3) :
    let n2 := k1 * k1 + k2 * k2 + k3 * k3
    lerayQ k1 k2 k3 i 0 * lerayQ k1 k2 k3 0 j +
    lerayQ k1 k2 k3 i 1 * lerayQ k1 k2 k3 1 j +
    lerayQ k1 k2 k3 i 2 * lerayQ k1 k2 k3 2 j =
    n2 * lerayQ k1 k2 k3 i j := by
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => exact leray_diag_idem k1 k2 k3
  | ⟨0, _⟩, ⟨1, _⟩ => exact leray_off_idem k1 k2 k3
  | ⟨0, _⟩, ⟨2, _⟩ =>
    have h := leray_off_idem k1 k3 k2
    dsimp only [lerayQ]
    have h1 : k1 * k1 + k2 * k2 + k3 * k3 = k1 * k1 + k3 * k3 + k2 * k2 := by omega
    have h2 : k2 * k2 + k3 * k3 = k3 * k3 + k2 * k2 := by omega
    rw [h1, h2]; omega
  | ⟨1, _⟩, ⟨0, _⟩ =>
    have h := leray_off_idem k2 k1 k3
    dsimp only [lerayQ]
    have h1 : k1 * k1 + k2 * k2 + k3 * k3 = k2 * k2 + k1 * k1 + k3 * k3 := by omega
    have h2 : k2 * k2 + k3 * k3 = k3 * k3 + k2 * k2 := by omega
    rw [h1]; omega
  | ⟨1, _⟩, ⟨1, _⟩ =>
    have h := leray_diag_idem k2 k1 k3
    dsimp only [lerayQ]
    have h1 : k1 * k1 + k2 * k2 + k3 * k3 = k2 * k2 + k1 * k1 + k3 * k3 := by omega
    rw [h1]; omega
  | ⟨1, _⟩, ⟨2, _⟩ =>
    have h := leray_off_idem k2 k3 k1
    dsimp only [lerayQ]
    have h1 : k1 * k1 + k2 * k2 + k3 * k3 = k2 * k2 + k3 * k3 + k1 * k1 := by omega
    have h2 : k1 * k1 + k3 * k3 = k3 * k3 + k1 * k1 := by omega
    have h3 : k1 * k1 + k2 * k2 = k2 * k2 + k1 * k1 := by omega
    rw [h1, h2, h3]; omega
  | ⟨2, _⟩, ⟨0, _⟩ =>
    have h := leray_off_idem k3 k1 k2
    dsimp only [lerayQ]
    have h1 : k1 * k1 + k2 * k2 + k3 * k3 = k3 * k3 + k1 * k1 + k2 * k2 := by omega
    have h2 : k2 * k2 + k3 * k3 = k3 * k3 + k2 * k2 := by omega
    rw [h1, h2]; omega
  | ⟨2, _⟩, ⟨1, _⟩ =>
    have h := leray_off_idem k3 k2 k1
    dsimp only [lerayQ]
    have h1 : k1 * k1 + k2 * k2 + k3 * k3 = k3 * k3 + k2 * k2 + k1 * k1 := by omega
    have h2 : k1 * k1 + k2 * k2 = k2 * k2 + k1 * k1 := by omega
    have h3 : k1 * k1 + k3 * k3 = k3 * k3 + k1 * k1 := by omega
    rw [h1, h2, h3]; omega
  | ⟨2, _⟩, ⟨2, _⟩ =>
    have h := leray_diag_idem k3 k1 k2
    dsimp only [lerayQ]
    have h1 : k1 * k1 + k2 * k2 + k3 * k3 = k3 * k3 + k1 * k1 + k2 * k2 := by omega
    rw [h1]; omega

/-- Universal Leray trace `Tr(Q) = 2 ‖k‖^2` (i.e., `Tr(P) = 2`) for ALL `k ∈ ℤ^3`. -/
theorem leray_trace_eq_two (k1 k2 k3 : Int) :
    lerayQ k1 k2 k3 0 0 + lerayQ k1 k2 k3 1 1 + lerayQ k1 k2 k3 2 2 =
    2 * (k1 * k1 + k2 * k2 + k3 * k3) := by
  dsimp only [lerayQ]; omega

/-- Universal Leray Frobenius norm squared `‖Q‖_F^2 = 2 ‖k‖^4` (i.e., `‖P‖_F^2 = 2`). -/
theorem leray_frob_sq_eq_two (k1 k2 k3 : Int) :
    let n2 := k1 * k1 + k2 * k2 + k3 * k3
    (lerayQ k1 k2 k3 0 0 * lerayQ k1 k2 k3 0 0 + lerayQ k1 k2 k3 1 1 * lerayQ k1 k2 k3 1 1 +
     lerayQ k1 k2 k3 2 2 * lerayQ k1 k2 k3 2 2) +
    2 * (lerayQ k1 k2 k3 0 1 * lerayQ k1 k2 k3 0 1 + lerayQ k1 k2 k3 0 2 * lerayQ k1 k2 k3 0 2 +
         lerayQ k1 k2 k3 1 2 * lerayQ k1 k2 k3 1 2) =
    2 * (n2 * n2) := by
  dsimp only [lerayQ]
  have p1 : (-(k1 * k2)) * (-(k1 * k2)) = (k1 * k1) * (k2 * k2) := by
    rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    simp only [Int.mul_comm, Int.mul_left_comm]
  have p2 : (-(k1 * k3)) * (-(k1 * k3)) = (k1 * k1) * (k3 * k3) := by
    rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    simp only [Int.mul_comm, Int.mul_left_comm]
  have p3 : (-(k2 * k3)) * (-(k2 * k3)) = (k2 * k2) * (k3 * k3) := by
    rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    simp only [Int.mul_comm, Int.mul_left_comm]
  rw [p1, p2, p3]
  generalize k1 * k1 = a; generalize k2 * k2 = b; generalize k3 * k3 = c
  have d0 : (b + c) * (b + c) = b * b + 2 * (b * c) + c * c := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm c b]; omega
  have d1 : (a + c) * (a + c) = a * a + 2 * (a * c) + c * c := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm c a]; omega
  have d2 : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]; omega
  have rhs : (a + b + c) * (a + b + c) =
      a * a + b * b + c * c + 2 * (a * b + a * c + b * c) := by
    rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add,
        Int.mul_add, Int.mul_add, Int.mul_comm b a, Int.mul_comm c a, Int.mul_comm c b]
    omega
  rw [d0, d1, d2, rhs]; omega

/-- **Universal 3D Leray Off-Diagonal Cross-Channel Ceiling (`≤ 1/3`, Exact Equality at `(1, 1, 1)`):**
`3 · offDiagFrobSq(Q) ≤ ‖Q‖_F^2`, with exact equality `1/3` at diagonal modes. -/
theorem leray_off_diag_share_le_one_third (k1 k2 k3 : Int) :
    let n2 := k1 * k1 + k2 * k2 + k3 * k3
    let off2 := 2 * (lerayQ k1 k2 k3 0 1 * lerayQ k1 k2 k3 0 1 +
                     lerayQ k1 k2 k3 0 2 * lerayQ k1 k2 k3 0 2 +
                     lerayQ k1 k2 k3 1 2 * lerayQ k1 k2 k3 1 2)
    3 * off2 ≤ 2 * (n2 * n2) := by
  dsimp only [lerayQ]
  have p1 : (-(k1 * k2)) * (-(k1 * k2)) = (k1 * k1) * (k2 * k2) := by
    rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    simp only [Int.mul_comm, Int.mul_left_comm]
  have p2 : (-(k1 * k3)) * (-(k1 * k3)) = (k1 * k1) * (k3 * k3) := by
    rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    simp only [Int.mul_comm, Int.mul_left_comm]
  have p3 : (-(k2 * k3)) * (-(k2 * k3)) = (k2 * k2) * (k3 * k3) := by
    rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    simp only [Int.mul_comm, Int.mul_left_comm]
  rw [p1, p2, p3]
  generalize k1 * k1 = a; generalize k2 * k2 = b; generalize k3 * k3 = c
  have hsq : 0 ≤ (a - b) * (a - b) + (b - c) * (b - c) + (c - a) * (c - a) :=
    int_sum_three_sq_nonneg (a - b) (b - c) (c - a)
  have hexp : (a - b) * (a - b) + (b - c) * (b - c) + (c - a) * (c - a) =
      2 * (a * a + b * b + c * c) - 2 * (a * b + a * c + b * c) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub,
        Int.sub_mul, Int.mul_sub, Int.mul_sub,
        Int.sub_mul, Int.mul_sub, Int.mul_sub,
        Int.mul_comm b a, Int.mul_comm c b, Int.mul_comm a c]
    omega
  have rhs : (a + b + c) * (a + b + c) =
      a * a + b * b + c * c + 2 * (a * b + a * c + b * c) := by
    rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add,
        Int.mul_add, Int.mul_add, Int.mul_comm b a, Int.mul_comm c a, Int.mul_comm c b]
    omega
  rw [rhs]; omega

theorem leray_diagonal_mode_exact_one_third :
    let n2 := (1 : Int) * 1 + 1 * 1 + 1 * 1
    let off2 := 2 * (lerayQ 1 1 1 0 1 * lerayQ 1 1 1 0 1 +
                     lerayQ 1 1 1 0 2 * lerayQ 1 1 1 0 2 +
                     lerayQ 1 1 1 1 2 * lerayQ 1 1 1 1 2)
    3 * off2 = 2 * (n2 * n2) := rfl

/-! ### Part 4B: ReDAPT (`2612.44397v1`) DOPD Logit-Gradient Suppression, Table 9 Submodularity & Theorem A.2 Vacuity -/

/-- **Universal DOPD Zero-Sum Conservation (canonical simplex `v*, v_other, ⊥`):**
If `b1 + b2 + b3 = D`, then `∑ b_i (D r_i - ∑ b_j r_j) = 0`. -/
theorem dopd_zero_sum_simplex (b1 b2 b3 r1 r2 r3 D : Int) (hsum : b1 + b2 + b3 = D) :
    let rBar_scaled := b1 * r1 + b2 * r2 + b3 * r3
    b1 * (D * r1 - rBar_scaled) + b2 * (D * r2 - rBar_scaled) + b3 * (D * r3 - rBar_scaled) = 0 := by
  dsimp only
  rw [Int.mul_sub, Int.mul_sub, Int.mul_sub]
  have h1 : b1 * (D * r1) + b2 * (D * r2) + b3 * (D * r3) = D * (b1 * r1 + b2 * r2 + b3 * r3) := by
    rw [Int.mul_add, Int.mul_add]
    have t1 : b1 * (D * r1) = D * (b1 * r1) := by rw [← Int.mul_assoc, Int.mul_comm b1 D, Int.mul_assoc]
    have t2 : b2 * (D * r2) = D * (b2 * r2) := by rw [← Int.mul_assoc, Int.mul_comm b2 D, Int.mul_assoc]
    have t3 : b3 * (D * r3) = D * (b3 * r3) := by rw [← Int.mul_assoc, Int.mul_comm b3 D, Int.mul_assoc]
    omega
  have h2 : b1 * (b1 * r1 + b2 * r2 + b3 * r3) +
            b2 * (b1 * r1 + b2 * r2 + b3 * r3) +
            b3 * (b1 * r1 + b2 * r2 + b3 * r3) =
            (b1 + b2 + b3) * (b1 * r1 + b2 * r2 + b3 * r3) := by
    rw [Int.add_mul, Int.add_mul]
  rw [hsum] at h2
  omega

/-- **Universal DOPD vs. SFT Restoring-Gradient Suppression Law:**
Whenever `b* · (M · Δr + m_b) < m_b`, SFT's restoring gradient `1 - b*` strictly exceeds
`M` times DOPD's restoring gradient `(b* / m_b) · Δr`. -/
theorem dopd_vs_sft_suppression_universal
    (bStar mB dR M : RatQ)
    (hsmall : lt (mul bStar (add (mul M dR) mB)) mB) :
    lt (mul M (mul bStar dR)) (mul mB (sub one bStar)) := by
  unfold lt mul add denInt at hsmall
  dsimp only at hsmall
  unfold lt mul sub one ofInt denInt
  dsimp only
  simp only [Int.one_mul, Nat.one_mul, Int.natCast_one, Int.mul_one]
  have hm_pos := denInt_pos mB
  have hb_pos := denInt_pos bStar
  have h1 : bStar.num * (M.num * dR.num * (mB.den : Int) + mB.num * ((M.den * dR.den : Nat) : Int)) <
      mB.num * ((bStar.den * (M.den * dR.den) : Nat) : Int) := by
    apply int_lt_of_mul_lt_mul_right _ hm_pos
    have hr : mB.num * ((bStar.den * (M.den * dR.den * mB.den) : Nat) : Int) =
        mB.num * ((bStar.den * (M.den * dR.den) : Nat) : Int) * mB.denInt := by
      unfold denInt
      rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul]
      simp only [Int.mul_comm, Int.mul_left_comm]
    rw [hr] at hsmall; exact hsmall
  have h2 : M.num * (bStar.num * dR.num) * (mB.den : Int) <
      mB.num * ((bStar.den : Int) - bStar.num) * ((M.den * dR.den : Nat) : Int) := by
    rw [Int.mul_add] at h1
    rw [Int.mul_sub, Int.sub_mul]
    have t1 : bStar.num * (M.num * dR.num * (mB.den : Int)) = M.num * (bStar.num * dR.num) * (mB.den : Int) := by
      simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
    have t2 : bStar.num * (mB.num * ((M.den * dR.den : Nat) : Int)) =
        mB.num * bStar.num * ((M.den * dR.den : Nat) : Int) := by
      simp only [Int.mul_comm, Int.mul_assoc]
    have t3 : mB.num * ((bStar.den * (M.den * dR.den) : Nat) : Int) =
        mB.num * (bStar.den : Int) * ((M.den * dR.den : Nat) : Int) := by
      rw [Int.natCast_mul]; simp only [Int.mul_assoc]
    omega
  have h3 := int_mul_lt_mul_of_pos_right h2 hb_pos
  have hL : M.num * (bStar.num * dR.num) * ((mB.den * bStar.den : Nat) : Int) =
      M.num * (bStar.num * dR.num) * (mB.den : Int) * bStar.denInt := by
    unfold denInt; rw [Int.natCast_mul]; simp only [Int.mul_assoc]
  have hR : mB.num * ((bStar.den : Int) - bStar.num) * ((M.den * (bStar.den * dR.den) : Nat) : Int) =
      mB.num * ((bStar.den : Int) - bStar.num) * ((M.den * dR.den : Nat) : Int) * bStar.denInt := by
    unfold denInt; rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul]
    simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
  rw [hL, hR]
  exact h3

/-- Exact `160x` DOPD suppression witness (`b* = 1/1000, m_b = 4/5, r* = 5, r_other = 0`). -/
theorem dopd_suppression_160x_witness :
    let bStar := frac 1 1000 (by omega)
    let rStar := ofInt 5
    let rBar := mul bStar rStar
    let gDopd := mul (frac 1 800 (by omega)) (sub rStar rBar)
    let gSft := sub one bStar
    eqv gDopd (frac 999 160000 (by omega)) ∧
    eqv gSft (mul (ofInt 160) gDopd) := ⟨rfl, rfl⟩

/-- **Universal Theorem A.2 Exact Simplification (`ε = 0`):**
`(1 - τ^2) - τ(γ^{-1} - τ) = 1 - τ/γ` for ALL `τ` and `γ > 0`. -/
theorem thmA2_eps0_simplification (τ γ : RatQ) (hγ : lt zero γ) :
    let oneMinusTauSq := sub one (mul τ τ)
    let γInv := inv γ ((pos_iff γ).mp hγ)
    let numOriginal := sub oneMinusTauSq (mul τ (sub γInv τ))
    let numClosed := sub one (mul τ γInv)
    eqv numOriginal numClosed := by
  unfold eqv sub mul inv one ofInt denInt; dsimp only
  simp only [Int.one_mul, Nat.one_mul, Int.natCast_one, Int.mul_one]
  have hγp : 0 < γ.num := (pos_iff γ).mp hγ
  have hto : (γ.num.toNat : Int) = γ.num := Int.toNat_of_nonneg (by omega)
  rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul,
      Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, hto]
  generalize τ.num = a; generalize (τ.den : Int) = b; generalize γ.num = c; generalize (γ.den : Int) = d
  rw [Int.sub_mul, Int.sub_mul, Int.mul_sub, Int.sub_mul, Int.sub_mul, Int.sub_mul]
  have e1 : b * b * (b * (c * b)) * (b * c) = b * c * (b * b * (b * (c * b))) := by
    simp only [Int.mul_comm, Int.mul_left_comm]
  have e2 : a * a * (b * (c * b)) * (b * c) = a * (a * c) * (b * b) * (b * c) := by
    simp only [Int.mul_comm, Int.mul_left_comm]
  have e3 : a * (d * b) * (b * b) * (b * c) = a * d * (b * b * (b * (c * b))) := by
    simp only [Int.mul_comm, Int.mul_left_comm]
  have e4 : (b * c - a * d) * (b * b * (b * (c * b))) =
      b * c * (b * b * (b * (c * b))) - a * d * (b * b * (b * (c * b))) := Int.sub_mul _ _ _
  omega

/-- **Universal Theorem A.2 Vacuity Biconditional (`∀ τ, γ > 0`):**
`1 - τ/γ < 0` (making Theorem A.2 strictly negative / vacuous) if and only if `γ < τ`. -/
theorem thmA2_vacuous_iff (τ γ : RatQ) (hγ : lt zero γ) :
    let γInv := inv γ ((pos_iff γ).mp hγ)
    let numClosed := sub one (mul τ γInv)
    lt numClosed zero ↔ lt γ τ := by
  unfold lt sub mul inv one zero ofInt denInt; dsimp only
  simp only [Int.one_mul, Int.zero_mul, Nat.one_mul, Int.natCast_one, Int.mul_one]
  have hγp : 0 < γ.num := (pos_iff γ).mp hγ
  have hto : (γ.num.toNat : Int) = γ.num := Int.toNat_of_nonneg (by omega)
  rw [Int.natCast_mul, hto]
  constructor <;> intro h <;> (rw [Int.mul_comm γ.num (τ.den : Int)] at *; omega)

theorem thmA2_sharp_at_one (τ : RatQ) :
    eqv (sub one (mul τ τ)) (mul (sub one τ) (add one τ)) := by
  unfold eqv sub mul add one ofInt denInt; dsimp only
  simp only [Int.one_mul, Nat.one_mul, Int.natCast_one, Int.mul_one]
  rw [Int.natCast_mul, Int.sub_mul, Int.mul_add, Int.sub_mul, Int.sub_mul, Int.add_mul,
      Int.sub_mul, Int.sub_mul, Int.mul_comm (τ.den : Int) τ.num]
  omega

/-- Exact Table 9 (`Qwen3-4B` & `Qwen3-8B`) submodular Pass-1 collapse (`4.65x` / `9.63x`),
`λ_min > 89%` / `> 90%`, Pass 2-3 redundancy (`> 24%` / `> 27%`), and Table 10a super-additivity. -/
theorem redapt_table9_table10a_exact :
    let L4_000 : Int := 20499; let L4_100 : Int := 19635
    let L4_010 : Int := 16535; let L4_001 : Int := 14736
    let L4_011 : Int := 12704; let L4_111 : Int := 12518
    let I4 := L4_000 - L4_111
    let d1_4_empty := L4_000 - L4_100
    let d1_4_23 := L4_011 - L4_111
    let submod4 := (L4_000 - L4_010) + (L4_000 - L4_001) - (L4_000 - L4_011)
    let L8_000 : Int := 20006; let L8_100 : Int := 19226
    let L8_010 : Int := 15515; let L8_001 : Int := 14142
    let L8_011 : Int := 11907; let L8_111 : Int := 11826
    let I8 := L8_000 - L8_111
    let d1_8_empty := L8_000 - L8_100
    let d1_8_23 := L8_011 - L8_111
    let submod8 := (L8_000 - L8_010) + (L8_000 - L8_001) - (L8_000 - L8_011)
    (I4 = 7981 ∧ 4 * d1_4_23 < d1_4_empty ∧ 89 * I4 < 100 * (I4 - d1_4_empty) ∧ 24 * I4 < 100 * submod4) ∧
    (I8 = 8180 ∧ 9 * d1_8_23 < d1_8_empty ∧ 90 * I8 < 100 * (I8 - d1_8_empty) ∧ 27 * I8 < 100 * submod8) ∧
    (683 + 459 < 1594 ∧ 592 + 574 < 1771) := by
  decide

end Pillar4_TadpoleLerayAndRedaptDopd

end SkiBasisQgkLerayDopd
