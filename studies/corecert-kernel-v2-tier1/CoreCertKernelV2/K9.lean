import Init
set_option autoImplicit false
open Std Lean.Grind

/-!
# K-9 · Quotient blindness and ℤ≥0 circuit-distance certificates

* `D1`/`D2` dichotomy (`dichotomy`, `ghostFiber`, `collisionBlinds`, `factorIff`).
* Fault banks with `ℤ≥0` multiplicities: circuit distance `≥ d` iff every coefficient
  `[z^r]`, `r < d`, of the bad-signature fault polynomial vanishes over `ℤ≥0` (`distanceIffCoeff`).
* Exact single-tick schedule semantics: propagation law (`run_closed`), hook law with the
  truncated suffix commutator `m_c` (`hookLaw`), `K_π = m_0` prefix shift (`prefixShift`).
* The concrete `[[4,2,2]]` `D2` collision pair (`pairData`, `kPiBlind`, `f2Blind`).
* Exact set sums vs linear spans (`setSum_sub_span`, `ghostSetSum`).
* Unit-weight contractions (`compression`, `distanceByContractions`), non-Abelian two-block
  commutation (`Grp.lr_commute`), coset confinement, exact factorisation (`Grp.factorisation`)
  and the Griesmer lock arithmetic (`lockArithmetic`).
-/

namespace CoreCertV2.K9

/-! ## Quotient blindness: `D1` ghost fibres and `D2` collision pairs. -/
section Blind
variable {X Q V W : Type}

/-- `D2` audit: a target factors through the retained data iff it is constant on fibres. -/
theorem factorIff [Inhabited V] (q : X → Q) (T : X → V) :
    (∃ f : Q → V, ∀ x, T x = f (q x)) ↔ ∀ x₁ x₂, q x₁ = q x₂ → T x₁ = T x₂ := by
  constructor
  · rintro ⟨f, hf⟩ x₁ x₂ h
    rw [hf x₁, hf x₂, h]
  · intro h
    classical
    refine ⟨fun y => if hy : ∃ x, q x = y then T (Classical.choose hy) else default, ?_⟩
    intro x
    have hy : ∃ z, q z = q x := ⟨x, rfl⟩
    dsimp only
    rw [dite_eq_left hy]
    exact h _ _ (Classical.choose_spec hy).symm

/-- `D2`: a collision pair defeats every decider that only sees the quotient. -/
theorem collisionBlinds (q : X → Q) (T : X → V) {x₁ x₂ : X} (same : q x₁ = q x₂)
    (split : T x₁ ≠ T x₂) (f : Q → V) : f (q x₁) ≠ T x₁ ∨ f (q x₂) ≠ T x₂ := by
  by_cases h : f (q x₁) = T x₁
  · exact Or.inr fun g => split (h.symm.trans (same ▸ g))
  · exact Or.inl h

/-- `D1`: an invariant valid on every realised point and violated at `y` certifies
that `y` has an empty fibre. -/
theorem ghostFiber (q : X → Q) (Φ : Q → W) (C : W → Prop) (inv : ∀ x, C (Φ (q x)))
    (y : Q) (out : ¬ C (Φ y)) : ∀ x, q x ≠ y := fun x e => out (e ▸ inv x)

/-- The adjoined cut keeps every realised point and removes the ghost. -/
theorem cutSound (q : X → Q) (Rl : Q → Prop) (hR : ∀ x, Rl (q x)) (Φ : Q → W) (C : W → Prop)
    (inv : ∀ x, C (Φ (q x))) (y : Q) (out : ¬ C (Φ y)) :
    (∀ x, Rl (q x) ∧ C (Φ (q x))) ∧ ¬ (Rl y ∧ C (Φ y)) :=
  ⟨fun x => ⟨hR x, inv x⟩, fun h => out h.2⟩

/-- **Quotient-blindness dichotomy.** If a relaxation value `g y` is matched by no
realised target value, then either `y` is a ghost (`D1`) or a realised preimage of `y`
has target different from its quotient value (`D2` proxy collision). -/
theorem dichotomy (q : X → Q) (g : Q → V) (T : X → V) (y : Q) (stall : ∀ x, T x ≠ g y) :
    (∀ x, q x ≠ y) ∨ (∃ x, q x = y ∧ T x ≠ g (q x)) := by
  by_cases h : ∃ x, q x = y
  · obtain ⟨x, hx⟩ := h
    exact Or.inr ⟨x, hx, hx ▸ stall x⟩
  · exact Or.inl fun x e => h ⟨x, e⟩

/-- Adjoining a separating invariant splits the collision pair. -/
theorem liftSeparates {L : Type} (q : X → Q) (lam : X → L) {x₁ x₂ : X} (sep : lam x₁ ≠ lam x₂) :
    (q x₁, lam x₁) ≠ (q x₂, lam x₂) := fun e => sep (congrArg Prod.snd e)
end Blind

/-! ## Fault banks with `ℤ≥0` multiplicities (signatures as bitmasks). -/
abbrev Bank := List (List Nat)

/-- Cost and XOR signature of every way to fire at most one effect per location. -/
def configs : Bank → List (Nat × Nat)
  | [] => [(0, 0)]
  | a :: p => configs p ++ a.flatMap (fun x => (configs p).map (fun c => (c.1 + 1, x ^^^ c.2)))

inductive Reach : Bank → Nat → Nat → Prop
  | empty : Reach [] 0 0
  | skip {p : Bank} {n x : Nat} (a : List Nat) : Reach p n x → Reach (a :: p) n x
  | use {p : Bank} {n x y : Nat} {a : List Nat} : x ∈ a → Reach p n y → Reach (a :: p) (n + 1) (x ^^^ y)

theorem reach_iff : ∀ (p : Bank) (n x : Nat), Reach p n x ↔ (n, x) ∈ configs p
  | [], n, x => by
    constructor
    · intro h; cases h; simp [configs]
    · intro h; simp [configs] at h; obtain ⟨rfl, rfl⟩ := h; exact .empty
  | a :: p, n, x => by
    simp only [configs, List.mem_append, List.mem_flatMap, List.mem_map]
    constructor
    · intro h
      cases h with
      | skip _ g => exact Or.inl ((reach_iff p n x).mp g)
      | @use _ m z w _ hz g => exact Or.inr ⟨z, hz, (m, w), (reach_iff p m w).mp g, rfl⟩
    · rintro (h | ⟨z, hz, ⟨m, w⟩, hc, he⟩)
      · exact .skip a ((reach_iff p n x).mpr h)
      · simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact .use hz ((reach_iff p m w).mpr hc)

/-- The `ℤ≥0` fault-polynomial coefficient `[z^r]` restricted to bad signatures. -/
def coeff (p : Bank) (bad : Nat → Bool) (r : Nat) : Nat :=
  (configs p).countP (fun c => c.1 == r && bad c.2)

/-- **`ℤ≥0` coefficient criterion.** Circuit distance at least `d` iff every
coefficient below `d` vanishes over `ℤ≥0` (reduction mod 2 is not enough). -/
theorem distanceIffCoeff (p : Bank) (bad : Nat → Bool) (d : Nat) :
    (∀ n x, Reach p n x → bad x = true → d ≤ n) ↔ ∀ r, r < d → coeff p bad r = 0 := by
  constructor
  · intro h r hr
    unfold coeff
    rw [List.countP_eq_zero]
    intro ⟨n, x⟩ hc hb
    simp only [Bool.and_eq_true, beq_iff_eq] at hb
    obtain ⟨rfl, hb⟩ := hb
    have := h n x ((reach_iff p n x).mpr hc) hb
    omega
  · intro h n x hr hb
    apply Nat.le_of_not_gt
    intro hn
    have z := h n hn
    unfold coeff at z
    rw [List.countP_eq_zero] at z
    exact z (n, x) ((reach_iff p n x).mp hr) (by simp [hb])

/-! ## Exact single-tick schedule semantics and the truncated suffix commutator. -/
section Schedule
variable {ι : Type}

def xorL : List Bool → Bool
  | [] => false
  | b :: bs => b ^^ xorL bs

theorem xorL_split (qs : List ι) (P S : ι → Bool) :
    xorL (qs.map fun q => P q ^^ S q) = (xorL (qs.map P) ^^ xorL (qs.map S)) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.map_cons, xorL, ih]
    cases P q <;> cases S q <;> cases xorL (qs.map P) <;> cases xorL (qs.map S) <;> rfl

theorem xorL_congr (qs : List ι) (P S : ι → Bool) (h : ∀ q ∈ qs, P q = S q) :
    xorL (qs.map P) = xorL (qs.map S) := by
  rw [List.map_congr_left h]

/-- Tick `t`: the X-ancilla copies onto sites with `xt q = t` (when it carries `X`),
then the Z-ancilla reads sites with `zt q = t`. -/
def tick (qs : List ι) (xt zt : ι → Nat) (ax : Bool) (t : Nat) (s : (ι → Bool) × Bool) :
    (ι → Bool) × Bool :=
  let d := fun q => s.1 q ^^ (ax && xt q == t)
  (d, s.2 ^^ xorL (qs.map fun q => zt q == t && d q))

/-- Run ticks `c+1, …, c+k`. -/
def run (qs : List ι) (xt zt : ι → Nat) (ax : Bool) : Nat → Nat → (ι → Bool) × Bool → (ι → Bool) × Bool
  | _, 0, s => s
  | c, k + 1, s => run qs xt zt ax (c + 1) k (tick qs xt zt ax (c + 1) s)

/-- Pointwise data update: a copy at tick `c+1` merges into the window `(c, c+k+1]`. -/
theorem dstep (d ax : Bool) (c k x : Nat) :
    ((d ^^ (ax && (x == c + 1))) ^^ (ax && decide (c + 1 < x ∧ x ≤ c + 1 + k))) =
      (d ^^ (ax && decide (c < x ∧ x ≤ c + (k + 1)))) := by
  by_cases h : x = c + 1
  · subst h
    have e1 : decide (c + 1 < c + 1 ∧ c + 1 ≤ c + 1 + k) = false := decide_eq_false (by omega)
    have e2 : decide (c < c + 1 ∧ c + 1 ≤ c + (k + 1)) = true := decide_eq_true (by omega)
    rw [e1, e2, beq_self_eq_true]; cases d <;> cases ax <;> rfl
  · have e0 : (x == c + 1) = false := beq_eq_false_iff_ne.mpr h
    have e1 : decide (c < x ∧ x ≤ c + (k + 1)) = decide (c + 1 < x ∧ x ≤ c + 1 + k) :=
      decide_eq_decide.mpr (by omega)
    rw [e0, e1]; cases d <;> cases ax <;> cases decide (c + 1 < x ∧ x ≤ c + 1 + k) <;> rfl

/-- Pointwise readout update for one site (copy and read ticks distinct). -/
theorem rstep (d ax : Bool) (c k x z : Nat) (hxz : x ≠ z) :
    (((z == c + 1) && (d ^^ (ax && (x == c + 1)))) ^^
      (decide (c + 1 < z ∧ z ≤ c + 1 + k) &&
        ((d ^^ (ax && (x == c + 1))) ^^ (ax && decide (c + 1 < x ∧ x < z))))) =
      (decide (c < z ∧ z ≤ c + (k + 1)) && (d ^^ (ax && decide (c < x ∧ x < z)))) := by
  by_cases hz : z = c + 1
  · subst hz
    have e0 : (x == c + 1) = false := beq_eq_false_iff_ne.mpr hxz
    have e1 : decide (c + 1 < c + 1 ∧ c + 1 ≤ c + 1 + k) = false := decide_eq_false (by omega)
    have e2 : decide (c < c + 1 ∧ c + 1 ≤ c + (k + 1)) = true := decide_eq_true (by omega)
    have e3 : decide (c < x ∧ x < c + 1) = false := decide_eq_false (by omega)
    rw [e0, e1, e2, e3, beq_self_eq_true]; cases d <;> cases ax <;> rfl
  · have e0 : (z == c + 1) = false := beq_eq_false_iff_ne.mpr hz
    have e1 : decide (c < z ∧ z ≤ c + (k + 1)) = decide (c + 1 < z ∧ z ≤ c + 1 + k) :=
      decide_eq_decide.mpr (by omega)
    rw [e0, e1]
    by_cases hw : c + 1 < z ∧ z ≤ c + 1 + k
    · rw [decide_eq_true hw]
      by_cases hx : x = c + 1
      · subst hx
        have e2 : decide (c + 1 < c + 1 ∧ c + 1 < z) = false := decide_eq_false (by omega)
        have e3 : decide (c < c + 1 ∧ c + 1 < z) = true := decide_eq_true (by omega)
        rw [e2, e3, beq_self_eq_true]; cases d <;> cases ax <;> rfl
      · have e2 : (x == c + 1) = false := beq_eq_false_iff_ne.mpr hx
        have e3 : decide (c < x ∧ x < z) = decide (c + 1 < x ∧ x < z) :=
          decide_eq_decide.mpr (by omega)
        rw [e2, e3]; cases d <;> cases ax <;> cases decide (c + 1 < x ∧ x < z) <;> rfl
    · rw [decide_eq_false hw]; cases d <;> cases ax <;> rfl

theorem xorL_false (l : List ι) : xorL (l.map fun _ => false) = false := by
  induction l with
  | nil => rfl
  | cons _ t ih =>
    show (false ^^ xorL (t.map fun _ => false)) = false
    rw [ih, Bool.xor_false]

/-- **Propagation law.** Starting after tick `c` with data `d₀` and readout `a₀`, after
tick `c+k` the data is `d₀ ⊕ [c < xt ≤ c+k]` and the readout gains every site read in the
window, with the copy counted when it precedes the read. -/
theorem run_closed (qs : List ι) (xt zt : ι → Nat) (ax : Bool) (distinct : ∀ q, xt q ≠ zt q) :
    ∀ (k c : Nat) (d₀ : ι → Bool) (a₀ : Bool),
      run qs xt zt ax c k (d₀, a₀) =
        (fun q => d₀ q ^^ (ax && decide (c < xt q ∧ xt q ≤ c + k)),
         a₀ ^^ xorL (qs.map fun q => decide (c < zt q ∧ zt q ≤ c + k) &&
            (d₀ q ^^ (ax && decide (c < xt q ∧ xt q < zt q)))))
  | 0, c, d₀, a₀ => by
    have e1 : ∀ t, decide (c < t ∧ t ≤ c + 0) = false := fun t => decide_eq_false (by omega)
    show (d₀, a₀) = _
    congr 1
    · funext q
      show d₀ q = (d₀ q ^^ (ax && decide (c < xt q ∧ xt q ≤ c + 0)))
      rw [e1, Bool.and_false, Bool.xor_false]
    · have hz : ∀ q ∈ qs, (decide (c < zt q ∧ zt q ≤ c + 0) &&
          (d₀ q ^^ (ax && decide (c < xt q ∧ xt q < zt q)))) = false := by
        intro q _; rw [e1, Bool.false_and]
      rw [xorL_congr qs _ _ hz, xorL_false, Bool.xor_false]
  | k + 1, c, d₀, a₀ => by
    show run qs xt zt ax (c + 1) k (tick qs xt zt ax (c + 1) (d₀, a₀)) = _
    rw [tick, run_closed qs xt zt ax distinct k (c + 1)]
    congr 1
    · funext q
      exact dstep (d₀ q) ax c k (xt q)
    · rw [Bool.xor_assoc a₀, ← xorL_split]
      congr 1
      apply xorL_congr
      intro q _
      exact rstep (d₀ q) ax c k (xt q) (zt q) (distinct q)

/-- The truncated suffix commutator `m_c = ⊕_q [c < xt q < zt q]`. -/
def mc (qs : List ι) (xt zt : ι → Nat) (c : Nat) : Bool :=
  xorL (qs.map fun q => decide (c < xt q ∧ xt q < zt q))

/-- **Hook law.** An X fault on the X-ancilla right after tick `c` leaves the suffix
`{q : c < xt q}` on the data and flips the Z readout by exactly `m_c`. -/
theorem hookLaw (qs : List ι) (xt zt : ι → Nat) (distinct : ∀ q, xt q ≠ zt q) (c T : Nat)
    (ticks : ∀ q, xt q ≤ T ∧ zt q ≤ T) (hc : c ≤ T) :
    run qs xt zt true c (T - c) (fun _ => false, false) =
      (fun q => decide (c < xt q), mc qs xt zt c) := by
  rw [run_closed qs xt zt true distinct]
  simp only [Prod.mk.injEq, Bool.false_xor, Bool.true_and, mc]
  constructor
  · funext q; have := ticks q; apply decide_eq_decide.mpr; omega
  · apply xorL_congr; intro q _; have := ticks q
    by_cases h : c < xt q ∧ xt q < zt q
    · have e : decide (c < zt q ∧ zt q ≤ c + (T - c)) = true := by simp; omega
      simp [h, e]
    · simp [h]

/-- The full-cycle commutator `K_π` is the cut at `0`; it differs from `m_c` by the
prefix commutator. Hence `K_π = 0` is blind to internal cuts. -/
theorem pstep (c x z : Nat) (hx : 0 < x) :
    decide (0 < x ∧ x < z) = (decide (c < x ∧ x < z) ^^ decide (x ≤ c ∧ x < z)) := by
  by_cases h2 : x < z
  · by_cases h1 : x ≤ c
    · rw [decide_eq_true (show 0 < x ∧ x < z from ⟨hx, h2⟩),
        decide_eq_false (show ¬ (c < x ∧ x < z) by omega),
        decide_eq_true (show x ≤ c ∧ x < z from ⟨h1, h2⟩)]
      all_goals rfl
    · rw [decide_eq_true (show 0 < x ∧ x < z from ⟨hx, h2⟩),
        decide_eq_true (show c < x ∧ x < z by omega),
        decide_eq_false (show ¬ (x ≤ c ∧ x < z) by omega)]
      all_goals rfl
  · rw [decide_eq_false (show ¬ (0 < x ∧ x < z) by omega),
      decide_eq_false (show ¬ (c < x ∧ x < z) by omega),
      decide_eq_false (show ¬ (x ≤ c ∧ x < z) by omega)]
    all_goals rfl

theorem prefixShift (qs : List ι) (xt zt : ι → Nat) (c : Nat) (pos : ∀ q, 0 < xt q) :
    mc qs xt zt 0 = (mc qs xt zt c ^^ xorL (qs.map fun q => decide (xt q ≤ c ∧ xt q < zt q))) := by
  unfold mc
  rw [← xorL_split]
  apply xorL_congr
  intro q _
  exact pstep c (xt q) (zt q) (pos q)
end Schedule

/-! ## The `[[4,2,2]]` `D2` collision pair (`H_X = H_Z = [1,1,1,1]`, four ticks). -/
section Pair
def sites : List Nat := [0, 1, 2, 3]
def schedA : Nat → Nat × Nat
  | 0 => (1, 2) | 1 => (2, 1) | 2 => (3, 4) | _ => (4, 3)
def schedB : Nat → Nat × Nat
  | 0 => (1, 3) | 1 => (2, 4) | 2 => (3, 1) | _ => (4, 2)

/-- X-type fault locations: the X-ancilla after ticks `0..4` plus a separate idle
location before tick 3, and every data wire after ticks `0..4`. A location is
`(onAncilla, wire, afterTick)`. -/
def locs : List (Bool × Nat × Nat) :=
  [(true, 0, 0), (true, 0, 1), (true, 0, 2), (true, 0, 3), (true, 0, 4), (true, 0, 2)] ++
  (List.range 5).flatMap fun t => sites.map fun q => (false, q, t)

def fire (σ : Nat → Nat × Nat) (ℓ : Bool × Nat × Nat) : (Nat → Bool) × Bool :=
  run sites (fun q => (σ q).1) (fun q => (σ q).2) ℓ.1 ℓ.2.2 (4 - ℓ.2.2)
    ((fun q => !ℓ.1 && q == ℓ.2.1), false)

/-- Undetected nontrivial logical: no readout flip, even final syndrome, not a stabilizer. -/
def undetected (s : (Nat → Bool) × Bool) : Bool :=
  !s.2 && !(xorL (sites.map s.1)) && !(sites.all fun q => !s.1 q) && !(sites.all s.1)

def kPi (σ : Nat → Nat × Nat) : Bool := mc sites (fun q => (σ q).1) (fun q => (σ q).2) 0
def m2 (σ : Nat → Nat × Nat) : Bool := mc sites (fun q => (σ q).1) (fun q => (σ q).2) 2
/-- `ℤ≥0` count of single faults producing an undetected logical. -/
def mult (σ : Nat → Nat × Nat) : Nat := locs.countP fun ℓ => undetected (fire σ ℓ)
def dcirc (σ : Nat → Nat × Nat) : Nat := if mult σ = 0 then 2 else 1

/-- Two data faults at the end always give an undetected logical (`X₀X₁`). -/
def twoData (σ : Nat → Nat × Nat) : (Nat → Bool) × Bool :=
  let a := fire σ (false, 0, 4)
  let b := fire σ (false, 1, 4)
  (fun q => a.1 q ^^ b.1 q, a.2 ^^ b.2)

theorem pairData :
    kPi schedA = false ∧ kPi schedB = false ∧ m2 schedA = true ∧ m2 schedB = false ∧
    mult schedA = 0 ∧ mult schedB = 2 ∧ mult schedB % 2 = 0 ∧
    dcirc schedA = 2 ∧ dcirc schedB = 1 ∧
    undetected (twoData schedA) = true ∧ undetected (twoData schedB) = true := by decide +kernel

/-- The hidden-multiplicity quotient `n ↦ n mod 2` collides `2` with `0`. -/
theorem f2Blind : (mult schedB) % 2 = 0 % 2 ∧ (decide (0 < mult schedB)) ≠ decide (0 < 0) := by
  decide +kernel

/-- **`D2` instance.** Same code, same depth and same `K_π`, opposite circuit distance:
no decider reading only `(K_π, depth)` can be correct on both schedules. -/
theorem kPiBlind (f : Bool × Nat → Nat) :
    f (kPi schedA, 4) ≠ dcirc schedA ∨ f (kPi schedB, 4) ≠ dcirc schedB := by
  have e : (kPi schedA, 4) = (kPi schedB, 4) := by decide +kernel
  have sp : dcirc schedA ≠ dcirc schedB := by decide +kernel
  by_cases h : f (kPi schedA, 4) = dcirc schedA
  · exact Or.inr fun g => sp (h.symm.trans (e ▸ g))
  · exact Or.inl h
end Pair

/-! ## Exact set sums versus linear spans (boundary-hook alignment). -/
section SetSum
def spanL : List Nat → List Nat
  | [] => [0]
  | g :: gs => spanL gs ++ (spanL gs).map (fun x => g ^^^ x)

/-- One initial-segment choice per site. -/
def setSum : List (List Nat) → List Nat
  | [] => [0]
  | C :: Cs => C.flatMap fun a => (setSum Cs).map (fun b => a ^^^ b)

theorem spanL_xor : ∀ (gs : List Nat), ∀ a ∈ spanL gs, ∀ b ∈ spanL gs, a ^^^ b ∈ spanL gs
  | [], a, ha, b, hb => by simp [spanL] at ha hb; simp [spanL, ha, hb]
  | g :: gs, a, ha, b, hb => by
    simp only [spanL, List.mem_append, List.mem_map] at ha hb ⊢
    have ih := spanL_xor gs
    rcases ha with ha | ⟨a', ha', rfl⟩ <;> rcases hb with hb | ⟨b', hb', rfl⟩
    · exact Or.inl (ih a ha b hb)
    · refine Or.inr ⟨a ^^^ b', ih a ha b' hb', ?_⟩
      rw [← Nat.xor_assoc, Nat.xor_comm g a, Nat.xor_assoc]
    · refine Or.inr ⟨a' ^^^ b, ih a' ha' b hb, ?_⟩
      rw [Nat.xor_assoc]
    · refine Or.inl ?_
      have : g ^^^ a' ^^^ (g ^^^ b') = a' ^^^ b' := by
        rw [Nat.xor_assoc, ← Nat.xor_assoc a', Nat.xor_comm a' g, Nat.xor_assoc, ← Nat.xor_assoc,
          Nat.xor_self, Nat.zero_xor]
      rw [this]; exact ih a' ha' b' hb'

theorem zero_mem_spanL : ∀ gs : List Nat, 0 ∈ spanL gs
  | [] => by simp [spanL]
  | g :: gs => by simp only [spanL, List.mem_append]; exact Or.inl (zero_mem_spanL gs)

theorem mem_spanL : ∀ (gs : List Nat) (x : Nat), x ∈ gs → x ∈ spanL gs
  | g :: gs, x, h => by
    simp only [List.mem_cons] at h
    simp only [spanL, List.mem_append, List.mem_map]
    rcases h with rfl | h
    · exact Or.inr ⟨0, zero_mem_spanL gs, Nat.xor_zero x⟩
    · exact Or.inl (mem_spanL gs x h)

theorem spanL_mono : ∀ (gs hs : List Nat), ∀ x ∈ spanL gs, x ∈ spanL (hs ++ gs)
  | gs, [], x, h => h
  | gs, h' :: hs, x, h => by
    simp only [List.cons_append, spanL, List.mem_append]
    exact Or.inl (spanL_mono gs hs x h)

theorem spanL_mono' : ∀ (gs hs : List Nat), ∀ x ∈ spanL gs, x ∈ spanL (gs ++ hs)
  | [], hs, x, h => by
    simp [spanL] at h; subst h
    exact zero_mem_spanL _
  | g :: gs, hs, x, h => by
    simp only [spanL, List.cons_append, List.mem_append, List.mem_map] at h ⊢
    rcases h with h | ⟨y, hy, rfl⟩
    · exact Or.inl (spanL_mono' gs hs x h)
    · exact Or.inr ⟨y, spanL_mono' gs hs y hy, rfl⟩

/-- Every exact set sum lies in the linear span; the converse fails (ghost fibre). -/
theorem setSum_sub_span : ∀ (Cs : List (List Nat)), ∀ x ∈ setSum Cs, x ∈ spanL Cs.flatten
  | [], x, h => by simp [setSum] at h; simp [spanL, h]
  | C :: Cs, x, h => by
    simp only [setSum, List.mem_flatMap, List.mem_map] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    simp only [List.flatten_cons]
    apply spanL_xor
    · exact spanL_mono' C Cs.flatten a (mem_spanL C a ha)
    · exact spanL_mono Cs.flatten C b (setSum_sub_span Cs b hb)

/-- `e₀ ⊕ e₁ ⊕ e₂ = 7` lies in `span(C₁ ∪ C₂)` but not in `C₁ ⊕ C₂`. -/
theorem ghostSetSum : 7 ∈ spanL ([0, 1, 3] ++ [0, 1, 5]) ∧ 7 ∉ setSum [[0, 1, 3], [0, 1, 5]] ∧
    (setSum [[0, 1, 3], [0, 1, 5]]).eraseDups.length = 7 ∧
    (spanL ([0, 1, 3] ++ [0, 1, 5])).eraseDups.length = 8 := by decide +kernel
end SetSum

/-! ## Unit-weight contractions and circuit distance. -/
section Contraction

/-- Hamming weight on a coordinate list for bitmask words. -/
def wt (n : Nat) (x : Nat) : Nat := ((List.range n).filter fun i => x.testBit i).length

theorem len_filter_single (f : Nat → Bool) (n : Nat) :
    ([n].filter f).length = if f n = true then 1 else 0 := by
  rw [List.filter_cons, List.filter_nil]
  cases f n <;> rfl

theorem ite_xor_le (a b : Bool) :
    (if (a ^^ b) = true then 1 else 0) ≤
      (if a = true then 1 else 0) + (if b = true then (1 : Nat) else 0) := by
  cases a <;> cases b <;> decide

theorem wt_xor (n x y : Nat) : wt n (x ^^^ y) ≤ wt n x + wt n y := by
  unfold wt
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.filter_append, List.filter_append,
      List.length_append, List.length_append, List.length_append,
      len_filter_single, len_filter_single, len_filter_single, Nat.testBit_xor]
    have := ite_xor_le (x.testBit n) (y.testBit n)
    omega

/-- Every fault configuration of cost `n` has contraction weight at most `n` when
each single effect has contraction weight at most one. -/
theorem compression (p : Bank) (Φ : Nat → Nat) (m : Nat) (z : Φ 0 = 0)
    (lin : ∀ x y, Φ (x ^^^ y) = Φ x ^^^ Φ y) (unit : ∀ a ∈ p, ∀ x ∈ a, wt m (Φ x) ≤ 1)
    {n v : Nat} (h : Reach p n v) : wt m (Φ v) ≤ n := by
  induction h with
  | empty => rw [z]; simp [wt]
  | skip a _ ih => exact ih fun b hb => unit b (List.mem_cons_of_mem a hb)
  | @use p n x y a hx _ ih =>
    have i := ih fun b hb => unit b (List.mem_cons_of_mem a hb)
    have j := unit a (by simp) x hx
    rw [lin]
    have := wt_xor m (Φ x) (Φ y)
    omega

/-- **Hook-contraction distance criterion.** If every undetected logical is detected
with weight `≥ d` by some unit-hook contraction, every failure costs at least `d`. -/
theorem distanceByContractions (p : Bank) (bad : Nat → Bool) (d m : Nat)
    (separate : ∀ v, bad v = true → ∃ Φ : Nat → Nat, Φ 0 = 0 ∧ (∀ x y, Φ (x ^^^ y) = Φ x ^^^ Φ y) ∧
      (∀ a ∈ p, ∀ x ∈ a, wt m (Φ x) ≤ 1) ∧ d ≤ wt m (Φ v)) :
    ∀ n v, Reach p n v → bad v = true → d ≤ n := by
  intro n v h hb
  obtain ⟨Φ, z, lin, unit, lo⟩ := separate v hb
  exact Nat.le_trans lo (compression p Φ m z lin unit h)
end Contraction

/-! ## Non-Abelian group algebras: commutation, coset confinement, exact factorisation. -/
structure Grp (G : Type) where
  mul : G → G → G
  one : G
  inv : G → G
  assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one

namespace Grp
variable {G : Type} (γ : Grp G)

theorem mul_inv (a : G) : γ.mul a (γ.inv a) = γ.one := by
  have h1 : γ.mul (γ.inv (γ.inv a)) (γ.inv a) = γ.one := γ.inv_mul _
  have h2 : γ.mul (γ.inv a) a = γ.one := γ.inv_mul a
  calc γ.mul a (γ.inv a) = γ.mul γ.one (γ.mul a (γ.inv a)) := (γ.one_mul _).symm
    _ = γ.mul (γ.mul (γ.inv (γ.inv a)) (γ.inv a)) (γ.mul a (γ.inv a)) := by rw [h1]
    _ = γ.mul (γ.inv (γ.inv a)) (γ.mul (γ.mul (γ.inv a) a) (γ.inv a)) := by
        rw [γ.assoc, ← γ.assoc (γ.inv a) a (γ.inv a)]
    _ = γ.one := by rw [h2, γ.one_mul, h1]

theorem cancel_left {a b c : G} (h : γ.mul a b = γ.mul a c) : b = c := by
  have := congrArg (γ.mul (γ.inv a)) h
  rwa [← γ.assoc, ← γ.assoc, γ.inv_mul, γ.one_mul, γ.one_mul] at this

theorem cancel_right {a b c : G} (h : γ.mul b a = γ.mul c a) : b = c := by
  have := congrArg (fun x => γ.mul x (γ.inv a)) h
  rwa [γ.assoc, γ.assoc, γ.mul_inv, γ.mul_one, γ.mul_one] at this

/-- Left multiplication by `A` and right multiplication by `B` (over `F₂`). -/
def lmul (A : List G) (v : G → Bool) (g : G) : Bool := xorL (A.map fun a => v (γ.mul (γ.inv a) g))
def rmul (B : List G) (v : G → Bool) (g : G) : Bool := xorL (B.map fun b => v (γ.mul g (γ.inv b)))

theorem xorL_comm2 {α β : Type} (A : List α) (B : List β) (f : α → β → Bool) :
    xorL (A.map fun a => xorL (B.map fun b => f a b)) = xorL (B.map fun b => xorL (A.map fun a => f a b)) := by
  induction A with
  | nil =>
    show false = xorL (B.map fun _ => false)
    rw [xorL_false]
  | cons a A ih =>
    simp only [List.map_cons, xorL, ih]
    rw [← xorL_split]

/-- **Two-block CSS commutation for every group, Abelian or not**: left and right
regular actions commute because multiplication is associative. -/
theorem lr_commute (A B : List G) (v : G → Bool) :
    γ.lmul A (γ.rmul B v) = γ.rmul B (γ.lmul A v) := by
  funext g
  simp only [lmul, rmul]
  rw [xorL_comm2]
  congr 1
  apply List.map_congr_left
  intro b _
  congr 1
  apply List.map_congr_left
  intro a _
  rw [γ.assoc]

/-- **Coset confinement.** If `A ⊆ H` and `H` is closed under inverses and products,
every element of the left support of check `g`, hence every hook prefix or suffix of
it, lies in the right coset `H g`. -/
theorem hookInCoset (H : G → Prop) (Hinv : ∀ a, H a → H (γ.inv a)) (A : List G) (hA : ∀ a ∈ A, H a)
    (g : G) : ∀ x ∈ A.map (fun a => γ.mul (γ.inv a) g), ∃ h, H h ∧ x = γ.mul h g := by
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨a, ha, rfl⟩ := hx
  exact ⟨γ.inv a, Hinv a (hA a ha), rfl⟩

theorem nodupConst {α : Type} (l : List α) (c : α) (nd : l.Nodup) (h : ∀ x ∈ l, x = c) :
    l.length ≤ 1 := by
  match l, nd, h with
  | [], _, _ => simp
  | [_], _, _ => simp
  | a :: b :: t, nd, h =>
    exfalso
    have ha := h a (by simp)
    have hb := h b (by simp)
    exact (List.nodup_cons.mp nd).1 (by rw [ha, ← hb]; simp)

/-- A coset-local contraction sends any word supported in one fibre to weight at most one. -/
theorem localContraction {C : Type} [DecidableEq C] (κ : G → C) (labels : List C) (nd : labels.Nodup)
    (els : List G) (u v : G → Bool) (c₀ : C) (supp : ∀ g, v g = true → κ g = c₀) :
    (labels.filter fun c => xorL ((els.filter fun g => decide (κ g = c)).map fun g => u g && v g)).length ≤ 1 := by
  have zero : ∀ c, c ≠ c₀ →
      xorL ((els.filter fun g => decide (κ g = c)).map fun g => u g && v g) = false := by
    intro c hc
    have : ∀ g ∈ els.filter (fun g => decide (κ g = c)), (u g && v g) = false := by
      intro g hg
      simp only [List.mem_filter, decide_eq_true_eq] at hg
      cases hv : v g
      · simp
      · exact absurd (hg.2.symm.trans (supp g hv)) hc
    rw [List.map_congr_left this]
    exact xorL_false _
  have sub : ∀ c ∈ labels.filter (fun c => xorL ((els.filter fun g => decide (κ g = c)).map fun g => u g && v g)),
      c = c₀ := by
    intro c hc
    simp only [List.mem_filter] at hc
    by_cases hne : c = c₀
    · exact hne
    · rw [zero c hne] at hc
      exact absurd hc.2 Bool.false_ne_true
  exact nodupConst _ c₀ (List.Pairwise.filter _ nd) sub

/-- **Exact factorisation is a product.** `φ(h,k) = h k` intertwines left
multiplication on `H` and right multiplication on `K`, and is injective when
`H ∩ K = {1}`. So such non-Abelian lifts are separate-axis products on `H × K`. -/
theorem factorisation (H K : G → Prop) (Hinv : ∀ a, H a → H (γ.inv a))
    (Hmul : ∀ a b, H a → H b → H (γ.mul a b)) (Kinv : ∀ a, K a → K (γ.inv a))
    (Kmul : ∀ a b, K a → K b → K (γ.mul a b)) (meet : ∀ x, H x → K x → x = γ.one) :
    (∀ a h k, γ.mul a (γ.mul h k) = γ.mul (γ.mul a h) k) ∧
    (∀ h k b, γ.mul (γ.mul h k) b = γ.mul h (γ.mul k b)) ∧
    (∀ h k h' k', H h → K k → H h' → K k' → γ.mul h k = γ.mul h' k' → h = h' ∧ k = k') := by
  refine ⟨fun a h k => (γ.assoc a h k).symm, fun h k b => γ.assoc h k b, ?_⟩
  intro h k h' k' hh hk hh' hk' e
  have e1 : γ.mul (γ.mul (γ.inv h') h) k = k' := by
    rw [γ.assoc, e, ← γ.assoc, γ.inv_mul, γ.one_mul]
  have e2 : γ.mul (γ.inv h') h = γ.mul k' (γ.inv k) := by
    calc γ.mul (γ.inv h') h = γ.mul (γ.mul (γ.mul (γ.inv h') h) k) (γ.inv k) := by
          rw [γ.assoc _ k, γ.mul_inv, γ.mul_one]
      _ = γ.mul k' (γ.inv k) := by rw [e1]
  have hx : H (γ.mul (γ.inv h') h) := Hmul _ _ (Hinv _ hh') hh
  have kx : K (γ.mul (γ.inv h') h) := e2 ▸ Kmul _ _ hk' (Kinv _ hk)
  have one := meet _ hx kx
  have h_eq : h = h' := by
    have := congrArg (γ.mul h') one
    rwa [← γ.assoc, γ.mul_inv, γ.one_mul, γ.mul_one] at this
  subst h_eq
  exact ⟨rfl, γ.cancel_left e⟩
end Grp

/-- **Lock arithmetic.** With Griesmer lengths `g(1)=12, g(2)=18, g(3)=21, g(k)≥25 (k≥6)`
for distance-12 binary codes, a free subgroup-separated product with `B` blocks,
`k = 2 B k_A k_B ≥ 12` and `N = 2 B n_A n_B < 672` forces `B = 1`, one factor with
`k = 1` on at most 13 sites and the other with `k ≥ 6` on 25 to 27 sites. -/
theorem lockArithmetic (B kA kB nA nB : Nat) (hk : 6 ≤ B * (kA * kB))
    (gA : 12 ≤ nA) (gB : 12 ≤ nB)
    (gA2 : 2 ≤ kA → 18 ≤ nA) (gB2 : 2 ≤ kB → 18 ≤ nB)
    (gA3 : 3 ≤ kA → 21 ≤ nA) (gB3 : 3 ≤ kB → 21 ≤ nB)
    (gA6 : 6 ≤ kA → 25 ≤ nA) (gB6 : 6 ≤ kB → 25 ≤ nB)
    (small : B * (nA * nB) < 336) :
    B = 1 ∧ ((kA = 1 ∧ nA ≤ 13 ∧ 6 ≤ kB ∧ 25 ≤ nB ∧ nB ≤ 27) ∨
             (kB = 1 ∧ nB ≤ 13 ∧ 6 ≤ kA ∧ 25 ≤ nA ∧ nA ≤ 27)) := by
  have hkA : kA ≠ 0 := by intro h; subst h; simp at hk
  have hkB : kB ≠ 0 := by intro h; subst h; simp at hk
  have hB0 : B ≠ 0 := by intro h; subst h; simp at hk
  have p : 12 * 12 ≤ nA * nB := Nat.mul_le_mul gA gB
  have pB := Nat.mul_le_mul_left B p
  have hB : B = 1 := by
    rcases (show B = 1 ∨ B = 2 by omega) with h | h
    · exact h
    · exfalso
      subst h
      rcases (show 2 ≤ kA ∨ kA = 1 by omega) with ha | ha
      · have := Nat.mul_le_mul (gA2 ha) gB; omega
      · subst ha
        have hb : 3 ≤ kB := by omega
        have := Nat.mul_le_mul gA (gB3 hb); omega
  subst hB
  simp only [Nat.one_mul] at hk small
  refine ⟨rfl, ?_⟩
  rcases (show kA = 1 ∨ 2 ≤ kA by omega) with ha | ha <;>
    rcases (show kB = 1 ∨ 2 ≤ kB by omega) with hb | hb
  · subst ha hb; omega
  · subst ha
    have hb6 : 6 ≤ kB := by omega
    have g6 := gB6 hb6
    refine Or.inl ⟨rfl, ?_, hb6, g6, ?_⟩
    · apply Nat.le_of_not_lt; intro h
      have := Nat.mul_le_mul (show 14 ≤ nA by omega) g6; omega
    · apply Nat.le_of_not_lt; intro h
      have := Nat.mul_le_mul gA (show 28 ≤ nB by omega); omega
  · subst hb
    have ha6 : 6 ≤ kA := by omega
    have g6 := gA6 ha6
    refine Or.inr ⟨rfl, ?_, ha6, g6, ?_⟩
    · apply Nat.le_of_not_lt; intro h
      have := Nat.mul_le_mul g6 (show 14 ≤ nB by omega); omega
    · apply Nat.le_of_not_lt; intro h
      have := Nat.mul_le_mul (show 28 ≤ nA by omega) gB; omega
  · exfalso
    have k3 : 3 ≤ kA ∨ 3 ≤ kB := by
      rcases (show kA = 2 ∨ 3 ≤ kA by omega) with h | h
      · subst h; right; omega
      · exact Or.inl h
    rcases k3 with h | h
    · have := Nat.mul_le_mul (gA3 h) (gB2 hb); omega
    · have := Nat.mul_le_mul (gA2 ha) (gB3 h); omega

end CoreCertV2.K9
