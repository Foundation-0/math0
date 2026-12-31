import CliffordT.Semantics

/-!
# Path-sum expansion

Symbolic execution of a gate list.  Path variable `0` is the constant one, variable
`i + 1` is input wire `i`, and every `h` introduces the next fresh variable.  A wire
holds an affine row, stored as a bit mask over the path variables.  All phases are
recorded as weighted parities `(mask, weight mod 8)`:

* a Hadamard link `4uv` is `2u + 2v - 2(u ⊕ v)`;
* a `ccz` sign `4abc` is `a + b + c - (a⊕b) - (a⊕c) - (b⊕c) + (a⊕b⊕c)`.
-/

namespace CliffordT
open ZOmega

/-- Assignment of Boolean values to path variables. -/
abbrev Env := Nat → Bool

def upd (e : Env) (k : Nat) (b : Bool) : Env := fun i => if i = k then b else e i

theorem upd_same (e : Env) (k b) : upd e k b k = b := by simp [upd]
theorem upd_ne (e : Env) {k i : Nat} (b) (h : i ≠ k) : upd e k b i = e i := by simp [upd, h]
theorem upd_comm (e : Env) {j k : Nat} (a b) (h : j ≠ k) :
    upd (upd e j a) k b = upd (upd e k b) j a := by
  funext i; simp only [upd]; split <;> split <;> simp_all
theorem upd_upd (e : Env) (k a b) : upd (upd e k a) k b = upd e k b := by
  funext i; simp only [upd]; split <;> rfl

/-- Parity of the variables below `K` selected by the mask `m`. -/
def dot : Nat → Nat → Env → Bool
  | 0, _, _ => false
  | k + 1, m, e => (m.testBit k && e k) ^^ dot k m e

theorem dot_xor (K a b e) : dot K (a ^^^ b) e = (dot K a e ^^ dot K b e) := by
  induction K with
  | zero => rfl
  | succ k ih =>
    simp only [dot, ih, Nat.testBit_xor]
    cases a.testBit k <;> cases b.testBit k <;> cases e k <;> cases dot k a e <;>
      cases dot k b e <;> rfl

theorem dot_congr {K m : Nat} {e e' : Env}
    (h : ∀ i, m.testBit i = true → e i = e' i) : dot K m e = dot K m e' := by
  induction K with
  | zero => rfl
  | succ k ih =>
    simp only [dot, ih]
    cases hb : m.testBit k with
    | false => rfl
    | true => rw [h k hb]

theorem dot_upd {K m k : Nat} {e : Env} {b} (h : m.testBit k = false) :
    dot K m (upd e k b) = dot K m e := by
  apply dot_congr
  intro i hi
  apply upd_ne
  intro hik; subst hik; simp [h] at hi

theorem dot_pow (K k e) : dot K (2 ^ k) e = (decide (k < K) && e k) := by
  induction K with
  | zero => simp [dot]
  | succ j ih =>
    simp only [dot, ih, Nat.testBit_two_pow]
    by_cases h : k = j
    · subst h; simp
    · have : decide (k < j + 1) = decide (k < j) := by
        apply decide_eq_decide.mpr; omega
      simp [h, this]

/-- Total phase exponent of a list of weighted parities. -/
def phaseSum (K : Nat) : List (Nat × Nat) → Env → Nat
  | [], _ => 0
  | (m, w) :: R, e => w * (dot K m e).toNat + phaseSum K R e

theorem phaseSum_congr {K : Nat} {e e' : Env} {R : List (Nat × Nat)}
    (h : ∀ p ∈ R, dot K p.1 e = dot K p.1 e') : phaseSum K R e = phaseSum K R e' := by
  induction R with
  | nil => rfl
  | cons p R ih =>
    simp only [phaseSum]
    rw [h p (by simp), ih (fun q hq => h q (by simp [hq]))]

/-! ## Symbolic execution -/

/-- Rows, next fresh variable, and accumulated weighted parities. -/
structure PState where
  rows : List Nat
  next : Nat
  phases : List (Nat × Nat)
deriving DecidableEq

/-- Execute one gate symbolically; `none` on any out-of-range operand. -/
def step (K : Nat) (st : PState) : Gate → Option PState
  | .h w =>
    match st.rows[w]? with
    | some u =>
      if Nat.blt st.next K then
        some ⟨st.rows.set w (2 ^ st.next), st.next + 1,
          (u, 2) :: (2 ^ st.next, 2) :: (u ^^^ 2 ^ st.next, 6) :: st.phases⟩
      else none
    | none => none
  | .x w =>
    match st.rows[w]? with
    | some u => some { st with rows := st.rows.set w (u ^^^ 1) }
    | none => none
  | .cx c t =>
    match st.rows[c]?, st.rows[t]? with
    | some u, some v => some { st with rows := st.rows.set t (v ^^^ u) }
    | _, _ => none
  | .t w => rot w 1
  | .tdg w => rot w 7
  | .s w => rot w 2
  | .sdg w => rot w 6
  | .z w => rot w 4
  | .ccz a b c =>
    match st.rows[a]?, st.rows[b]?, st.rows[c]? with
    | some u, some v, some r =>
      some { st with phases :=
        (u, 1) :: (v, 1) :: (r, 1) :: (u ^^^ v, 7) :: (u ^^^ r, 7) :: (v ^^^ r, 7) ::
          (u ^^^ v ^^^ r, 1) :: st.phases }
    | _, _, _ => none
where
  rot (w k : Nat) : Option PState :=
    match st.rows[w]? with
    | some u => some { st with phases := (u, k) :: st.phases }
    | none => none

/-- Execute a gate list symbolically. -/
def exec (K : Nat) : List Gate → PState → Option PState
  | [], st => some st
  | g :: gs, st =>
    match step K st g with
    | some st' => exec K gs st'
    | none => none

theorem exec_append {K gs hs st st'} (h : exec K gs st = some st') :
    exec K (gs ++ hs) st = exec K hs st' := by
  induction gs generalizing st with
  | nil => simp only [exec, Option.some.injEq] at h; subst h; rfl
  | cons g gs ih =>
    simp only [exec, List.cons_append] at h ⊢
    split at h
    · rename_i s hs'; exact ih h
    · cases h

/-- Sum over all values of the listed path variables. -/
def pathSum : List Nat → (Env → ZOmega) → Env → ZOmega
  | [], f, e => f e
  | k :: ks, f, e => pathSum ks f (upd e k false) + pathSum ks f (upd e k true)

/-- The output basis state `y` agrees with the rows under `e`. -/
def hits (K : Nat) (rows : List Nat) (e : Env) (y : Nat) : Prop :=
  ∀ i r, rows[i]? = some r → y.testBit i = dot K r e

open Classical in
/-- Indicator of `hits`. -/
noncomputable def ind (K : Nat) (rows : List Nat) (e : Env) (y : Nat) : ZOmega :=
  if hits K rows e y then 1 else 0

/-- Contribution of one path. -/
noncomputable def term (K : Nat) (st : PState) (y : Nat) (e : Env) : ZOmega :=
  omegaPow (phaseSum K st.phases e) * ind K st.rows e y

/-- Masks only mention variables that already exist. -/
def Fresh (st : PState) : Prop :=
  (∀ r ∈ st.rows, ∀ i, st.next ≤ i → r.testBit i = false) ∧
  (∀ p ∈ st.phases, ∀ i, st.next ≤ i → p.1.testBit i = false) ∧ 0 < st.next

theorem testBit_setBit (x w i : Nat) (b : Bool) :
    (setBit x w b).testBit i = if i = w then b else x.testBit i := by
  unfold setBit
  split
  · split <;> simp_all
  · rename_i h
    rw [Nat.testBit_xor, Nat.testBit_two_pow]
    by_cases hi : i = w
    · subst hi; revert h; cases x.testBit i <;> cases b <;> simp
    · have : ¬ w = i := fun h => hi h.symm
      simp [hi, this]

theorem setBit_lt {n x w : Nat} {b} (hx : x < 2 ^ n) (hw : w < n) : setBit x w b < 2 ^ n := by
  unfold setBit
  split
  · exact hx
  · exact Nat.xor_lt_two_pow hx (Nat.pow_lt_pow_right (by decide) hw)

theorem mem_set {l : List Nat} {w v r : Nat} (h : r ∈ l.set w v) : r = v ∨ r ∈ l := by
  rcases List.mem_or_eq_of_mem_set h with h | h
  · exact Or.inr h
  · exact Or.inl h

theorem testBit_pow_fresh {k i : Nat} (h : k + 1 ≤ i) : (2 ^ k).testBit i = false := by
  rw [Nat.testBit_two_pow]; simp; omega

theorem testBit_one_fresh {k i : Nat} (hk : 0 < k) (h : k ≤ i) : (1 : Nat).testBit i = false := by
  have := testBit_pow_fresh (k := 0) (i := i) (by omega)
  simpa using this

theorem getElem?_lt {l : List Nat} {w r : Nat} (h : l[w]? = some r) : w < l.length := by
  rcases Nat.lt_or_ge w l.length with h' | h'
  · exact h'
  · rw [List.getElem?_eq_none h'] at h; cases h

theorem getElem?_mem' {l : List Nat} {w r : Nat} (h : l[w]? = some r) : r ∈ l :=
  List.mem_of_getElem? h

theorem hits_iff_eq {K n σ y e} {rows : List Nat} (hl : rows.length = n)
    (hσ : σ < 2 ^ n) (hy : y < 2 ^ n) (h : hits K rows e σ) :
    hits K rows e y ↔ σ = y := by
  constructor
  · intro h'
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < n
    · have hr : rows[i]? = some (rows[i]'(by omega)) := List.getElem?_eq_getElem _
      rw [h i _ hr, h' i _ hr]
    · have h2 : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hσ h2),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy h2)]
  · intro h'; subst h'; exact h

/-- Rotating by `(u, k)` multiplies a path by the diagonal phase of the wire. -/
theorem rot_phase {K u k : Nat} {R e} :
    omegaPow (phaseSum K ((u, k) :: R) e)
      = phase (dot K u e) k * omegaPow (phaseSum K R e) := by
  simp only [phaseSum, omegaPow_add, phase]
  cases dot K u e
  · simp only [Bool.toNat_false, Nat.mul_zero]; rfl
  · simp

theorem ccz_phase {K u v r : Nat} {R e} :
    omegaPow (phaseSum K ((u, 1) :: (v, 1) :: (r, 1) :: (u ^^^ v, 7) :: (u ^^^ r, 7) ::
        (v ^^^ r, 7) :: (u ^^^ v ^^^ r, 1) :: R) e)
      = phase (dot K u e && dot K v e && dot K r e) 4 * omegaPow (phaseSum K R e) := by
  simp only [rot_phase, dot_xor, ← mul_assoc]
  congr 1
  cases dot K u e <;> cases dot K v e <;> cases dot K r e <;> decide

theorem h_phase {K u k : Nat} {R e} (hk : k < K) (hu : u.testBit k = false)
    (hR : ∀ p ∈ R, p.1.testBit k = false) (b : Bool) :
    omegaPow (phaseSum K ((u, 2) :: (2 ^ k, 2) :: (u ^^^ 2 ^ k, 6) :: R) (upd e k b))
      = (if b then sgn (dot K u e) else 1) * omegaPow (phaseSum K R e) := by
  have hR' : phaseSum K R (upd e k b) = phaseSum K R e :=
    phaseSum_congr fun p hp => dot_upd (hR p hp)
  simp only [rot_phase, dot_xor, dot_pow, hR', dot_upd hu, upd_same, hk, decide_true,
    Bool.true_and, ← mul_assoc]
  congr 1
  cases b <;> cases dot K u e <;> decide

/-- **Path-sum expansion**, by induction on the gate list. -/
theorem path_expand {K n y : Nat} (hy : y < 2 ^ n) :
    ∀ (gs : List Gate) (st st' : PState), exec K gs st = some st' →
    st.rows.length = n → Fresh st → ∀ (σ : Nat) (e : Env), σ < 2 ^ n → e 0 = true →
    hits K st.rows e σ → 0 < K →
    omegaPow (phaseSum K st.phases e) * num gs σ y
      = pathSum (List.range' st.next (hCount gs)) (term K st' y) e := by
  intro gs
  induction gs with
  | nil =>
    intro st st' hx hl _ σ e hσ _ hh _
    simp only [exec, Option.some.injEq] at hx
    subst hx
    simp only [num, hCount, List.range'_zero, pathSum, term, ind, hits_iff_eq hl hσ hy hh]
  | cons g gs ih =>
    intro st st' hx hl hf σ e hσ he hh hK
    simp only [exec] at hx
    split at hx
    case h_2 => cases hx
    rename_i s1 hs
    obtain ⟨f1, f2, f3⟩ := hf
    -- diagonal single-wire gates
    have diag : ∀ w k, step.rot st w k = some s1 →
        omegaPow (phaseSum K st.phases e) * (phase (σ.testBit w) k * num gs σ y)
          = pathSum (List.range' st.next (hCount gs)) (term K st' y) e := by
      intro w k hr
      simp only [step.rot] at hr
      split at hr
      case h_2 => cases hr
      rename_i u hu
      simp only [Option.some.injEq] at hr
      subst hr
      have := ih _ _ hx hl ⟨f1, by
        intro p hp i hi
        rcases List.mem_cons.mp hp with rfl | hp
        · exact f1 _ (getElem?_mem' hu) i hi
        · exact f2 p hp i hi, f3⟩ σ e hσ he hh hK
      rw [← this, rot_phase, hh w u hu, ← mul_assoc, mul_comm (omegaPow _) (phase _ _)]
    cases g with
    | h w =>
      simp only [step] at hs
      split at hs
      case h_2 => cases hs
      rename_i u hu
      split at hs
      case isFalse => cases hs
      rename_i hkK
      have hkK : st.next < K := by simpa [Nat.blt_eq] using hkK
      simp only [Option.some.injEq] at hs
      subst hs
      have hw := getElem?_lt hu
      have hub := f1 u (getElem?_mem' hu) st.next (Nat.le_refl _)
      have key : ∀ b, omegaPow (phaseSum K ((u, 2) :: (2 ^ st.next, 2) ::
            (u ^^^ 2 ^ st.next, 6) :: st.phases) (upd e st.next b)) * num gs (setBit σ w b) y
          = pathSum (List.range' (st.next + 1) (hCount gs)) (term K st' y)
              (upd e st.next b) := by
        intro b
        refine ih _ _ hx (by simp [hl]) ⟨?_, ?_, Nat.succ_pos _⟩ _ _
          (setBit_lt hσ (hl ▸ hw)) ?_ ?_ hK
        · intro r hr i hi
          rcases mem_set hr with rfl | hr
          · exact testBit_pow_fresh hi
          · exact f1 r hr i (by simp only at hi; omega)
        · intro p hp i hi
          simp only at hi
          have hu' := f1 u (getElem?_mem' hu) i (by omega)
          simp only [List.mem_cons] at hp
          rcases hp with rfl | rfl | rfl | hp
          · exact hu'
          · exact testBit_pow_fresh hi
          · simp only [Nat.testBit_xor, hu', testBit_pow_fresh hi]; rfl
          · exact f2 p hp i (by omega)
        · rw [upd_ne _ _ (by omega)]; exact he
        · intro i r hr
          rw [testBit_setBit]
          rw [List.getElem?_set] at hr
          by_cases hi : w = i
          · subst hi
            simp only [hw, ite_true, Option.some.injEq] at hr
            subst hr
            simp [dot_pow, hkK, upd_same]
          · simp only [hi, ite_false] at hr
            have hi' : ¬ i = w := fun h => hi h.symm
            rw [ite_eq_right hi', dot_upd (f1 r (getElem?_mem' hr) _ (Nat.le_refl _))]
            exact hh i r hr
      have k0 := key false
      have k1 := key true
      have hR : ∀ p ∈ st.phases, p.1.testBit st.next = false :=
        fun p hp => f2 p hp _ (Nat.le_refl _)
      rw [h_phase hkK hub hR] at k0 k1
      simp only [num, hCount]
      rw [List.range'_succ]
      simp only [pathSum]
      rw [← k0, ← k1, mul_add, hh w u hu]
      simp only [ite_true, Bool.false_eq_true, ite_false, one_mul]
      congr 1
      rw [← mul_assoc, mul_comm (omegaPow _) (sgn _)]
    | x w =>
      simp only [step] at hs
      split at hs
      case h_2 => cases hs
      rename_i u hu
      simp only [Option.some.injEq] at hs
      subst hs
      have hw := getElem?_lt hu
      simp only [num, hCount]
      refine ih _ _ hx (by simp [hl]) ⟨?_, f2, f3⟩ _ e
        (Nat.xor_lt_two_pow hσ (Nat.pow_lt_pow_right (by decide) (hl ▸ hw))) he ?_ hK
      · intro r hr i hi
        rcases mem_set hr with rfl | hr
        · rw [Nat.testBit_xor, f1 u (getElem?_mem' hu) i hi, testBit_one_fresh f3 hi]; rfl
        · exact f1 r hr i hi
      · intro i r hr
        rw [List.getElem?_set] at hr
        rw [Nat.testBit_xor, Nat.testBit_two_pow]
        by_cases hi : w = i
        · subst hi
          simp only [hw, ite_true, Option.some.injEq] at hr
          subst hr
          have h1 := dot_pow K 0 e
          rw [Nat.pow_zero] at h1
          rw [hh w u hu, dot_xor, h1, he]
          simp [hK]
        · simp only [hi, ite_false] at hr
          rw [hh i r hr]; simp [hi]
    | cx c t =>
      simp only [step] at hs
      split at hs
      case h_2 => cases hs
      rename_i u v hu hv
      simp only [Option.some.injEq] at hs
      subst hs
      have hw := getElem?_lt hv
      simp only [num, hCount]
      refine ih _ _ hx (by simp [hl]) ⟨?_, f2, f3⟩ _ e ?_ he ?_ hK
      · intro r hr i hi
        rcases mem_set hr with rfl | hr
        · rw [Nat.testBit_xor, f1 u (getElem?_mem' hu) i hi, f1 v (getElem?_mem' hv) i hi]; rfl
        · exact f1 r hr i hi
      · split
        · exact Nat.xor_lt_two_pow hσ (Nat.pow_lt_pow_right (by decide) (hl ▸ hw))
        · exact hσ
      · intro i r hr
        rw [List.getElem?_set] at hr
        have hc := hh c u hu
        by_cases hi : t = i
        · subst hi
          simp only [hw, ite_true, Option.some.injEq] at hr
          subst hr
          rw [dot_xor, ← hh t v hv, ← hc]
          split <;> simp_all [Nat.testBit_xor]
        · simp only [hi, ite_false] at hr
          rw [← hh i r hr]
          split <;> simp [Nat.testBit_xor, hi]
    | t w => exact diag w 1 hs
    | tdg w => exact diag w 7 hs
    | s w => exact diag w 2 hs
    | sdg w => exact diag w 6 hs
    | z w => exact diag w 4 hs
    | ccz a b c =>
      simp only [step] at hs
      split at hs
      case h_2 => cases hs
      rename_i u v r hu hv hr
      simp only [Option.some.injEq] at hs
      subst hs
      simp only [num, hCount]
      have := ih _ _ hx hl ⟨f1, by
        intro p hp i hi
        have a1 := f1 _ (getElem?_mem' hu) i hi
        have a2 := f1 _ (getElem?_mem' hv) i hi
        have a3 := f1 _ (getElem?_mem' hr) i hi
        simp only [List.mem_cons] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hp <;>
          first
          | exact f2 p hp i hi
          | simp only [Nat.testBit_xor, a1, a2, a3, Bool.xor_self], f3⟩ σ e hσ he hh hK
      rw [← this, ccz_phase, hh a u hu, hh b v hv, hh c r hr, ← mul_assoc,
        mul_comm (omegaPow _) (phase _ _)]

/-! ## Reordering and factoring path sums -/

theorem pathSum_perm {l l' : List Nat} (h : l.Perm l') (f : Env → ZOmega) :
    ∀ e, pathSum l f e = pathSum l' f e := by
  induction h with
  | nil => intro e; rfl
  | cons k _ ih => intro e; simp only [pathSum, ih]
  | swap a b l =>
    intro e
    simp only [pathSum]
    by_cases hab : a = b
    · subst hab; rfl
    · rw [upd_comm e false false hab, upd_comm e false true hab, upd_comm e true false hab,
        upd_comm e true true hab]
      ac_rfl
  | trans _ _ ih1 ih2 => intro e; rw [ih1, ih2]

/-- Congruence on the slice of environments that agree with `e` off the summed variables. -/
theorem pathSum_congr {ks : List Nat} {f f' : Env → ZOmega} :
    ∀ {e : Env}, (∀ e', (∀ i, i ∉ ks → e' i = e i) → f e' = f' e') →
    pathSum ks f e = pathSum ks f' e := by
  induction ks with
  | nil => intro e h; exact h e (fun _ _ => rfl)
  | cons k ks ih =>
    intro e h
    have aux : ∀ b, pathSum ks f (upd e k b) = pathSum ks f' (upd e k b) := by
      intro b
      apply ih
      intro e' he'
      apply h
      intro i hi
      simp only [List.mem_cons, not_or] at hi
      rw [he' i hi.2, upd_ne _ _ hi.1]
    simp only [pathSum, aux]

theorem pathSum_mul (c : ZOmega) (f : Env → ZOmega) (ks : List Nat) :
    ∀ e, pathSum ks (fun e => c * f e) e = c * pathSum ks f e := by
  induction ks with
  | nil => intro e; rfl
  | cons k ks ih => intro e; simp only [pathSum, ih, mul_add]

end CliffordT
