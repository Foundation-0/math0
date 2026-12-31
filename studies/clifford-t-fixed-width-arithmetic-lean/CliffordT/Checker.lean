import CliffordT.CarryBijection

/-!
# Elimination of path variables and soundness of the circuit checker

A certificate splits the fresh variables into pairs `(s, y, F)`.  The phase contains
`4 s (y ⊕ F)`, so summing over `s` gives `2 [y = F]` and summing over `y` keeps one value.
-/

namespace CliffordT
open ZOmega

/-- `(opening selector, closing variable, closing polynomial)`. -/
abbrev Pair := Nat × Nat × List Nat

/-- The phase polynomial `Σ s (y ⊕ F) ⊕ residual` described by a certificate. -/
def pairPoly (res : List Nat) : List Pair → List Nat
  | [] => res
  | (s, y, F) :: ps => (2 ^ s ||| 2 ^ y) :: (F.map (2 ^ s ||| ·) ++ pairPoly res ps)

def pairVars : List Pair → List Nat
  | [] => []
  | (s, y, _) :: ps => y :: s :: pairVars ps

/-- Impose the closing equations in order. -/
def close (K : Nat) : List Pair → Env → Env
  | [], e => e
  | (_, y, F) :: ps, e => close K ps (upd e y (poly K F e))

/-- No mask in the list mentions the variable `v`. -/
def avoids (v : Nat) (ms : List Nat) : Bool := ms.all fun m => !bit m v

def pairsOK (K : Nat) (rows res : List Nat) : List Pair → Bool
  | [] => true
  | (s, y, F) :: ps =>
    let vs := pairVars ps
    Nat.blt s K && Nat.blt y K && !Nat.beq s y &&
    vs.all (fun v => !Nat.beq v s && !Nat.beq v y) &&
    avoids s F && avoids y F && vs.all (fun v => avoids v F) &&
    ps.all (fun q => avoids s q.2.2) && avoids s rows && avoids s res &&
    pairsOK K rows res ps

theorem avoids_spec {v ms} (h : avoids v ms = true) :
    ∀ m ∈ ms, m.testBit v = false := by
  intro m hm
  have := List.all_eq_true.mp h m hm
  rw [bit_eq] at this
  simpa using this

theorem poly_avoid {K v Q e b} (h : avoids v Q = true) :
    poly K Q (upd e v b) = poly K Q e := by
  apply poly_congr
  intro m hm i hi
  apply upd_ne
  intro h'; subst h'; rw [avoids_spec h m hm] at hi; cases hi

theorem ite_iff {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) :
    (if p then (1 : ZOmega) else 0) = if q then 1 else 0 := by
  by_cases hq : q <;> simp [h, hq]

theorem ind_avoid {K v rows e b y} (h : avoids v rows = true) :
    ind K rows (upd e v b) y = ind K rows e y := by
  have : hits K rows (upd e v b) y ↔ hits K rows e y := by
    constructor <;> intro H i r hr <;> have := H i r hr <;>
      rw [dot_upd (avoids_spec h r (List.mem_of_getElem? hr))] at * <;> exact this
  unfold ind
  exact @ite_iff _ _ (_) (_) this

theorem close_upd {K v b} : ∀ {ps : List Pair} {e : Env},
    (∀ u ∈ pairVars ps, u ≠ v) → (∀ q ∈ ps, avoids v q.2.2 = true) →
    close K ps (upd e v b) = upd (close K ps e) v b := by
  intro ps
  induction ps with
  | nil => intro e _ _; rfl
  | cons q ps ih =>
    obtain ⟨s, y, F⟩ := q
    intro e h1 h2
    have hF := h2 _ (List.mem_cons_self ..)
    simp only at hF
    simp only [close]
    rw [poly_avoid hF, upd_comm _ _ _ (fun h => h1 y (by simp [pairVars]) h.symm)]
    exact ih (fun u hu => h1 u (by simp [pairVars, hu])) (fun q hq => h2 q (by simp [hq]))

/-- The two-path identity: summing `(-1)^(s (y ⊕ q))` over `s` and `y` selects `y = q`. -/
theorem two_path (q : Bool) (Z : Bool → ZOmega) :
    (sgn (false && (false ^^ q)) * Z false + sgn (true && (false ^^ q)) * Z false)
      + (sgn (false && (true ^^ q)) * Z true + sgn (true && (true ^^ q)) * Z true)
      = ofInt 2 * Z q := by
  cases q <;> ext <;> simp [sgn] <;> omega

/-- **Elimination of all path variables.** -/
theorem eliminate {K rows res y0} : ∀ {ps : List Pair}, pairsOK K rows res ps = true →
    ∀ e : Env,
    pathSum (pairVars ps) (fun e => sgn (poly K (pairPoly res ps) e) * ind K rows e y0) e
      = ofInt (2 ^ ps.length)
        * (sgn (poly K res (close K ps e)) * ind K rows (close K ps e) y0) := by
  intro ps
  induction ps with
  | nil =>
    intro _ e
    simp only [pairVars, pathSum, pairPoly, close, List.length_nil, Int.pow_zero]
    exact (one_mul _).symm
  | cons q ps ih =>
    obtain ⟨s, y, F⟩ := q
    intro h e
    simp only [pairsOK, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsK, hyK⟩, hsy⟩, hvs⟩, hFs⟩, hFy⟩, hFv⟩, hps⟩, hrs⟩, hres⟩, hok⟩ := h
    have hsK : decide (s < K) = true := by simpa [Nat.blt_eq] using hsK
    have hyK : decide (y < K) = true := by simpa [Nat.blt_eq] using hyK
    have hsy : ¬ s = y := by
      intro h'; subst h'; simp at hsy
    have hv : ∀ v ∈ pairVars ps, v ≠ s ∧ v ≠ y := by
      intro v hv
      have := List.all_eq_true.mp hvs v hv
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
      exact ⟨Nat.ne_of_beq_eq_false this.1, Nat.ne_of_beq_eq_false this.2⟩
    have hps' : ∀ q ∈ ps, avoids s q.2.2 = true := fun q hq => List.all_eq_true.mp hps q hq
    -- value of the inner sum on each branch
    have branch : ∀ b a, pathSum (pairVars ps)
        (fun e => sgn (poly K (pairPoly res ((s, y, F) :: ps)) e) * ind K rows e y0)
          (upd (upd e y b) s a)
        = sgn (a && (b ^^ poly K F e)) * (ofInt (2 ^ ps.length)
          * (sgn (poly K res (close K ps (upd e y b)))
            * ind K rows (close K ps (upd e y b)) y0)) := by
      intro b a
      have hcl : close K ps (upd (upd e y b) s a) = upd (close K ps (upd e y b)) s a :=
        close_upd (fun u hu => (hv u hu).1) hps'
      have hih := ih hok (upd (upd e y b) s a)
      rw [hcl, poly_avoid hres, ind_avoid hrs] at hih
      rw [← hih, ← pathSum_mul]
      apply pathSum_congr
      intro e' he'
      have es : e' s = a := by
        rw [he' s (fun hm => (hv s hm).1 rfl), upd_same]
      have ey : e' y = b := by
        rw [he' y (fun hm => (hv y hm).2 rfl), upd_ne _ _ (fun h' => hsy h'.symm), upd_same]
      have hF : poly K F e' = poly K F e := by
        apply poly_congr
        intro m hm i hi
        have hi1 : i ∉ pairVars ps := by
          intro hmem
          have := avoids_spec (List.all_eq_true.mp hFv i hmem) m hm
          rw [this] at hi; cases hi
        have hi2 : i ≠ s := by
          intro h'; subst h'; rw [avoids_spec hFs m hm] at hi; cases hi
        have hi3 : i ≠ y := by
          intro h'; subst h'; rw [avoids_spec hFy m hm] at hi; cases hi
        rw [he' i hi1, upd_ne _ _ hi2, upd_ne _ _ hi3]
      have hQ : poly K (pairPoly res ((s, y, F) :: ps)) e'
          = ((a && (b ^^ poly K F e)) ^^ poly K (pairPoly res ps) e') := by
        simp only [pairPoly, poly, poly_append, poly_map_or, mon_or, mon_pow, hsK, hyK, es, ey,
          hF, Bool.true_and]
        cases a <;> cases b <;> cases poly K F e <;> cases poly K (pairPoly res ps) e' <;> rfl
      rw [hQ, sgn_xor, mul_assoc]
    simp only [pairVars, pathSum, close, List.length_cons]
    rw [branch, branch, branch, branch]
    have := two_path (poly K F e) fun b => ofInt (2 ^ ps.length)
          * (sgn (poly K res (close K ps (upd e y b)))
            * ind K rows (close K ps (upd e y b)) y0)
    rw [this, Int.pow_succ, Int.mul_comm, ofInt_mul, mul_assoc]

/-! ## Substituting the closing equations -/

/-- Input table: the constant, the input polynomials, then room for `h` fresh variables. -/
def initTable (inA : List (List Nat)) (h : Nat) : List (List Nat) :=
  [0] :: (inA ++ List.replicate h [])

def closeTable (K : Nat) : List Pair → List (List Nat) → Option (List (List Nat))
  | [], A => some A
  | (_, y, F) :: ps, A =>
    match substPoly A F with
    | none => none
    | some p =>
      if Nat.blt y A.length && F.all (fun m => Nat.blt m (2 ^ K)) then
        closeTable K ps (A.set y p)
      else none

theorem all_blt {ms : List Nat} {b} (h : ms.all (fun m => Nat.blt m b) = true) :
    ∀ m ∈ ms, m < b := by
  intro m hm
  have := List.all_eq_true.mp h m hm
  simpa [Nat.blt_eq] using this

theorem closeTable_sound {K N X} : ∀ {ps : List Pair} {A A' : List (List Nat)} {e : Env},
    closeTable K ps A = some A' → Rep N A X e → Rep N A' X (close K ps e) := by
  intro ps
  induction ps with
  | nil => intro A A' e h hr; cases h; exact hr
  | cons q ps ih =>
    obtain ⟨s, y, F⟩ := q
    intro A A' e h hr
    simp only [closeTable] at h
    split at h
    case h_1 => cases h
    rename_i p hp
    split at h
    case isFalse => cases h
    rename_i hc
    rw [Bool.and_eq_true] at hc
    have hy : y < A.length := by simpa [Nat.blt_eq] using hc.1
    have hv := substPoly_sound hr hp (all_blt hc.2)
    refine ih h ?_
    intro i
    by_cases hi : i = y
    · subst hi
      rw [upd_same, hv]
      simp [List.getD_eq_getElem?_getD, hy]
    · have hi' : ¬ y = i := fun h' => hi h'.symm
      rw [upd_ne _ _ hi, hr i]
      simp [List.getD_eq_getElem?_getD, hi']

/-- Output polynomials of all wires. -/
def outRows (K : Nat) (A : List (List Nat)) : List Nat → Option (List (List Nat))
  | [] => some []
  | r :: rs =>
    if Nat.blt r (2 ^ K) then
      match substRow A r, outRows K A rs with
      | some p, some ps => some (p :: ps)
      | _, _ => none
    else none

/-- The output state `y` has wire values `out` at coordinates `X`. -/
def outHits (N : Nat) (out : List (List Nat)) (X : Env) (y : Nat) : Prop :=
  ∀ i p, out[i]? = some p → y.testBit i = poly N p X

theorem outRows_sound {K N X e A} (hr : Rep N A X e) :
    ∀ {rows out}, outRows K A rows = some out →
    ∀ i : Nat, (rows[i]?).map (dot K · e) = (out[i]?).map (poly N · X) := by
  intro rows
  induction rows with
  | nil => intro out h i; cases h; simp
  | cons r rs ih =>
    intro out h i
    simp only [outRows] at h
    split at h
    case isFalse => cases h
    rename_i hlt
    split at h
    case h_2 => cases h
    rename_i p ps hp hps
    cases h
    cases i with
    | zero =>
      have := substRow_sound hp hr (K := K) (by simpa [Nat.blt_eq] using hlt)
      simp [this]
    | succ i => simpa using ih hps i

theorem hits_iff_outHits {K N X e y A rows out} (hr : Rep N A X e)
    (h : outRows K A rows = some out) : hits K rows e y ↔ outHits N out X y := by
  have key := outRows_sound hr h
  constructor
  · intro H i p hp
    have k := key i
    rw [hp] at k
    cases hri : rows[i]? with
    | none => rw [hri] at k; cases k
    | some r =>
      rw [hri] at k
      simp only [Option.map_some, Option.some.injEq] at k
      rw [H i r hri, k]
  · intro H i r hri
    have k := key i
    rw [hri] at k
    cases hp : out[i]? with
    | none => rw [hp] at k; cases k
    | some p =>
      rw [hp] at k
      simp only [Option.map_some, Option.some.injEq] at k
      rw [H i p hp, k]

/-! ## Soundness for one circuit -/

/-- Wire `i` starts as path variable `i + 1`. -/
def initState (n : Nat) : PState := ⟨(List.range n).map (fun i => 2 ^ (i + 1)), n + 1, []⟩

open Classical in
noncomputable def outInd (n : Nat) (out : List (List Nat)) (X : Env) (y : Nat) : ZOmega :=
  if outHits n out X y then 1 else 0

/-- Input `x` has coordinate vector `X`. -/
def HasCoords (n : Nat) (inA : List (List Nat)) (x : Nat) (X : Env) : Prop :=
  ∀ i, i < n → x.testBit i = poly n (inA.getD i []) X

/-- The gate list maps the state with coordinates `X` to the single basis state with wire
values `out`, with amplitude exactly one after division by `√2^(hCount)`. -/
def Realizes (n : Nat) (gs : List Gate) (inA out : List (List Nat)) : Prop :=
  ∃ p, hCount gs = 2 * p ∧ ∀ x y X, x < 2 ^ n → y < 2 ^ n → HasCoords n inA x X →
    num gs x y = ofInt (2 ^ p) * outInd n out X y

theorem pairVars_length (ps : List Pair) : (pairVars ps).length = 2 * ps.length := by
  induction ps with
  | nil => rfl
  | cons q ps ih => obtain ⟨s, y, F⟩ := q; simp [pairVars, ih]; omega

/-- **Soundness of the circuit checker.**  Every hypothesis is a closed Boolean or data
equation; together they determine the full amplitude table of `gs`. -/
theorem circuit_sound {n K : Nat} {gs : List Gate} {st : PState} {ps : List Pair}
    {res : List Nat} {inA out A : List (List Nat)}
    (hK : Nat.blt n K = true)
    (hexec : exec K gs (initState n) = some st)
    (hbase : check8Base st.phases (pairPoly res ps) = true)
    (hder : ∀ k, 1 ≤ k → k < K → check8Var st.phases (pairPoly res ps) k = true)
    (hperm : (List.range' (n + 1) (hCount gs)).isPerm (pairVars ps) = true)
    (hpairs : pairsOK K st.rows res ps = true)
    (hlen : inA.length = n)
    (hclose : closeTable K ps (initTable inA (hCount gs)) = some A)
    (hout : outRows K A st.rows = some out)
    (hresK : res.all (fun m => Nat.blt m (2 ^ K)) = true)
    (hres : substPoly A res = some []) :
    Realizes n gs inA out := by
  have hK : n < K := by simpa [Nat.blt_eq] using hK
  have hperm := List.isPerm_iff.mp hperm
  have hcount : hCount gs = 2 * ps.length := by
    have := hperm.length_eq
    rw [List.length_range', pairVars_length] at this
    exact this
  refine ⟨ps.length, hcount, ?_⟩
  intro x y X hx hy hX
  let e : Env := fun i => match i with
    | 0 => true
    | i + 1 => x.testBit i
  have he0 : e 0 = true := rfl
  have hxhi : ∀ i, n ≤ i → x.testBit i = false := fun i hi =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hi))
  have hinit : hits K (initState n).rows e x := by
    intro i r hr
    simp only [initState, List.getElem?_map] at hr
    cases hri : (List.range n)[i]? with
    | none => rw [hri] at hr; cases hr
    | some j =>
      rw [hri] at hr
      have hj : i < n ∧ i = j := by simpa [List.getElem?_range, List.getElem?_eq_some_iff] using hri
      simp only [Option.map_some, Option.some.injEq] at hr
      subst hr
      obtain ⟨h1, h2⟩ := hj
      subst h2
      have : decide (i + 1 < K) = true := decide_eq_true (by omega)
      rw [dot_pow, this]; rfl
  have hfresh : Fresh (initState n) := by
    refine ⟨?_, ?_, Nat.succ_pos _⟩
    · intro r hr i hi
      simp only [initState, List.mem_map, List.mem_range] at hr hi
      obtain ⟨j, hj, rfl⟩ := hr
      exact testBit_pow_fresh (by omega)
    · intro p hp; simp [initState] at hp
  have hexp := path_expand hy gs _ _ hexec (by simp [initState]) hfresh x e hx he0 hinit
    (by omega)
  have hp0 : omegaPow (phaseSum K (initState n).phases e) = 1 := rfl
  rw [hp0, one_mul] at hexp
  have hterm : pathSum (List.range' (n + 1) (hCount gs)) (term K st y) e
      = pathSum (List.range' (n + 1) (hCount gs))
          (fun e => sgn (poly K (pairPoly res ps) e) * ind K st.rows e y) e := by
    apply pathSum_congr
    intro e' he'
    have h0 : e' 0 = true := by
      rw [he' 0 (fun h => by have := List.mem_range'_1.mp h; omega)]
    have h8 := check8_sound (e := e') (by omega : 0 < K) h0 hbase hder
    unfold term
    rw [← omegaPow_mod, h8]
    cases poly K (pairPoly res ps) e' <;> rfl
  have hnext : (initState n).next = n + 1 := rfl
  rw [hnext, hterm, pathSum_perm hperm, eliminate hpairs] at hexp
  -- the table represents the initial environment
  have hrep : Rep n (initTable inA (hCount gs)) X e := by
    intro i
    cases i with
    | zero => simp [initTable, poly, mon_zero, he0]
    | succ i =>
      show x.testBit i = _
      simp only [initTable, List.getD_cons_succ]
      by_cases hi : i < n
      · rw [hX i hi]
        simp [List.getD_eq_getElem?_getD, List.getElem?_append, hlen, hi]
      · rw [hxhi i (by omega)]
        have : (inA ++ List.replicate (hCount gs) []).getD i [] = [] := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append, hlen, hi, ite_false,
            List.getElem?_replicate]
          split <;> rfl
        rw [this]; rfl
  have hrep' := closeTable_sound hclose hrep
  have hzero : poly K res (close K ps e) = false :=
    substPoly_sound hrep' hres (all_blt hresK)
  have hind : ind K st.rows (close K ps e) y = outInd n out X y := by
    unfold ind outInd
    exact @ite_iff _ _ (_) (_) (hits_iff_outHits hrep' hout)
  rw [hexp, hzero, hind]
  congr 1
  exact one_mul _

/-- The whole checker as one Boolean function. -/
def certify (n K : Nat) (gs : List Gate) (ps : List Pair) (res : List Nat)
    (inA out : List (List Nat)) : Bool :=
  match exec K gs (initState n) with
  | none => false
  | some st =>
    Nat.blt n K && check8Base st.phases (pairPoly res ps) &&
    allVars K (check8Var st.phases (pairPoly res ps)) &&
    (List.range' (n + 1) (hCount gs)).isPerm (pairVars ps) &&
    pairsOK K st.rows res ps && Nat.beq inA.length n &&
    res.all (fun m => Nat.blt m (2 ^ K)) &&
    match closeTable K ps (initTable inA (hCount gs)) with
    | none => false
    | some A => decide (outRows K A st.rows = some out) && decide (substPoly A res = some [])

/-- **General soundness.**  Acceptance determines every amplitude of `gs`. -/
theorem certify_sound {n K gs ps res inA out}
    (h : certify n K gs ps res inA out = true) : Realizes n gs inA out := by
  unfold certify at h
  split at h
  case h_1 => cases h
  rename_i st hexec
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  split at h8
  case h_1 => cases h8
  rename_i A hA
  rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff] at h8
  exact circuit_sound h1 hexec h2 (allVars_sound h3) h4 h5 (Nat.eq_of_beq_eq_true h6) hA
    h8.1 h7 h8.2

/-! ## Composing segments -/

theorem step_frame {K g r k P r' k' Q} (P0)
    (h : step K ⟨r, k, P⟩ g = some ⟨r', k', Q⟩) :
    step K ⟨r, k, P ++ P0⟩ g = some ⟨r', k', Q ++ P0⟩ := by
  have rot : ∀ w j, step.rot ⟨r, k, P⟩ w j = some ⟨r', k', Q⟩ →
      step.rot ⟨r, k, P ++ P0⟩ w j = some ⟨r', k', Q ++ P0⟩ := by
    intro w j h
    simp only [step.rot] at h ⊢
    cases hu : r[w]? with
    | none => rw [hu] at h; cases h
    | some u => rw [hu] at h; cases h; rfl
  cases g with
  | h w =>
    simp only [step] at h ⊢
    cases hu : r[w]? with
    | none => rw [hu] at h; cases h
    | some u =>
      rw [hu] at h
      cases hk : Nat.blt k K with
      | false => simp [hk] at h
      | true =>
        simp only [hk, ite_true, Option.some.injEq, PState.mk.injEq] at h ⊢
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨rfl, rfl, rfl⟩
  | x w =>
    simp only [step] at h ⊢
    cases hu : r[w]? with
    | none => rw [hu] at h; cases h
    | some u => rw [hu] at h; cases h; rfl
  | cx c q =>
    simp only [step] at h ⊢
    cases hu : r[c]? with
    | none => rw [hu] at h; cases h
    | some u =>
      cases hv : r[q]? with
      | none => rw [hu, hv] at h; cases h
      | some v => rw [hu, hv] at h; cases h; rfl
  | ccz a b c =>
    simp only [step] at h ⊢
    cases hu : r[a]? with
    | none => rw [hu] at h; cases h
    | some u =>
      cases hv : r[b]? with
      | none => rw [hu, hv] at h; cases h
      | some v =>
        cases ht : r[c]? with
        | none => rw [hu, hv, ht] at h; cases h
        | some t => rw [hu, hv, ht] at h; cases h; rfl
  | t w => exact rot w 1 h
  | tdg w => exact rot w 7 h
  | s w => exact rot w 2 h
  | sdg w => exact rot w 6 h
  | z w => exact rot w 4 h

theorem exec_frame {K} (P0) : ∀ {gs r k P r' k' Q},
    exec K gs ⟨r, k, P⟩ = some ⟨r', k', Q⟩ →
    exec K gs ⟨r, k, P ++ P0⟩ = some ⟨r', k', Q ++ P0⟩ := by
  intro gs
  induction gs with
  | nil =>
    intro r k P r' k' Q h
    simp only [exec, Option.some.injEq, PState.mk.injEq] at h ⊢
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨rfl, rfl, rfl⟩
  | cons g gs ih =>
    intro r k P r' k' Q h
    simp only [exec] at h ⊢
    split at h
    case h_2 => cases h
    rename_i s1 hs
    obtain ⟨r1, k1, P1⟩ := s1
    rw [step_frame P0 hs]
    exact ih h

/-- Consecutive gate slices, each executed from an empty phase list, compose. -/
theorem exec_seq {K gs hs r k r1 k1 P r2 k2 Q}
    (h1 : exec K gs ⟨r, k, []⟩ = some ⟨r1, k1, P⟩)
    (h2 : exec K hs ⟨r1, k1, []⟩ = some ⟨r2, k2, Q⟩) :
    exec K (gs ++ hs) ⟨r, k, []⟩ = some ⟨r2, k2, Q ++ P⟩ := by
  rw [exec_append h1]
  exact exec_frame P h2

/-- `f` holds on `a ≤ k < b`. -/
def rangeCheck (f : Nat → Bool) (a b : Nat) : Bool := (List.range' a (b - a)).all f

theorem rangeCheck_spec {f a b} (h : rangeCheck f a b = true) :
    ∀ k, a ≤ k → k < b → f k = true := by
  intro k h1 h2
  exact List.all_eq_true.mp h k (by rw [List.mem_range'_1]; omega)

theorem forall_join {f : Nat → Bool} {a b c : Nat}
    (h1 : ∀ k, a ≤ k → k < b → f k = true) (h2 : ∀ k, b ≤ k → k < c → f k = true) :
    ∀ k, a ≤ k → k < c → f k = true := by
  intro k h3 h4
  rcases Nat.lt_or_ge k b with h | h
  · exact h1 k h3 h
  · exact h2 k h h4

/-! ## Equality of two circuits -/

theorem ofInt_two_pow_add (a b : Nat) :
    ofInt (2 ^ (a + b)) = ofInt (2 ^ a) * ofInt (2 ^ b) := by
  rw [Int.pow_add, ofInt_mul]

/-- **Soundness.**  Two circuits that realize the same map have equal amplitudes. -/
theorem amp_eq_of_realizes {n : Nat} {ops ref : List Gate} {Gs out : List (List Nat)}
    (hG : Gs.length = n) (ht : triangular 0 Gs = true)
    (h1 : Realizes n ops (coords 0 Gs) out) (h2 : Realizes n ref (coords 0 Gs) out) :
    ∀ x y : Nat, x < 2 ^ n → y < 2 ^ n → amp n ops x y = amp n ref x y := by
  intro x y hx hy
  obtain ⟨p, hp, h1⟩ := h1
  obtain ⟨q, hq, h2⟩ := h2
  obtain ⟨X, _, hX⟩ := coords_surjective (N := n) (fun i => x.testBit i) Gs 0
    (fun _ => false) ht (by omega)
  have hc : HasCoords n (coords 0 Gs) x X := by
    intro i hi
    have := hX i (by omega)
    rw [Nat.zero_add] at this
    exact this.symm
  unfold amp
  apply divSqrt2Pow_eq
  rw [h1 x y X hx hy hc, h2 x y X hx hy hc, hp, hq, sqrt2_pow_even, sqrt2_pow_even,
    show 2 * p = p + p by omega, show 2 * q = q + q by omega, ofInt_two_pow_add,
    ofInt_two_pow_add]
  ac_rfl

theorem setBit_setBit (x w a b) : setBit (setBit x w a) w b = setBit x w b := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_setBit]
  split <;> rfl

theorem setBit_self (x w) : setBit x w (x.testBit w) = x := by simp [setBit]

/-- `H² = 1`, with the denominator cleared. -/
theorem num_hh (w : Nat) (gs : List Gate) (x y : Nat) :
    num (.h w :: .h w :: gs) x y = ofInt 2 * num gs x y := by
  have hs := setBit_self x w
  simp only [num, setBit_setBit, testBit_setBit, ite_true]
  cases hb : x.testBit w <;> rw [hb] at hs <;> rw [hs] <;> ext <;>
    simp [sgn] <;> omega

/-- **Soundness after right composition with `H` on wire `w`.**  If `suf` and `h w :: ref`
realize the same map then `h w :: suf` and `ref` have equal amplitudes. -/
theorem amp_eq_of_realizes_conj {n w : Nat} {suf ref : List Gate} {Gs out : List (List Nat)}
    (hw : Nat.blt w n = true) (hG : Gs.length = n) (ht : triangular 0 Gs = true)
    (h1 : Realizes n suf (coords 0 Gs) out)
    (h2 : Realizes n (.h w :: ref) (coords 0 Gs) out) :
    ∀ x y : Nat, x < 2 ^ n → y < 2 ^ n →
      amp n (.h w :: suf) x y = amp n ref x y := by
  intro x y hx hy
  have hw : w < n := by simpa [Nat.blt_eq] using hw
  obtain ⟨p, hp, h1⟩ := h1
  obtain ⟨q', hq, h2⟩ := h2
  simp only [hCount] at hq
  obtain ⟨q, rfl⟩ : ∃ q, q' = q + 1 := ⟨q' - 1, by omega⟩
  have hq : hCount ref = q + q + 1 := by omega
  have hcoord : ∀ b, ∃ X, HasCoords n (coords 0 Gs) (setBit x w b) X := by
    intro b
    obtain ⟨X, _, hX⟩ := coords_surjective (N := n) (fun i => (setBit x w b).testBit i) Gs 0
      (fun _ => false) ht (by omega)
    refine ⟨X, fun i hi => ?_⟩
    have := hX i (by omega)
    rw [Nat.zero_add] at this
    exact this.symm
  obtain ⟨X0, hX0⟩ := hcoord false
  obtain ⟨X1, hX1⟩ := hcoord true
  have b0 := setBit_lt (b := false) hx hw
  have b1 := setBit_lt (b := true) hx hw
  have hsuf : num (.h w :: suf) x y = ofInt (2 ^ p)
      * (outInd n out X0 y + sgn (x.testBit w) * outInd n out X1 y) := by
    simp only [num]
    rw [h1 _ y X0 b0 hy hX0, h1 _ y X1 b1 hy hX1, mul_add]
    congr 1
    ac_rfl
  have href : ofInt 2 * num ref x y = ofInt (2 ^ (q + 1))
      * (outInd n out X0 y + sgn (x.testBit w) * outInd n out X1 y) := by
    rw [← num_hh w ref x y]
    show num (.h w :: ref) (setBit x w false) y
      + sgn (x.testBit w) * num (.h w :: ref) (setBit x w true) y = _
    rw [h2 _ y X0 b0 hy hX0, h2 _ y X1 b1 hy hX1, mul_add]
    congr 1
    ac_rfl
  generalize outInd n out X0 y + sgn (x.testBit w) * outInd n out X1 y = J at hsuf href
  unfold amp
  apply divSqrt2Pow_eq
  have hhs : hCount (.h w :: suf) = p + p + 1 := by simp only [hCount]; omega
  have hs : ∀ k, sqrt2 ^ (k + k + 1) = ofInt (2 ^ k) * sqrt2 := by
    intro k
    rw [pow_succ, show k + k = 2 * k by omega, sqrt2_pow_even]
  have h21 : ofInt (2 ^ 1) = ofInt 2 := rfl
  rw [hhs, hq, hs, hs, hsuf]
  simp only [ofInt_two_pow_add, h21] at href ⊢
  calc ofInt (2 ^ q) * ofInt (2 ^ q) * ofInt 2
          * (ofInt (2 ^ p) * J * (ofInt (2 ^ p) * sqrt2))
      = ofInt (2 ^ p) * ofInt (2 ^ p) * ofInt (2 ^ q) * sqrt2
          * (ofInt (2 ^ q) * ofInt 2 * J) := by ac_rfl
    _ = ofInt (2 ^ p) * ofInt (2 ^ p) * ofInt (2 ^ q) * sqrt2
          * (ofInt 2 * num ref x y) := by rw [href]
    _ = _ := by ac_rfl

end CliffordT
