import OAI.Detection

namespace OAI.BalancedTransport.Jet
noncomputable section

abbrev A := Fin 10 × ℕ
abbrev P := List (List A)
abbrev D := Option (Fin 3)
abbrev Z := ℝ × Space

def G (n : ℕ) (s : ℝ) := s⁻¹ ^ n * expNegInvGlue s

theorem G_deriv (n : ℕ) (s : ℝ) :
    HasDerivAt (G n) (G (n+2) s + -(n:ℝ) * G (n+1) s) s := by
  open Polynomial in
    have h := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (X ^ n) s
    simp [derivative_X_pow, -inv_pow] at h
    unfold G
    convert! h using 1
    cases n with
    | zero => simp
    | succ n => simp only [Nat.add_sub_cancel, Nat.cast_succ, pow_succ]; ring

@[simp] lemma G_zero (s : ℝ) : G 0 s = expNegInvGlue s := by simp [G]

def denom (t : ℝ) := expNegInvGlue t + expNegInvGlue (1-t)
def atom (h : ℝ) (z : Z) (a : A) : ℝ :=
  ![-(a.2:ℝ), z.2 0 - 2, z.2 1, z.2 2, G a.2 z.1, G a.2 (1-z.1),
    G a.2 (5-q z.2), (denom z.1)⁻¹, Real.exp 1, Real.pi/2+h] a.1

def mono (v : A → ℝ) (l : List A) : ℝ := (l.map v).prod
def eval (v : A → ℝ) (p : P) : ℝ := (p.map (mono v)).sum

def times (p r : P) : P := p.flatMap fun l => r.map fun k => l ++ k

@[simp] lemma mono_append (v : A → ℝ) (l k : List A) :
    mono v (l ++ k) = mono v l * mono v k := by simp [mono]
@[simp] lemma eval_append (v : A → ℝ) (p r : P) :
    eval v (p ++ r) = eval v p + eval v r := by simp [eval]

@[simp] lemma eval_times (v : A → ℝ) (p r : P) :
    eval v (times p r) = eval v p * eval v r := by
  have h (l : List A) : eval v (r.map fun k => l ++ k) = mono v l * eval v r := by
    induction r with
    | nil => simp [eval]
    | cons k r ih =>
      simp only [eval, List.map_cons, List.sum_cons] at *
      rw [mono_append, ih, mul_add]
  induction p with
  | nil => simp [times, eval]
  | cons l p ih =>
    rw [times, List.flatMap_cons, eval_append, h, ← times, ih]
    simp [eval, add_mul]

def dt (d : D) : ℝ := if d = none then 1 else 0
def dx (d : D) (i : Fin 3) : ℝ := if d = some i then 1 else 0

def unitD (d e : D) : P := if d = e then [[]] else []
def radialD (d : D) : P := match d with
  | none => []
  | some i => [[(0,2), (![1,2,3] i,0)]]

def baseD (i : Fin 10) (n : ℕ) : P := [[(i,n+2)],[(0,n),(i,n+1)]]
def invD : P := [[(0,1),(7,0),(7,0),(4,2)],[(7,0),(7,0),(5,2)]]
def da (d : D) (a : A) : P :=
  ![[], unitD d (some 0), unitD d (some 1), unitD d (some 2),
    times (baseD 4 a.2) (unitD d none),
    times (baseD 5 a.2) (times [[(0,1)]] (unitD d none)),
    times (baseD 6 a.2) (radialD d), times invD (unitD d none), [], []] a.1

lemma eval_unit (v : A → ℝ) (d e : D) :
    eval v (unitD d e) = if d = e then 1 else 0 := by
  by_cases he : d = e <;> simp [he,unitD,eval,mono]

lemma radial_deriv (h : ℝ) (d : D) (z : ℝ → Z) (s : ℝ)
    (hx : ∀ i, HasDerivAt (fun u => (z u).2 i) (dx d i) s) :
    HasDerivAt (fun u => 5-q (z u).2) (eval (atom h (z s)) (radialD d)) s := by
  have hd := (((((hx 0).sub_const 2).pow 2).add ((hx 1).pow 2)).add ((hx 2).pow 2)).const_sub 5
  convert! hd using 1
  cases d with
  | none => simp [eval, radialD, dx]
  | some i =>
    fin_cases i <;> norm_num [eval, mono, atom, radialD, dx]

lemma inv_deriv (t : ℝ) : HasDerivAt (fun u => (denom u)⁻¹)
    (-1 * (denom t)⁻¹ * (denom t)⁻¹ * G 2 t + (denom t)⁻¹ * (denom t)⁻¹ * G 2 (1-t)) t := by
  have a (x : ℝ) : HasDerivAt expNegInvGlue (G 2 x) x := by
    simpa [show G 0 = expNegInvGlue from funext G_zero] using G_deriv 0 x
  have b := (a t).add ((a (1-t)).comp t ((hasDerivAt_id' t).const_sub 1))
  convert! b.inv (Real.smoothTransition.pos_denom t).ne' using 1
  simp [denom, div_eq_mul_inv, ← inv_pow]
  ring

set_option maxHeartbeats 1500000 in
lemma atom_deriv (h : ℝ) (d : D) (z : ℝ → Z) (s : ℝ)
    (ht : HasDerivAt (fun u => (z u).1) (dt d) s)
    (hx : ∀ i, HasDerivAt (fun u => (z u).2 i) (dx d i) s) (a : A) :
    HasDerivAt (fun u => atom h (z u) a) (eval (atom h (z s)) (da d a)) s := by
  obtain ⟨i,n⟩ := a
  fin_cases i
  · exact hasDerivAt_const s _
  · change HasDerivAt _ (eval _ (unitD d (some 0))) _
    rw [eval_unit]
    exact (hx 0).sub_const 2
  · change HasDerivAt _ (eval _ (unitD d (some 1))) _
    rw [eval_unit]
    exact hx 1
  · change HasDerivAt _ (eval _ (unitD d (some 2))) _
    rw [eval_unit]
    exact hx 2
  · change HasDerivAt _ (eval _ (times (baseD 4 n) (unitD d none))) _
    rw [eval_times, eval_unit]
    convert! (G_deriv n _).comp s ht using 1
    simp [baseD, eval, mono, atom, dt]
  · change HasDerivAt _ (eval _ (times (baseD 5 n) (times [[(0,1)]] (unitD d none)))) _
    rw [eval_times, eval_times, eval_unit]
    convert! (G_deriv n _).comp s (ht.const_sub 1) using 1
    simp [baseD, eval, mono, atom, dt]
    split <;> ring
  · change HasDerivAt _ (eval _ (times (baseD 6 n) (radialD d))) _
    rw [eval_times]
    convert! (G_deriv n _).comp s (radial_deriv h d z s hx) using 1
    simp [baseD, eval, mono, atom]
  · change HasDerivAt _ (eval _ (times invD (unitD d none))) _
    rw [eval_times, eval_unit]
    convert! (inv_deriv _).comp s ht using 1
    simp [invD, eval, mono, atom, dt]
    ring
  · exact hasDerivAt_const s _
  · exact hasDerivAt_const s _

def dm (d : D) (l : List A) : P :=
  l.recOn [] fun a k ih => times (da d a) [k] ++ times [[a]] ih
def diff (d : D) (p : P) := p.flatMap (dm d)
def many (p : P) (a : MultiIndex) := a.foldr diff p

lemma eval_deriv (h : ℝ) (d : D) (z : ℝ → Z) (s : ℝ)
    (ht : HasDerivAt (fun u => (z u).1) (dt d) s)
    (hx : ∀ i, HasDerivAt (fun u => (z u).2 i) (dx d i) s) (p : P) :
    HasDerivAt (fun u => eval (atom h (z u)) p) (eval (atom h (z s)) (diff d p)) s := by
  have hm (l : List A) : HasDerivAt (fun u => mono (atom h (z u)) l)
      (eval (atom h (z s)) (dm d l)) s := by
    induction l with
    | nil => exact hasDerivAt_const s 1
    | cons a l ih =>
      change HasDerivAt _ (eval _ (times (da d a) [l] ++ times [[a]] (dm d l))) _
      rw [eval_append, eval_times, eval_times]
      simpa [eval,mono] using! (atom_deriv h d z s ht hx a).mul ih
  induction p with
  | nil => exact hasDerivAt_const s 0
  | cons l p ih =>
    rw [diff,List.flatMap_cons,eval_append]
    simpa [eval, diff] using! (hm l).add ih

theorem prTimes : Primrec₂ times := by
  exact Primrec₂.mk <| Primrec.list_flatMap Primrec.fst <| Primrec₂.mk <|
    Primrec.list_map (Primrec.snd.comp Primrec.fst) <| Primrec₂.mk <|
      Primrec.list_append.comp (Primrec.snd.comp Primrec.fst) Primrec.snd

theorem prBase (i : Fin 10) : Primrec (baseD i) := by
  have hs := Primrec.succ
  have p := (Primrec.const i).pair (hs.comp hs)
  have q := (Primrec.const (0 : Fin 10)).pair (Primrec.id (α := ℕ))
  have r := (Primrec.const i).pair hs
  exact Primrec.list_cons.comp (Primrec.list_cons.comp p (.const []))
    (Primrec.list_cons.comp (Primrec.list_cons.comp q (Primrec.list_cons.comp r (.const [])))
      (.const []))

theorem prDa : Primrec₂ da := by
  have hc : Primrec₂ (fun i : Fin 10 => fun p : D × ℕ => da p.1 (i,p.2)) := by
    apply Primrec.fin_curry₁.mpr
    intro i
    fin_cases i
    · exact Primrec.const []
    · exact (Primrec.dom_finite (fun d => unitD d (some 0))).comp Primrec.fst
    · exact (Primrec.dom_finite (fun d => unitD d (some 1))).comp Primrec.fst
    · exact (Primrec.dom_finite (fun d => unitD d (some 2))).comp Primrec.fst
    · exact prTimes.comp ((prBase 4).comp Primrec.snd)
        ((Primrec.dom_finite (fun d => unitD d none)).comp Primrec.fst)
    · exact prTimes.comp ((prBase 5).comp Primrec.snd)
        ((Primrec.dom_finite (fun d => times [[(0,1)]] (unitD d none))).comp Primrec.fst)
    · exact prTimes.comp ((prBase 6).comp Primrec.snd)
        ((Primrec.dom_finite radialD).comp Primrec.fst)
    · exact (Primrec.dom_finite (fun d => times invD (unitD d none))).comp Primrec.fst
    · exact Primrec.const []
    · exact Primrec.const []
  exact Primrec₂.mk <| hc.comp (Primrec.fst.comp Primrec.snd)
    (Primrec.fst.pair (Primrec.snd.comp Primrec.snd))

theorem prDm : Primrec₂ dm := by
  apply Primrec₂.mk
  unfold dm
  refine Primrec.list_rec (h := fun p : D × List A => fun r : A × List A × P =>
    times (da p.1 r.1) [r.2.1] ++ times [[r.1]] r.2.2) Primrec.snd (.const ([] : P)) (Primrec₂.mk ?_)
  have a := Primrec.fst.comp (Primrec.snd (α := D × List A) (β := A × List A × P))
  have k := Primrec.snd.comp (Primrec.snd (α := D × List A) (β := A × List A × P))
  exact Primrec.list_append.comp
    (prTimes.comp (prDa.comp (Primrec.fst.comp Primrec.fst) a)
      (Primrec.list_cons.comp (Primrec.fst.comp k) (.const [])))
    (prTimes.comp (Primrec.list_cons.comp (Primrec.list_cons.comp a (.const [])) (.const []))
      (Primrec.snd.comp k))

theorem prDiff : Primrec₂ diff := by
  exact Primrec₂.mk <| Primrec.list_flatMap Primrec.snd <| Primrec₂.mk <|
    prDm.comp (Primrec.fst.comp Primrec.fst) Primrec.snd

theorem prMany (p : P) : Primrec (many p) :=
  Primrec.list_foldr (h := fun _ : MultiIndex => fun r : D × P => diff r.1 r.2) Primrec.id (.const p) (Primrec₂.mk <| prDiff.comp
    (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))

end
end OAI.BalancedTransport.Jet
