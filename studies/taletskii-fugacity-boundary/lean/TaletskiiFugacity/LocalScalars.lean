import TaletskiiFugacity.Packed

/-!
# The local scalar inequalities

`LocalScalars lam t` collects every scalar inequality used by the induction. One
Boolean checker `checkAll` covers all three regimes: the weight is presented as
`lam = L(t) / Q(t)` with integer polynomials `L` and `Q`, and each inequality is
cleared to a polynomial in `t` and certified by `mobiusClear`.
-/

namespace Taletskii

universe u

section Defs

variable {K : Type u} [OrderedField K]

/-- `esum lam n f` is the sum of `lam ^ |S| * f |S|` over the subsets `S` of an `n`-set. -/
def esum (lam : K) : Nat → (Nat → K) → K
  | 0, f => f 0
  | n + 1, f => esum lam n f + lam * esum lam n (fun k => f (k + 1))

/-- Indicator of `k ≤ c`. -/
def ind (c k : Nat) : K := if k ≤ c then 1 else 0

/-- `Yv t c e = (t ^ c - 1) * t ^ e`; in the notes this is `lam * y`. -/
def Yv (t : K) (c e : Nat) : K := (t ^ c - 1) * t ^ e

/-- Net weight of a chosen set with `a` light and `k` heavy neighbours. -/
def mu (lam Y kap : K) (c a k : Nat) : K :=
  if a + k ≤ c then lam - (if k = 0 then Y else if k = 1 then Y * kap else 0) else 0

/-- The refined neighbourhood inequality (3), with a sign choice `M`. -/
def Refined (lam t : K) (c d h : Nat) : Prop :=
  ∃ (kap : K) (M : Nat → K), 0 ≤ kap ∧ ((c = 2 ∧ kap * (1 + lam) ^ (d - 1) ≤ 1) ∨ kap = 0) ∧
    Yv t c (d + h) * kap ≤ lam ∧
    M 0 = esum lam h (mu lam (Yv t c (d + h)) kap c 0) ∧
    (∀ a, 0 ≤ M (a + 1) ∧ esum lam h (mu lam (Yv t c (d + h)) kap c (a + 1)) ≤ M (a + 1)) ∧
    esum lam (d - h) M ≤ lam * t ^ (c + d + h)

/-- One row `(c, d, h)`: deletion bound, repaired inequality (2'), or refined inequality (3). -/
def RowOK (lam t : K) (c d h : Nat) : Prop :=
  1 + lam ≤ t ^ c ∨
  (1 + lam - t ^ c) * esum lam d (ind c) ≤ lam * t ^ (c + d + h) ∨
  Refined lam t c d h

/-- Slack left after charging the pivot and all but one neighbour, for unit caps. -/
def exitSlack (lam t : K) (d : Nat) : K :=
  lam * t ^ (d + 1) - (lam - Yv t 1 d) * (1 + ofNat (d - 1) * lam)

/-- The complete bundle of local scalar inequalities. -/
structure LocalScalars (lam t : K) : Prop where
  lam_pos : 0 < lam
  one_le : 1 ≤ t
  big : 1 + lam ≤ t ^ 4
  row : ∀ c d h, 1 ≤ c → c ≤ 3 → h ≤ d → d ≤ c + 3 → (c = 1 → d = 4 ∧ h = 0) → RowOK lam t c d h
  clique : ∀ n, 1 ≤ n → n ≤ 4 → esum lam n (ind 2) ≤ t ^ n * esum lam n (ind 1)
  noexit : ∀ d, d = 2 ∨ d = 3 →
    lam * (1 + ofNat d * lam) - Yv t 1 d * (1 + ofNat d * lam + lam * lam) ≤ lam * t ^ (d + 1)
  exit_nonneg : ∀ d, d = 2 ∨ d = 3 → 0 ≤ exitSlack lam t d
  exit_ratio : ∀ d, d = 2 ∨ d = 3 → ∀ kap : K, kap * (1 + lam) ^ (d - 1) = 1 →
    lam * (lam - t * Yv t 1 d) ≤ exitSlack lam t d * t * (1 + lam * kap)

end Defs

/-! ### The checker -/

/-- A closed rational interval `[aNum / aDen, bNum / bDen]`. -/
structure Ivl where
  aNum : Nat
  aDen : Nat
  bNum : Nat
  bDen : Nat

/-- Certified nonnegativity of `p` on the interval. -/
def cert (J : Ivl) (p : List Int) : Bool :=
  forceP p fun p => fastCert p J.aNum J.aDen J.bNum J.bDen

/-- Tabulated values `f 0, ..., f n`. -/
def tab : Nat → (Nat → List Int) → List (List Int)
  | 0, f => [f 0]
  | n + 1, f => forceP (f 0) fun x => x :: tab n (fun k => f (k + 1))

/-- One Pascal step: `x_k` becomes `Q * x_k + L * x_(k+1)`. -/
def pascal (L Q : List Int) : List (List Int) → List (List Int)
  | [] => []
  | x :: r => match r with
    | [] => []
    | y :: _ => forceP (padd (pmul Q x) (pmul L y)) fun z => z :: pascal L Q r

def esumT (L Q : List Int) : Nat → List (List Int) → List Int
  | 0, [] => []
  | 0, x :: _ => x
  | n + 1, r => esumT L Q n (pascal L Q r)

/-- Polynomial version of `esum`, cleared by `Q ^ n`. -/
def esumP (L Q : List Int) (n : Nat) (f : Nat → List Int) : List Int :=
  esumT L Q n (tab n f)

def indP (c k : Nat) : List Int := if k ≤ c then [1] else []

def YP (c e : Nat) : List Int := pmul (psub (pX c) [1]) (pX e)

/-- `mu`, cleared by `Q * (Q + L) ^ (d - 1)`. The flag switches the heavy credit on. -/
def muP (L Q : List Int) (c d h : Nat) (fl : Bool) (a k : Nat) : List Int :=
  if a + k ≤ c then
    psub (pmul L (ppow (padd Q L) (d - 1)))
      (if k = 0 then pmul (pmul Q (ppow (padd Q L) (d - 1))) (YP c (d + h))
       else if k = 1 then (if fl then pmul (pmul Q (ppow Q (d - 1))) (YP c (d + h)) else [])
       else [])
  else []

def maskOf (b1 b2 b3 : Bool) : Nat → Bool
  | 0 => true
  | 1 => b1
  | 2 => b2
  | 3 => b3
  | _ => false

def maskedP (L Q : List Int) (c d h : Nat) (fl : Bool) (m : Nat → Bool) (a : Nat) : List Int :=
  if m a then esumP L Q h (muP L Q c d h fl a) else []

def bothB (f : Bool → Bool) : Bool := f true && f false

/-- The repaired coarse inequality (2'). -/
def coarseCheck (J : Ivl) (L Q : List Int) (c d h : Nat) : Bool :=
  cert J (psub (pmul (pmul L (ppow Q d)) (pX (c + d + h)))
    (pmul (psub (padd Q L) (pmul Q (pX c))) (esumP L Q d (indP c))))

def refinedCheck (J : Ivl) (L Q : List Int) (c d h : Nat) (fl : Bool) : Bool :=
  cert J (psub (pmul L (ppow (padd Q L) (d - 1)))
    (if fl then pmul (pmul Q (ppow Q (d - 1))) (YP c (d + h)) else [])) &&
  bothB fun b1 => bothB fun b2 => bothB fun b3 =>
    cert J (psub
      (pmul (pmul (pmul L (ppow (padd Q L) (d - 1))) (ppow Q h))
        (pmul (ppow Q (d - h)) (pX (c + d + h))))
      (esumP L Q (d - h) (maskedP L Q c d h fl (maskOf b1 b2 b3))))

def delCheck (J : Ivl) (L Q : List Int) (c : Nat) : Bool :=
  cert J (psub (pmul Q (pX c)) (padd Q L))

def rowCheck (J : Ivl) (L Q : List Int) (c d h : Nat) : Bool :=
  delCheck J L Q c || coarseCheck J L Q c d h || refinedCheck J L Q c d h (decide (c = 2) && decide (0 < h))

/-- All `n < N`. -/
def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f n && allBelow n f

/-- The 49 rows with cap two or three. -/
def rowsCheck (J : Ivl) (L Q : List Int) (c : Nat) : Bool :=
  allBelow (c + 4) fun d => allBelow (d + 1) fun h => rowCheck J L Q c d h

def cliqueCheck (J : Ivl) (L Q : List Int) (n : Nat) : Bool :=
  cert J (psub (pmul (pX n) (esumP L Q n (indP 1))) (esumP L Q n (indP 2)))

def noexitCheck (J : Ivl) (L Q : List Int) (d : Nat) : Bool :=
  cert J (psub (pmul (pmul L Q) (pX (d + 1)))
    (psub (pmul L (padd Q (pmul [(d : Int)] L)))
      (pmul (YP 1 d) (padd (padd (pmul Q Q) (pmul (pmul [(d : Int)] L) Q)) (pmul L L)))))

/-- `exitSlack`, cleared by `Q ^ 2`. -/
def slackP (L Q : List Int) (d : Nat) : List Int :=
  psub (pmul (pmul L Q) (pX (d + 1)))
    (pmul (psub L (pmul Q (YP 1 d))) (padd Q (pmul [((d - 1 : Nat) : Int)] L)))

def exitCheck (J : Ivl) (L Q : List Int) (d : Nat) : Bool :=
  cert J (slackP L Q d) &&
  cert J (psub
    (pmul (pmul (slackP L Q d) (pX 1))
      (padd (pmul Q (ppow (padd Q L) (d - 1))) (pmul L (ppow Q (d - 1)))))
    (pmul (pmul L (psub L (pmul (pmul Q (pX 1)) (YP 1 d))))
      (pmul Q (ppow (padd Q L) (d - 1)))))

/-- Every local inequality outside the 49 rows, except the four-clique. -/
def restCheck (J : Ivl) (L Q : List Int) : Bool :=
  delCheck J L Q 4 && rowCheck J L Q 1 4 0 &&
  cliqueCheck J L Q 1 && cliqueCheck J L Q 2 && cliqueCheck J L Q 3 &&
  noexitCheck J L Q 2 && noexitCheck J L Q 3 && exitCheck J L Q 2 && exitCheck J L Q 3

/-- Every local inequality except the four-clique, on one interval. -/
def checkAll (J : Ivl) (L Q : List Int) : Bool :=
  restCheck J L Q && rowsCheck J L Q 2 && rowsCheck J L Q 3

/-! ### Soundness -/

section Sound

variable {K : Type u} [OrderedField K]

open CommRing OrderedField

theorem esum_congr {lam : K} {f g : Nat → K} (n : Nat) (h : ∀ k, f k = g k) :
    esum lam n f = esum lam n g := by
  induction n generalizing f g with
  | zero => exact h 0
  | succ n ih => simp only [esum]; rw [ih h, ih fun k => h (k + 1)]

theorem esum_step (lam : K) (n : Nat) (f : Nat → K) :
    esum lam (n + 1) f = esum lam n (fun k => f k + lam * f (k + 1)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [esum, ih f, ih fun k => f (k + 1)]; rfl

theorem esum_zero (lam : K) (n : Nat) : esum lam n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [esum, ih]; ring_in [lam]

/-- A table of polynomials represents `s * f` at the point `t`. -/
def Rep (t s : K) : (Nat → K) → Nat → List (List Int) → Prop
  | _, _, [] => False
  | f, 0, x :: _ => evalPoly x t = s * f 0
  | f, n + 1, x :: r => evalPoly x t = s * f 0 ∧ Rep t s (fun k => f (k + 1)) n r

theorem rep_head {t s : K} {f : Nat → K} {n : Nat} {x : List Int} {r : List (List Int)}
    (h : Rep t s f n (x :: r)) : evalPoly x t = s * f 0 := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

theorem rep_tab {t s : K} (n : Nat) {f : Nat → K} {F : Nat → List Int}
    (h : ∀ k, evalPoly (F k) t = s * f k) : Rep t s f n (tab n F) := by
  induction n generalizing f F with
  | zero => exact h 0
  | succ n ih => rw [tab, forceP_eq]; exact ⟨h 0, ih fun k => h (k + 1)⟩

theorem rep_pascal {L Q : List Int} {t s lam : K} (hl : evalPoly L t = evalPoly Q t * lam)
    (n : Nat) {f : Nat → K} {r : List (List Int)} (h : Rep t s f (n + 1) r) :
    Rep t (evalPoly Q t * s) (fun k => f k + lam * f (k + 1)) n (pascal L Q r) := by
  induction n generalizing f r with
  | zero =>
    match r, h with
    | [x], h => exact h.2.elim
    | x :: y :: r, h =>
      rw [pascal, forceP_eq]
      show evalPoly _ t = _
      rw [eval_padd, eval_pmul, eval_pmul, h.1, rep_head h.2, hl]
      ring_in [evalPoly Q t, s, lam, f 0, f (0 + 1)]
  | succ n ih =>
    match r, h with
    | [x], h => exact h.2.elim
    | x :: y :: r, h =>
      rw [pascal, forceP_eq]
      refine ⟨?_, ih h.2⟩
      rw [eval_padd, eval_pmul, eval_pmul, h.1, rep_head h.2, hl]
      ring_in [evalPoly Q t, s, lam, f 0, f (0 + 1)]

theorem eval_esumT {L Q : List Int} {t lam : K} (hl : evalPoly L t = evalPoly Q t * lam)
    (n : Nat) {s : K} {f : Nat → K} {r : List (List Int)} (h : Rep t s f n r) :
    evalPoly (esumT L Q n r) t = evalPoly Q t ^ n * s * esum lam n f := by
  induction n generalizing f r s with
  | zero =>
    match r, h with
    | x :: r, h => show evalPoly x t = 1 * s * f 0; rw [rep_head h, one_mul]
  | succ n ih =>
    show evalPoly (esumT L Q n (pascal L Q r)) t = _
    rw [ih (rep_pascal hl n h), esum_step, pow_succ]
    generalize esum lam n _ = E
    generalize evalPoly Q t ^ n = P
    ring_in [evalPoly Q t, s, E, P]

theorem eval_esumP {L Q : List Int} {t lam : K} (hl : evalPoly L t = evalPoly Q t * lam)
    (n : Nat) {s : K} {f : Nat → K} {F : Nat → List Int} (h : ∀ k, evalPoly (F k) t = s * f k) :
    evalPoly (esumP L Q n F) t = evalPoly Q t ^ n * s * esum lam n f :=
  eval_esumT hl n (rep_tab n h)

theorem eval_indP (t : K) (c k : Nat) : evalPoly (indP c k) t = 1 * ind c k := by
  unfold indP ind
  split
  · rw [eval_one, one_mul]
  · rw [eval_nil, mul_zero]

theorem eval_YP (t : K) (c e : Nat) : evalPoly (YP c e) t = Yv t c e := by
  rw [YP, Yv, eval_pmul, eval_psub, eval_pX, eval_pX, eval_one]

theorem eval_const (t : K) (n : Nat) : evalPoly [(n : Int)] t = ofNat n := by
  show ofNat n + t * 0 = _
  rw [mul_zero, add_zero]

theorem allBelow_spec {N : Nat} {f : Nat → Bool} (h : allBelow N f = true) :
    ∀ n, n < N → f n = true := by
  induction N with
  | zero => intro n hn; exact absurd hn (Nat.not_lt_zero n)
  | succ N ih =>
    intro n hn
    simp only [allBelow, Bool.and_eq_true] at h
    by_cases e : n = N
    · rw [e]; exact h.1
    · exact ih h.2 n (by omega)

theorem bothB_spec {f : Bool → Bool} (h : bothB f = true) (b : Bool) : f b = true := by
  simp only [bothB, Bool.and_eq_true] at h
  cases b
  · exact h.2
  · exact h.1

/-- The fast check implies the specified list certificate. -/
theorem cert_spec {J : Ivl} {p : List Int} (h : cert J p = true) :
    allNonneg (mobiusClear p J.aNum J.aDen J.bNum J.bDen) = true := by
  rw [cert, forceP_eq] at h
  exact mobiusClear_of_fastCert h

/-- The data shared by all soundness lemmas. -/
structure Point (J : Ivl) (L Q : List Int) (lam t : K) : Prop where
  pos : ∀ p, cert J p = true → 0 ≤ evalPoly p t
  hq : 0 < evalPoly Q t
  hl : evalPoly L t = evalPoly Q t * lam
  hlam : 0 < lam
  ht : 1 ≤ t

theorem point_of_mem {J : Ivl} {L Q : List Int} {lam t : K} (ha : 0 < J.aDen) (hb : 0 < J.bDen)
    (h1 : ofNat J.aNum ≤ ofNat J.aDen * t) (h2 : ofNat J.bDen * t ≤ ofNat J.bNum)
    (hq : 0 < evalPoly Q t) (hl : evalPoly L t = evalPoly Q t * lam) (hlam : 0 < lam)
    (ht : 1 ≤ t) : Point J L Q lam t where
  pos p h := evalPoly_nonneg_of_cleared ha hb h1 h2 p (cert_spec h)
  hq := hq
  hl := hl
  hlam := hlam
  ht := ht

variable {J : Ivl} {L Q : List Int} {lam t : K}

theorem del_sound (P : Point J L Q lam t) {c : Nat} (h : delCheck J L Q c = true) :
    1 + lam ≤ t ^ c := by
  have h1 := P.pos _ h
  rw [eval_psub, eval_pmul, eval_padd, eval_pX, P.hl] at h1
  refine le_of_mul_le_mul_left P.hq (le_cert h1 ?_)
  generalize t ^ c = T
  ring_in [evalPoly Q t, lam, T]

theorem coarse_sound (P : Point J L Q lam t) {c d h : Nat} (hc : coarseCheck J L Q c d h = true) :
    (1 + lam - t ^ c) * esum lam d (ind c) ≤ lam * t ^ (c + d + h) := by
  have h1 := P.pos _ hc
  rw [eval_psub, eval_pmul, eval_pmul, eval_ppow, eval_pX, eval_pmul, eval_psub, eval_padd,
    eval_pmul, eval_pX, eval_esumP P.hl d (eval_indP t c), P.hl] at h1
  refine le_of_mul_le_mul_left (mul_pos P.hq (pow_pos P.hq d)) (le_cert h1 ?_)
  generalize t ^ c = T
  generalize t ^ (c + d + h) = X
  generalize evalPoly Q t ^ d = D
  generalize esum lam d _ = W
  ring_in [evalPoly Q t, lam, T, X, D, W]

theorem inv_pow_mul {m : K} (hm : 0 < m) (n : Nat) : (m ^ n)⁻¹ * m ^ n = 1 := by
  rw [mul_comm, mul_inv_cancel _ (ne_of_gt (pow_pos hm n))]

theorem sum_eq (P : Point J L Q lam t) (n : Nat) :
    evalPoly (ppow (padd Q L) n) t = evalPoly Q t ^ n * (1 + lam) ^ n := by
  rw [eval_ppow, eval_padd, P.hl, ← mul_pow]
  congr 1
  ring_in [evalPoly Q t, lam]

theorem eval_muP (P : Point J L Q lam t) (c d h : Nat) (fl : Bool) (a k : Nat) {kap : K}
    (hk : if fl then kap * (1 + lam) ^ (d - 1) = 1 else kap = 0) :
    evalPoly (muP L Q c d h fl a k) t =
      evalPoly Q t * (evalPoly Q t ^ (d - 1) * (1 + lam) ^ (d - 1)) *
        mu lam (Yv t c (d + h)) kap c a k := by
  unfold muP mu
  by_cases h1 : a + k ≤ c
  · rw [ite_eq_left h1, ite_eq_left h1, eval_psub, eval_pmul, sum_eq P, P.hl]
    by_cases h2 : k = 0
    · rw [ite_eq_left h2, ite_eq_left h2, eval_pmul, eval_pmul, sum_eq P, eval_YP]
      generalize Yv t c (d + h) = Y
      generalize evalPoly Q t ^ (d - 1) = D
      generalize (1 + lam) ^ (d - 1) = M
      ring_in [evalPoly Q t, lam, D, M, Y]
    · rw [ite_eq_right h2, ite_eq_right h2]
      by_cases h3 : k = 1
      · rw [ite_eq_left h3, ite_eq_left h3]
        cases fl with
        | true =>
          rw [ite_eq_left rfl] at hk ⊢
          rw [eval_pmul, eval_pmul, eval_ppow, eval_YP]
          generalize Yv t c (d + h) = Y
          generalize evalPoly Q t ^ (d - 1) = D
          generalize (1 + lam) ^ (d - 1) = M at *
          have e : evalPoly Q t * (D * M) * (lam - Y * kap)
              = evalPoly Q t * lam * (D * M) - evalPoly Q t * D * Y * (kap * M) := by
            ring_in [evalPoly Q t, lam, D, M, Y, kap]
          rw [e, hk, mul_one]
        | false =>
          have hk : kap = 0 := hk
          rw [ite_eq_right (by decide), eval_nil, hk]
          generalize evalPoly Q t ^ (d - 1) = D
          generalize (1 + lam) ^ (d - 1) = M
          generalize Yv t c (d + h) = Y
          ring_in [evalPoly Q t, lam, D, M, Y]
      · rw [ite_eq_right h3, ite_eq_right h3, eval_nil]
        generalize evalPoly Q t ^ (d - 1) = D
        generalize (1 + lam) ^ (d - 1) = M
        ring_in [evalPoly Q t, lam, D, M]
  · rw [ite_eq_right h1, ite_eq_right h1, eval_nil, mul_zero]

theorem exists_sign (x : K) : ∃ b : Bool, 0 ≤ (if b then x else 0) ∧ x ≤ (if b then x else 0) := by
  cases le_total 0 x with
  | inl h => exact ⟨true, h, le_rfl⟩
  | inr h => exact ⟨false, le_rfl, h⟩

theorem mu_zero_of_lt {Y kap : K} {c a : Nat} (h : c < a) (k : Nat) :
    mu lam Y kap c a k = 0 := by
  unfold mu; rw [ite_eq_right (by omega)]

theorem refined_sound (P : Point J L Q lam t) {c d h : Nat} {fl : Bool} (hc3 : c ≤ 3)
    (hfl : fl = true → c = 2) (hc : refinedCheck J L Q c d h fl = true) :
    Refined lam t c d h := by
  simp only [refinedCheck, Bool.and_eq_true] at hc
  obtain ⟨hz, hm⟩ := hc
  have hm0 : (0 : K) < 1 + lam := add_pos_of_pos_of_nonneg zero_lt_one (le_of_lt P.hlam)
  obtain ⟨kap, hk⟩ : ∃ kap : K,
      if fl = true then kap * (1 + lam) ^ (d - 1) = 1 else kap = 0 := by
    cases fl with
    | true => exact ⟨((1 + lam) ^ (d - 1))⁻¹, inv_pow_mul hm0 _⟩
    | false => exact ⟨0, rfl⟩
  have hk0 : 0 ≤ kap := by
    cases fl with
    | true =>
      refine nonneg_of_mul_nonneg (pow_pos hm0 (d - 1)) ?_
      rw [mul_comm]; exact le_tr zero_le_one (le_of_eq (Eq.symm hk))
    | false => exact le_of_eq (Eq.symm hk)
  have hD := pow_pos P.hq (d - 1)
  have hM := pow_pos hm0 (d - 1)
  obtain ⟨b1, s1⟩ := exists_sign (esum lam h (mu lam (Yv t c (d + h)) kap c 1))
  obtain ⟨b2, s2⟩ := exists_sign (esum lam h (mu lam (Yv t c (d + h)) kap c 2))
  obtain ⟨b3, s3⟩ := exists_sign (esum lam h (mu lam (Yv t c (d + h)) kap c 3))
  refine ⟨kap, fun a => if maskOf b1 b2 b3 a then
    esum lam h (mu lam (Yv t c (d + h)) kap c a) else 0, hk0, ?_, ?_, rfl, ?_, ?_⟩
  · cases fl with
    | true => exact Or.inl ⟨hfl rfl, le_of_eq hk⟩
    | false => exact Or.inr hk
  · cases fl with
    | false =>
      rw [show kap = 0 from hk, mul_zero]; exact le_of_lt P.hlam
    | true =>
      have h1 := P.pos _ hz
      have hk : kap * (1 + lam) ^ (d - 1) = 1 := hk
      rw [eval_psub, eval_pmul, sum_eq P, P.hl, ite_eq_left rfl, eval_pmul, eval_pmul, eval_ppow,
        eval_YP] at h1
      refine le_of_mul_le_mul_left (mul_pos P.hq (mul_pos hD hM)) (le_cert h1 ?_)
      generalize Yv t c (d + h) = Y
      generalize evalPoly Q t ^ (d - 1) = D
      generalize (1 + lam) ^ (d - 1) = M at *
      have e : evalPoly Q t * (D * M) * lam - evalPoly Q t * (D * M) * (Y * kap)
          = evalPoly Q t * lam * (D * M) - evalPoly Q t * D * Y * (kap * M) := by
        ring_in [evalPoly Q t, lam, D, M, Y, kap]
      rw [e, hk]
      ring_in [evalPoly Q t, lam, D, M, Y]
  · intro a
    match a with
    | 0 => exact s1
    | 1 => exact s2
    | 2 => exact s3
    | a + 3 =>
      refine ⟨le_rfl, ?_⟩
      rw [esum_congr (g := fun _ => 0) h (mu_zero_of_lt (by omega)), esum_zero]
      exact le_rfl
  · have h1 := P.pos _ (bothB_spec (bothB_spec (bothB_spec hm b1) b2) b3)
    have hMP : ∀ a, evalPoly (maskedP L Q c d h fl (maskOf b1 b2 b3) a) t =
        evalPoly Q t ^ h * (evalPoly Q t * (evalPoly Q t ^ (d - 1) * (1 + lam) ^ (d - 1))) *
        (if maskOf b1 b2 b3 a then esum lam h (mu lam (Yv t c (d + h)) kap c a) else 0) := by
      intro a
      unfold maskedP
      split
      · exact eval_esumP P.hl h fun k => eval_muP P c d h fl a k hk
      · rw [eval_nil, mul_zero]
    rw [eval_psub, eval_esumP P.hl (d - h) hMP] at h1
    simp only [eval_pmul, sum_eq P, eval_ppow, eval_pX] at h1
    rw [P.hl] at h1
    refine le_of_mul_le_mul_left (mul_pos (pow_pos P.hq (d - h)) (mul_pos (pow_pos P.hq h)
      (mul_pos P.hq (mul_pos hD hM)))) (le_cert h1 ?_)
    generalize esum lam (d - h) _ = E
    generalize evalPoly Q t ^ (d - 1) = D
    generalize evalPoly Q t ^ (d - h) = D'
    generalize evalPoly Q t ^ h = H
    generalize (1 + lam) ^ (d - 1) = M
    generalize t ^ (c + d + h) = X
    ring_in [evalPoly Q t, lam, D, D', H, M, E, X]

theorem row_sound (P : Point J L Q lam t) {c d h : Nat} (hc3 : c ≤ 3)
    (hc : rowCheck J L Q c d h = true) : RowOK lam t c d h := by
  simp only [rowCheck, Bool.or_eq_true] at hc
  rcases hc with (hc | hc) | hc
  · exact Or.inl (del_sound P hc)
  · exact Or.inr (Or.inl (coarse_sound P hc))
  · refine Or.inr (Or.inr (refined_sound P hc3 ?_ hc))
    intro e
    simp only [Bool.and_eq_true, decide_eq_true_eq] at e
    exact e.1

theorem rows_sound (P : Point J L Q lam t) {c d h : Nat} (hc3 : c ≤ 3) (hhd : h ≤ d)
    (hdc : d ≤ c + 3) (hc : rowsCheck J L Q c = true) : RowOK lam t c d h :=
  row_sound P hc3 (allBelow_spec (allBelow_spec hc d (by omega)) h (by omega))

theorem clique_sound (P : Point J L Q lam t) {n : Nat} (hc : cliqueCheck J L Q n = true) :
    esum lam n (ind 2) ≤ t ^ n * esum lam n (ind 1) := by
  have h1 := P.pos _ hc
  rw [eval_psub, eval_pmul, eval_pX, eval_esumP P.hl n (eval_indP t 1),
    eval_esumP P.hl n (eval_indP t 2)] at h1
  refine le_of_mul_le_mul_left (pow_pos P.hq n) (le_cert h1 ?_)
  generalize esum lam n (ind 1) = A
  generalize esum lam n (ind 2) = B
  generalize evalPoly Q t ^ n = D
  generalize t ^ n = T
  ring_in [A, B, D, T]

theorem noexit_sound (P : Point J L Q lam t) {d : Nat} (hc : noexitCheck J L Q d = true) :
    lam * (1 + ofNat d * lam) - Yv t 1 d * (1 + ofNat d * lam + lam * lam)
      ≤ lam * t ^ (d + 1) := by
  have h1 := P.pos _ hc
  simp only [eval_psub, eval_padd, eval_pmul, eval_pX, eval_const, eval_YP] at h1
  rw [P.hl] at h1
  refine le_of_mul_le_mul_left (mul_pos P.hq P.hq) (le_cert h1 ?_)
  generalize Yv t 1 d = Y
  generalize t ^ (d + 1) = T
  generalize (ofNat d : K) = N
  ring_in [evalPoly Q t, lam, Y, T, N]

theorem eval_slackP (P : Point J L Q lam t) (d : Nat) :
    evalPoly (slackP L Q d) t = evalPoly Q t * evalPoly Q t * exitSlack lam t d := by
  simp only [slackP, eval_psub, eval_padd, eval_pmul, eval_pX, eval_const, eval_YP]
  rw [P.hl, exitSlack]
  generalize Yv t 1 d = Y
  generalize t ^ (d + 1) = T
  generalize (ofNat (d - 1) : K) = N
  ring_in [evalPoly Q t, lam, Y, T, N]

theorem exit_sound (P : Point J L Q lam t) {d : Nat} (hc : exitCheck J L Q d = true) :
    0 ≤ exitSlack lam t d ∧ ∀ kap : K, kap * (1 + lam) ^ (d - 1) = 1 →
      lam * (lam - t * Yv t 1 d) ≤ exitSlack lam t d * t * (1 + lam * kap) := by
  simp only [exitCheck, Bool.and_eq_true] at hc
  have hm0 : (0 : K) < 1 + lam := add_pos_of_pos_of_nonneg zero_lt_one (le_of_lt P.hlam)
  constructor
  · have h1 := P.pos _ hc.1
    rw [eval_slackP P] at h1
    exact nonneg_of_mul_nonneg (mul_pos P.hq P.hq) h1
  · intro kap hk
    have h1 := P.pos _ hc.2
    simp only [eval_psub, eval_padd, eval_pmul, eval_slackP P, eval_YP, sum_eq P, eval_ppow,
      eval_pX, pow_succ, pow_zero, one_mul] at h1
    rw [P.hl] at h1
    refine le_of_mul_le_mul_left (mul_pos (mul_pos P.hq (mul_pos P.hq P.hq))
      (mul_pos (pow_pos P.hq (d - 1)) (pow_pos hm0 (d - 1)))) (le_cert h1 ?_)
    generalize Yv t 1 d = Y
    generalize exitSlack lam t d = E
    generalize evalPoly Q t ^ (d - 1) = D
    generalize (1 + lam) ^ (d - 1) = M at *
    generalize evalPoly Q t = q
    have e : q * (q * q) * (D * M) * (E * t * (1 + lam * kap))
        = q * (q * q) * D * E * t * (M + lam * (kap * M)) := by
      ring_in [q, lam, Y, E, D, M, t, kap]
    rw [e, hk]
    ring_in [q, lam, Y, E, D, M, t]

/-- Soundness of the full checker. The four-clique inequality is supplied separately. -/
theorem localScalars_of_checkAll (P : Point J L Q lam t) (hc : checkAll J L Q = true)
    (h4 : esum lam 4 (ind 2) ≤ t ^ 4 * esum lam 4 (ind 1)) : LocalScalars lam t := by
  simp only [checkAll, restCheck, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hbig, h140⟩, hc1⟩, hc2⟩, hc3⟩, hn2⟩, hn3⟩, he2⟩, he3⟩, hr2⟩, hr3⟩ := hc
  refine ⟨P.hlam, P.ht, del_sound P hbig, ?_, ?_, ?_, ?_, ?_⟩
  · intro c d h h1 h3 hhd hdc h11
    by_cases e1 : c = 1
    · obtain ⟨rfl, rfl⟩ := h11 e1
      subst e1
      exact row_sound P h3 h140
    · by_cases e2 : c = 2
      · subst e2; exact rows_sound P h3 hhd hdc hr2
      · have e3 : c = 3 := by omega
        subst e3; exact rows_sound P h3 hhd hdc hr3
  · intro n h1 hn
    match n, h1, hn with
    | 1, _, _ => exact clique_sound P hc1
    | 2, _, _ => exact clique_sound P hc2
    | 3, _, _ => exact clique_sound P hc3
    | 4, _, _ => exact h4
  · rintro d (rfl | rfl)
    · exact noexit_sound P hn2
    · exact noexit_sound P hn3
  · rintro d (rfl | rfl)
    · exact (exit_sound P he2).1
    · exact (exit_sound P he3).1
  · rintro d (rfl | rfl)
    · exact (exit_sound P he2).2
    · exact (exit_sound P he3).2

end Sound

end Taletskii
