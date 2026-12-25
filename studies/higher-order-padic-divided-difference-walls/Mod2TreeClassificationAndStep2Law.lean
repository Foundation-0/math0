import Init

set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

namespace Mod2TreeWalls

/-! # Wall A (`#216` Escalation): Complete Mod-2 Tree Classification,
    Step-2 Odd-Leaf Dichotomy, and Odd-Prime Impossibility

Pure-`Init` Lean 4.36.0 formalization resolving all three parts of the Wall A escalation:
1. **Complete Mod-2 Ideal-Coset Classification (`tree_classification_iff`, `orbit_classification_iff`):**
   At step size `4`, a polynomial `B ∈ ℤ[x]` satisfies the arbitrary-tree 2-adic determinant law
   `M_T(a,b,c) = 2^{W(T)} (b-a)(c-a)(c-b) (1 + 2z)` iff
   `B ∈ (1 + x + x² + x⁴(x+1)⁴ ℤ[x] + 2ℤ[x]) ∪ (x + x² + x³(x+1)³ ℤ[x] + 2ℤ[x])`
   (already forced by the two trees `leaf 1` and `fork (leaf 1) (leaf 1)`).
   Adding the orbit-gap law uniquely isolates `C₁ = 1 + x + x² + x⁴(x+1)⁴ ℤ[x] + 2ℤ[x]`.
2. **Exact Step-2 Odd-Leaf Dichotomy (`step2_dichotomy_iff`):**
   At step size `2`, any binary tree `T` with independent leaves in `C₁` (or all in `C₀`)
   satisfies the exact valuation law `v₂(M_T) = W₂(T) + v₂(Δ)` iff every leaf iteration count
   `n_ℓ` is odd; whenever any leaf has even `n_ℓ`, `2^(W₂(T)+1) Δ ∣ M_T(a,b,c)` universally.
3. **Odd-Prime Impossibility / 2-Adic Uniqueness (`odd_prime_impossibility`):**
   For every odd prime `p`, every `s ≥ 1`, and every `B ∈ ℤ[x]`, the exact `p`-adic tree law
   fails already on `{leaf 1, 4-leaf nested fork}` via a fixed-point-free involution parity wall.
-/

/-! ## Section 1: Exact Integer Polynomials in Horner Form -/

abbrev Poly := List Int

def eval : Poly → Int → Int
  | [], _ => 0
  | a :: r, x => a + x * eval r x

def pAdd : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a :: r, b :: s => (a + b) :: pAdd r s

def pScale (c : Int) : Poly → Poly
  | [] => []
  | a :: r => (c * a) :: pScale c r

def pSub (p q : Poly) : Poly := pAdd p (pScale (-1) q)

def pMul : Poly → Poly → Poly
  | [], _ => []
  | a :: r, q => pAdd (pScale a q) (0 :: pMul r q)

def pComp : Poly → Poly → Poly
  | [], _ => []
  | a :: r, q => pAdd [a] (pMul q (pComp r q))

def pDeriv : Poly → Poly
  | [] => []
  | _ :: r => pAdd r (0 :: pDeriv r)

def pDiv1 (a : Int) : Poly → Poly
  | [] => []
  | _ :: r => pAdd r (pScale a (pDiv1 a r))

def pTaylor2 (d : Poly) : Poly → Poly
  | [] => []
  | _ :: r => pAdd (pDeriv r) (pMul (pAdd [0, 1] d) (pTaylor2 d r))

def pShift1 (p : Poly) : Poly := pComp p [1, 1]
def pUnshift1 (p : Poly) : Poly := pComp p [-1, 1]

def dd2 (p : Poly) (a b c : Int) : Int :=
  eval (pDiv1 b (pDiv1 a p)) c

def det (p : Poly) (a b c : Int) : Int :=
  (b - a) * (eval p c - eval p a) - (c - a) * (eval p b - eval p a)

def vand (a b c : Int) : Int := (b - a) * (c - a) * (c - b)

@[simp] theorem eval_nil (x : Int) : eval [] x = 0 := rfl
@[simp] theorem eval_cons (a : Int) (r : Poly) (x : Int) :
    eval (a :: r) x = a + x * eval r x := rfl

@[simp] theorem eval_pAdd (p q : Poly) (x : Int) :
    eval (pAdd p q) x = eval p x + eval q x := by
  induction p generalizing q with
  | nil => simp [pAdd]
  | cons a r ih =>
    cases q with
    | nil => simp [pAdd]
    | cons b s => simp only [pAdd, eval_cons, ih]; grind only

@[simp] theorem eval_pScale (c : Int) (p : Poly) (x : Int) :
    eval (pScale c p) x = c * eval p x := by
  induction p with
  | nil => simp [pScale]
  | cons a r ih => simp only [pScale, eval_cons, ih]; grind only

@[simp] theorem eval_pSub (p q : Poly) (x : Int) :
    eval (pSub p q) x = eval p x - eval q x := by
  simp only [pSub, eval_pAdd, eval_pScale]; grind only

@[simp] theorem eval_pMul (p q : Poly) (x : Int) :
    eval (pMul p q) x = eval p x * eval q x := by
  induction p with
  | nil => simp [pMul]
  | cons a r ih => simp only [pMul, eval_pAdd, eval_pScale, eval_cons, ih]; grind only

@[simp] theorem eval_pComp (p q : Poly) (x : Int) :
    eval (pComp p q) x = eval p (eval q x) := by
  induction p with
  | nil => simp [pComp]
  | cons a r ih => simp only [pComp, eval_pAdd, eval_pMul, eval_cons, eval_nil, ih]; grind only

theorem eval_pDiv1 (a : Int) (p : Poly) (x : Int) :
    eval p x - eval p a = (x - a) * eval (pDiv1 a p) x := by
  induction p with
  | nil => simp [pDiv1]
  | cons c r ih =>
    simp only [pDiv1, eval_cons, eval_pAdd, eval_pScale]
    grind only

theorem eval_pDiv1_self (a : Int) (p : Poly) :
    eval (pDiv1 a p) a = eval (pDeriv p) a := by
  induction p with
  | nil => simp [pDiv1, pDeriv]
  | cons c r ih =>
    simp only [pDiv1, pDeriv, eval_pAdd, eval_pScale, eval_cons, ih]
    grind only

theorem eval_pTaylor2 (d p : Poly) (x : Int) :
    eval p (x + eval d x) =
      eval p x + eval d x * eval (pDeriv p) x + (eval d x) ^ 2 * eval (pTaylor2 d p) x := by
  induction p with
  | nil => simp [pDeriv, pTaylor2]
  | cons c r ih =>
    simp only [pDeriv, pTaylor2, eval_cons, eval_pAdd, eval_pMul, eval_nil]
    rw [ih]
    grind only

theorem det_eq_dd2 (p : Poly) (a b c : Int) :
    det p a b c = vand a b c * dd2 p a b c := by
  unfold det vand dd2
  have h1 := eval_pDiv1 a p c
  have h2 := eval_pDiv1 a p b
  have h3 := eval_pDiv1 b (pDiv1 a p) c
  grind only

def PolyEq (p q : Poly) : Prop := ∀ x : Int, eval p x = eval q x

theorem eval_zero_at_point (h : Poly) (a : Int) (hz : ∀ x : Int, x ≠ a → eval h x = 0) :
    eval h a = 0 := by
  let M : Int := ((eval h a).natAbs : Int) + 1
  have hne : a + M ≠ a := by omega
  have h0 : eval h (a + M) = 0 := hz (a + M) hne
  have hd := eval_pDiv1 a h (a + M)
  rw [h0] at hd
  have heq : eval h a = M * (-eval (pDiv1 a h) (a + M)) := by grind only
  have hnat : (eval h a).natAbs = M.natAbs * (-eval (pDiv1 a h) (a + M)).natAbs := by
    have := congrArg Int.natAbs heq
    simpa [Int.natAbs_mul] using this
  cases hk : (-eval (pDiv1 a h) (a + M)).natAbs with
  | zero =>
    rw [hk, Nat.mul_zero] at hnat
    omega
  | succ k =>
    have hle : M.natAbs ≤ M.natAbs * (k + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    rw [hk] at hnat
    have hMn : M.natAbs = (eval h a).natAbs + 1 := by omega
    omega

theorem polyEq_div1 {p q : Poly} (h : PolyEq p q) (a : Int) :
    PolyEq (pDiv1 a p) (pDiv1 a q) := by
  intro x
  by_cases hxa : x = a
  · subst hxa
    have hz : ∀ y : Int, y ≠ x → eval (pSub (pDiv1 x p) (pDiv1 x q)) y = 0 := by
      intro y hy
      rw [eval_pSub]
      have h1 := eval_pDiv1 x p y
      have h2 := eval_pDiv1 x q y
      have hp := h y
      have hpa := h x
      have hmul : (y - x) * (eval (pDiv1 x p) y - eval (pDiv1 x q) y) = 0 := by grind only
      exact (Int.mul_eq_zero.mp hmul).resolve_left (by omega)
    have h0 := eval_zero_at_point (pSub (pDiv1 x p) (pDiv1 x q)) x hz
    rw [eval_pSub] at h0
    omega
  · have h1 := eval_pDiv1 a p x
    have h2 := eval_pDiv1 a q x
    have hp := h x
    have hpa := h a
    have hmul : (x - a) * (eval (pDiv1 a p) x - eval (pDiv1 a q) x) = 0 := by grind only
    exact Int.eq_of_sub_eq_zero ((Int.mul_eq_zero.mp hmul).resolve_left (by omega))

theorem polyEq_deriv {p q : Poly} (h : PolyEq p q) :
    PolyEq (pDeriv p) (pDeriv q) := by
  intro a
  rw [← eval_pDiv1_self, ← eval_pDiv1_self]
  exact polyEq_div1 h a a

theorem polyEq_dd2 {p q : Poly} (h : PolyEq p q) (a b c : Int) :
    dd2 p a b c = dd2 q a b c :=
  polyEq_div1 (polyEq_div1 h a) b c

theorem eval_pDeriv_pAdd (p q : Poly) (x : Int) :
    eval (pDeriv (pAdd p q)) x = eval (pDeriv p) x + eval (pDeriv q) x := by
  induction p generalizing q with
  | nil => simp [pAdd, pDeriv]
  | cons a r ih =>
    cases q with
    | nil => simp [pAdd, pDeriv]
    | cons b s =>
      simp only [pAdd, pDeriv, eval_pAdd, eval_cons, ih]
      grind only

theorem eval_pDeriv_pScale (c : Int) (p : Poly) (x : Int) :
    eval (pDeriv (pScale c p)) x = c * eval (pDeriv p) x := by
  induction p with
  | nil => simp [pScale, pDeriv]
  | cons a r ih =>
    simp only [pScale, pDeriv, eval_pAdd, eval_pScale, eval_cons, ih]
    grind only

theorem eval_pDeriv_pMul (p q : Poly) (x : Int) :
    eval (pDeriv (pMul p q)) x =
      eval (pDeriv p) x * eval q x + eval p x * eval (pDeriv q) x := by
  induction p with
  | nil => simp [pMul, pDeriv]
  | cons a r ih =>
    have h0 : eval (pDeriv (0 :: pMul r q)) x =
        eval (pMul r q) x + x * eval (pDeriv (pMul r q)) x := by
      simp [pDeriv]
    rw [show pMul (a :: r) q = pAdd (pScale a q) (0 :: pMul r q) from rfl,
        eval_pDeriv_pAdd, eval_pDeriv_pScale, h0, ih]
    simp only [pDeriv, eval_pAdd, eval_pMul, eval_cons]
    grind only

theorem pDiv1_pAdd (a : Int) (p q : Poly) :
    PolyEq (pDiv1 a (pAdd p q)) (pAdd (pDiv1 a p) (pDiv1 a q)) := by
  intro x
  by_cases hxa : x = a
  · subst hxa
    rw [eval_pAdd, eval_pDiv1_self, eval_pDiv1_self, eval_pDiv1_self, eval_pDeriv_pAdd]
  · rw [eval_pAdd]
    have ha := eval_pDiv1 a (pAdd p q) x
    have hb := eval_pDiv1 a p x
    have hc := eval_pDiv1 a q x
    simp only [eval_pAdd] at ha
    have hm : (x - a) * (eval (pDiv1 a (pAdd p q)) x -
        (eval (pDiv1 a p) x + eval (pDiv1 a q) x)) = 0 := by grind only
    exact Int.eq_of_sub_eq_zero ((Int.mul_eq_zero.mp hm).resolve_left (by omega))

theorem pDiv1_pScale (a k : Int) (p : Poly) :
    PolyEq (pDiv1 a (pScale k p)) (pScale k (pDiv1 a p)) := by
  intro x
  by_cases hxa : x = a
  · subst hxa
    rw [eval_pScale, eval_pDiv1_self, eval_pDiv1_self, eval_pDeriv_pScale]
  · rw [eval_pScale]
    have ha := eval_pDiv1 a (pScale k p) x
    have hb := eval_pDiv1 a p x
    simp only [eval_pScale] at ha
    have hm : (x - a) * (eval (pDiv1 a (pScale k p)) x - k * eval (pDiv1 a p) x) = 0 := by
      grind only
    exact Int.eq_of_sub_eq_zero ((Int.mul_eq_zero.mp hm).resolve_left (by omega))

theorem dd2_pAdd (p q : Poly) (a b c : Int) :
    dd2 (pAdd p q) a b c = dd2 p a b c + dd2 q a b c := by
  unfold dd2
  rw [polyEq_div1 (pDiv1_pAdd a p q) b c, pDiv1_pAdd b (pDiv1 a p) (pDiv1 a q) c, eval_pAdd]

theorem dd2_pScale (k : Int) (p : Poly) (a b c : Int) :
    dd2 (pScale k p) a b c = k * dd2 p a b c := by
  unfold dd2
  rw [polyEq_div1 (pDiv1_pScale a k p) b c, pDiv1_pScale b k (pDiv1 a p) c, eval_pScale]

theorem eval_pDiv1_pMul (a : Int) (p q : Poly) (x : Int) :
    eval (pDiv1 a (pMul p q)) x =
      eval p a * eval (pDiv1 a q) x + eval (pDiv1 a p) x * eval q x := by
  by_cases hxa : x = a
  · subst hxa
    rw [eval_pDiv1_self, eval_pDiv1_self, eval_pDiv1_self, eval_pDeriv_pMul]
    grind only
  · have h1 := eval_pDiv1 a (pMul p q) x
    have h2 := eval_pDiv1 a p x
    have h3 := eval_pDiv1 a q x
    simp only [eval_pMul] at h1
    have hm : (x - a) * (eval (pDiv1 a (pMul p q)) x -
        (eval p a * eval (pDiv1 a q) x + eval (pDiv1 a p) x * eval q x)) = 0 := by grind only
    exact Int.eq_of_sub_eq_zero ((Int.mul_eq_zero.mp hm).resolve_left (by omega))

theorem dd2_pMul (p q : Poly) (a b c : Int) :
    dd2 (pMul p q) a b c =
      eval p a * dd2 q a b c + eval (pDiv1 a p) b * eval (pDiv1 b q) c +
        dd2 p a b c * eval q c := by
  have h1 : PolyEq (pDiv1 a (pMul p q))
      (pAdd (pScale (eval p a) (pDiv1 a q)) (pMul (pDiv1 a p) q)) := by
    intro x
    simp only [eval_pAdd, eval_pScale, eval_pMul, eval_pDiv1_pMul]
  unfold dd2
  rw [polyEq_div1 h1 b c, pDiv1_pAdd b _ _ c, eval_pAdd, pDiv1_pScale b _ _ c,
      eval_pScale, eval_pDiv1_pMul]
  grind only

theorem eval_pShift1 (p : Poly) (y : Int) :
    eval (pShift1 p) y = eval p (1 + y) := by
  simp only [pShift1, eval_pComp, eval_cons, eval_nil]
  grind only

theorem eval_pUnshift1 (p : Poly) (x : Int) :
    eval (pUnshift1 p) x = eval p (x - 1) := by
  simp only [pUnshift1, eval_pComp, eval_cons, eval_nil]
  grind only

theorem pDiv1_pShift1 (p : Poly) (a : Int) :
    PolyEq (pDiv1 a (pShift1 p)) (pShift1 (pDiv1 (1 + a) p)) := by
  have h : ∀ z, eval (pShift1 p) z - eval (pShift1 p) a =
      (z - a) * eval (pDiv1 (1 + a) p) (1 + z) := by
    intro z
    rw [eval_pShift1, eval_pShift1]
    have hd := eval_pDiv1 (1 + a) p (1 + z)
    grind only
  intro z
  by_cases hza : z = a
  · subst hza
    have hz : ∀ w : Int, w ≠ z →
        eval (pSub (pDiv1 z (pShift1 p)) (pShift1 (pDiv1 (1 + z) p))) w = 0 := by
      intro w hw
      rw [eval_pSub, eval_pShift1]
      have h1 := eval_pDiv1 z (pShift1 p) w
      have h2 := h w
      have hm : (w - z) * (eval (pDiv1 z (pShift1 p)) w -
          eval (pDiv1 (1 + z) p) (1 + w)) = 0 := by grind only
      exact (Int.mul_eq_zero.mp hm).resolve_left (by omega)
    have h0 := eval_zero_at_point _ z hz
    rw [eval_pSub] at h0
    omega
  · have h1 := eval_pDiv1 a (pShift1 p) z
    have h2 := h z
    rw [eval_pShift1]
    have hm : (z - a) * (eval (pDiv1 a (pShift1 p)) z -
        eval (pDiv1 (1 + a) p) (1 + z)) = 0 := by grind only
    exact Int.eq_of_sub_eq_zero ((Int.mul_eq_zero.mp hm).resolve_left (by omega))

theorem eval_pShift1_deriv (p : Poly) (y : Int) :
    eval (pDeriv (pShift1 p)) y = eval (pDeriv p) (1 + y) := by
  rw [← eval_pDiv1_self, pDiv1_pShift1 p y y, eval_pShift1, eval_pDiv1_self]

theorem dd2_pShift1 (p : Poly) (a b c : Int) :
    dd2 (pShift1 p) a b c = dd2 p (1 + a) (1 + b) (1 + c) := by
  unfold dd2
  rw [polyEq_div1 (pDiv1_pShift1 p a) b c, pDiv1_pShift1 (pDiv1 (1 + a) p) b c, eval_pShift1]

theorem eval_mod_eq (m : Int) (p : Poly) {x y : Int} (h : x % m = y % m) :
    eval p x % m = eval p y % m := by
  induction p with
  | nil => simp
  | cons a r ih =>
    simp only [eval_cons]
    rw [Int.add_emod, Int.add_emod a (y * _), Int.mul_emod, Int.mul_emod y, h, ih]

theorem eval_pDiv1_mod_eq (m : Int) (p : Poly) {a a' x x' : Int}
    (ha : a % m = a' % m) (hx : x % m = x' % m) :
    eval (pDiv1 a p) x % m = eval (pDiv1 a' p) x' % m := by
  induction p with
  | nil => simp [pDiv1]
  | cons c r ih =>
    simp only [pDiv1, eval_pAdd, eval_pScale]
    rw [Int.add_emod, Int.add_emod (eval r x'), eval_mod_eq m r hx,
        Int.mul_emod, Int.mul_emod a', ha, ih]

theorem dd2_cons (d : Int) (r : Poly) (a b c : Int) :
    dd2 (d :: r) a b c = eval (pDiv1 b r) c + a * dd2 r a b c := by
  unfold dd2
  rw [show pDiv1 a (d :: r) = pAdd r (pScale a (pDiv1 a r)) from rfl,
      pDiv1_pAdd b _ _ c, eval_pAdd, pDiv1_pScale b _ _ c, eval_pScale]

theorem dd2_mod_eq (m : Int) (p : Poly) {a a' b b' c c' : Int}
    (ha : a % m = a' % m) (hb : b % m = b' % m) (hc : c % m = c' % m) :
    dd2 p a b c % m = dd2 p a' b' c' % m := by
  induction p with
  | nil => simp [dd2, pDiv1]
  | cons d r ih =>
    rw [dd2_cons, dd2_cons]
    rw [Int.add_emod, Int.add_emod (eval (pDiv1 b' r) c'),
        eval_pDiv1_mod_eq m r hb hc, Int.mul_emod, Int.mul_emod a', ha, ih]

/-! ## Section 2: Mod-2 Ideal Cosets `C₁`, `C₀` and Ideals `I₄`, `I₃` -/

def X2X : Poly := [0, 1, 1]
def B1 : Poly := [1, 1, 1]
def X3 : Poly := pMul (pMul X2X X2X) X2X
def X4 : Poly := pMul X3 X2X

def InI4 (p : Poly) : Prop :=
  ∃ q r : Poly, PolyEq p (pAdd (pMul X4 q) (pScale 2 r))

def InI3 (p : Poly) : Prop :=
  ∃ q r : Poly, PolyEq p (pAdd (pMul X3 q) (pScale 2 r))

def InC1 (p : Poly) : Prop :=
  ∃ q r : Poly, PolyEq p (pAdd B1 (pAdd (pMul X4 q) (pScale 2 r)))

def InC0 (p : Poly) : Prop :=
  ∃ q r : Poly, PolyEq p (pAdd X2X (pAdd (pMul X3 q) (pScale 2 r)))

theorem inI4_imp_inI3 {p : Poly} (h : InI4 p) : InI3 p := by
  obtain ⟨q, r, hp⟩ := h
  refine ⟨pMul X2X q, r, fun x => ?_⟩
  have hx := hp x
  simp only [X4, eval_pAdd, eval_pMul, eval_pScale] at hx ⊢
  grind only

theorem eval_X2X_even (x : Int) : eval X2X x % 2 = 0 := by
  have hform : eval X2X x = x + x * x := by
    simp only [X2X, eval_cons, eval_nil]; grind only
  rw [hform]
  have hpar : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have hsq : (x * x) % 2 = x % 2 := by
    rw [Int.mul_emod]
    rcases hpar with h0 | h1
    · rw [h0]; decide
    · rw [h1]; decide
  omega

theorem dd2_inI3_even {p : Poly} (h : InI3 p) (a b c : Int) :
    dd2 p a b c % 2 = 0 := by
  obtain ⟨q, r, hp⟩ := h
  rw [polyEq_dd2 hp, dd2_pAdd, dd2_pScale]
  have h1 : dd2 (pMul X3 q) a b c =
      eval X2X a * dd2 (pMul (pMul X2X X2X) q) a b c +
        eval (pDiv1 a X2X) b * eval (pDiv1 b (pMul (pMul X2X X2X) q)) c +
        dd2 X2X a b c * eval (pMul (pMul X2X X2X) q) c := by
    have hassoc : PolyEq (pMul X3 q) (pMul X2X (pMul (pMul X2X X2X) q)) := by
      intro x; simp only [X3, eval_pMul]; grind only
    rw [polyEq_dd2 hassoc, dd2_pMul]
  have h2 : eval (pDiv1 b (pMul (pMul X2X X2X) q)) c =
      eval X2X b * eval (pDiv1 b (pMul X2X q)) c +
        eval (pDiv1 b X2X) c * eval (pMul X2X q) c := by
    have hassoc : PolyEq (pMul (pMul X2X X2X) q) (pMul X2X (pMul X2X q)) := by
      intro x; simp only [eval_pMul]; grind only
    rw [polyEq_div1 hassoc b c, eval_pDiv1_pMul]
  have ha := eval_X2X_even a
  have hb := eval_X2X_even b
  have hc := eval_X2X_even c
  have hm1 : (eval X2X a * dd2 (pMul (pMul X2X X2X) q) a b c) % 2 = 0 := by
    rw [Int.mul_emod, ha]; simp
  have hm2 : (eval (pMul (pMul X2X X2X) q) c) % 2 = 0 := by
    simp only [eval_pMul]; rw [Int.mul_emod, Int.mul_emod (eval X2X c), hc]; simp
  have hm3 : (eval (pMul X2X q) c) % 2 = 0 := by
    simp only [eval_pMul]; rw [Int.mul_emod, hc]; simp
  have hm4 : (eval (pDiv1 b (pMul (pMul X2X X2X) q)) c) % 2 = 0 := by
    rw [h2, Int.add_emod, Int.mul_emod (eval X2X b), hb,
        Int.mul_emod _ (eval (pMul X2X q) c), hm3]; simp
  have hm5 : dd2 (pMul X3 q) a b c % 2 = 0 := by
    rw [h1, Int.add_emod, Int.add_emod _ (_ * _), hm1,
        Int.mul_emod _ (eval (pDiv1 b _) c), hm4,
        Int.mul_emod _ (eval (pMul (pMul X2X X2X) q) c), hm2]; simp
  omega

theorem dd2_inC1_odd {p : Poly} (h : InC1 p) (a b c : Int) :
    dd2 p a b c % 2 = 1 := by
  obtain ⟨q, r, hp⟩ := h
  have hi : InI3 (pAdd (pMul X4 q) (pScale 2 r)) :=
    inI4_imp_inI3 ⟨q, r, fun _ => rfl⟩
  rw [polyEq_dd2 hp, dd2_pAdd]
  have hB1 : dd2 B1 a b c = 1 := by
    simp only [B1, dd2, pDiv1, pAdd, pScale, eval_cons, eval_nil]
    grind only
  have hI := dd2_inI3_even hi a b c
  omega

theorem dd2_inC0_odd {p : Poly} (h : InC0 p) (a b c : Int) :
    dd2 p a b c % 2 = 1 := by
  obtain ⟨q, r, hp⟩ := h
  have hi : InI3 (pAdd (pMul X3 q) (pScale 2 r)) := ⟨q, r, fun _ => rfl⟩
  rw [polyEq_dd2 hp, dd2_pAdd]
  have hX2X : dd2 X2X a b c = 1 := by
    simp only [X2X, dd2, pDiv1, pAdd, pScale, eval_cons, eval_nil]
    grind only
  have hI := dd2_inI3_even hi a b c
  omega

/-! ### Closure of `C₁`, `C₀`, `I₄`, `I₃` under Differential Products & Shifts -/

theorem eval_pDeriv_X2X (x : Int) : eval (pDeriv X2X) x = 1 + 2 * x := by
  simp only [X2X, pDeriv, pAdd, eval_cons, eval_nil]; grind only

theorem eval_pDeriv_B1 (x : Int) : eval (pDeriv B1) x = 1 + 2 * x := by
  simp only [B1, pDeriv, pAdd, eval_cons, eval_nil]; grind only

theorem eval_pDeriv_X3 (x : Int) :
    eval (pDeriv X3) x = 3 * (eval X2X x) ^ 2 * (1 + 2 * x) := by
  simp only [X3, eval_pDeriv_pMul, eval_pMul, eval_pDeriv_X2X]; grind only

theorem eval_pDeriv_X4 (x : Int) :
    eval (pDeriv X4) x = 4 * (eval X2X x) ^ 3 * (1 + 2 * x) := by
  simp only [X4, eval_pDeriv_pMul, eval_pDeriv_X3, eval_pDeriv_X2X]
  have hX3 : eval X3 x = (eval X2X x) ^ 3 := by
    simp only [X3, eval_pMul]; grind only
  rw [hX3]; grind only

theorem inI4_deriv {p : Poly} (h : InI4 p) : InI4 (pDeriv p) := by
  obtain ⟨q, r, hp⟩ := h
  refine ⟨pDeriv q, pAdd (pMul (pScale 2 (pMul X3 [1, 2])) q) (pDeriv r), fun x => ?_⟩
  rw [polyEq_deriv hp x, eval_pDeriv_pAdd, eval_pDeriv_pMul, eval_pDeriv_pScale, eval_pDeriv_X4]
  simp only [X3, eval_pAdd, eval_pMul, eval_pScale, eval_cons, eval_nil]
  grind only

theorem inI4_mul_right {p k : Poly} (h : InI4 p) : InI4 (pMul p k) := by
  obtain ⟨q, r, hp⟩ := h
  refine ⟨pMul q k, pMul r k, fun x => ?_⟩
  simp only [eval_pAdd, eval_pMul, eval_pScale, hp x]; grind only

theorem inI4_mul_left {p k : Poly} (h : InI4 k) : InI4 (pMul p k) := by
  obtain ⟨q, r, hk⟩ := h
  refine ⟨pMul p q, pMul p r, fun x => ?_⟩
  simp only [eval_pAdd, eval_pMul, eval_pScale, hk x]; grind only

theorem inI3_mul_left {p k : Poly} (h : InI3 k) : InI3 (pMul p k) := by
  obtain ⟨q, r, hk⟩ := h
  refine ⟨pMul p q, pMul p r, fun x => ?_⟩
  simp only [eval_pAdd, eval_pMul, eval_pScale, hk x]; grind only

theorem inI4_add {p q : Poly} (hp : InI4 p) (hq : InI4 q) : InI4 (pAdd p q) := by
  obtain ⟨a, b, ha⟩ := hp
  obtain ⟨c, d, hb⟩ := hq
  refine ⟨pAdd a c, pAdd b d, fun x => ?_⟩
  simp only [eval_pAdd, eval_pMul, eval_pScale, ha x, hb x]; grind only

theorem inI3_add {p q : Poly} (hp : InI3 p) (hq : InI3 q) : InI3 (pAdd p q) := by
  obtain ⟨a, b, ha⟩ := hp
  obtain ⟨c, d, hb⟩ := hq
  refine ⟨pAdd a c, pAdd b d, fun x => ?_⟩
  simp only [eval_pAdd, eval_pMul, eval_pScale, ha x, hb x]; grind only

theorem inI4_even (r : Poly) : InI4 (pScale 2 r) :=
  ⟨[], r, fun x => by simp⟩

theorem inI3_even (r : Poly) : InI3 (pScale 2 r) :=
  ⟨[], r, fun x => by simp⟩

theorem inI4_scale (c : Int) {p : Poly} (h : InI4 p) : InI4 (pScale c p) := by
  obtain ⟨q, r, hp⟩ := h
  refine ⟨pScale c q, pScale c r, fun x => ?_⟩
  simp only [eval_pScale, eval_pAdd, eval_pMul, hp x]; grind only

theorem inI3_scale (c : Int) {p : Poly} (h : InI3 p) : InI3 (pScale c p) := by
  obtain ⟨q, r, hp⟩ := h
  refine ⟨pScale c q, pScale c r, fun x => ?_⟩
  simp only [eval_pScale, eval_pAdd, eval_pMul, hp x]; grind only

theorem inC1_add_even {p : Poly} (h : InC1 p) (s : Poly) : InC1 (pAdd p (pScale 2 s)) := by
  obtain ⟨q, r, hp⟩ := h
  refine ⟨q, pAdd r s, fun x => ?_⟩
  simp only [eval_pAdd, eval_pScale, hp x]; grind only

theorem inC0_add_even {p : Poly} (h : InC0 p) (s : Poly) : InC0 (pAdd p (pScale 2 s)) := by
  obtain ⟨q, r, hp⟩ := h
  refine ⟨q, pAdd r s, fun x => ?_⟩
  simp only [eval_pAdd, eval_pScale, hp x]; grind only

theorem inC1_deriv_mul {p k : Poly} (hp : InC1 p) (hk : InC1 k) :
    InC1 (pMul (pDeriv p) k) := by
  obtain ⟨qp, rp, hpeq⟩ := hp
  obtain ⟨qk, rk, hkeq⟩ := hk
  let q1 := pAdd (pMul (pDeriv qp) k) qk
  let r1 := pAdd (pMul (pAdd [0, 1] (pAdd (pMul (pScale 2 (pMul X3 [1, 2])) qp) (pDeriv rp))) k) rk
  refine ⟨q1, r1, fun x => ?_⟩
  rw [eval_pMul, polyEq_deriv hpeq x, eval_pDeriv_pAdd, eval_pDeriv_pAdd,
      eval_pDeriv_B1, eval_pDeriv_pMul, eval_pDeriv_X4, eval_pDeriv_pScale]
  have hkx := hkeq x
  simp only [q1, r1, X3, eval_pAdd, eval_pMul, eval_pScale, eval_cons, eval_nil] at hkx ⊢
  grind only

theorem inC0_deriv_mul {p k : Poly} (hp : InC0 p) (hk : InC0 k) :
    InC0 (pMul (pDeriv p) k) := by
  obtain ⟨qp, rp, hpeq⟩ := hp
  obtain ⟨qk, rk, hkeq⟩ := hk
  let u := pAdd [1] (pMul (pMul X2X X2X) qk)
  let q1 := pAdd (pMul (pMul (pScale 3 [1, 2]) qp) u)
              (pAdd (pMul (pDeriv qp) k) qk)
  let r1 := pAdd (pMul (pAdd [0, 1] (pDeriv rp)) k)
              (pAdd (pMul (pMul (pScale 3 (pMul (pMul X2X X2X) [1, 2])) qp) rk) rk)
  refine ⟨q1, r1, fun x => ?_⟩
  rw [eval_pMul, polyEq_deriv hpeq x, eval_pDeriv_pAdd, eval_pDeriv_pAdd,
      eval_pDeriv_X2X, eval_pDeriv_pMul, eval_pDeriv_X3, eval_pDeriv_pScale]
  have hkx := hkeq x
  simp only [q1, r1, u, X3, eval_pAdd, eval_pMul, eval_pScale, eval_cons, eval_nil] at hkx ⊢
  grind only

theorem inI3_deriv_mul_inC0 {p k : Poly} (hp : InI3 p) (hk : InC0 k) :
    InI3 (pMul (pDeriv p) k) := by
  obtain ⟨qp, rp, hpeq⟩ := hp
  obtain ⟨qk, rk, hkeq⟩ := hk
  let u := pAdd [1] (pMul (pMul X2X X2X) qk)
  let q1 := pAdd (pMul (pMul (pScale 3 [1, 2]) qp) u) (pMul (pDeriv qp) k)
  let r1 := pAdd (pMul (pDeriv rp) k)
              (pMul (pMul (pScale 3 (pMul (pMul X2X X2X) [1, 2])) qp) rk)
  refine ⟨q1, r1, fun x => ?_⟩
  rw [eval_pMul, polyEq_deriv hpeq x, eval_pDeriv_pAdd, eval_pDeriv_pMul,
      eval_pDeriv_X3, eval_pDeriv_pScale]
  have hkx := hkeq x
  simp only [q1, r1, u, X3, eval_pAdd, eval_pMul, eval_pScale, eval_cons, eval_nil] at hkx ⊢
  grind only

theorem inI3_deriv_mul_inI3 {p k : Poly} (_hp : InI3 p) (hk : InI3 k) :
    InI3 (pMul (pDeriv p) k) :=
  inI3_mul_left hk

/-- Core shift-difference lemma for `InC1`: for any `t : Int` and `m ≥ 1`,
    `p(x + 2*t*k(x)) - p(x) = 2*t * w(x)` with `w ∈ InC1`. -/
theorem shift_diff_inC1 {p k : Poly} (hp : InC1 p) (hk : InC1 k) (t : Int) :
    ∃ w : Poly, InC1 w ∧
      PolyEq (pSub (pComp p (pAdd [0, 1] (pScale (2 * t) k))) p) (pScale (2 * t) w) := by
  let d := pScale (2 * t) k
  let w := pAdd (pMul (pDeriv p) k) (pScale (2 * t) (pMul (pMul k k) (pTaylor2 d p)))
  refine ⟨w, ?_, fun x => ?_⟩
  · have hw := inC1_add_even (inC1_deriv_mul hp hk)
      (pScale t (pMul (pMul k k) (pTaylor2 d p)))
    obtain ⟨q, r, hq⟩ := hw
    refine ⟨q, r, fun x => ?_⟩
    have hqx := hq x
    simp only [w, eval_pAdd, eval_pMul, eval_pScale] at hqx ⊢
    grind only
  · simp only [w, eval_pSub, eval_pComp, eval_pAdd, eval_pScale, eval_pMul, eval_cons, eval_nil]
    have ht := eval_pTaylor2 d p x
    simp only [d, eval_pScale] at ht
    have harg : 0 + x * (1 + x * 0) + 2 * t * eval k x = x + 2 * t * eval k x := by grind only
    rw [harg, ht]
    grind only

theorem shift_diff_inC0 {p k : Poly} (hp : InC0 p) (hk : InC0 k) (t : Int) :
    ∃ w : Poly, InC0 w ∧
      PolyEq (pSub (pComp p (pAdd [0, 1] (pScale (2 * t) k))) p) (pScale (2 * t) w) := by
  let d := pScale (2 * t) k
  let w := pAdd (pMul (pDeriv p) k) (pScale (2 * t) (pMul (pMul k k) (pTaylor2 d p)))
  refine ⟨w, ?_, fun x => ?_⟩
  · have hw := inC0_add_even (inC0_deriv_mul hp hk)
      (pScale t (pMul (pMul k k) (pTaylor2 d p)))
    obtain ⟨q, r, hq⟩ := hw
    refine ⟨q, r, fun x => ?_⟩
    have hqx := hq x
    simp only [w, eval_pAdd, eval_pMul, eval_pScale] at hqx ⊢
    grind only
  · simp only [w, eval_pSub, eval_pComp, eval_pAdd, eval_pScale, eval_pMul, eval_cons, eval_nil]
    have ht := eval_pTaylor2 d p x
    simp only [d, eval_pScale] at ht
    have harg : 0 + x * (1 + x * 0) + 2 * t * eval k x = x + 2 * t * eval k x := by grind only
    rw [harg, ht]
    grind only

theorem shift_diff_inI4_any {p k : Poly} (hp : InI4 p) (t : Int) :
    ∃ w : Poly, InI4 w ∧
      PolyEq (pSub (pComp p (pAdd [0, 1] (pScale (2 * t) k))) p) (pScale (2 * t) w) := by
  let d := pScale (2 * t) k
  let w := pAdd (pMul (pDeriv p) k) (pScale (2 * t) (pMul (pMul k k) (pTaylor2 d p)))
  refine ⟨w, ?_, fun x => ?_⟩
  · have hw : InI4 (pAdd (pMul (pDeriv p) k) (pScale 2 (pScale t (pMul (pMul k k) (pTaylor2 d p))))) :=
      inI4_add (inI4_mul_right (k := k) (inI4_deriv hp))
        (inI4_even (pScale t (pMul (pMul k k) (pTaylor2 d p))))
    obtain ⟨q, r, hq⟩ := hw
    refine ⟨q, r, fun x => ?_⟩
    have hqx := hq x
    simp only [w, eval_pAdd, eval_pMul, eval_pScale] at hqx ⊢
    grind only
  · simp only [w, eval_pSub, eval_pComp, eval_pAdd, eval_pScale, eval_pMul, eval_cons, eval_nil]
    have ht := eval_pTaylor2 d p x
    simp only [d, eval_pScale] at ht
    have harg : 0 + x * (1 + x * 0) + 2 * t * eval k x = x + 2 * t * eval k x := by grind only
    rw [harg, ht]
    grind only

theorem shift_diff_any_inI4 {p k : Poly} (hk : InI4 k) (t : Int) :
    ∃ w : Poly, InI4 w ∧
      PolyEq (pSub (pComp p (pAdd [0, 1] (pScale (2 * t) k))) p) (pScale (2 * t) w) := by
  let d := pScale (2 * t) k
  let w := pAdd (pMul (pDeriv p) k) (pScale (2 * t) (pMul (pMul k k) (pTaylor2 d p)))
  refine ⟨w, ?_, fun x => ?_⟩
  · have hw : InI4 (pAdd (pMul (pDeriv p) k) (pScale 2 (pScale t (pMul (pMul k k) (pTaylor2 d p))))) :=
      inI4_add (inI4_mul_left (p := pDeriv p) hk)
        (inI4_even (pScale t (pMul (pMul k k) (pTaylor2 d p))))
    obtain ⟨q, r, hq⟩ := hw
    refine ⟨q, r, fun x => ?_⟩
    have hqx := hq x
    simp only [w, eval_pAdd, eval_pMul, eval_pScale] at hqx ⊢
    grind only
  · simp only [w, eval_pSub, eval_pComp, eval_pAdd, eval_pScale, eval_pMul, eval_cons, eval_nil]
    have ht := eval_pTaylor2 d p x
    simp only [d, eval_pScale] at ht
    have harg : 0 + x * (1 + x * 0) + 2 * t * eval k x = x + 2 * t * eval k x := by grind only
    rw [harg, ht]
    grind only

theorem shift_diff_inI3_inC0 {p k : Poly} (hp : InI3 p) (hk : InC0 k) (t : Int) :
    ∃ w : Poly, InI3 w ∧
      PolyEq (pSub (pComp p (pAdd [0, 1] (pScale (2 * t) k))) p) (pScale (2 * t) w) := by
  let d := pScale (2 * t) k
  let w := pAdd (pMul (pDeriv p) k) (pScale (2 * t) (pMul (pMul k k) (pTaylor2 d p)))
  refine ⟨w, ?_, fun x => ?_⟩
  · have hw := inI3_add (inI3_deriv_mul_inC0 hp hk)
      (inI3_even (pScale t (pMul (pMul k k) (pTaylor2 d p))))
    obtain ⟨q, r, hq⟩ := hw
    refine ⟨q, r, fun x => ?_⟩
    have hqx := hq x
    simp only [w, eval_pAdd, eval_pMul, eval_pScale] at hqx ⊢
    grind only
  · simp only [w, eval_pSub, eval_pComp, eval_pAdd, eval_pScale, eval_pMul, eval_cons, eval_nil]
    have ht := eval_pTaylor2 d p x
    simp only [d, eval_pScale] at ht
    have harg : 0 + x * (1 + x * 0) + 2 * t * eval k x = x + 2 * t * eval k x := by grind only
    rw [harg, ht]
    grind only

theorem shift_diff_any_inI3 {p k : Poly} (hk : InI3 k) (t : Int) :
    ∃ w : Poly, InI3 w ∧
      PolyEq (pSub (pComp p (pAdd [0, 1] (pScale (2 * t) k))) p) (pScale (2 * t) w) := by
  let d := pScale (2 * t) k
  let w := pAdd (pMul (pDeriv p) k) (pScale (2 * t) (pMul (pMul k k) (pTaylor2 d p)))
  refine ⟨w, ?_, fun x => ?_⟩
  · have hw : InI3 (pAdd (pMul (pDeriv p) k) (pScale 2 (pScale t (pMul (pMul k k) (pTaylor2 d p))))) :=
      inI3_add (inI3_mul_left (p := pDeriv p) hk)
        (inI3_even (pScale t (pMul (pMul k k) (pTaylor2 d p))))
    obtain ⟨q, r, hq⟩ := hw
    refine ⟨q, r, fun x => ?_⟩
    have hqx := hq x
    simp only [w, eval_pAdd, eval_pMul, eval_pScale] at hqx ⊢
    grind only
  · simp only [w, eval_pSub, eval_pComp, eval_pAdd, eval_pScale, eval_pMul, eval_cons, eval_nil]
    have ht := eval_pTaylor2 d p x
    simp only [d, eval_pScale] at ht
    have harg : 0 + x * (1 + x * 0) + 2 * t * eval k x = x + 2 * t * eval k x := by grind only
    rw [harg, ht]
    grind only

/-! ## Section 3: Theorem A1 — Complete Mod-2 Classification for Arbitrary Trees (Step 4) -/

def iterPoly (f : Poly) : Nat → Poly
  | 0 => [0, 1]
  | n + 1 => pComp f (iterPoly f n)

theorem eval_iterPoly_add (f : Poly) (n m : Nat) (x : Int) :
    eval (iterPoly f (n + m)) x = eval (iterPoly f m) (eval (iterPoly f n) x) := by
  induction m with
  | zero => simp [iterPoly]
  | succ m ih =>
    rw [Nat.add_succ, iterPoly, iterPoly, eval_pComp, eval_pComp, ih]

def Fstep (s : Int) (p : Poly) : Poly := pAdd [0, 1] (pScale s p)

inductive Tree where
  | leaf (p : Poly) (k e : Nat)
  | fork (l r : Tree)

def leafLen (k e : Nat) : Nat := (2 * k + 1) * 2 ^ e

def Dstep (s : Int) : Tree → Poly
  | .leaf p k e => pSub (iterPoly (Fstep s p) (leafLen k e)) [0, 1]
  | .fork l r => pSub (pComp (Dstep s l) (pAdd [0, 1] (Dstep s r))) (Dstep s l)

def W4 : Tree → Nat
  | .leaf _ _ e => 2 + e
  | .fork l r => W4 l + W4 r

def LeavesIn (S : Poly → Prop) : Tree → Prop
  | .leaf p _ _ => S p
  | .fork l r => LeavesIn S l ∧ LeavesIn S r

theorem lift4_inC1 {p : Poly} (hp : InC1 p) (k e : Nat) :
    ∃ q : Poly, InC1 q ∧
      PolyEq (pSub (iterPoly (Fstep 4 p) (leafLen k e)) [0, 1]) (pScale (2 ^ (2 + e)) q) := by
  have hstep : ∀ n (t : Int),
      (∃ q, InC1 q ∧ PolyEq (pSub (iterPoly (Fstep 4 p) n) [0, 1]) (pScale (4 * t) q)) →
      ∃ q', InC1 q' ∧
        PolyEq (pSub (iterPoly (Fstep 4 p) (n + n)) [0, 1]) (pScale (4 * (2 * t)) q') := by
    intro n t ⟨q, hq, heq⟩
    obtain ⟨w, hw, hdiff⟩ := shift_diff_inC1 hq hq (2 * t)
    refine ⟨pAdd q (pScale (2 * t) w), ?_, fun x => ?_⟩
    · have h2 := inC1_add_even hq (pScale t w)
      obtain ⟨a, b, hab⟩ := h2
      refine ⟨a, b, fun x => ?_⟩
      have hx := hab x
      simp only [eval_pAdd, eval_pScale] at hx ⊢
      grind only
    · rw [eval_pSub, eval_iterPoly_add]
      have h1 := heq x
      have h2 := heq (eval (iterPoly (Fstep 4 p) n) x)
      have h3 := hdiff x
      simp only [eval_pSub, eval_pComp, eval_pAdd, eval_pScale, eval_cons, eval_nil] at h1 h2 h3 ⊢
      have harg : eval (iterPoly (Fstep 4 p) n) x = 0 + x * 1 + 2 * (2 * t) * eval q x := by
        grind only
      rw [harg] at h2
      grind only
  change ∃ q, InC1 q ∧
    PolyEq (pSub (iterPoly (Fstep 4 p) ((2 * k + 1) * 2 ^ e)) [0, 1])
      (pScale (2 ^ (2 + e)) q)
  induction e with
  | zero =>
    simp only [Nat.pow_zero, Nat.mul_one, Nat.add_zero]
    have hone : ∃ q, InC1 q ∧
        PolyEq (pSub (iterPoly (Fstep 4 p) 1) [0, 1]) (pScale (4 * 1) q) := by
      refine ⟨p, hp, fun x => ?_⟩
      simp only [iterPoly, Fstep, eval_pSub, eval_pComp, eval_pAdd, eval_pScale,
                 eval_cons, eval_nil]
      grind only
    have htwo := hstep 1 1 hone
    induction k with
    | zero =>
      obtain ⟨q, hq, heq⟩ := hone
      exact ⟨q, hq, fun x => by have := heq x; simp only [eval_pScale] at this ⊢; grind only⟩
    | succ k ih =>
      obtain ⟨q, hq, heq⟩ := ih
      obtain ⟨s, hs, h2⟩ := htwo
      obtain ⟨w, hw, hdiff⟩ := shift_diff_inC1 hs hq 2
      refine ⟨pAdd q (pAdd (pScale 2 s) (pScale 8 w)), ?_, fun x => ?_⟩
      · have hcl := inC1_add_even hq (pAdd s (pScale 4 w))
        obtain ⟨a, b, hab⟩ := hcl
        refine ⟨a, b, fun x => ?_⟩
        have hx := hab x
        simp only [eval_pAdd, eval_pScale] at hx ⊢
        grind only
      · rw [show 2 * (k + 1) + 1 = (2 * k + 1) + (1 + 1) by omega, eval_pSub, eval_iterPoly_add]
        have h1 := heq x
        have h3 := h2 (eval (iterPoly (Fstep 4 p) (2 * k + 1)) x)
        have h4 := hdiff x
        simp only [eval_pSub, eval_pComp, eval_pAdd, eval_pScale, eval_cons, eval_nil]
          at h1 h3 h4 ⊢
        have harg : eval (iterPoly (Fstep 4 p) (2 * k + 1)) x = 0 + x * 1 + 2 * 2 * eval q x := by
          grind only
        rw [harg] at h3
        grind only
  | succ e ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_two]
    obtain ⟨q, hq, heq⟩ := ih
    have h4 : PolyEq (pSub (iterPoly (Fstep 4 p) ((2 * k + 1) * 2 ^ e)) [0, 1])
        (pScale (4 * (2 : Int) ^ e) q) := by
      intro x
      have hx := heq x
      simp only [eval_pScale] at hx ⊢
      rw [hx, Int.pow_add]
      grind only
    obtain ⟨q', hq', heq'⟩ := hstep _ ((2 : Int) ^ e) ⟨q, hq, h4⟩
    refine ⟨q', hq', fun x => ?_⟩
    have hx := heq' x
    simp only [eval_pScale] at hx ⊢
    rw [hx, show 2 + (e + 1) = (2 + e) + 1 by omega, Int.pow_succ, Int.pow_add]
    grind only

theorem lift4_inC0 {p : Poly} (hp : InC0 p) (k e : Nat) :
    ∃ q : Poly, InC0 q ∧
      PolyEq (pSub (iterPoly (Fstep 4 p) (leafLen k e)) [0, 1]) (pScale (2 ^ (2 + e)) q) := by
  have hstep : ∀ n (t : Int),
      (∃ q, InC0 q ∧ PolyEq (pSub (iterPoly (Fstep 4 p) n) [0, 1]) (pScale (4 * t) q)) →
      ∃ q', InC0 q' ∧
        PolyEq (pSub (iterPoly (Fstep 4 p) (n + n)) [0, 1]) (pScale (4 * (2 * t)) q') := by
    intro n t ⟨q, hq, heq⟩
    obtain ⟨w, hw, hdiff⟩ := shift_diff_inC0 hq hq (2 * t)
    refine ⟨pAdd q (pScale (2 * t) w), ?_, fun x => ?_⟩
    · have h2 := inC0_add_even hq (pScale t w)
      obtain ⟨a, b, hab⟩ := h2
      refine ⟨a, b, fun x => ?_⟩
      have hx := hab x
      simp only [eval_pAdd, eval_pScale] at hx ⊢
      grind only
    · rw [eval_pSub, eval_iterPoly_add]
      have h1 := heq x
      have h2 := heq (eval (iterPoly (Fstep 4 p) n) x)
      have h3 := hdiff x
      simp only [eval_pSub, eval_pComp, eval_pAdd, eval_pScale, eval_cons, eval_nil] at h1 h2 h3 ⊢
      have harg : eval (iterPoly (Fstep 4 p) n) x = 0 + x * 1 + 2 * (2 * t) * eval q x := by
        grind only
      rw [harg] at h2
      grind only
  change ∃ q, InC0 q ∧
    PolyEq (pSub (iterPoly (Fstep 4 p) ((2 * k + 1) * 2 ^ e)) [0, 1])
      (pScale (2 ^ (2 + e)) q)
  induction e with
  | zero =>
    simp only [Nat.pow_zero, Nat.mul_one, Nat.add_zero]
    have hone : ∃ q, InC0 q ∧
        PolyEq (pSub (iterPoly (Fstep 4 p) 1) [0, 1]) (pScale (4 * 1) q) := by
      refine ⟨p, hp, fun x => ?_⟩
      simp only [iterPoly, Fstep, eval_pSub, eval_pComp, eval_pAdd, eval_pScale,
                 eval_cons, eval_nil]
      grind only
    have htwo := hstep 1 1 hone
    induction k with
    | zero =>
      obtain ⟨q, hq, heq⟩ := hone
      exact ⟨q, hq, fun x => by have := heq x; simp only [eval_pScale] at this ⊢; grind only⟩
    | succ k ih =>
      obtain ⟨q, hq, heq⟩ := ih
      obtain ⟨s, hs, h2⟩ := htwo
      obtain ⟨w, hw, hdiff⟩ := shift_diff_inC0 hs hq 2
      refine ⟨pAdd q (pAdd (pScale 2 s) (pScale 8 w)), ?_, fun x => ?_⟩
      · have hcl := inC0_add_even hq (pAdd s (pScale 4 w))
        obtain ⟨a, b, hab⟩ := hcl
        refine ⟨a, b, fun x => ?_⟩
        have hx := hab x
        simp only [eval_pAdd, eval_pScale] at hx ⊢
        grind only
      · rw [show 2 * (k + 1) + 1 = (2 * k + 1) + (1 + 1) by omega, eval_pSub, eval_iterPoly_add]
        have h1 := heq x
        have h3 := h2 (eval (iterPoly (Fstep 4 p) (2 * k + 1)) x)
        have h4 := hdiff x
        simp only [eval_pSub, eval_pComp, eval_pAdd, eval_pScale, eval_cons, eval_nil]
          at h1 h3 h4 ⊢
        have harg : eval (iterPoly (Fstep 4 p) (2 * k + 1)) x = 0 + x * 1 + 2 * 2 * eval q x := by
          grind only
        rw [harg] at h3
        grind only
  | succ e ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_two]
    obtain ⟨q, hq, heq⟩ := ih
    have h4 : PolyEq (pSub (iterPoly (Fstep 4 p) ((2 * k + 1) * 2 ^ e)) [0, 1])
        (pScale (4 * (2 : Int) ^ e) q) := by
      intro x
      have hx := heq x
      simp only [eval_pScale] at hx ⊢
      rw [hx, Int.pow_add]
      grind only
    obtain ⟨q', hq', heq'⟩ := hstep _ ((2 : Int) ^ e) ⟨q, hq, h4⟩
    refine ⟨q', hq', fun x => ?_⟩
    have hx := heq' x
    simp only [eval_pScale] at hx ⊢
    rw [hx, show 2 + (e + 1) = (2 + e) + 1 by omega, Int.pow_succ, Int.pow_add]
    grind only

theorem W4_pos (T : Tree) : 1 ≤ W4 T := by
  induction T with
  | leaf _ _ _ => simp [W4]; omega
  | fork _ _ ihl ihr => simp [W4]; omega

theorem tree4_norm_inC1 (T : Tree) (hT : LeavesIn InC1 T) :
    ∃ q : Poly, InC1 q ∧ PolyEq (Dstep 4 T) (pScale (2 ^ W4 T) q) := by
  induction T with
  | leaf p k e => exact lift4_inC1 hT k e
  | fork l r ihl ihr =>
    obtain ⟨ql, hql, hel⟩ := ihl hT.1
    obtain ⟨qr, hqr, her⟩ := ihr hT.2
    have hwr : 1 ≤ W4 r := W4_pos r
    have h2r : (2 : Int) ^ W4 r = 2 * (2 : Int) ^ (W4 r - 1) := by
      rw [← Int.pow_succ', show W4 r - 1 + 1 = W4 r by omega]
    obtain ⟨w, hw, hdiff⟩ := shift_diff_inC1 hql hqr ((2 : Int) ^ (W4 r - 1))
    refine ⟨w, hw, fun x => ?_⟩
    rw [Dstep, eval_pSub, eval_pComp, eval_pAdd, hel, hel, her, h2r]
    have hd := hdiff x
    simp only [eval_pSub, eval_pComp, eval_pAdd, eval_pScale, eval_cons, eval_nil] at hd
    simp only [W4, eval_pScale, eval_cons, eval_nil]
    rw [Int.pow_add, h2r]
    grind only

theorem tree4_norm_inC0 (T : Tree) (hT : LeavesIn InC0 T) :
    ∃ q : Poly, InC0 q ∧ PolyEq (Dstep 4 T) (pScale (2 ^ W4 T) q) := by
  induction T with
  | leaf p k e => exact lift4_inC0 hT k e
  | fork l r ihl ihr =>
    obtain ⟨ql, hql, hel⟩ := ihl hT.1
    obtain ⟨qr, hqr, her⟩ := ihr hT.2
    have hwr : 1 ≤ W4 r := W4_pos r
    have h2r : (2 : Int) ^ W4 r = 2 * (2 : Int) ^ (W4 r - 1) := by
      rw [← Int.pow_succ', show W4 r - 1 + 1 = W4 r by omega]
    obtain ⟨w, hw, hdiff⟩ := shift_diff_inC0 hql hqr ((2 : Int) ^ (W4 r - 1))
    refine ⟨w, hw, fun x => ?_⟩
    rw [Dstep, eval_pSub, eval_pComp, eval_pAdd, hel, hel, her, h2r]
    have hd := hdiff x
    simp only [eval_pSub, eval_pComp, eval_pAdd, eval_pScale, eval_cons, eval_nil] at hd
    simp only [W4, eval_pScale, eval_cons, eval_nil]
    rw [Int.pow_add, h2r]
    grind only

theorem tree4_det_inC1 (T : Tree) (hT : LeavesIn InC1 T) (a b c : Int) :
    ∃ z : Int, det (Dstep 4 T) a b c = 2 ^ W4 T * vand a b c * (1 + 2 * z) := by
  obtain ⟨q, hq, heq⟩ := tree4_norm_inC1 T hT
  have hodd := dd2_inC1_odd hq a b c
  refine ⟨dd2 q a b c / 2, ?_⟩
  rw [det_eq_dd2, polyEq_dd2 heq, dd2_pScale]
  grind only

theorem tree4_det_inC0 (T : Tree) (hT : LeavesIn InC0 T) (a b c : Int) :
    ∃ z : Int, det (Dstep 4 T) a b c = 2 ^ W4 T * vand a b c * (1 + 2 * z) := by
  obtain ⟨q, hq, heq⟩ := tree4_norm_inC0 T hT
  have hodd := dd2_inC0_odd hq a b c
  refine ⟨dd2 q a b c / 2, ?_⟩
  rw [det_eq_dd2, polyEq_dd2 heq, dd2_pScale]
  grind only

theorem tree4_orbit_inC1 (T : Tree) (hT : LeavesIn InC1 T) {p : Poly} (hp : InC1 p)
    (x : Int) (k1 e1 k2 e2 k3 e3 : Nat)
    (hs : leafLen k1 e1 + leafLen k2 e2 = leafLen k3 e3) :
    ∃ z : Int,
      det (Dstep 4 T) x (eval (iterPoly (Fstep 4 p) (leafLen k1 e1)) x)
        (eval (iterPoly (Fstep 4 p) (leafLen k3 e3)) x) =
      2 ^ (W4 T + 6 + e1 + e2 + e3) * (1 + 2 * z) := by
  have hgap : ∀ (k e : Nat) (y : Int),
      ∃ m : Int, eval (iterPoly (Fstep 4 p) (leafLen k e)) y - y = 2 ^ (2 + e) * (1 + 2 * m) := by
    intro k e y
    obtain ⟨q, hq, heq⟩ := lift4_inC1 hp k e
    obtain ⟨uq, rq, hqr⟩ := hq
    have h1 := heq y
    simp only [eval_pSub, eval_pScale, eval_cons, eval_nil] at h1
    have h2 := hqr y
    have hev := eval_X2X_even y
    have hB1 : eval B1 y % 2 = 1 := by
      have hf : eval B1 y = 1 + eval X2X y := by
        simp only [B1, X2X, eval_cons, eval_nil]; grind only
      rw [hf]; omega
    have hX4 : eval (pMul X4 uq) y % 2 = 0 := by
      have hf : eval (pMul X4 uq) y = eval X2X y * (eval X3 y * eval uq y) := by
        simp only [X4, eval_pMul]; grind only
      rw [hf, Int.mul_emod, hev]; simp
    have hodd : eval q y % 2 = 1 := by
      rw [h2, eval_pAdd, eval_pAdd, eval_pScale]
      omega
    refine ⟨eval q y / 2, ?_⟩
    grind only
  let x1 := eval (iterPoly (Fstep 4 p) (leafLen k1 e1)) x
  let x3 := eval (iterPoly (Fstep 4 p) (leafLen k3 e3)) x
  obtain ⟨r, hr⟩ := tree4_det_inC1 T hT x x1 x3
  obtain ⟨m1, hm1⟩ := hgap k1 e1 x
  obtain ⟨m3, hm3⟩ := hgap k3 e3 x
  obtain ⟨m2, hm2⟩ := hgap k2 e2 x1
  have hx3 : eval (iterPoly (Fstep 4 p) (leafLen k2 e2)) x1 = x3 := by
    change eval (iterPoly (Fstep 4 p) (leafLen k2 e2))
        (eval (iterPoly (Fstep 4 p) (leafLen k1 e1)) x) = _
    rw [← eval_iterPoly_add, hs]
  rw [hx3] at hm2
  rw [hr, vand, hm1, hm3, hm2]
  have hexp : (2 : Int) ^ (W4 T + 6 + e1 + e2 + e3) =
      2 ^ W4 T * 2 ^ (2 + e1) * 2 ^ (2 + e3) * 2 ^ (2 + e2) := by
    rw [show W4 T + 6 + e1 + e2 + e3 = ((W4 T + (2 + e1)) + (2 + e3)) + (2 + e2) by omega]
    simp only [Int.pow_add]
  rw [hexp]
  refine ⟨m1 * (1 + 2 * m3) * (1 + 2 * m2) * (1 + 2 * r) +
      m3 * (1 + 2 * m2) * (1 + 2 * r) + m2 * (1 + 2 * r) + r, ?_⟩
  grind only

/-! ### Necessity Direction of Theorem A1 (Complete Mod-2 Classification) -/

def decomp4 (p : Poly) : Int × Int × Int × Int × Poly :=
  match p with
  | [] => (0, 0, 0, 0, [])
  | [a0] => (a0, 0, 0, 0, [])
  | [a0, a1] => (a0, a1, 0, 0, [])
  | [a0, a1, a2] => (a0, a1, a2, 0, [])
  | a0 :: a1 :: a2 :: a3 :: rest => (a0, a1, a2, a3, rest)

theorem decomp4_eq (p : Poly) :
    let (c0, c1, c2, c3, q) := decomp4 p
    PolyEq p (c0 :: c1 :: c2 :: c3 :: q) := by
  cases p with
  | nil => intro x; simp
  | cons a0 r0 =>
    cases r0 with
    | nil => intro x; simp
    | cons a1 r1 =>
      cases r1 with
      | nil => intro x; simp
      | cons a2 r2 =>
        cases r2 with
        | nil => intro x; simp
        | cons a3 rest => intro x; simp

theorem decomp4_vals (c0 c1 c2 c3 : Int) (q : Poly) :
    eval (c0 :: c1 :: c2 :: c3 :: q) 0 = c0 ∧
    eval (pDeriv (c0 :: c1 :: c2 :: c3 :: q)) 0 = c1 ∧
    dd2 (c0 :: c1 :: c2 :: c3 :: q) 0 0 0 = c2 ∧
    dd2 (pDeriv (c0 :: c1 :: c2 :: c3 :: q)) 0 0 0 = 3 * c3 ∧
    eval (pDeriv (pDeriv (c0 :: c1 :: c2 :: c3 :: q))) 0 = 2 * c2 := by
  refine ⟨by simp, ?_, ?_, ?_, ?_⟩
  · simp [pDeriv, pAdd]
  · simp [dd2_cons, pDiv1]
  · simp [pDeriv, pAdd, dd2_cons, pDiv1]; grind only
  · simp [pDeriv, pAdd]; grind only

theorem bezout_crt_mod2_4 {p q0 r0 q1 r1 : Poly}
    (h0 : PolyEq p (pAdd (0 :: 0 :: 0 :: 0 :: q0) (pScale 2 r0)))
    (h1 : PolyEq (pShift1 p) (pAdd (0 :: 0 :: 0 :: 0 :: q1) (pScale 2 r1))) :
    InI4 p := by
  let q1u := pUnshift1 q1
  let r1u := pUnshift1 r1
  have h1' : ∀ x : Int, eval p x = (x - 1) ^ 4 * eval q1u x + 2 * eval r1u x := by
    intro x
    have hx := h1 (x - 1)
    rw [eval_pShift1, show 1 + (x - 1) = x by omega] at hx
    simp only [q1u, r1u, eval_pUnshift1, eval_pAdd, eval_pScale, eval_cons] at hx ⊢
    grind only
  have h0' : ∀ x : Int, eval p x = x ^ 4 * eval q0 x + 2 * eval r0 x := by
    intro x
    have hx := h0 x
    simp only [eval_pAdd, eval_pScale, eval_cons] at hx
    grind only
  let xp1_4 : Poly := [1, 4, 6, 4, 1]
  let x_4 : Poly := [0, 0, 0, 0, 1]
  let bezR : Poly := [0, 2, 3, 2, 1]
  let diffR : Poly := [0, 4, 0, 4]
  let Q := pAdd q1u q0
  let R := pAdd (pMul x_4 (pSub r1u (pMul diffR q1u)))
             (pSub (pMul xp1_4 r0) (pMul bezR p))
  refine ⟨Q, R, fun x => ?_⟩
  have ha := h0' x
  have hb := h1' x
  have hX4 : eval X4 x = x ^ 4 * (x + 1) ^ 4 := by
    simp only [X4, X3, X2X, eval_pMul, eval_cons, eval_nil]; grind only
  have hxp1 : eval xp1_4 x = (x + 1) ^ 4 := by
    simp only [xp1_4, eval_cons, eval_nil]; grind only
  have hx4 : eval x_4 x = x ^ 4 := by
    simp only [x_4, eval_cons, eval_nil]; grind only
  have hbez : x ^ 4 + (x + 1) ^ 4 = 1 + 2 * eval bezR x := by
    simp only [bezR, eval_cons, eval_nil]; grind only
  have hdiff : (x - 1) ^ 4 = (x + 1) ^ 4 - 2 * eval diffR x := by
    simp only [diffR, eval_cons, eval_nil]; grind only
  simp only [Q, R, eval_pAdd, eval_pSub, eval_pMul, eval_pScale]
  rw [hX4, hxp1, hx4]
  calc eval p x
      = (x ^ 4 + (x + 1) ^ 4 - 2 * eval bezR x) * eval p x := by
          have : x ^ 4 + (x + 1) ^ 4 - 2 * eval bezR x = 1 := by omega
          rw [this, Int.one_mul]
    _ = x ^ 4 * eval p x + (x + 1) ^ 4 * eval p x - 2 * (eval bezR x * eval p x) := by grind only
    _ = x ^ 4 * (((x + 1) ^ 4 - 2 * eval diffR x) * eval q1u x + 2 * eval r1u x) +
          (x + 1) ^ 4 * (x ^ 4 * eval q0 x + 2 * eval r0 x) -
          2 * (eval bezR x * eval p x) := by rw [← hdiff, ← hb, ← ha]
    _ = x ^ 4 * (x + 1) ^ 4 * (eval q1u x + eval q0 x) +
          2 * (x ^ 4 * (eval r1u x - eval diffR x * eval q1u x) +
            ((x + 1) ^ 4 * eval r0 x - eval bezR x * eval p x)) := by grind only

theorem bezout_crt_mod2_3 {p q0 r0 q1 r1 : Poly}
    (h0 : PolyEq p (pAdd (0 :: 0 :: 0 :: q0) (pScale 2 r0)))
    (h1 : PolyEq (pShift1 p) (pAdd (0 :: 0 :: 0 :: q1) (pScale 2 r1))) :
    InI3 p := by
  let q1u := pUnshift1 q1
  let r1u := pUnshift1 r1
  have h1' : ∀ x : Int, eval p x = (x - 1) ^ 3 * eval q1u x + 2 * eval r1u x := by
    intro x
    have hx := h1 (x - 1)
    rw [eval_pShift1, show 1 + (x - 1) = x by omega] at hx
    simp only [q1u, r1u, eval_pUnshift1, eval_pAdd, eval_pScale, eval_cons] at hx ⊢
    grind only
  have h0' : ∀ x : Int, eval p x = x ^ 3 * eval q0 x + 2 * eval r0 x := by
    intro x
    have hx := h0 x
    simp only [eval_pAdd, eval_pScale, eval_cons] at hx
    grind only
  let xp1_4 : Poly := [1, 4, 6, 4, 1]
  let x_4 : Poly := [0, 0, 0, 0, 1]
  let bezR : Poly := [0, 2, 3, 2, 1]
  let diffR : Poly := [1, 0, 3]
  let Q := pAdd (pMul [0, 1] q1u) (pMul [1, 1] q0)
  let R := pAdd (pMul x_4 (pSub r1u (pMul diffR q1u)))
             (pSub (pMul xp1_4 r0) (pMul bezR p))
  refine ⟨Q, R, fun x => ?_⟩
  have ha := h0' x
  have hb := h1' x
  have hX3 : eval X3 x = x ^ 3 * (x + 1) ^ 3 := by
    simp only [X3, X2X, eval_pMul, eval_cons, eval_nil]; grind only
  have hxp1 : eval xp1_4 x = (x + 1) ^ 4 := by
    simp only [xp1_4, eval_cons, eval_nil]; grind only
  have hx4 : eval x_4 x = x ^ 4 := by
    simp only [x_4, eval_cons, eval_nil]; grind only
  have hbez : x ^ 4 + (x + 1) ^ 4 = 1 + 2 * eval bezR x := by
    simp only [bezR, eval_cons, eval_nil]; grind only
  have hdiff : (x - 1) ^ 3 = (x + 1) ^ 3 - 2 * eval diffR x := by
    simp only [diffR, eval_cons, eval_nil]; grind only
  simp only [Q, R, eval_pAdd, eval_pSub, eval_pMul, eval_pScale, eval_cons, eval_nil]
  rw [hX3, hxp1, hx4]
  calc eval p x
      = (x ^ 4 + (x + 1) ^ 4 - 2 * eval bezR x) * eval p x := by
          have : x ^ 4 + (x + 1) ^ 4 - 2 * eval bezR x = 1 := by omega
          rw [this, Int.one_mul]
    _ = x ^ 4 * eval p x + (x + 1) ^ 4 * eval p x - 2 * (eval bezR x * eval p x) := by grind only
    _ = x ^ 4 * (((x + 1) ^ 3 - 2 * eval diffR x) * eval q1u x + 2 * eval r1u x) +
          (x + 1) ^ 4 * (x ^ 3 * eval q0 x + 2 * eval r0 x) -
          2 * (eval bezR x * eval p x) := by rw [← hdiff, ← hb, ← ha]
    _ = x ^ 3 * (x + 1) ^ 3 * ((0 + x * (1 + x * 0)) * eval q1u x + (1 + x * (1 + x * 0)) * eval q0 x) +
          2 * (x ^ 4 * (eval r1u x - eval diffR x * eval q1u x) +
            ((x + 1) ^ 4 * eval r0 x - eval bezR x * eval p x)) := by grind only

/-- Single-polynomial tree law at step 4: every tree whose leaves all use polynomial `B`. -/
def ExactTreeLaw4 (B : Poly) : Prop :=
  ∀ T : Tree, LeavesIn (fun q => q = B) T →
    ∀ a b c : Int, ∃ z : Int, det (Dstep 4 T) a b c = 2 ^ W4 T * vand a b c * (1 + 2 * z)

/-- Even just the two minimal trees `leaf B 0 0` and `fork (leaf B 0 0) (leaf B 0 0)` suffice! -/
def LeafAndForkLaw4 (B : Poly) : Prop :=
  (∀ a b c : Int, ∃ z : Int,
      det (Dstep 4 (.leaf B 0 0)) a b c = 2 ^ 2 * vand a b c * (1 + 2 * z)) ∧
  (∀ a b c : Int, ∃ z : Int,
      det (Dstep 4 (.fork (.leaf B 0 0) (.leaf B 0 0))) a b c =
        2 ^ 4 * vand a b c * (1 + 2 * z))

theorem leaf_and_fork_imp_cosets (B : Poly) (h : LeafAndForkLaw4 B) :
    InC1 B ∨ InC0 B := by
  have h1 : ∀ a b c : Int, a ≠ b → a ≠ c → b ≠ c → dd2 B a b c % 2 = 1 := by
    intro a b c hab hac hbc
    obtain ⟨z, hz⟩ := h.1 a b c
    have hD1 : PolyEq (Dstep 4 (.leaf B 0 0)) (pScale 4 B) := by
      intro x
      simp only [Dstep, leafLen, iterPoly, Fstep, eval_pSub, eval_pComp, eval_pAdd,
                 eval_pScale, eval_cons, eval_nil]
      grind only
    rw [det_eq_dd2, polyEq_dd2 hD1, dd2_pScale] at hz
    have hv : 4 * vand a b c ≠ 0 := by
      unfold vand
      exact Int.mul_ne_zero (by decide)
        (Int.mul_ne_zero (Int.mul_ne_zero (by omega) (by omega)) (by omega))
    have hmul : (4 * vand a b c) * dd2 B a b c = (4 * vand a b c) * (1 + 2 * z) := by
      grind only
    have heq := Int.eq_of_mul_eq_mul_left hv hmul
    omega
  have h2 : ∀ a b c : Int, a ≠ b → a ≠ c → b ≠ c → dd2 (pMul (pDeriv B) B) a b c % 2 = 1 := by
    intro a b c hab hac hbc
    obtain ⟨z, hz⟩ := h.2 a b c
    have hD1 : PolyEq (Dstep 4 (.leaf B 0 0)) (pScale 4 B) := by
      intro x
      simp only [Dstep, leafLen, iterPoly, Fstep, eval_pSub, eval_pComp, eval_pAdd,
                 eval_pScale, eval_cons, eval_nil]
      grind only
    let R2 := pMul (pScale 2 (pMul B B)) (pTaylor2 (pScale 4 B) B)
    have hD2 : PolyEq (Dstep 4 (.fork (.leaf B 0 0) (.leaf B 0 0)))
        (pScale 16 (pAdd (pMul (pDeriv B) B) (pScale 2 R2))) := by
      intro x
      rw [Dstep, eval_pSub, eval_pComp, eval_pAdd, hD1, hD1]
      simp only [eval_pScale, eval_pAdd, eval_pMul, eval_cons, eval_nil]
      have ht := eval_pTaylor2 (pScale 4 B) B x
      simp only [eval_pScale] at ht
      have harg : 0 + x * (1 + x * 0) + 4 * eval B x = x + 4 * eval B x := by grind only
      rw [harg, ht]
      simp only [R2, eval_pMul, eval_pScale]
      grind only
    rw [det_eq_dd2, polyEq_dd2 hD2, dd2_pScale, dd2_pAdd, dd2_pScale] at hz
    have hv : 16 * vand a b c ≠ 0 := by
      unfold vand
      exact Int.mul_ne_zero (by decide)
        (Int.mul_ne_zero (Int.mul_ne_zero (by omega) (by omega)) (by omega))
    have hmul : (16 * vand a b c) * (dd2 (pMul (pDeriv B) B) a b c + 2 * dd2 R2 a b c) =
        (16 * vand a b c) * (1 + 2 * z) := by grind only
    have heq := Int.eq_of_mul_eq_mul_left hv hmul
    omega
  -- Reduce to the 4 mod-2 triples (0,0,0), (1,1,1), (0,0,1), (0,1,1)
  have hB000 : dd2 B 0 0 0 % 2 = 1 := by
    rw [← dd2_mod_eq 2 B (a := 0) (a' := 0) (b := 2) (b' := 0) (c := 4) (c' := 0) rfl rfl rfl]
    exact h1 0 2 4 (by omega) (by omega) (by omega)
  have hB111 : dd2 B 1 1 1 % 2 = 1 := by
    rw [← dd2_mod_eq 2 B (a := 1) (a' := 1) (b := 3) (b' := 1) (c := 5) (c' := 1) rfl rfl rfl]
    exact h1 1 3 5 (by omega) (by omega) (by omega)
  have hB001 : dd2 B 0 0 1 % 2 = 1 := by
    rw [← dd2_mod_eq 2 B (a := 0) (a' := 0) (b := 2) (b' := 0) (c := 1) (c' := 1) rfl rfl rfl]
    exact h1 0 2 1 (by omega) (by omega) (by omega)
  have hB011 : dd2 B 0 1 1 % 2 = 1 := by
    rw [← dd2_mod_eq 2 B (a := 0) (a' := 0) (b := 1) (b' := 1) (c := 3) (c' := 1) rfl rfl rfl]
    exact h1 0 1 3 (by omega) (by omega) (by omega)
  have hF000 : dd2 (pMul (pDeriv B) B) 0 0 0 % 2 = 1 := by
    rw [← dd2_mod_eq 2 _ (a := 0) (a' := 0) (b := 2) (b' := 0) (c := 4) (c' := 0) rfl rfl rfl]
    exact h2 0 2 4 (by omega) (by omega) (by omega)
  have hF111 : dd2 (pMul (pDeriv B) B) 1 1 1 % 2 = 1 := by
    rw [← dd2_mod_eq 2 _ (a := 1) (a' := 1) (b := 3) (b' := 1) (c := 5) (c' := 1) rfl rfl rfl]
    exact h2 1 3 5 (by omega) (by omega) (by omega)
  have hF001 : dd2 (pMul (pDeriv B) B) 0 0 1 % 2 = 1 := by
    rw [← dd2_mod_eq 2 _ (a := 0) (a' := 0) (b := 2) (b' := 0) (c := 1) (c' := 1) rfl rfl rfl]
    exact h2 0 2 1 (by omega) (by omega) (by omega)
  -- Express B at 0 and at 1 via decomp4
  rcases hdec0 : decomp4 B with ⟨c0, c1, c2, c3, q0⟩
  have hBeq0 : PolyEq B (c0 :: c1 :: c2 :: c3 :: q0) := by
    have := decomp4_eq B; rw [hdec0] at this; exact this
  obtain ⟨hv0, hd0, hdd0, hddp0, hdp0⟩ := decomp4_vals c0 c1 c2 c3 q0
  rw [← hBeq0 0] at hv0
  rw [← polyEq_deriv hBeq0 0] at hd0
  rw [← polyEq_dd2 hBeq0] at hdd0
  rw [← polyEq_dd2 (polyEq_deriv hBeq0)] at hddp0
  rw [← polyEq_deriv (polyEq_deriv hBeq0) 0] at hdp0
  rcases hdec1 : decomp4 (pShift1 B) with ⟨d0, d1, d2, d3, q1⟩
  have hBeq1 : PolyEq (pShift1 B) (d0 :: d1 :: d2 :: d3 :: q1) := by
    have := decomp4_eq (pShift1 B); rw [hdec1] at this; exact this
  obtain ⟨h1v0, h1d0, h1dd0, h1ddp0, h1dp0⟩ := decomp4_vals d0 d1 d2 d3 q1
  rw [← hBeq1 0, eval_pShift1] at h1v0
  rw [← polyEq_deriv hBeq1 0, eval_pShift1_deriv] at h1d0
  rw [← polyEq_dd2 hBeq1, dd2_pShift1] at h1dd0
  have h1ddp0' : dd2 (pDeriv (pShift1 B)) 0 0 0 = 3 * d3 := by
    rw [polyEq_dd2 (polyEq_deriv hBeq1)]; exact h1ddp0
  have h1dp0' : eval (pDeriv (pDeriv (pShift1 B))) 0 = 2 * d2 := by
    rw [polyEq_deriv (polyEq_deriv hBeq1) 0]; exact h1dp0
  -- Exact formulas for dd2 B 0 0 1 and dd2 B 0 1 1
  have eq001 : ∀ P : Poly, dd2 P 0 0 1 = eval P 1 - eval P 0 - eval (pDeriv P) 0 := by
    intro P
    have ha := eval_pDiv1 0 P 1
    have hb := eval_pDiv1 0 (pDiv1 0 P) 1
    have hc := eval_pDiv1_self 0 P
    unfold dd2
    grind only
  have eq011 : ∀ P : Poly, dd2 P 0 1 1 = eval (pDeriv P) 1 - (eval P 1 - eval P 0) := by
    intro P
    have ha := eval_pDiv1 0 P 1
    have hb := eval_pDiv1 1 (pDiv1 0 P) 0
    have hc := eval_pDiv1_self 1 (pDiv1 0 P)
    -- Use symmetry via det_eq_dd2? Even simpler: use pShift1 at (0,0,-1) or direct!
    have hshift : dd2 P 0 1 1 = eval (pDeriv P) 1 - eval (pDiv1 0 P) 1 := by
      have h1 := eval_pDiv1 1 P 0
      -- P(1) - P(0) = eval (pDiv1 0 P) 1
      -- Wait: dd2 P 0 1 1 = eval (pDiv1 1 (pDiv1 0 P)) 1 = eval (pDeriv (pDiv1 0 P)) 1
      -- And P(x) - P(0) = x * eval (pDiv1 0 P) x -> differentiate at x=1!
      have hpeq : PolyEq (pSub P [eval P 0]) (pMul [0, 1] (pDiv1 0 P)) := by
        intro x
        simp only [eval_pSub, eval_pMul, eval_cons, eval_nil]
        have := eval_pDiv1 0 P x; grind only
      have hder := polyEq_deriv hpeq 1
      simp only [pSub, eval_pDeriv_pAdd, eval_pDeriv_pScale, eval_pDeriv_pMul,
                 pDeriv, pAdd, eval_cons, eval_nil] at hder
      unfold dd2
      rw [eval_pDiv1_self]
      grind only
    grind only
  have hc2 : c2 % 2 = 1 := by rw [← hdd0]; exact hB000
  have hd2 : d2 % 2 = 1 := by rw [← h1dd0]; exact hB111
  have hrel0 : (d0 - c0 - c1) % 2 = 1 := by
    have := eq001 B; rw [show (1 + 0 : Int) = 1 by decide] at h1v0
    rw [hv0, hd0, h1v0] at this; rw [← this]; exact hB001
  have hrel1 : (d1 - (d0 - c0)) % 2 = 1 := by
    have := eq011 B; rw [show (1 + 0 : Int) = 1 by decide] at h1v0 h1d0
    rw [hv0, h1v0, h1d0] at this; rw [← this]; exact hB011
  -- Force c0 % 2 = d0 % 2 from hF001!
  have hF001_eq := eq001 (pMul (pDeriv B) B)
  rw [eval_pMul, eval_pMul, eval_pDeriv_pMul] at hF001_eq
  rw [show (1 + 0 : Int) = 1 by decide] at h1v0 h1d0
  rw [hv0, hd0, h1v0, h1d0, hdp0] at hF001_eq
  have hpar : c0 % 2 = d0 % 2 := by
    have hmod : (d1 * d0 - c1 * c0 - (2 * (c2 * c0) + c1 * c1)) % 2 = 1 := by
      rw [← show 2 * c2 * c0 = 2 * (c2 * c0) by grind only, ← hF001_eq]; exact hF001
    have hc1_even_if : (d0 - c0) % 2 = 1 → c1 % 2 = 0 ∧ d1 % 2 = 0 := by omega
    by_cases hne : (d0 - c0) % 2 = 1
    · obtain ⟨hc1e, hd1e⟩ := hc1_even_if hne
      have hsq : (c1 * c1) % 2 = 0 := by rw [Int.mul_emod, hc1e]; simp
      have hm1 : (d1 * d0) % 2 = 0 := by rw [Int.mul_emod, hd1e]; simp
      have hm2 : (c1 * c0) % 2 = 0 := by rw [Int.mul_emod, hc1e]; simp
      omega
    · omega
  have hc1 : c1 % 2 = 1 := by omega
  have hd1 : d1 % 2 = 1 := by omega
  -- Split on c0 % 2 = 1 (gives InC1) vs c0 % 2 = 0 (gives InC0)
  by_cases hc0 : c0 % 2 = 1
  · left
    -- Compute dd2 (B' * B) 0 0 0 and 1 1 1 to force c3 % 2 = 0 and d3 % 2 = 0!
    have hF0 : dd2 (pMul (pDeriv B) B) 0 0 0 =
        c1 * c2 + 2 * (c2 * c1) + (3 * c3) * c0 := by
      rw [dd2_pMul, eval_pDiv1_self, eval_pDiv1_self, hv0, hd0, hdd0, hddp0, hdp0]
      grind only
    have hc3 : c3 % 2 = 0 := by
      rw [hF0] at hF000
      have h12 : (c1 * c2) % 2 = 1 := by rw [Int.mul_emod, hc1, hc2]; simp
      have h30 : (3 * c3 * c0) % 2 = c3 % 2 := by
        rw [Int.mul_emod, Int.mul_emod 3 c3, hc0]; omega
      omega
    have hF1_shift : dd2 (pMul (pDeriv (pShift1 B)) (pShift1 B)) 0 0 0 =
        dd2 (pMul (pDeriv B) B) 1 1 1 := by
      have hpeq : PolyEq (pMul (pDeriv (pShift1 B)) (pShift1 B))
          (pShift1 (pMul (pDeriv B) B)) := by
        intro y
        rw [eval_pMul, eval_pShift1_deriv, eval_pShift1, eval_pShift1, eval_pMul]
      rw [polyEq_dd2 hpeq, dd2_pShift1]; rfl
    have h1dd0' : dd2 B 1 1 1 = d2 := by
      rw [show (1 + 0 : Int) = 1 by decide] at h1dd0; exact h1dd0
    have hF1 : dd2 (pMul (pDeriv (pShift1 B)) (pShift1 B)) 0 0 0 =
        d1 * d2 + 2 * (d2 * d1) + (3 * d3) * d0 := by
      rw [dd2_pMul, eval_pDiv1_self, eval_pDiv1_self, eval_pShift1, eval_pShift1_deriv,
          dd2_pShift1, show (1 + 0 : Int) = 1 by decide, h1v0, h1d0, h1ddp0', h1dp0', h1dd0']
      grind only
    have hd3 : d3 % 2 = 0 := by
      rw [← hF1_shift, hF1] at hF111
      have h12 : (d1 * d2) % 2 = 1 := by rw [Int.mul_emod, hd1, hd2]; simp
      have hd0_odd : d0 % 2 = 1 := by omega
      have h30 : (3 * d3 * d0) % 2 = d3 % 2 := by
        rw [Int.mul_emod, Int.mul_emod 3 d3, hd0_odd]; omega
      omega
    -- Apply Bezout CRT mod 2 at degree 4 to (B - B1)!
    have hsub0 : PolyEq (pSub B B1)
        (pAdd (0 :: 0 :: 0 :: 0 :: q0)
          (pScale 2 [(c0 - 1) / 2, (c1 - 1) / 2, (c2 - 1) / 2, c3 / 2])) := by
      intro x
      rw [eval_pSub, hBeq0 x]
      simp only [B1, eval_pAdd, eval_pScale, eval_cons, eval_nil]
      have e0 : c0 - 1 = 2 * ((c0 - 1) / 2) := by omega
      have e1 : c1 - 1 = 2 * ((c1 - 1) / 2) := by omega
      have e2 : c2 - 1 = 2 * ((c2 - 1) / 2) := by omega
      have e3 : c3 = 2 * (c3 / 2) := by omega
      grind only
    have hsub1 : PolyEq (pShift1 (pSub B B1))
        (pAdd (0 :: 0 :: 0 :: 0 :: q1)
          (pScale 2 [(d0 - 3) / 2, (d1 - 3) / 2, (d2 - 1) / 2, d3 / 2])) := by
      intro y
      rw [eval_pShift1, eval_pSub, ← eval_pShift1, hBeq1 y]
      simp only [B1, eval_pAdd, eval_pScale, eval_cons, eval_nil]
      have hd0_odd : d0 % 2 = 1 := by omega
      have e0 : d0 - 3 = 2 * ((d0 - 3) / 2) := by omega
      have e1 : d1 - 3 = 2 * ((d1 - 3) / 2) := by omega
      have e2 : d2 - 1 = 2 * ((d2 - 1) / 2) := by omega
      have e3 : d3 = 2 * (d3 / 2) := by omega
      grind only
    obtain ⟨Q, R, hQR⟩ := bezout_crt_mod2_4 hsub0 hsub1
    refine ⟨Q, R, fun x => ?_⟩
    have hx := hQR x
    simp only [eval_pSub, eval_pAdd] at hx ⊢
    grind only
  · right
    -- c0 % 2 = 0 and d0 % 2 = 0 -> apply Bezout CRT mod 2 at degree 3 to (B - X2X)!
    have hc0e : c0 % 2 = 0 := by omega
    have hd0e : d0 % 2 = 0 := by omega
    have hsub0 : PolyEq (pSub B X2X)
        (pAdd (0 :: 0 :: 0 :: (c3 :: q0))
          (pScale 2 [c0 / 2, (c1 - 1) / 2, (c2 - 1) / 2])) := by
      intro x
      rw [eval_pSub, hBeq0 x]
      simp only [X2X, eval_pAdd, eval_pScale, eval_cons, eval_nil]
      have e0 : c0 = 2 * (c0 / 2) := by omega
      have e1 : c1 - 1 = 2 * ((c1 - 1) / 2) := by omega
      have e2 : c2 - 1 = 2 * ((c2 - 1) / 2) := by omega
      grind only
    have hsub1 : PolyEq (pShift1 (pSub B X2X))
        (pAdd (0 :: 0 :: 0 :: (d3 :: q1))
          (pScale 2 [(d0 - 2) / 2, (d1 - 3) / 2, (d2 - 1) / 2])) := by
      intro y
      rw [eval_pShift1, eval_pSub, ← eval_pShift1, hBeq1 y]
      simp only [X2X, eval_pAdd, eval_pScale, eval_cons, eval_nil]
      have e0 : d0 - 2 = 2 * ((d0 - 2) / 2) := by omega
      have e1 : d1 - 3 = 2 * ((d1 - 3) / 2) := by omega
      have e2 : d2 - 1 = 2 * ((d2 - 1) / 2) := by omega
      grind only
    obtain ⟨Q, R, hQR⟩ := bezout_crt_mod2_3 hsub0 hsub1
    refine ⟨Q, R, fun x => ?_⟩
    have hx := hQR x
    simp only [eval_pSub, eval_pAdd] at hx ⊢
    grind only

/-- **Theorem A1a (Complete Mod-2 Tree Classification — Exact Iff):**
    An integer polynomial `B` satisfies the exact arbitrary-tree 2-adic Vandermonde valuation law
    at step 4 iff `B ∈ C₁ ∪ C₀` (and already the 2 trees `{leaf 1, fork(leaf 1, leaf 1)}` suffice). -/
theorem tree_classification_iff (B : Poly) :
    ExactTreeLaw4 B ↔ InC1 B ∨ InC0 B := by
  constructor
  · intro h
    apply leaf_and_fork_imp_cosets B
    refine ⟨?_, ?_⟩
    · intro a b c
      exact h (.leaf B 0 0) rfl a b c
    · intro a b c
      exact h (.fork (.leaf B 0 0) (.leaf B 0 0)) ⟨rfl, rfl⟩ a b c
  · rintro (h1 | h0) T hT a b c
    · have hT1 : LeavesIn InC1 T := by
        induction T with
        | leaf q k e => subst hT; exact h1
        | fork l r ihl ihr => exact ⟨ihl hT.1, ihr hT.2⟩
      exact tree4_det_inC1 T hT1 a b c
    · have hT0 : LeavesIn InC0 T := by
        induction T with
        | leaf q k e => subst hT; exact h0
        | fork l r ihl ihr => exact ⟨ihl hT.1, ihr hT.2⟩
      exact tree4_det_inC0 T hT0 a b c

/-- **Theorem A1b (Exact Orbit-Gap Classification):**
    Requiring both the tree determinant law and the odd-displacement orbit condition
    `∀ x, eval B x % 2 = 1` uniquely isolates the single ideal coset
    `C₁ = 1 + x + x² + x⁴(x+1)⁴ ℤ[x] + 2ℤ[x]`. -/
theorem orbit_classification_iff (B : Poly) :
    (ExactTreeLaw4 B ∧ ∀ x : Int, eval B x % 2 = 1) ↔ InC1 B := by
  constructor
  · rintro ⟨hT, hodd⟩
    rcases (tree_classification_iff B).mp hT with h1 | h0
    · exact h1
    · obtain ⟨q, r, hB⟩ := h0
      have h0ev := hodd 0
      have hx := hB 0
      simp only [X2X, X3, eval_pAdd, eval_pMul, eval_pScale, eval_cons, eval_nil] at hx
      omega
  · intro h1
    refine ⟨(tree_classification_iff B).mpr (.inl h1), fun x => ?_⟩
    obtain ⟨q, r, hB⟩ := h1
    have hx := hB x
    have hev := eval_X2X_even x
    have hB1 : eval B1 x % 2 = 1 := by
      have hf : eval B1 x = 1 + eval X2X x := by
        simp only [B1, X2X, eval_cons, eval_nil]; grind only
      rw [hf]; omega
    have hX4 : eval (pMul X4 q) x % 2 = 0 := by
      have hf : eval (pMul X4 q) x = eval X2X x * (eval X3 x * eval q x) := by
        simp only [X4, eval_pMul]; grind only
      rw [hf, Int.mul_emod, hev]; simp
    rw [hx, eval_pAdd, eval_pAdd, eval_pScale]
    omega

/-- Explicit sharp refutation of the `x³(x+1)³` conjecture:
    `B_bad = 1 + x + x² + x³(x+1)³` has odd `dd2` on a single leaf yet fails `fork(leaf, leaf)`
    at `(0, 2, 4)` (`v₂ = 9` vs expected `4 + 4 = 8`). -/
def B_bad : Poly := pAdd B1 X3

theorem B_bad_not_inC1 : ¬ InC1 B_bad := by
  intro h
  obtain ⟨q, r, hq⟩ := h
  have hdiff : PolyEq X3 (pAdd (pMul X4 q) (pScale 2 r)) := by
    intro x
    have hx := hq x
    simp only [B_bad, eval_pAdd] at hx ⊢
    grind only
  have hd := polyEq_dd2 (polyEq_deriv hdiff) 0 0 0
  have hL : dd2 (pDeriv X3) 0 0 0 = 3 := by decide
  have hR : dd2 (pDeriv (pAdd (pMul X4 q) (pScale 2 r))) 0 0 0 % 2 = 0 := by
    have hI4 : InI4 (pDeriv (pAdd (pMul X4 q) (pScale 2 r))) :=
      inI4_deriv ⟨q, r, fun _ => rfl⟩
    exact dd2_inI3_even (inI4_imp_inI3 hI4) 0 0 0
  rw [hL] at hd
  omega

theorem B_bad_fork_jump :
    det (Dstep 4 (.fork (.leaf B_bad 0 0) (.leaf B_bad 0 0))) 0 2 4 =
      2 ^ 9 * 17057544865964825780476881 := by
  simp only [det, Dstep, leafLen, iterPoly, Fstep, eval_pSub, eval_pComp, eval_pAdd, eval_pScale]
  decide

/-- Explicit witness outside `𝔽₂[x²]` that STILL satisfies all trees and orbit law:
    `B_nonsq = 1 + x + x² + x⁵ + x⁹ = 1 + x + x² + x · x⁴(x+1)⁴ ∈ C₁`. -/
def B_nonsq : Poly := [1, 1, 1, 0, 0, 1, 0, 0, 0, 1]

theorem B_nonsq_inC1 : InC1 B_nonsq := by
  refine ⟨[0, 1], [0, 0, 0, 0, 0, 0, -2, -3, -2], fun x => ?_⟩
  simp only [B_nonsq, B1, X4, X3, X2X, eval_pAdd, eval_pMul, eval_pScale, eval_cons, eval_nil]
  grind only

/-! ## Section 4: Theorem A2 — Exact Step-2 Odd-Leaf Dichotomy -/

def W2 : Tree → Nat
  | .leaf _ _ e => 1 + e
  | .fork l r => W2 l + W2 r

def AllOdd : Tree → Prop
  | .leaf _ _ e => e = 0
  | .fork l r => AllOdd l ∧ AllOdd r

def HasEven : Tree → Prop
  | .leaf _ _ e => 0 < e
  | .fork l r => HasEven l ∨ HasEven r

theorem not_allOdd_iff_hasEven (T : Tree) : ¬ AllOdd T ↔ HasEven T := by
  induction T with
  | leaf _ _ e => simp [AllOdd, HasEven]; omega
  | fork l r ihl ihr =>
    simp only [AllOdd, HasEven]
    constructor
    · intro h
      by_cases hl : AllOdd l
      · exact .inr (ihr.mp (fun hr => h ⟨hl, hr⟩))
      · exact .inl (ihl.mp hl)
    · rintro (hl | hr) ⟨al, ar⟩
      · exact ihl.mpr hl al
      · exact ihr.mpr hr ar

private theorem eval_Fstep (s : Int) (p : Poly) (x : Int) :
    eval (Fstep s p) x = x + s * eval p x := by
  simp only [Fstep, eval_pAdd, eval_pScale, eval_cons, eval_nil]; grind only

private theorem eval_iterPoly_two (f : Poly) (x : Int) :
    eval (iterPoly f 2) x = eval f (eval f x) := by
  simp only [iterPoly, eval_pComp, eval_cons, eval_nil]
  have : 0 + x * (1 + x * 0) = x := by grind only
  rw [this]

/-- At step size `2`, iterating ANY polynomial `p` an even number of times yields `x + 4 * G(x)`. -/
theorem step2_iter_even (p : Poly) (m : Nat) :
    ∃ G : Poly, PolyEq (pSub (iterPoly (Fstep 2 p) (2 * m)) [0, 1]) (pScale 4 G) := by
  induction m with
  | zero => exact ⟨[], fun x => by simp [iterPoly]⟩
  | succ m ih =>
    obtain ⟨G, hG⟩ := ih
    have h2 : ∃ H : Poly, PolyEq (pSub (iterPoly (Fstep 2 p) 2) [0, 1]) (pScale 4 H) := by
      let H := pAdd p (pMul p (pAdd (pDeriv p) (pScale 2 (pMul p (pTaylor2 (pScale 2 p) p)))))
      refine ⟨H, fun x => ?_⟩
      rw [eval_pSub, eval_iterPoly_two, eval_Fstep, eval_Fstep]
      have ht := eval_pTaylor2 (pScale 2 p) p x
      simp only [eval_pScale] at ht
      rw [ht]
      simp only [H, eval_pAdd, eval_pMul, eval_pScale, eval_cons, eval_nil]
      grind only
    obtain ⟨H, hH⟩ := h2
    refine ⟨pAdd G (pComp H (pAdd [0, 1] (pScale 4 G))), fun x => ?_⟩
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, eval_pSub, eval_iterPoly_add]
    have h1 := hG x
    have h3 := hH (eval (iterPoly (Fstep 2 p) (2 * m)) x)
    simp only [eval_pSub, eval_pComp, eval_pAdd, eval_pScale, eval_cons, eval_nil] at h1 h3 ⊢
    have harg : eval (iterPoly (Fstep 2 p) (2 * m)) x = 0 + x * (1 + x * 0) + 4 * eval G x := by
      grind only
    rw [harg] at h3
    grind only

/-- For ANY odd iteration count `2k+1`, step-2 leaf displacement stays in `2 * (p + 2*ℤ[x])`. -/
theorem step2_odd_leaf (p : Poly) (k : Nat) :
    ∃ r : Poly,
      PolyEq (pSub (iterPoly (Fstep 2 p) (leafLen k 0)) [0, 1])
        (pScale 2 (pAdd p (pScale 2 r))) := by
  obtain ⟨G, hG⟩ := step2_iter_even p k
  let r := pAdd G (pAdd (pScale 2 (pMul G (pDeriv p)))
             (pScale 8 (pMul (pMul G G) (pTaylor2 (pScale 4 G) p))))
  refine ⟨r, fun x => ?_⟩
  simp only [leafLen, Nat.pow_zero, Nat.mul_one]
  rw [eval_pSub, eval_iterPoly_add]
  have h1 := hG x
  simp only [eval_pSub, eval_pScale, eval_cons, eval_nil] at h1
  have harg : eval (iterPoly (Fstep 2 p) (2 * k)) x = x + 4 * eval G x := by grind only
  rw [harg]
  simp only [iterPoly, eval_pComp, eval_cons, eval_nil]
  have harg2 : 0 + (x + 4 * eval G x) * (1 + (x + 4 * eval G x) * 0) = x + 4 * eval G x := by
    grind only
  rw [harg2, eval_Fstep]
  have ht := eval_pTaylor2 (pScale 4 G) p x
  simp only [eval_pScale] at ht
  rw [ht]
  simp only [r, eval_pAdd, eval_pScale, eval_pMul]
  grind only

/-- Step-2 double-step cancellation: for `p ∈ C₁`, `F₂^{∘2}(x) - x ∈ 4 * I₄`. -/
theorem step2_twice_inI4 {p : Poly} (hp : InC1 p) :
    ∃ K : Poly, InI4 K ∧
      PolyEq (pSub (iterPoly (Fstep 2 p) 2) [0, 1]) (pScale 4 K) := by
  obtain ⟨q, r, hpeq⟩ := hp
  have h1p : InI4 (pAdd [1] (pDeriv p)) := by
    have hI4_xq : InI4 (pDeriv (pMul X4 q)) := inI4_deriv ⟨q, [], fun x => by simp⟩
    obtain ⟨a, b, hab⟩ := hI4_xq
    refine ⟨a, pAdd (pAdd [1, 1] b) (pDeriv r), fun x => ?_⟩
    rw [eval_pAdd, polyEq_deriv hpeq x, eval_pDeriv_pAdd, eval_pDeriv_pAdd,
        eval_pDeriv_B1, eval_pDeriv_pScale]
    have hx := hab x
    simp only [eval_pAdd, eval_pScale, eval_cons, eval_nil] at hx ⊢
    grind only
  let K := pAdd (pMul p (pAdd [1] (pDeriv p)))
             (pScale 2 (pMul (pMul p p) (pTaylor2 (pScale 2 p) p)))
  refine ⟨K, inI4_add (inI4_mul_left h1p) (inI4_even _), fun x => ?_⟩
  rw [eval_pSub, eval_iterPoly_two, eval_Fstep, eval_Fstep]
  have ht := eval_pTaylor2 (pScale 2 p) p x
  simp only [eval_pScale] at ht
  rw [ht]
  simp only [K, eval_pAdd, eval_pMul, eval_pScale, eval_cons, eval_nil]
  grind only

/-- Step-2 double-step cancellation: for `p ∈ C₀`, `F₂^{∘2}(x) - x ∈ 4 * I₃`. -/
theorem step2_twice_inI3 {p : Poly} (hp : InC0 p) :
    ∃ K : Poly, InI3 K ∧
      PolyEq (pSub (iterPoly (Fstep 2 p) 2) [0, 1]) (pScale 4 K) := by
  obtain ⟨q, r, hpeq⟩ := hp
  have hprod : InI3 (pMul p (pAdd [1] (pDeriv p))) := by
    let u := pAdd [1] (pMul (pMul X2X X2X) q)
    let Q := pAdd (pMul u (pMul (pScale 3 [1, 2]) q)) (pMul p (pDeriv q))
    let R := pAdd (pMul p (pAdd [1, 1] (pDeriv r)))
               (pMul r (pMul (pScale 3 (pMul (pMul X2X X2X) [1, 2])) q))
    refine ⟨Q, R, fun x => ?_⟩
    rw [eval_pMul, eval_pAdd, polyEq_deriv hpeq x, eval_pDeriv_pAdd, eval_pDeriv_pAdd,
        eval_pDeriv_X2X, eval_pDeriv_pMul, eval_pDeriv_X3, eval_pDeriv_pScale]
    have hpx := hpeq x
    simp only [Q, R, u, X3, eval_pAdd, eval_pMul, eval_pScale, eval_cons, eval_nil] at hpx ⊢
    grind only
  let K := pAdd (pMul p (pAdd [1] (pDeriv p)))
             (pScale 2 (pMul (pMul p p) (pTaylor2 (pScale 2 p) p)))
  refine ⟨K, inI3_add hprod (inI3_even _), fun x => ?_⟩
  rw [eval_pSub, eval_iterPoly_two, eval_Fstep, eval_Fstep]
  have ht := eval_pTaylor2 (pScale 2 p) p x
  simp only [eval_pScale] at ht
  rw [ht]
  simp only [K, eval_pAdd, eval_pMul, eval_pScale, eval_cons, eval_nil]
  grind only

/-- Lifting an ideal displacement `G(x) = x + 4*K(x)` (`K ∈ I₄`) to `m = (2k+1)2^e` gives
    `G^{∘m}(x) - x ∈ 2^{2+e} * I₄`. -/
theorem lift4_ideal_inI4 {G K : Poly} (hK : InI4 K)
    (hG : PolyEq (pSub G [0, 1]) (pScale 4 K)) (k e : Nat) :
    ∃ Q : Poly, InI4 Q ∧
      PolyEq (pSub (iterPoly G (leafLen k e)) [0, 1]) (pScale (2 ^ (2 + e)) Q) := by
  have hstep : ∀ n (t : Int),
      (∃ q, InI4 q ∧ PolyEq (pSub (iterPoly G n) [0, 1]) (pScale (4 * t) q)) →
      ∃ q', InI4 q' ∧
        PolyEq (pSub (iterPoly G (n + n)) [0, 1]) (pScale (4 * (2 * t)) q') := by
    intro n t ⟨q, hq, heq⟩
    obtain ⟨w, hw, hdiff⟩ := shift_diff_inI4_any (k := q) hq (2 * t)
    refine ⟨pAdd q (pScale (2 * t) w), ?_, fun x => ?_⟩
    · exact inI4_add hq (inI4_scale (2 * t) hw)
    · rw [eval_pSub, eval_iterPoly_add]
      have h1 := heq x
      have h2 := heq (eval (iterPoly G n) x)
      have h3 := hdiff x
      simp only [eval_pSub, eval_pComp, eval_pAdd, eval_pScale, eval_cons, eval_nil] at h1 h2 h3 ⊢
      have harg : eval (iterPoly G n) x = 0 + x * (1 + x * 0) + 2 * (2 * t) * eval q x := by
        grind only
      rw [harg] at h2
      grind only
  change ∃ Q, InI4 Q ∧
    PolyEq (pSub (iterPoly G ((2 * k + 1) * 2 ^ e)) [0, 1]) (pScale (2 ^ (2 + e)) Q)
  induction e with
  | zero =>
    simp only [Nat.pow_zero, Nat.mul_one, Nat.add_zero]
    have hone : ∃ q, InI4 q ∧ PolyEq (pSub (iterPoly G 1) [0, 1]) (pScale (4 * 1) q) := by
      refine ⟨K, hK, fun x => ?_⟩
      have hx := hG x
      simp only [iterPoly, eval_pSub, eval_pComp, eval_pScale, eval_cons, eval_nil] at hx ⊢
      grind only
    have htwo := hstep 1 1 hone
    induction k with
    | zero =>
      obtain ⟨q, hq, heq⟩ := hone
      exact ⟨q, hq, fun x => by have := heq x; simp only [eval_pScale] at this ⊢; grind only⟩
    | succ k ih =>
      obtain ⟨q, hq, heq⟩ := ih
      obtain ⟨s, hs, h2⟩ := htwo
      obtain ⟨w, hw, hdiff⟩ := shift_diff_inI4_any (k := q) hs 2
      refine ⟨pAdd q (pAdd (pScale 2 s) (pScale 8 w)), ?_, fun x => ?_⟩
      · exact inI4_add hq (inI4_add (inI4_even s) (inI4_scale 8 hw))
      · rw [show 2 * (k + 1) + 1 = (2 * k + 1) + (1 + 1) by omega, eval_pSub, eval_iterPoly_add]
        have h1 := heq x
        have h3 := h2 (eval (iterPoly G (2 * k + 1)) x)
        have h4 := hdiff x
        simp only [eval_pSub, eval_pComp, eval_pAdd, eval_pScale, eval_cons, eval_nil]
          at h1 h3 h4 ⊢
        have harg : eval (iterPoly G (2 * k + 1)) x = 0 + x * (1 + x * 0) + 2 * 2 * eval q x := by
          grind only
        rw [harg] at h3
        grind only
  | succ e ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_two]
    obtain ⟨q, hq, heq⟩ := ih
    have h4 : PolyEq (pSub (iterPoly G ((2 * k + 1) * 2 ^ e)) [0, 1])
        (pScale (4 * (2 : Int) ^ e) q) := by
      intro x; have hx := heq x
      simp only [eval_pScale] at hx ⊢; rw [hx, Int.pow_add]; grind only
    obtain ⟨q', hq', heq'⟩ := hstep _ ((2 : Int) ^ e) ⟨q, hq, h4⟩
    refine ⟨q', hq', fun x => ?_⟩
    have hx := heq' x; simp only [eval_pScale] at hx ⊢
    rw [hx, show 2 + (e + 1) = (2 + e) + 1 by omega, Int.pow_succ, Int.pow_add]
    grind only

theorem lift4_ideal_inI3 {G K : Poly} (hK : InI3 K)
    (hG : PolyEq (pSub G [0, 1]) (pScale 4 K)) (k e : Nat) :
    ∃ Q : Poly, InI3 Q ∧
      PolyEq (pSub (iterPoly G (leafLen k e)) [0, 1]) (pScale (2 ^ (2 + e)) Q) := by
  have hstep : ∀ n (t : Int),
      (∃ q, InI3 q ∧ PolyEq (pSub (iterPoly G n) [0, 1]) (pScale (4 * t) q)) →
      ∃ q', InI3 q' ∧
        PolyEq (pSub (iterPoly G (n + n)) [0, 1]) (pScale (4 * (2 * t)) q') := by
    intro n t ⟨q, hq, heq⟩
    obtain ⟨w, hw, hdiff⟩ := shift_diff_any_inI3 (p := q) hq (2 * t)
    refine ⟨pAdd q (pScale (2 * t) w), ?_, fun x => ?_⟩
    · exact inI3_add hq (inI3_scale (2 * t) hw)
    · rw [eval_pSub, eval_iterPoly_add]
      have h1 := heq x
      have h2 := heq (eval (iterPoly G n) x)
      have h3 := hdiff x
      simp only [eval_pSub, eval_pComp, eval_pAdd, eval_pScale, eval_cons, eval_nil] at h1 h2 h3 ⊢
      have harg : eval (iterPoly G n) x = 0 + x * (1 + x * 0) + 2 * (2 * t) * eval q x := by
        grind only
      rw [harg] at h2
      grind only
  change ∃ Q, InI3 Q ∧
    PolyEq (pSub (iterPoly G ((2 * k + 1) * 2 ^ e)) [0, 1]) (pScale (2 ^ (2 + e)) Q)
  induction e with
  | zero =>
    simp only [Nat.pow_zero, Nat.mul_one, Nat.add_zero]
    have hone : ∃ q, InI3 q ∧ PolyEq (pSub (iterPoly G 1) [0, 1]) (pScale (4 * 1) q) := by
      refine ⟨K, hK, fun x => ?_⟩
      have hx := hG x
      simp only [iterPoly, eval_pSub, eval_pComp, eval_pScale, eval_cons, eval_nil] at hx ⊢
      grind only
    have htwo := hstep 1 1 hone
    induction k with
    | zero =>
      obtain ⟨q, hq, heq⟩ := hone
      exact ⟨q, hq, fun x => by have := heq x; simp only [eval_pScale] at this ⊢; grind only⟩
    | succ k ih =>
      obtain ⟨q, hq, heq⟩ := ih
      obtain ⟨s, hs, h2⟩ := htwo
      obtain ⟨w, hw, hdiff⟩ := shift_diff_any_inI3 (p := s) hq 2
      refine ⟨pAdd q (pAdd (pScale 2 s) (pScale 8 w)), ?_, fun x => ?_⟩
      · exact inI3_add hq (inI3_add (inI3_even s) (inI3_scale 8 hw))
      · rw [show 2 * (k + 1) + 1 = (2 * k + 1) + (1 + 1) by omega, eval_pSub, eval_iterPoly_add]
        have h1 := heq x
        have h3 := h2 (eval (iterPoly G (2 * k + 1)) x)
        have h4 := hdiff x
        simp only [eval_pSub, eval_pComp, eval_pAdd, eval_pScale, eval_cons, eval_nil]
          at h1 h3 h4 ⊢
        have harg : eval (iterPoly G (2 * k + 1)) x = 0 + x * (1 + x * 0) + 2 * 2 * eval q x := by
          grind only
        rw [harg] at h3
        grind only
  | succ e ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_two]
    obtain ⟨q, hq, heq⟩ := ih
    have h4 : PolyEq (pSub (iterPoly G ((2 * k + 1) * 2 ^ e)) [0, 1])
        (pScale (4 * (2 : Int) ^ e) q) := by
      intro x; have hx := heq x
      simp only [eval_pScale] at hx ⊢; rw [hx, Int.pow_add]; grind only
    obtain ⟨q', hq', heq'⟩ := hstep _ ((2 : Int) ^ e) ⟨q, hq, h4⟩
    refine ⟨q', hq', fun x => ?_⟩
    have hx := heq' x; simp only [eval_pScale] at hx ⊢
    rw [hx, show 2 + (e + 1) = (2 + e) + 1 by omega, Int.pow_succ, Int.pow_add]
    grind only

theorem eval_iterPoly_mul (f : Poly) (a b : Nat) (x : Int) :
    eval (iterPoly (iterPoly f a) b) x = eval (iterPoly f (a * b)) x := by
  induction b with
  | zero => simp [iterPoly]
  | succ b ih =>
    rw [iterPoly, eval_pComp, ih, Nat.mul_succ, eval_iterPoly_add]

theorem W2_pos (T : Tree) : 1 ≤ W2 T := by
  induction T with
  | leaf _ _ _ => simp [W2]
  | fork _ _ ihl ihr => simp [W2]; omega

/-- Simultaneous step-2 tree normal form for `InC1` leaves:
    - If `AllOdd T`, `D₂(T) ∈ 2^{W₂(T)} C₁`;
    - If `HasEven T`, `D₂(T) ∈ 2^{W₂(T)} I₄`. -/
theorem step2_tree_norm_inC1 (T : Tree) (hT : LeavesIn InC1 T) :
    (AllOdd T → ∃ q : Poly, InC1 q ∧ PolyEq (Dstep 2 T) (pScale (2 ^ W2 T) q)) ∧
    (HasEven T → ∃ q : Poly, InI4 q ∧ PolyEq (Dstep 2 T) (pScale (2 ^ W2 T) q)) := by
  induction T with
  | leaf p k e =>
    constructor
    · intro hodd
      subst hodd
      obtain ⟨r, hr⟩ := step2_odd_leaf p k
      refine ⟨pAdd p (pScale 2 r), inC1_add_even hT r, fun x => ?_⟩
      simpa [Dstep, W2] using hr x
    · intro hev
      obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by unfold HasEven at hev; omega⟩
      obtain ⟨K, hK, h2⟩ := step2_twice_inI4 hT
      obtain ⟨Q, hQ, hQeq⟩ := lift4_ideal_inI4 hK h2 k e'
      refine ⟨Q, hQ, fun x => ?_⟩
      have hlen : leafLen k (e' + 1) = 2 * leafLen k e' := by
        unfold leafLen; rw [Nat.pow_succ]; grind only
      have hx := hQeq x
      simp only [Dstep, W2, eval_pSub, eval_pScale, eval_cons, eval_nil] at hx ⊢
      rw [hlen, ← eval_iterPoly_mul, show 1 + (e' + 1) = 2 + e' by omega]
      exact hx
  | fork l r ihl ihr =>
    obtain ⟨hlo, hle⟩ := ihl hT.1
    obtain ⟨hro, hre⟩ := ihr hT.2
    have hwr : 1 ≤ W2 r := W2_pos r
    have h2r : (2 : Int) ^ W2 r = 2 * (2 : Int) ^ (W2 r - 1) := by
      rw [← Int.pow_succ', show W2 r - 1 + 1 = W2 r by omega]
    constructor
    · rintro ⟨ol, or_⟩
      obtain ⟨ql, hql, hel⟩ := hlo ol
      obtain ⟨qr, hqr, her⟩ := hro or_
      obtain ⟨w, hw, hdiff⟩ := shift_diff_inC1 hql hqr ((2 : Int) ^ (W2 r - 1))
      refine ⟨w, hw, fun x => ?_⟩
      rw [Dstep, eval_pSub, eval_pComp, eval_pAdd, hel, hel, her, h2r]
      have hd := hdiff x
      simp only [eval_pSub, eval_pComp, eval_pAdd, eval_pScale, eval_cons, eval_nil] at hd
      simp only [W2, eval_pScale, eval_cons, eval_nil]
      rw [Int.pow_add, h2r]; grind only
    · intro hev
      have hcomb : ∀ ql qr (hel : PolyEq (Dstep 2 l) (pScale (2 ^ W2 l) ql))
          (her : PolyEq (Dstep 2 r) (pScale (2 ^ W2 r) qr)),
          (InI4 ql ∨ InI4 qr) →
          ∃ w : Poly, InI4 w ∧ PolyEq (Dstep 2 (.fork l r)) (pScale (2 ^ W2 (.fork l r)) w) := by
        intro ql qr hel her hside
        have hstep : ∃ w : Poly, InI4 w ∧
            PolyEq (pSub (pComp ql (pAdd [0, 1] (pScale (2 * (2 : Int) ^ (W2 r - 1)) qr))) ql)
              (pScale (2 * (2 : Int) ^ (W2 r - 1)) w) := by
          rcases hside with hil | hir
          · exact shift_diff_inI4_any hil ((2 : Int) ^ (W2 r - 1))
          · exact shift_diff_any_inI4 hir ((2 : Int) ^ (W2 r - 1))
        obtain ⟨w, hw, hdiff⟩ := hstep
        refine ⟨w, hw, fun x => ?_⟩
        rw [Dstep, eval_pSub, eval_pComp, eval_pAdd, hel, hel, her, h2r]
        have hd := hdiff x
        simp only [eval_pSub, eval_pComp, eval_pAdd, eval_pScale, eval_cons, eval_nil] at hd
        simp only [W2, eval_pScale, eval_cons, eval_nil]
        rw [Int.pow_add, h2r]; grind only
      rcases hev with el | er
      · obtain ⟨ql, hql, hel⟩ := hle el
        by_cases hr : AllOdd r
        · obtain ⟨qr, _, her⟩ := hro hr
          exact hcomb ql qr hel her (.inl hql)
        · obtain ⟨qr, hqr, her⟩ := hre ((not_allOdd_iff_hasEven r).mp hr)
          exact hcomb ql qr hel her (.inl hql)
      · obtain ⟨qr, hqr, her⟩ := hre er
        by_cases hl : AllOdd l
        · obtain ⟨ql, _, hel⟩ := hlo hl
          exact hcomb ql qr hel her (.inr hqr)
        · obtain ⟨ql, hql, hel⟩ := hle ((not_allOdd_iff_hasEven l).mp hl)
          exact hcomb ql qr hel her (.inr hqr)

/-- Simultaneous step-2 tree normal form for `InC0` leaves:
    - If `AllOdd T`, `D₂(T) ∈ 2^{W₂(T)} C₀`;
    - If `HasEven T`, `D₂(T) ∈ 2^{W₂(T)} I₃`. -/
theorem step2_tree_norm_inC0 (T : Tree) (hT : LeavesIn InC0 T) :
    (AllOdd T → ∃ q : Poly, InC0 q ∧ PolyEq (Dstep 2 T) (pScale (2 ^ W2 T) q)) ∧
    (HasEven T → ∃ q : Poly, InI3 q ∧ PolyEq (Dstep 2 T) (pScale (2 ^ W2 T) q)) := by
  induction T with
  | leaf p k e =>
    constructor
    · intro hodd
      subst hodd
      obtain ⟨r, hr⟩ := step2_odd_leaf p k
      refine ⟨pAdd p (pScale 2 r), inC0_add_even hT r, fun x => ?_⟩
      simpa [Dstep, W2] using hr x
    · intro hev
      obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by unfold HasEven at hev; omega⟩
      obtain ⟨K, hK, h2⟩ := step2_twice_inI3 hT
      obtain ⟨Q, hQ, hQeq⟩ := lift4_ideal_inI3 hK h2 k e'
      refine ⟨Q, hQ, fun x => ?_⟩
      have hlen : leafLen k (e' + 1) = 2 * leafLen k e' := by
        unfold leafLen; rw [Nat.pow_succ]; grind only
      have hx := hQeq x
      simp only [Dstep, W2, eval_pSub, eval_pScale, eval_cons, eval_nil] at hx ⊢
      rw [hlen, ← eval_iterPoly_mul, show 1 + (e' + 1) = 2 + e' by omega]
      exact hx
  | fork l r ihl ihr =>
    obtain ⟨hlo, hle⟩ := ihl hT.1
    obtain ⟨hro, hre⟩ := ihr hT.2
    have hwr : 1 ≤ W2 r := W2_pos r
    have h2r : (2 : Int) ^ W2 r = 2 * (2 : Int) ^ (W2 r - 1) := by
      rw [← Int.pow_succ', show W2 r - 1 + 1 = W2 r by omega]
    constructor
    · rintro ⟨ol, or_⟩
      obtain ⟨ql, hql, hel⟩ := hlo ol
      obtain ⟨qr, hqr, her⟩ := hro or_
      obtain ⟨w, hw, hdiff⟩ := shift_diff_inC0 hql hqr ((2 : Int) ^ (W2 r - 1))
      refine ⟨w, hw, fun x => ?_⟩
      rw [Dstep, eval_pSub, eval_pComp, eval_pAdd, hel, hel, her, h2r]
      have hd := hdiff x
      simp only [eval_pSub, eval_pComp, eval_pAdd, eval_pScale, eval_cons, eval_nil] at hd
      simp only [W2, eval_pScale, eval_cons, eval_nil]
      rw [Int.pow_add, h2r]; grind only
    · intro hev
      have finish : ∀ ql qr w (hw : InI3 w)
          (hel : PolyEq (Dstep 2 l) (pScale (2 ^ W2 l) ql))
          (her : PolyEq (Dstep 2 r) (pScale (2 ^ W2 r) qr))
          (hdiff : PolyEq (pSub (pComp ql (pAdd [0, 1] (pScale (2 * (2 : Int) ^ (W2 r - 1)) qr))) ql)
              (pScale (2 * (2 : Int) ^ (W2 r - 1)) w)),
          ∃ w' : Poly, InI3 w' ∧ PolyEq (Dstep 2 (.fork l r)) (pScale (2 ^ W2 (.fork l r)) w') := by
        intro ql qr w hw hel her hdiff
        refine ⟨w, hw, fun x => ?_⟩
        rw [Dstep, eval_pSub, eval_pComp, eval_pAdd, hel, hel, her, h2r]
        have hd := hdiff x
        simp only [eval_pSub, eval_pComp, eval_pAdd, eval_pScale, eval_cons, eval_nil] at hd
        simp only [W2, eval_pScale, eval_cons, eval_nil]
        rw [Int.pow_add, h2r]; grind only
      rcases hev with el | er
      · obtain ⟨ql, hql, hel⟩ := hle el
        by_cases hr : AllOdd r
        · obtain ⟨qr, hqr, her⟩ := hro hr
          obtain ⟨w, hw, hd⟩ := shift_diff_inI3_inC0 hql hqr ((2 : Int) ^ (W2 r - 1))
          exact finish ql qr w hw hel her hd
        · obtain ⟨qr, hqr, her⟩ := hre ((not_allOdd_iff_hasEven r).mp hr)
          obtain ⟨w, hw, hd⟩ := shift_diff_any_inI3 (p := ql) hqr ((2 : Int) ^ (W2 r - 1))
          exact finish ql qr w hw hel her hd
      · obtain ⟨qr, hqr, her⟩ := hre er
        by_cases hl : AllOdd l
        · obtain ⟨ql, _, hel⟩ := hlo hl
          obtain ⟨w, hw, hd⟩ := shift_diff_any_inI3 (p := ql) hqr ((2 : Int) ^ (W2 r - 1))
          exact finish ql qr w hw hel her hd
        · obtain ⟨ql, _, hel⟩ := hle ((not_allOdd_iff_hasEven l).mp hl)
          obtain ⟨w, hw, hd⟩ := shift_diff_any_inI3 (p := ql) hqr ((2 : Int) ^ (W2 r - 1))
          exact finish ql qr w hw hel her hd

/-- **Theorem A2 (Exact Step-2 Odd-Leaf Dichotomy — Exact Iff):**
    For any finite ordered binary tree `T` with independent leaves in `C₁` (or all in `C₀`):
    - If `AllOdd T`, then `M_T^{(2)}(a,b,c) = 2^{W₂(T)} Δ (1 + 2z)` for all `(a,b,c)`;
    - If `HasEven T`, then `2^{W₂(T) + 1} Δ ∣ M_T^{(2)}(a,b,c)` for all `(a,b,c)`.
    Hence the exact step-2 tree valuation law holds IF AND ONLY IF every leaf count is odd. -/
theorem step2_dichotomy_iff (T : Tree) (hT : LeavesIn InC1 T ∨ LeavesIn InC0 T) :
    (∀ a b c : Int, ∃ z : Int, det (Dstep 2 T) a b c = 2 ^ W2 T * vand a b c * (1 + 2 * z)) ↔
      AllOdd T := by
  constructor
  · intro hlaw
    apply Classical.byContradiction
    intro hnot
    have hev : HasEven T := (not_allOdd_iff_hasEven T).mp hnot
    have hI3 : ∃ q : Poly, InI3 q ∧ PolyEq (Dstep 2 T) (pScale (2 ^ W2 T) q) := by
      rcases hT with h1 | h0
      · obtain ⟨q, hq, heq⟩ := (step2_tree_norm_inC1 T h1).2 hev
        exact ⟨q, inI4_imp_inI3 hq, heq⟩
      · exact (step2_tree_norm_inC0 T h0).2 hev
    obtain ⟨q, hq, heq⟩ := hI3
    obtain ⟨z, hz⟩ := hlaw 0 1 2
    rw [det_eq_dd2, polyEq_dd2 heq, dd2_pScale] at hz
    have hv : (2 : Int) ^ W2 T * vand 0 1 2 ≠ 0 := by
      have h2 : (2 : Int) ^ W2 T ≠ 0 := by
        induction W2 T with
        | zero => decide
        | succ n ih => rw [Int.pow_succ]; exact Int.mul_ne_zero ih (by decide)
      exact Int.mul_ne_zero h2 (by unfold vand; decide)
    have heq2 : dd2 q 0 1 2 = 1 + 2 * z :=
      Int.eq_of_mul_eq_mul_left hv (by grind only)
    have hqev := dd2_inI3_even hq 0 1 2
    omega
  · intro hodd a b c
    rcases hT with h1 | h0
    · obtain ⟨q, hq, heq⟩ := (step2_tree_norm_inC1 T h1).1 hodd
      have hqodd := dd2_inC1_odd hq a b c
      refine ⟨dd2 q a b c / 2, ?_⟩
      rw [det_eq_dd2, polyEq_dd2 heq, dd2_pScale]; grind only
    · obtain ⟨q, hq, heq⟩ := (step2_tree_norm_inC0 T h0).1 hodd
      have hqodd := dd2_inC0_odd hq a b c
      refine ⟨dd2 q a b c / 2, ?_⟩
      rw [det_eq_dd2, polyEq_dd2 heq, dd2_pScale]; grind only

theorem step2_even_universal_jump (T : Tree) (hT : LeavesIn InC1 T ∨ LeavesIn InC0 T)
    (hev : HasEven T) (a b c : Int) :
    2 ^ (W2 T + 1) * vand a b c ∣ det (Dstep 2 T) a b c := by
  have hI3 : ∃ q : Poly, InI3 q ∧ PolyEq (Dstep 2 T) (pScale (2 ^ W2 T) q) := by
    rcases hT with h1 | h0
    · obtain ⟨q, hq, heq⟩ := (step2_tree_norm_inC1 T h1).2 hev
      exact ⟨q, inI4_imp_inI3 hq, heq⟩
    · exact (step2_tree_norm_inC0 T h0).2 hev
  obtain ⟨q, hq, heq⟩ := hI3
  have hqev := dd2_inI3_even hq a b c
  refine ⟨dd2 q a b c / 2, ?_⟩
  rw [det_eq_dd2, polyEq_dd2 heq, dd2_pScale, Int.pow_succ]
  grind only

/-! ## Section 5: Theorem A3 — Odd-Prime Impossibility / 2-Adic Uniqueness -/

def IsPrimeInt (p : Int) : Prop :=
  2 ≤ p ∧ ∀ x y : Int, p ∣ x * y → p ∣ x ∨ p ∣ y

/-- Any injective endomap of `Fin n` is surjective (Pure-`Init` pigeonhole via `List`). -/
private theorem list_nodup_len_le {α : Type} [DecidableEq α] :
    ∀ (l m : List α), l.Nodup → (∀ x ∈ l, x ∈ m) → l.length ≤ m.length := by
  intro l
  induction l with
  | nil => intro _ _ _; simp
  | cons a r ih =>
    intro m hnd hsub
    have ha : a ∈ m := hsub a (by simp)
    have hnd_r : r.Nodup := (List.nodup_cons.mp hnd).2
    have hna : a ∉ r := (List.nodup_cons.mp hnd).1
    have hsub' : ∀ x ∈ r, x ∈ m.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hna (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (by simp [hx]))
    have hle := ih (m.erase a) hnd_r hsub'
    have hlen : (m.erase a).length + 1 = m.length := by
      have := List.length_erase_of_mem ha
      have hpos : 0 < m.length := List.length_pos_of_mem ha
      omega
    simp only [List.length_cons]
    omega

private theorem nodup_map {α β : Type} (f : α → β) (hinj : ∀ a b, f a = f b → a = b) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: r, hnd => by
    obtain ⟨hna, hr⟩ := List.nodup_cons.mp hnd
    apply List.nodup_cons.mpr
    refine ⟨?_, nodup_map f hinj hr⟩
    intro hmem
    obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hmem
    exact hna (hinj b a hfb ▸ hb)

private theorem fin_inj_surj {n : Nat} (f : Fin n → Fin n)
    (hinj : ∀ a b : Fin n, f a = f b → a = b) (y : Fin n) :
    ∃ x : Fin n, f x = y := by
  let L := (List.finRange n).map f
  have hnd : L.Nodup := nodup_map f hinj (List.nodup_finRange n)
  apply Classical.byContradiction
  intro hno
  have hnotmem : y ∉ L := by
    intro hmem
    obtain ⟨x, _, hx⟩ := List.mem_map.mp hmem
    exact hno ⟨x, hx⟩
  have hsub : ∀ z ∈ y :: L, z ∈ List.finRange n := by
    intro z _; exact List.mem_finRange z
  have hnd2 : (y :: L).Nodup := List.nodup_cons.mpr ⟨hnotmem, hnd⟩
  have hle := list_nodup_len_le (y :: L) (List.finRange n) hnd2 hsub
  simp [L] at hle
  omega

/-- A fixed-point-free involution on a finite `Nodup` list forces even length. -/
private theorem nodup_fpf_involution_even {α : Type} [DecidableEq α]
    (ι : α → α) (hfpf : ∀ x, ι x ≠ x) (hinv : ∀ x, ι (ι x) = x) :
    ∀ (k : Nat) (L : List α), L.length = k → L.Nodup → (∀ x ∈ L, ι x ∈ L) → k % 2 = 0 := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro L hlen hnd hcl
    cases L with
    | nil => simp at hlen; omega
    | cons a r =>
      have hnd_r : r.Nodup := (List.nodup_cons.mp hnd).2
      have hna : a ∉ r := (List.nodup_cons.mp hnd).1
      have hia_mem : ι a ∈ a :: r := hcl a (by simp)
      have hia_r : ι a ∈ r := by
        rcases List.mem_cons.mp hia_mem with h | h
        · exact absurd h (hfpf a)
        · exact h
      let L' := r.erase (ι a)
      have hlen' : L'.length + 2 = k := by
        have hpos : 0 < r.length := List.length_pos_of_mem hia_r
        have he : L'.length = r.length - 1 := List.length_erase_of_mem hia_r
        simp only [List.length_cons] at hlen
        omega
      have hnd' : L'.Nodup := List.Nodup.erase (ι a) hnd_r
      have hcl' : ∀ x ∈ L', ι x ∈ L' := by
        intro x hx
        have hxr : x ∈ r := List.mem_of_mem_erase hx
        have hxne_ia : x ≠ ι a := fun heq => by
          rw [heq] at hx
          exact (List.Nodup.not_mem_erase hnd_r) hx
        have hxne_a : x ≠ a := fun heq => hna (heq ▸ hxr)
        have hix_mem : ι x ∈ a :: r := hcl x (by simp [hxr])
        have hix_ne_a : ι x ≠ a := fun heq => hxne_ia (by rw [← heq, hinv])
        have hix_ne_ia : ι x ≠ ι a := fun heq => hxne_a (by rw [← hinv x, heq, hinv])
        have hix_r : ι x ∈ r := (List.mem_cons.mp hix_mem).resolve_left hix_ne_a
        exact (List.mem_erase_of_ne hix_ne_ia).mpr hix_r
      have hev := ih L'.length (by omega) L' rfl hnd' hcl'
      omega

private theorem not_dvd_fin_diff {p : Int} (hp : 2 ≤ p) {u v : Fin p.toNat} (huv : u ≠ v) :
    ¬ p ∣ ((u.val : Int) - (v.val : Int)) := by
  intro ⟨m, hm⟩
  have hu' : (u.val : Int) < p := by have := u.isLt; omega
  have hv' : (v.val : Int) < p := by have := v.isLt; omega
  have hm0 : m = 0 := by
    by_cases hmp : 0 < m
    · have hle : p * 1 ≤ p * m := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      have hle' : p ≤ (u.val : Int) - (v.val : Int) := by
        rw [hm]; rw [Int.mul_one] at hle; exact hle
      omega
    · by_cases hmn : m < 0
      · have hle : p * m ≤ p * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        have hle' : (u.val : Int) - (v.val : Int) ≤ -p := by
          rw [hm]; rw [Int.mul_neg_one] at hle; exact hle
        omega
      · omega
  rw [hm0, Int.mul_zero] at hm
  exact huv (Fin.ext (by omega))

/-- **Core Parity Obstruction (`odd_prime_deriv_vanishes`):**
    For EVERY odd prime `p` and EVERY integer polynomial `B`, if `p ∤ dd2 B a b c` for all
    `a, b, c ∈ ℤ`, then `B'(r) ≡ 0 (mod p)` for some `0 ≤ r < p`. -/
theorem odd_prime_deriv_vanishes {p : Int} (hp : IsPrimeInt p) (hodd : p % 2 = 1)
    (B : Poly) (hnd : ∀ a b c : Int, ¬ p ∣ dd2 B a b c) :
    ∃ r : Int, 0 ≤ r ∧ r < p ∧ p ∣ eval (pDeriv B) r := by
  apply Classical.byContradiction
  intro hno
  let n := p.toNat
  have hpn : (n : Int) = p := by have := hp.1; omega
  have hp3 : 3 ≤ p := by have := hp.1; omega
  have hderiv_nz : ∀ i : Fin n, ¬ p ∣ eval (pDeriv B) (i.val : Int) := by
    intro i hd
    exact hno ⟨(i.val : Int), by omega, by omega, hd⟩
  have hpair : ∀ r : Fin n, ∃ s : Fin n, s ≠ r ∧ p ∣ eval B (s.val : Int) - eval B (r.val : Int) := by
    intro r
    let f : Fin n → Fin n := fun s =>
      if s = r then
        ⟨(eval (pDeriv B) (r.val : Int) % p).toNat, by
          have h1 := Int.emod_nonneg (eval (pDeriv B) (r.val : Int)) (by omega : p ≠ 0)
          have h2 := Int.emod_lt_of_pos (eval (pDeriv B) (r.val : Int)) (by omega : 0 < p)
          change (eval (pDeriv B) (r.val : Int) % p).toNat < p.toNat
          omega⟩
      else
        ⟨(eval (pDiv1 (r.val : Int) B) (s.val : Int) % p).toNat, by
          have h1 := Int.emod_nonneg (eval (pDiv1 (r.val : Int) B) (s.val : Int)) (by omega : p ≠ 0)
          have h2 := Int.emod_lt_of_pos (eval (pDiv1 (r.val : Int) B) (s.val : Int)) (by omega : 0 < p)
          change (eval (pDiv1 (r.val : Int) B) (s.val : Int) % p).toNat < p.toNat
          omega⟩
    have hinj : ∀ s1 s2 : Fin n, f s1 = f s2 → s1 = s2 := by
      intro s1 s2 heq
      by_cases h1 : s1 = r
      · by_cases h2 : s2 = r
        · exact h1.trans h2.symm
        · exfalso
          simp only [f, h1, h2, ite_true, ite_false] at heq
          have hv := congrArg Fin.val heq
          dsimp only at hv
          have hnn1 := Int.emod_nonneg (eval (pDeriv B) (r.val : Int)) (by omega : p ≠ 0)
          have hnn2 := Int.emod_nonneg (eval (pDiv1 (r.val : Int) B) (s2.val : Int)) (by omega : p ≠ 0)
          have hmod : eval (pDeriv B) (r.val : Int) % p =
              eval (pDiv1 (r.val : Int) B) (s2.val : Int) % p := by omega
          have hsub : p ∣ eval (pDiv1 (r.val : Int) B) (s2.val : Int) -
              eval (pDiv1 (r.val : Int) B) (r.val : Int) := by
            rw [eval_pDiv1_self]
            apply Int.dvd_of_emod_eq_zero
            rw [Int.sub_emod, hmod]; simp
          rw [eval_pDiv1] at hsub
          exact hnd _ _ _ ((hp.2 _ _ hsub).resolve_left (not_dvd_fin_diff hp.1 h2))
      · by_cases h2 : s2 = r
        · exfalso
          simp only [f, h1, h2, ite_true, ite_false] at heq
          have hv := congrArg Fin.val heq
          dsimp only at hv
          have hnn1 := Int.emod_nonneg (eval (pDiv1 (r.val : Int) B) (s1.val : Int)) (by omega : p ≠ 0)
          have hnn2 := Int.emod_nonneg (eval (pDeriv B) (r.val : Int)) (by omega : p ≠ 0)
          have hmod : eval (pDiv1 (r.val : Int) B) (s1.val : Int) % p =
              eval (pDeriv B) (r.val : Int) % p := by omega
          have hsub : p ∣ eval (pDiv1 (r.val : Int) B) (s1.val : Int) -
              eval (pDiv1 (r.val : Int) B) (r.val : Int) := by
            rw [eval_pDiv1_self]
            apply Int.dvd_of_emod_eq_zero
            rw [Int.sub_emod, hmod]; simp
          rw [eval_pDiv1] at hsub
          exact hnd _ _ _ ((hp.2 _ _ hsub).resolve_left (not_dvd_fin_diff hp.1 h1))
        · apply Classical.byContradiction
          intro hne12
          simp only [f, h1, h2, ite_false] at heq
          have hv := congrArg Fin.val heq
          dsimp only at hv
          have hnn1 := Int.emod_nonneg (eval (pDiv1 (r.val : Int) B) (s1.val : Int)) (by omega : p ≠ 0)
          have hnn2 := Int.emod_nonneg (eval (pDiv1 (r.val : Int) B) (s2.val : Int)) (by omega : p ≠ 0)
          have hmod : eval (pDiv1 (r.val : Int) B) (s1.val : Int) % p =
              eval (pDiv1 (r.val : Int) B) (s2.val : Int) % p := by omega
          have hsub : p ∣ eval (pDiv1 (r.val : Int) B) (s2.val : Int) -
              eval (pDiv1 (r.val : Int) B) (s1.val : Int) := by
            apply Int.dvd_of_emod_eq_zero
            rw [Int.sub_emod, hmod]; simp
          rw [eval_pDiv1] at hsub
          exact hnd _ _ _ ((hp.2 _ _ hsub).resolve_left (not_dvd_fin_diff hp.1 (Ne.symm hne12)))
    obtain ⟨s, hs⟩ := fin_inj_surj f hinj ⟨0, by omega⟩
    have hsr : s ≠ r := by
      intro heq
      subst heq
      simp only [f, ite_true] at hs
      have hv := congrArg Fin.val hs
      dsimp only at hv
      have hnn := Int.emod_nonneg (eval (pDeriv B) (s.val : Int)) (by omega : p ≠ 0)
      have h0 : eval (pDeriv B) (s.val : Int) % p = 0 := by omega
      exact hderiv_nz s (Int.dvd_of_emod_eq_zero h0)
    simp only [f, hsr, ite_false] at hs
    have hv := congrArg Fin.val hs
    dsimp only at hv
    have hnn := Int.emod_nonneg (eval (pDiv1 (r.val : Int) B) (s.val : Int)) (by omega : p ≠ 0)
    have h0 : eval (pDiv1 (r.val : Int) B) (s.val : Int) % p = 0 := by omega
    refine ⟨s, hsr, ?_⟩
    rw [eval_pDiv1]
    exact Int.dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero h0)
  let ι : Fin n → Fin n := fun r => Classical.choose (hpair r)
  have hfpf : ∀ r : Fin n, ι r ≠ r := fun r => (Classical.choose_spec (hpair r)).1
  have hval : ∀ r : Fin n, p ∣ eval B ((ι r).val : Int) - eval B (r.val : Int) :=
    fun r => (Classical.choose_spec (hpair r)).2
  have hinv : ∀ r : Fin n, ι (ι r) = r := by
    intro r
    apply Classical.byContradiction
    intro hne
    let a := r
    let b := ι r
    let c := ι (ι r)
    have hba : b ≠ a := hfpf r
    have hcb : c ≠ b := hfpf b
    have hca : c ≠ a := hne
    have h1 : p ∣ eval B (b.val : Int) - eval B (a.val : Int) := hval a
    have h2 : p ∣ eval B (c.val : Int) - eval B (b.val : Int) := hval b
    have h3 : p ∣ eval B (c.val : Int) - eval B (a.val : Int) := by
      obtain ⟨u, hu⟩ := h1
      obtain ⟨v, hv⟩ := h2
      exact ⟨u + v, by grind only⟩
    rw [eval_pDiv1] at h1 h3
    have hd1 : p ∣ eval (pDiv1 (a.val : Int) B) (b.val : Int) :=
      (hp.2 _ _ h1).resolve_left (not_dvd_fin_diff hp.1 hba)
    have hd3 : p ∣ eval (pDiv1 (a.val : Int) B) (c.val : Int) :=
      (hp.2 _ _ h3).resolve_left (not_dvd_fin_diff hp.1 hca)
    have hsub : p ∣ eval (pDiv1 (a.val : Int) B) (c.val : Int) -
        eval (pDiv1 (a.val : Int) B) (b.val : Int) := Int.dvd_sub hd3 hd1
    rw [eval_pDiv1] at hsub
    have hdd : p ∣ dd2 B (a.val : Int) (b.val : Int) (c.val : Int) :=
      (hp.2 _ _ hsub).resolve_left (not_dvd_fin_diff hp.1 hcb)
    exact hnd _ _ _ hdd
  have heven := nodup_fpf_involution_even ι hfpf hinv n (List.finRange n)
    (List.length_finRange) (List.nodup_finRange n) (fun _ _ => List.mem_finRange _)
  omega

/-- Auxiliary lemma: if `p ∣ eval f r`, then `p ∣ dd2 (f^3 * B) r r r`. -/
private theorem dvd_dd2_cube_mul {p : Int} {f B : Poly} {r : Int} (hf : p ∣ eval f r) :
    p ∣ dd2 (pMul (pMul (pMul f f) f) B) r r r := by
  have h1 : dd2 (pMul f (pMul (pMul f f) B)) r r r =
      eval f r * dd2 (pMul (pMul f f) B) r r r +
        eval (pDiv1 r f) r * eval (pDiv1 r (pMul (pMul f f) B)) r +
        dd2 f r r r * eval (pMul (pMul f f) B) r := dd2_pMul f _ r r r
  have h2 : eval (pDiv1 r (pMul (pMul f f) B)) r =
      eval f r * eval (pDiv1 r (pMul f B)) r +
        eval (pDiv1 r f) r * eval (pMul f B) r := by
    have ha : PolyEq (pMul (pMul f f) B) (pMul f (pMul f B)) := by
      intro x; simp only [eval_pMul]; grind only
    rw [polyEq_div1 ha r r, eval_pDiv1_pMul]
  have hassoc : PolyEq (pMul (pMul (pMul f f) f) B) (pMul f (pMul (pMul f f) B)) := by
    intro x; simp only [eval_pMul]; grind only
  rw [polyEq_dd2 hassoc, h1, h2]
  have d1 : p ∣ eval f r * dd2 (pMul (pMul f f) B) r r r := Int.dvd_mul_of_dvd_left hf
  have d2 : p ∣ eval (pMul f B) r := by
    rw [eval_pMul]; exact Int.dvd_mul_of_dvd_left hf
  have d3 : p ∣ eval (pDiv1 r f) r *
      (eval f r * eval (pDiv1 r (pMul f B)) r + eval (pDiv1 r f) r * eval (pMul f B) r) :=
    Int.dvd_mul_of_dvd_right (Int.dvd_add (Int.dvd_mul_of_dvd_left hf)
      (Int.dvd_mul_of_dvd_right d2))
  have d4 : p ∣ dd2 f r r r * eval (pMul (pMul f f) B) r := by
    rw [eval_pMul, eval_pMul]
    exact Int.dvd_mul_of_dvd_right (Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_left hf))
  exact Int.dvd_add (Int.dvd_add d1 d3) d4

/-- **Theorem A3 (Odd-Prime Impossibility / 2-Adic Uniqueness Theorem):**
    For EVERY odd prime `p`, EVERY step exponent `s ≥ 1`, and EVERY integer polynomial `B`,
    the exact `p`-adic tree-determinant law fails already on `{leaf 1, 4-leaf right-nested fork}`:
    either the 1-leaf determinant jumps at some distinct `(a,b,c)` (`p^{s+1} Δ ∣ M_{T₁}`),
    or the 4-leaf nested fork `T₄` jumps at `(r, r+p, r+2p)` (`p^{4s+1} Δ ∣ M_{T₄}`). -/
theorem odd_prime_impossibility (p : Int) (hp : IsPrimeInt p) (hodd : p % 2 = 1)
    (s : Nat) (hs : 1 ≤ s) (B : Poly) :
    let T1 : Tree := .leaf B 0 0
    let T4 : Tree := .fork T1 (.fork T1 (.fork T1 T1))
    (∃ a b c : Int, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      p ^ (s + 1) * vand a b c ∣ det (Dstep (p ^ s) T1) a b c) ∨
    (∃ a b c : Int, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      p ^ (4 * s + 1) * vand a b c ∣ det (Dstep (p ^ s) T4) a b c) := by
  intro T1 T4
  have hp3 : 3 ≤ p := by have := hp.1; omega
  have hps_dvd : p ∣ p ^ s := by
    rw [show s = (s - 1) + 1 by omega, Int.pow_succ]
    exact Int.dvd_mul_left (p ^ (s - 1)) p
  by_cases hbad1 : ∃ a b c : Int, p ∣ dd2 B a b c
  · left
    obtain ⟨a0, b0, c0, hd0⟩ := hbad1
    let b' := if b0 = a0 then b0 + p else b0
    let stepC : Int := ((a0 - c0).natAbs + (b' - c0).natAbs + 1 : Int)
    let c' := if c0 = a0 ∨ c0 = b' then c0 + stepC * p else c0
    have hstepC_ge : stepC * 3 ≤ stepC * p :=
      Int.mul_le_mul_of_nonneg_left hp3 (by omega)
    have hab : a0 ≠ b' := by
      simp only [b']; split <;> omega
    have hac : a0 ≠ c' := by
      simp only [c']; split
      · omega
      · rename_i h; intro heq; exact h (.inl heq.symm)
    have hbc : b' ≠ c' := by
      simp only [c']; split
      · omega
      · rename_i h; intro heq; exact h (.inr heq.symm)
    have hb_mod : b' % p = b0 % p := by
      simp only [b']; split
      · rw [Int.add_emod, Int.emod_self]; simp
      · rfl
    have hc_mod : c' % p = c0 % p := by
      simp only [c']; split
      · rw [Int.add_emod, Int.mul_emod, Int.emod_self]; simp
      · rfl
    have hd' : p ∣ dd2 B a0 b' c' := by
      have hm := dd2_mod_eq p B (a := a0) (a' := a0) (b := b') (b' := b0)
        (c := c') (c' := c0) rfl hb_mod hc_mod
      have h0 : dd2 B a0 b0 c0 % p = 0 := Int.emod_eq_zero_of_dvd hd0
      rw [h0] at hm
      exact Int.dvd_of_emod_eq_zero hm
    obtain ⟨k, hk⟩ := hd'
    refine ⟨a0, b', c', hab, hac, hbc, k, ?_⟩
    have hD1 : PolyEq (Dstep (p ^ s) T1) (pScale (p ^ s) B) := by
      intro x
      simp only [T1, Dstep, leafLen, iterPoly, Fstep, eval_pSub, eval_pComp, eval_pAdd,
                 eval_pScale, eval_cons, eval_nil]
      grind only
    rw [det_eq_dd2, polyEq_dd2 hD1, dd2_pScale, hk, Int.pow_succ]
    grind only
  · right
    have hnd : ∀ a b c : Int, ¬ p ∣ dd2 B a b c := fun a b c hd => hbad1 ⟨a, b, c, hd⟩
    obtain ⟨r, _, _, hr⟩ := odd_prime_deriv_vanishes hp hodd B hnd
    let ps := p ^ s
    have hD1 : PolyEq (Dstep ps T1) (pScale ps B) := by
      intro x
      simp only [T1, Dstep, leafLen, iterPoly, Fstep, eval_pSub, eval_pComp, eval_pAdd,
                 eval_pScale, eval_cons, eval_nil]
      grind only
    have hstep_mod : ∀ (U Q R : Poly) (m : Nat) (_hm : 1 ≤ m),
        PolyEq U (pScale (ps ^ m) (pAdd Q (pScale p R))) →
        ∃ R' : Poly,
          PolyEq (pSub (pComp (Dstep ps T1) (pAdd [0, 1] U)) (Dstep ps T1))
            (pScale (ps ^ (m + 1)) (pAdd (pMul (pDeriv B) Q) (pScale p R'))) := by
      intro U Q R m hm hU
      let K := pAdd Q (pScale p R)
      have hpsm : p ∣ ps ^ m := by
        rw [show m = (m - 1) + 1 by omega, Int.pow_succ]
        exact Int.dvd_mul_of_dvd_right hps_dvd
      obtain ⟨c, hc⟩ := hpsm
      let R' := pAdd (pMul (pDeriv B) R)
                  (pScale c (pMul (pMul K K) (pTaylor2 (pScale (ps ^ m) K) B)))
      refine ⟨R', fun x => ?_⟩
      simp only [eval_pSub, eval_pComp, eval_pAdd, eval_pScale, eval_cons, eval_nil]
      rw [hD1, hD1, hU x]
      simp only [eval_pScale]
      have ht := eval_pTaylor2 (pScale (ps ^ m) K) B x
      simp only [eval_pScale] at ht
      have harg : 0 + x * (1 + x * 0) + ps ^ m * eval K x = x + ps ^ m * eval K x := by grind only
      rw [harg, ht, Int.pow_succ, hc]
      simp only [R', K, eval_pAdd, eval_pMul, eval_pScale]
      grind only
    have h1 : PolyEq (Dstep ps T1) (pScale (ps ^ 1) (pAdd B (pScale p []))) := by
      intro x; rw [hD1 x]; simp [Int.pow_one]
    obtain ⟨R2, h2⟩ := hstep_mod (Dstep ps T1) B [] 1 (by omega) h1
    obtain ⟨R3, h3⟩ := hstep_mod (Dstep ps (.fork T1 T1)) (pMul (pDeriv B) B) R2 2 (by omega) h2
    obtain ⟨R4, h4⟩ := hstep_mod (Dstep ps (.fork T1 (.fork T1 T1)))
      (pMul (pDeriv B) (pMul (pDeriv B) B)) R3 3 (by omega) h3
    have hT4 : PolyEq (Dstep ps T4)
        (pScale (p ^ (4 * s))
          (pAdd (pMul (pMul (pMul (pDeriv B) (pDeriv B)) (pDeriv B)) B) (pScale p R4))) := by
      intro x
      have hx := h4 x
      change eval (pSub (pComp (Dstep ps T1) (pAdd [0, 1] (Dstep ps (.fork T1 (.fork T1 T1)))))
          (Dstep ps T1)) x = _
      rw [hx]
      simp only [ps, eval_pScale, eval_pAdd, eval_pMul]
      have hpow : (p ^ s) ^ 4 = p ^ (4 * s) := by
        rw [← Int.pow_mul, Nat.mul_comm]
      rw [hpow]
      grind only
    let a := r
    let b := r + p
    let c := r + 2 * p
    have hab : a ≠ b := by omega
    have hac : a ≠ c := by omega
    have hbc : b ≠ c := by omega
    have hd_cube : p ∣ dd2 (pMul (pMul (pMul (pDeriv B) (pDeriv B)) (pDeriv B)) B) r r r :=
      dvd_dd2_cube_mul hr
    have hd_abc : p ∣ dd2 (pMul (pMul (pMul (pDeriv B) (pDeriv B)) (pDeriv B)) B) a b c := by
      have hm := dd2_mod_eq p (pMul (pMul (pMul (pDeriv B) (pDeriv B)) (pDeriv B)) B)
        (a := a) (a' := r) (b := b) (b' := r) (c := c) (c' := r) rfl
        (by simp [b])
        (by simp [c])
      have h0 : dd2 _ r r r % p = 0 := Int.emod_eq_zero_of_dvd hd_cube
      rw [h0] at hm
      exact Int.dvd_of_emod_eq_zero hm
    have hd_tot : p ∣ dd2 (pAdd (pMul (pMul (pMul (pDeriv B) (pDeriv B)) (pDeriv B)) B)
        (pScale p R4)) a b c := by
      rw [dd2_pAdd, dd2_pScale]
      exact Int.dvd_add hd_abc (Int.dvd_mul_right p _)
    obtain ⟨k, hk⟩ := hd_tot
    refine ⟨a, b, c, hab, hac, hbc, k, ?_⟩
    rw [det_eq_dd2, polyEq_dd2 hT4, dd2_pScale, hk, Int.pow_succ]
    grind only

end Mod2TreeWalls
