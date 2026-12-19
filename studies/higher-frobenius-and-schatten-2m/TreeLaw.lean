import Frobenius

/-! Taylor and iteration lemmas adapted from #231. Different leaves may carry
different polynomials and different unit slopes. -/
namespace Higher

def r0 (p : Nat) : Nat :=
  if p = 2 then 2 else 1

def mulPoly : Poly → Poly → Poly
  | [], _ => []
  | a :: f, g => addPoly (scalePoly a g) (0 :: mulPoly f g)

def compPoly : Poly → Poly → Poly
  | [], _ => []
  | a :: f, g => addPoly [a] (mulPoly g (compPoly f g))

def deriv : Poly → Poly
  | [] => []
  | _ :: f => addPoly f (0 :: deriv f)

/-- Constructive 2nd-order polynomial Taylor remainder in `ℤ[x]`:
    `f(x + g(x)) = f(x) + g(x) f'(x) + g(x)^2 * taylor2 f g (x)`. -/
def taylor2 : Poly → Poly → Poly
  | [], _ => []
  | _ :: f, g => addPoly (deriv f) (mulPoly (addPoly polyX g) (taylor2 f g))

def taylor1 (f g : Poly) : Poly :=
  addPoly (deriv f) (mulPoly g (taylor2 f g))

theorem eval_mul (f g : Poly) (x : Int) : eval (mulPoly f g) x = eval f x * eval g x := by
  induction f with
  | nil => simp [mulPoly, eval]
  | cons a f ih =>
    simp only [mulPoly, eval_add, eval_scale, eval, ih]
    grind

theorem eval_comp (f g : Poly) (x : Int) : eval (compPoly f g) x = eval f (eval g x) := by
  induction f with
  | nil => simp [compPoly, eval]
  | cons a f ih =>
    simp only [compPoly, eval_add, eval_mul, eval, ih]
    grind

theorem eval_deriv_add (f g : Poly) (x : Int) :
    eval (deriv (addPoly f g)) x = eval (deriv f) x + eval (deriv g) x := by
  induction f generalizing g with
  | nil => simp [addPoly, deriv, eval]
  | cons a f ih =>
    cases g with
    | nil => simp [addPoly, deriv, eval]
    | cons b g =>
      simp only [addPoly, deriv, eval_add, eval, ih]
      grind

theorem eval_deriv_scale (c : Int) (f : Poly) (x : Int) :
    eval (deriv (scalePoly c f)) x = c * eval (deriv f) x := by
  induction f with
  | nil => simp [scalePoly, deriv, eval]
  | cons a f ih =>
    simp only [scalePoly, deriv, eval_add, eval_scale, eval, ih]
    grind

theorem eval_deriv_polyPowX (n : Nat) (x : Int) :
    eval (deriv (polyPowX n)) x = (n : Int) * x ^ (n - 1) := by
  induction n with
  | zero => simp [polyPowX, deriv, addPoly, eval]
  | succ n ih =>
    cases n with
    | zero => simp [polyPowX, deriv, addPoly, eval]
    | succ k =>
      change eval (addPoly (polyPowX (k + 1)) (0 :: deriv (polyPowX (k + 1)))) x = _
      rw [eval_add, eval_polyPowX, eval, ih]
      simp only [Nat.add_sub_cancel, Int.natCast_succ, Int.pow_succ]
      grind

/-- Exact 2nd-order polynomial Taylor identity over `ℤ[x]`. -/
theorem eval_taylor2 (f g : Poly) (x : Int) :
    eval (compPoly f (addPoly polyX g)) x =
      eval f x + eval g x * eval (deriv f) x +
      eval g x * eval g x * eval (taylor2 f g) x := by
  induction f with
  | nil => simp [compPoly, deriv, taylor2, eval]
  | cons a f ih =>
    simp only [compPoly, deriv, taylor2, eval_add, eval_mul, eval_polyX, eval] at ih ⊢
    rw [ih]
    grind

/-- Exact 1st-order polynomial Taylor identity over `ℤ[x]`. -/
theorem eval_taylor1 (f g : Poly) (x : Int) :
    eval (compPoly f (addPoly polyX g)) x =
      eval f x + eval g x * eval (taylor1 f g) x := by
  simp only [taylor1, eval_add, eval_mul]
  rw [eval_taylor2]
  grind

/-- Exact polynomial iteration `iterPoly F n`. -/
def iterPoly (F : Poly) : Nat → Poly
  | 0 => polyX
  | n + 1 => compPoly F (iterPoly F n)

theorem eval_iterPoly_zero (F : Poly) (x : Int) : eval (iterPoly F 0) x = x :=
  eval_polyX x

theorem eval_iterPoly_succ (F : Poly) (n : Nat) (x : Int) :
    eval (iterPoly F (n + 1)) x = eval F (eval (iterPoly F n) x) :=
  eval_comp F (iterPoly F n) x

theorem eval_iterPoly_add (F : Poly) (m n : Nat) (x : Int) :
    eval (iterPoly F (m + n)) x = eval (iterPoly F m) (eval (iterPoly F n) x) := by
  induction m with
  | zero => simp [iterPoly, eval_polyX]
  | succ m ih =>
    have h : m + 1 + n = (m + n) + 1 := by omega
    rw [h, eval_iterPoly_succ, eval_iterPoly_succ, ih]

theorem eval_iterPoly_mul (F : Poly) (m n : Nat) (x : Int) :
    eval (iterPoly F (m * n)) x = eval (iterPoly (iterPoly F n) m) x := by
  induction m with
  | zero => simp [iterPoly, eval_polyX]
  | succ m ih =>
    have h : (m + 1) * n = n + m * n := by rw [Nat.succ_mul, Nat.add_comm]
    rw [h, eval_iterPoly_add, ih, eval_iterPoly_succ]

def choose2 (m : Nat) : Nat := m * (m - 1) / 2

theorem choose2_zero : choose2 0 = 0 := rfl

theorem choose2_succ (m : Nat) : choose2 (m + 1) = choose2 m + m := by
  simp only [choose2, Nat.add_sub_cancel]
  cases m with
  | zero => rfl
  | succ k =>
    simp only [Nat.add_sub_cancel]
    have hmul : (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by grind
    rw [hmul, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]

theorem choose2_odd_dvd {p : Nat} (hodd : p % 2 = 1) : p ∣ choose2 p := by
  refine ⟨p / 2, ?_⟩
  simp only [choose2]
  have hp : p = 2 * (p / 2) + 1 := by omega
  have h1 : p - 1 = 2 * (p / 2) := by omega
  rw [h1]
  have h2 : p * (2 * (p / 2)) = (p * (p / 2)) * 2 := by grind
  rw [h2, Nat.mul_div_cancel _ (by omega : 0 < 2)]

/-- Universal 5-line Taylor-iteration identity over `ℤ[x]` for `F(x) = x + t H(x)`. -/
theorem iterPoly_taylor_exact (H : Poly) (t : Int) (m : Nat) :
    ∃ R : Poly, ∀ x : Int,
      eval (iterPoly (addPoly polyX (scalePoly t H)) m) x =
        x + (m : Int) * t * eval H x +
        (choose2 m : Int) * (t * t) * (eval H x * eval (deriv H) x) +
        (t * t * t) * eval R x := by
  let F := addPoly polyX (scalePoly t H)
  induction m with
  | zero =>
    refine ⟨[], fun x => ?_⟩
    simp [iterPoly, eval_polyX, choose2, eval]
  | succ m ih =>
    rcases ih with ⟨Rm, hRm⟩
    let Gm : Poly := addPoly (scalePoly (m : Int) H)
      (addPoly (scalePoly ((choose2 m : Int) * t) (mulPoly H (deriv H)))
               (scalePoly (t * t) Rm))
    let dm : Poly := scalePoly t Gm
    let Rnext : Poly := addPoly Rm
      (addPoly (mulPoly (addPoly (scalePoly (choose2 m : Int) (mulPoly H (deriv H)))
                                  (scalePoly t Rm)) (deriv H))
               (mulPoly (mulPoly Gm Gm) (taylor2 H dm)))
    refine ⟨Rnext, fun x => ?_⟩
    have hFm : eval (iterPoly F m) x = x + eval dm x := by
      rw [hRm x]
      simp only [dm, Gm, eval_scale, eval_add, eval_mul]
      grind
    rw [eval_iterPoly_succ, hFm]
    have hFstep : eval F (x + eval dm x) =
        (x + eval dm x) + t * eval (compPoly H (addPoly polyX dm)) x := by
      simp only [F, eval_add, eval_polyX, eval_scale, eval_comp]
    rw [hFstep, eval_taylor2 H dm x]
    have hch : (choose2 (m + 1) : Int) = (choose2 m : Int) + (m : Int) := by
      rw [choose2_succ]; omega
    rw [hch]
    simp only [Rnext, dm, Gm, eval_add, eval_scale, eval_mul, Int.natCast_succ]
    grind

/-- Theorem I.2A (Universal Prime-Step Iteration Lemma with Sharp `p=2` vs `p≥3` Phase Transition):
    For `F(x) = x + p^w H(x)` with `w ≥ r0(p)` (`w ≥ 2` if `p = 2`, `w ≥ 1` if `p ≥ 3` odd),
    `F^{∘ p}(x) - x = p^{w+1}(H(x) + p Q(x))`. -/
theorem iterPoly_prime_step {p w : Nat} (hp : IsPrime p) (hw : r0 p ≤ w) (H : Poly) :
    ∃ Q : Poly, ∀ x : Int,
      eval (iterPoly (addPoly polyX (scalePoly ((p : Int) ^ w) H)) p) x - x =
        (p : Int) ^ (w + 1) * (eval H x + (p : Int) * eval Q x) := by
  rcases iterPoly_taylor_exact H ((p : Int) ^ w) p with ⟨R, hR⟩
  have hw1 : 1 ≤ w := by
    simp only [r0] at hw
    by_cases h2 : p = 2 <;> simp [h2] at hw <;> omega
  have h3w : w + 2 ≤ 3 * w := by omega
  rcases prime_two_or_odd hp with rfl | hodd
  · have hw2 : 2 ≤ w := by simpa [r0] using hw
    let c2 : Int := (2 : Int) ^ (w - 2)
    let c3 : Int := (2 : Int) ^ (2 * w - 2)
    refine ⟨addPoly (scalePoly c2 (mulPoly H (deriv H))) (scalePoly c3 R), fun x => ?_⟩
    rw [hR x]
    simp only [eval_add, eval_scale, eval_mul]
    have hch2 : choose2 2 = 1 := rfl
    rw [hch2]
    have hp2 : (2 : Int) ^ w * (2 : Int) ^ w = (2 : Int) ^ (w + 1) * (2 : Int) * c2 := by
      simp only [c2]
      have hexp : w + w = (w + 1) + 1 + (w - 2) := by omega
      rw [← Int.pow_add, hexp, Int.pow_add, Int.pow_add, Int.pow_one]
    have hp3 : (2 : Int) ^ w * (2 : Int) ^ w * (2 : Int) ^ w =
        (2 : Int) ^ (w + 1) * (2 : Int) * c3 := by
      simp only [c3]
      have hexp : w + w + w = (w + 1) + 1 + (2 * w - 2) := by omega
      rw [← Int.pow_add, ← Int.pow_add, hexp, Int.pow_add, Int.pow_add, Int.pow_one]
    have hp1 : (2 : Int) * (2 : Int) ^ w = (2 : Int) ^ (w + 1) := by
      rw [Int.pow_succ]; grind
    grind
  · rcases choose2_odd_dvd hodd with ⟨k, hk⟩
    let c2 : Int := (k : Int) * (p : Int) ^ (w - 1)
    let c3 : Int := (p : Int) ^ (2 * w - 2)
    refine ⟨addPoly (scalePoly c2 (mulPoly H (deriv H))) (scalePoly c3 R), fun x => ?_⟩
    rw [hR x]
    simp only [eval_add, eval_scale, eval_mul]
    have hki : (choose2 p : Int) = (p : Int) * (k : Int) := by omega
    have hp1 : (p : Int) * (p : Int) ^ w = (p : Int) ^ (w + 1) := by
      rw [Int.pow_succ]; grind
    have hp2 : (choose2 p : Int) * ((p : Int) ^ w * (p : Int) ^ w) =
        (p : Int) ^ (w + 1) * (p : Int) * c2 := by
      rw [hki]
      simp only [c2]
      have hexp : 1 + (w + w) = (w + 1) + 1 + (w - 1) := by omega
      have hpa : (p : Int) ^ (1 + (w + w)) = (p : Int) * ((p : Int) ^ w * (p : Int) ^ w) := by
        rw [Int.pow_add, Int.pow_add, Int.pow_one]
      have hpb : (p : Int) ^ ((w + 1) + 1 + (w - 1)) =
          (p : Int) ^ (w + 1) * (p : Int) * (p : Int) ^ (w - 1) := by
        rw [Int.pow_add, Int.pow_add, Int.pow_one]
      grind
    have hp3 : (p : Int) ^ w * (p : Int) ^ w * (p : Int) ^ w =
        (p : Int) ^ (w + 1) * (p : Int) * c3 := by
      simp only [c3]
      have hexp : w + w + w = (w + 1) + 1 + (2 * w - 2) := by omega
      rw [← Int.pow_add, ← Int.pow_add, hexp, Int.pow_add, Int.pow_add, Int.pow_one]
    grind

/-- Theorem I.2B (Universal `m * p^e` Nonlinear Orbit Lifting Lemma):
    For `F(x) = x + p^r H(x)` with `r ≥ r0(p)`, every `n = m * p^e` satisfies
    `F^{∘ n}(x) - x = p^{r+e}(m H(x) + p Q(x))`. -/
theorem iterPoly_exact_form {p r : Nat} (hp : IsPrime p) (hr : r0 p ≤ r)
    (H : Poly) (m e : Nat) :
    ∃ Q : Poly, ∀ x : Int,
      eval (iterPoly (addPoly polyX (scalePoly ((p : Int) ^ r) H)) (m * p ^ e)) x - x =
        (p : Int) ^ (r + e) * ((m : Int) * eval H x + (p : Int) * eval Q x) := by
  -- Step 1: iterate `p^e` times by induction on `e`
  have hpe : ∀ e : Nat, ∃ Qe : Poly, ∀ x : Int,
      eval (iterPoly (addPoly polyX (scalePoly ((p : Int) ^ r) H)) (p ^ e)) x =
        x + (p : Int) ^ (r + e) * eval (addPoly H (scalePoly (p : Int) Qe)) x := by
    intro e'
    induction e' with
    | zero =>
      refine ⟨[], fun x => ?_⟩
      simp [iterPoly, eval_comp, eval_add, eval_polyX, eval_scale, eval]
    | succ e' ih =>
      rcases ih with ⟨Qe, hQe⟩
      let He := addPoly H (scalePoly (p : Int) Qe)
      let F := addPoly polyX (scalePoly ((p : Int) ^ r) H)
      let G := addPoly polyX (scalePoly ((p : Int) ^ (r + e')) He)
      have hFG : ∀ x : Int, eval (iterPoly F (p ^ e')) x = eval G x := by
        intro x
        rw [hQe x]
        simp only [G, He, eval_add, eval_polyX, eval_scale]
      have hFGiter : ∀ k : Nat, ∀ x : Int, eval (iterPoly (iterPoly F (p ^ e')) k) x =
          eval (iterPoly G k) x := by
        intro k
        induction k with
        | zero => intro x; simp [iterPoly]
        | succ k ihk =>
          intro x
          rw [eval_iterPoly_succ, eval_iterPoly_succ, ihk x, hFG]
      have hwe : r0 p ≤ r + e' := by omega
      rcases iterPoly_prime_step hp hwe He with ⟨Qstep, hQstep⟩
      refine ⟨addPoly Qe Qstep, fun x => ?_⟩
      have hpow : p ^ (e' + 1) = p * p ^ e' := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow, eval_iterPoly_mul, hFGiter p x]
      have hs := hQstep x
      have hexp : r + (e' + 1) = r + e' + 1 := by omega
      rw [hexp]
      simp only [He, eval_add, eval_scale] at hs ⊢
      grind
  -- Step 2: iterate the `p^e`-map `m` times
  rcases hpe e with ⟨Qe, hQe⟩
  let He := addPoly H (scalePoly (p : Int) Qe)
  let F := addPoly polyX (scalePoly ((p : Int) ^ r) H)
  let G := addPoly polyX (scalePoly ((p : Int) ^ (r + e)) He)
  have hFG : ∀ x : Int, eval (iterPoly F (p ^ e)) x = eval G x := by
    intro x; rw [hQe x]; simp only [G, He, eval_add, eval_polyX, eval_scale]
  have hFGiter : ∀ k : Nat, ∀ x : Int, eval (iterPoly (iterPoly F (p ^ e)) k) x =
      eval (iterPoly G k) x := by
    intro k
    induction k with
    | zero => intro x; simp [iterPoly]
    | succ k ihk =>
      intro x
      rw [eval_iterPoly_succ, eval_iterPoly_succ, ihk x, hFG]
  rcases iterPoly_taylor_exact He ((p : Int) ^ (r + e)) m with ⟨Rm, hRm⟩
  have hre1 : 1 ≤ r + e := by
    simp only [r0] at hr
    by_cases h2 : p = 2 <;> simp [h2] at hr <;> omega
  let c2 : Int := (choose2 m : Int) * (p : Int) ^ (r + e - 1)
  let c3 : Int := (p : Int) ^ (2 * (r + e) - 1)
  refine ⟨addPoly (scalePoly (m : Int) Qe)
            (addPoly (scalePoly c2 (mulPoly He (deriv He))) (scalePoly c3 Rm)), fun x => ?_⟩
  rw [eval_iterPoly_mul, hFGiter m x, hRm x]
  have hp2 : (p : Int) ^ (r + e) * (p : Int) ^ (r + e) =
      (p : Int) ^ (r + e) * (p : Int) * (p : Int) ^ (r + e - 1) := by
    have hexp : (r + e) + (r + e) = (r + e) + 1 + (r + e - 1) := by omega
    rw [← Int.pow_add, hexp, Int.pow_add, Int.pow_add, Int.pow_one]
  have hp3 : (p : Int) ^ (r + e) * (p : Int) ^ (r + e) * (p : Int) ^ (r + e) =
      (p : Int) ^ (r + e) * (p : Int) * (p : Int) ^ (2 * (r + e) - 1) := by
    have hexp : (r + e) + (r + e) + (r + e) = (r + e) + 1 + (2 * (r + e) - 1) := by omega
    rw [← Int.pow_add, ← Int.pow_add, hexp, Int.pow_add, Int.pow_add, Int.pow_one]
  simp only [He, c2, c3, eval_add, eval_scale, eval_mul]
  grind

theorem derivative_remainder {p d : Nat} {a : Coeff} {c : Int} (hd : Derivative p d a c) :
    ∃ J : Poly, ∀ x, eval (deriv (polynomial d a)) x = c+(p:Int)*eval J x := by
  induction d with
  | zero => have := hd.1; omega
  | succ d ih =>
    by_cases he : d = 0
    · subst d
      obtain ⟨q,hq⟩ := hd.2.2.1
      refine ⟨[q],fun x => ?_⟩
      simp only [polynomial,eval_deriv_add,eval_deriv_scale,eval_deriv_polyPowX,
        Nat.sub_self,Int.pow_zero,Int.mul_one]
      simp [deriv,addPoly,eval]
      omega
    obtain ⟨J,hJ⟩ := ih ⟨by omega,hd.2.1,hd.2.2.1,
      fun i hi hl => hd.2.2.2 i hi (by omega)⟩
    obtain ⟨q,hq⟩ := hd.2.2.2 (d+1) (by omega) (by omega)
    refine ⟨addPoly J (scalePoly q (polyPowX d)),fun x => ?_⟩
    rw [polynomial,eval_deriv_add,hJ,eval_deriv_scale,eval_deriv_polyPowX,
      Nat.add_sub_cancel,eval_add,eval_scale,eval_polyPowX]
    grind

inductive Tree where
  | leaf (r m e : Nat) (a : Coeff) (c : Int) (P : Poly)
  | node (L R : Tree)

def valid (p d : Nat) : Tree → Prop
  | .leaf r m _ a c _ => r0 p ≤ r ∧ ¬ (p:Int) ∣ (m:Int) ∧ Derivative p d a c
  | .node L R => valid p d L ∧ valid p d R

def weight : Tree → Nat
  | .leaf r _ e _ _ _ => r+e
  | .node L R => weight L + weight R

def last : Tree → Coeff
  | .leaf _ _ _ a _ _ => a
  | .node _ R => last R

def slope : Tree → Int
  | .leaf _ _ _ _ c _ => c
  | .node _ R => slope R

def unit : Tree → Int
  | .leaf _ m _ _ _ _ => m
  | .node L R => slope L * unit L * unit R

def difference (p d : Nat) : Tree → Poly
  | .leaf r m e a _ P =>
    let F := addPoly polyX (perturb p r 1 (polynomial d a) P)
    subPoly (iterPoly F (m*p^e)) polyX
  | .node L R =>
    subPoly (compPoly (difference p d L) (addPoly polyX (difference p d R))) (difference p d L)

theorem data_last {p d : Nat} {T : Tree} (h : valid p d T) :
    Derivative p d (last T) (slope T) := by
  induction T with
  | leaf r m e a c P => exact h.2.2
  | node _ _ _ ir => exact ir h.2

theorem weight_pos {p d : Nat} {T : Tree} (h : valid p d T) : 1 ≤ weight T := by
  induction T with
  | leaf r m e a c P =>
    have := h.1
    simp only [weight]
    unfold r0 at this
    split at this <;> omega
  | node _ _ il _ => simp only [weight]; have := il h.1; omega

theorem unit_good {p d : Nat} (hp : IsPrime p) {T : Tree} (h : valid p d T) :
    ¬ (p:Int) ∣ unit T := by
  induction T with
  | leaf r m e a c P => exact h.2.1
  | node _ _ il ir =>
    exact prime_not_dvd_mul hp (prime_not_dvd_mul hp (data_last h.1).2.1 (il h.1)) (ir h.2)

/-- The rightmost leaf supplies the polynomial. Every other leaf contributes its slope. -/
theorem rightmost_law {p d : Nat} (hp : IsPrime p) {T : Tree} (h : valid p d T) :
    ∃ Q : Poly, ∀ x, eval (difference p d T) x =
      (p:Int)^(weight T) * (unit T * value d (last T) x + p * eval Q x) := by
  induction T with
  | leaf r m e a c P =>
    let H := addPoly (scalePoly 1 (polynomial d a)) (scalePoly p P)
    obtain ⟨Q,hQ⟩ := iterPoly_exact_form hp h.1 H m e
    refine ⟨addPoly (scalePoly (m:Int) P) Q,fun x => ?_⟩
    simp only [difference,weight,unit,last,eval_sub,eval_polyX]
    rw [show perturb p r 1 (polynomial d a) P = scalePoly ((p:Int)^r) H by rfl,hQ]
    simp only [H,value,eval_add,eval_scale]
    grind
  | node L R il ir =>
    obtain ⟨QL,hQL⟩ := il h.1
    obtain ⟨QR,hQR⟩ := ir h.2
    obtain ⟨J,hJ⟩ := derivative_remainder (data_last h.1)
    let wL := weight L
    let wR := weight R
    let uL := unit L
    let uR := unit R
    let B := polynomial d (last L)
    let C := polynomial d (last R)
    let DL := difference p d L
    let DR := difference p d R
    let H := addPoly (scalePoly uR C) (scalePoly p QR)
    have hw : 1 ≤ wR := weight_pos h.2
    let t₁ := scalePoly (slope L*uL) QR
    let t₂ := scalePoly uL (mulPoly H J)
    let t₃ := scalePoly (uL*(p:Int)^(wR-1)) (mulPoly (mulPoly H H) (taylor2 B DR))
    let t₄ := mulPoly H (taylor1 QL DR)
    refine ⟨addPoly t₁ (addPoly t₂ (addPoly t₃ t₄)),fun x => ?_⟩
    have shift : eval (compPoly DL (addPoly polyX DR)) x - eval DL x =
        (p:Int)^wL * (uL*(eval (compPoly B (addPoly polyX DR)) x - eval B x) +
          p*(eval (compPoly QL (addPoly polyX DR)) x - eval QL x)) := by
      simp only [eval_comp,eval_add,eval_polyX]
      rw [hQL (x+eval DR x),hQL x]
      unfold value
      grind
    have dr : eval DR x = (p:Int)^wR * eval H x := by
      simp only [H,eval_add,eval_scale]
      exact hQR x
    have ds : eval DR x * eval DR x =
        (p:Int)^wR * p * (p:Int)^(wR-1) * (eval H x * eval H x) := by
      have e : (p:Int)^wR * (p:Int)^wR = (p:Int)^wR * p * (p:Int)^(wR-1) := by
        rw [← Int.pow_add,show wR+wR = wR+1+(wR-1) by omega,Int.pow_add,Int.pow_succ]
      rw [dr]
      grind
    simp only [difference,weight,unit,last,eval_sub]
    rw [shift,eval_taylor2,eval_taylor1,hJ,Int.pow_add,ds,dr]
    simp only [t₁,t₂,t₃,t₄,H,eval_add,eval_scale,eval_mul,value]
    grind

theorem tree_determinant_iff {p k v : Nat} (hp : IsPrime p) {T : Tree} (h : valid p (k*p) T)
    {nodes : Coeff} (hv : pValDiv p v (vandermondeProd (k*p) nodes)) :
    pValDiv p (v+weight T) (det (k*p+1)
      (vandermondeMat (k*p) nodes (eval (difference p (k*p) T)))) ↔
    ¬ (p:Int) ∣ last T (k*p) := by
  obtain ⟨Q,hQ⟩ := rightmost_law hp h
  have e : eval (difference p (k*p) T) =
      eval (perturb p (weight T) (unit T) (polynomial (k*p) (last T)) Q) := by
    funext x
    rw [hQ]; simp only [perturb,value,eval_scale,eval_add]
  rw [e]
  exact perturbed_val_iff hp (unit_good hp h) Q hv

end Higher
