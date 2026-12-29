import Init

/-! Exact certificate calculus. Lists count occurrences. Scalar arguments are
polynomial unless a field, sign condition, or discrete operation is explicit. -/
set_option autoImplicit false
namespace CoreCert
open Std Lean.Grind

variable {R I J : Type}

section Sums
variable [CommRing R]

def total (s : List I) (f : I → R) : R :=
  s.foldr (fun i z => f i + z) 0

@[simp] theorem empty (f : I → R) : total [] f = 0 := rfl
@[simp] theorem cons (i : I) (s : List I) (f : I → R) :
    total (i :: s) f = f i + total s f := rfl

theorem zero (s : List I) : total s (fun _ => (0 : R)) = 0 := by
  induction s <;> simp_all [Semiring.add_zero]

theorem linear (s : List I) (f g : I → R) :
    total s (fun i => f i + g i) = total s f + total s g := by
  induction s with
  | nil => simp [Semiring.add_zero]
  | cons i s ih => rw [cons, ih, cons, cons]; grind

theorem scale (s : List I) (a : R) (f : I → R) :
    total s (fun i => a * f i) = a * total s f := by
  induction s with
  | nil => simp [Semiring.mul_zero]
  | cons i s ih => rw [cons, ih, cons]; grind

theorem scaleRight (s : List I) (f : I → R) (a : R) :
    total s (fun i => f i * a) = total s f * a := by
  induction s with
  | nil => simp [Semiring.zero_mul]
  | cons i s ih => rw [cons, ih, cons]; grind

theorem fubini (s : List I) (t : List J) (f : I → J → R) :
    total s (fun i => total t (f i)) = total t (fun j => total s (fun i => f i j)) := by
  induction s with
  | nil => simp only [empty, zero]
  | cons i s ih => simp only [cons, ih, linear]

theorem telescope (n : Nat) (f : Nat → R) :
    total (List.range n) (fun i => f (i+1) - f i) = f n - f 0 := by
  have snoc (s : List Nat) (i : Nat) (g : Nat → R) :
      total (s ++ [i]) g = total s g + g i := by
    induction s with
    | nil => simp only [List.nil_append, cons, empty]; grind
    | cons _ _ ih => rw [List.cons_append, cons, ih, cons]; grind
  induction n with
  | zero => rw [List.range_zero, empty]; grind
  | succ n ih => rw [List.range_succ, snoc, ih]; grind

def quad (s : List I) (A : I → I → R) (x : I → R) : R :=
  total s fun i => total s fun j => (x i * x j) * A i j

/-- The pivots and columns may be rectangular or rank deficient. -/
theorem ldl (s : List I) (t : List J) (A : I → I → R) (L : I → J → R)
    (d : J → R) (x : I → R)
    (fac : ∀ i j, A i j = total t (fun k => d k * (L i k * L j k))) :
    quad s A x = total t (fun k => d k * (total s (fun i => x i * L i k)) ^ 2) := by
  have row (i : I) :
      total s (fun j => (x i * x j) * A i j) =
      total t (fun k => (d k * (x i * L i k)) * total s (fun j => x j * L j k)) := by
    simp only [fac, ← scale]
    rw [fubini]
    apply congrArg (total t)
    funext k
    apply congrArg (total s)
    funext j
    grind
  unfold quad
  simp only [row]
  rw [fubini]
  apply congrArg (total t)
  funext k
  rw [scaleRight, scale]
  grind

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

theorem mono (s : List I) {f g : I → R} (h : ∀ i ∈ s, f i ≤ g i) :
    total s f ≤ total s g := by
  induction s with
  | nil => exact le_refl _
  | cons i s ih =>
    have hi := h i (by simp)
    have hs := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    rw [cons, cons]
    grind

theorem nonneg (s : List I) {f : I → R} (h : ∀ i ∈ s, 0 ≤ f i) :
    0 ≤ total s f := by
  simpa only [zero] using mono (f := fun _ => 0) s h

theorem sos (s : List I) (d x : I → R) (hd : ∀ i ∈ s, 0 ≤ d i) :
    0 ≤ total s (fun i => d i * x i ^ 2) :=
  nonneg s fun i hi => OrderedRing.mul_nonneg (hd i hi) OrderedRing.sq_nonneg

theorem psd (s : List I) (t : List J) (A : I → I → R) (L : I → J → R)
    (d : J → R) (hd : ∀ k ∈ t, 0 ≤ d k)
    (fac : ∀ i j, A i j = total t (fun k => d k * (L i k * L j k))) (x : I → R) :
    0 ≤ quad s A x := by
  rw [ldl s t A L d x fac]
  exact sos t d _ hd

theorem cauchy (s : List I) (x y : I → R) :
    total s (fun i => x i * y i) ^ 2 ≤
      total s (fun i => x i ^ 2) * total s (fun i => y i ^ 2) := by
  have cross (a b : R) (t : List I) :
      0 ≤ a^2 * total t (fun i => y i ^ 2) + b^2 * total t (fun i => x i ^ 2)
          - 2*a*b * total t (fun i => x i * y i) := by
    induction t with
    | nil => simp only [empty]; grind
    | cons j t ih =>
      have hs : 0 ≤ (a*y j - b*x j)^2 := OrderedRing.sq_nonneg
      simp only [cons]
      grind
  induction s with
  | nil => simp only [empty]; grind
  | cons i s ih =>
    have h := cross (x i) (y i) s
    simp only [cons]
    grind

/-- Pair a primal and a dual point with the opposite residuals. -/
theorem conic {p b pairing primalSlack dualSlack : R}
    (hp : p + dualSlack = pairing) (hb : pairing + primalSlack = b)
    (hd : 0 ≤ dualSlack) (hs : 0 ≤ primalSlack) : p ≤ b := by grind

theorem weakDuality (s : List I) (t : List J) (A : I → J → R)
    (b y : I → R) (c x : J → R) (hy : ∀ i ∈ s, 0 ≤ y i) (hx : ∀ j ∈ t, 0 ≤ x j)
    (primal : ∀ i ∈ s, total t (fun j => A i j * x j) ≤ b i)
    (dual : ∀ j ∈ t, c j ≤ total s (fun i => y i * A i j)) :
    total t (fun j => c j * x j) ≤ total s (fun i => y i * b i) := by
  calc
    _ ≤ total t (fun j => total s (fun i => y i * A i j) * x j) :=
      mono t fun j hj => OrderedRing.mul_le_mul_of_nonneg_right (dual j hj) (hx j hj)
    _ = total s (fun i => y i * total t (fun j => A i j * x j)) := by
      simp only [← scaleRight, ← scale, Semiring.mul_assoc]
      rw [fubini]
    _ ≤ _ := mono s fun i hi => OrderedRing.mul_le_mul_of_nonneg_left (primal i hi) (hy i hi)

end Sums

/-- An adjoint pair transfers cone membership to a weak dual bound. -/
theorem conicDuality {X Y : Type} [Sub X] [Sub Y] (K : X → Prop) (H : Y → Prop)
    (p : X → X → Rat) (q : Y → Y → Rat) (A : X → Y) (B : Y → X)
    (adj : ∀ u v, p (B v) u = q v (A u))
    (subP : ∀ a b u, p (a-b) u = p a u - p b u)
    (subQ : ∀ v a b, q v (a-b) = q v a - q v b)
    (x c : X) (y b : Y) (hx : K x) (hs : H (b - A x))
    (hy : ∀ h, H h → 0 ≤ q y h) (hd : ∀ k, K k → 0 ≤ p (B y - c) k) :
    p c x ≤ q y b := by
  apply conic (pairing := q y (A x)) (dualSlack := p (B y - c) x)
    (primalSlack := q y (b - A x))
  · rw [subP, adj]; grind
  · rw [subQ]; grind
  · exact hd x hx
  · exact hy _ hs

theorem floorBound {z m b : Int} (hm : 0 < m) (h : z*m ≤ b) : z ≤ b/m :=
  Int.le_ediv_of_mul_le hm h

/-- Best upper endpoint of a residue class even when b is negative. -/
theorem residueBound {z m b r : Int} (hm : 0 < m) (h : z ≤ b)
    (hr : z % m = r) : z ≤ r + m * ((b-r)/m) := by
  have e := Int.emod_add_mul_ediv z m
  rw [hr] at e
  have u : z/m ≤ (b-r)/m := floorBound hm (by rw [Int.mul_comm]; omega)
  have := Int.mul_le_mul_of_nonneg_left u (Int.le_of_lt hm)
  omega

theorem splitBound {z m cap : Int} (hm : 0 < m) (b : Int → Int)
    (h : z ≤ b (z % m)) (branches : ∀ r, 0 ≤ r → r < m → r + m*((b r-r)/m) ≤ cap) :
    z ≤ cap :=
  Int.le_trans (residueBound hm h rfl)
    (branches _ (Int.emod_nonneg z (by omega)) (Int.emod_lt_of_pos z hm))

structure Box where
  lo : Rat
  hi : Rat

namespace Box
def mem (a : Box) (x : Rat) : Prop := a.lo ≤ x ∧ x ≤ a.hi
def point (x : Rat) : Box := ⟨x, x⟩
def cut (a b : Box) : Box := ⟨max a.lo b.lo, min a.hi b.hi⟩
def add (a b : Box) : Box := ⟨a.lo + b.lo, a.hi + b.hi⟩
def neg (a : Box) : Box := ⟨-a.hi, -a.lo⟩
def sub (a b : Box) : Box := a.add b.neg
def span (u v : Rat) : Box := ⟨min u v, max u v⟩
def hull (a b : Box) : Box := ⟨min a.lo b.lo, max a.hi b.hi⟩
def mul (a b : Box) : Box :=
  hull (span (a.lo*b.lo) (a.lo*b.hi)) (span (a.hi*b.lo) (a.hi*b.hi))

variable {a b : Box} {x y : Rat}

theorem singleton (x : Rat) : (point x).mem x := ⟨Rat.le_refl, Rat.le_refl⟩

theorem cut_iff : (cut a b).mem x ↔ a.mem x ∧ b.mem x := by
  simp only [mem, cut, Rat.min_def, Rat.max_def]
  split <;> split <;> grind

theorem add_sound (hx : a.mem x) (hy : b.mem y) : (add a b).mem (x+y) := by
  unfold mem add at *
  grind

theorem neg_sound (hx : a.mem x) : a.neg.mem (-x) :=
  ⟨Rat.neg_le_neg hx.2, Rat.neg_le_neg hx.1⟩

theorem sub_sound (hx : a.mem x) (hy : b.mem y) : (sub a b).mem (x-y) := by
  rw [Rat.sub_eq_add_neg]
  exact add_sound hx (neg_sound hy)

private theorem between {c : Box} {k : Rat} (hx : a.mem x)
    (hl : c.mem (k*a.lo)) (hr : c.mem (k*a.hi)) : c.mem (k*x) := by
  by_cases h : 0 ≤ k
  · exact ⟨Rat.le_trans hl.1 (Rat.mul_le_mul_of_nonneg_left hx.1 h),
      Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hx.2 h) hr.2⟩
  · have hn : k ≤ 0 := by grind
    exact ⟨Rat.le_trans hr.1 (OrderedRing.mul_le_mul_of_nonpos_left hx.2 hn),
      Rat.le_trans (OrderedRing.mul_le_mul_of_nonpos_left hx.1 hn) hl.2⟩

private theorem corners (u v w z : Rat) :
    let c := hull (span u v) (span w z)
    c.mem u ∧ c.mem v ∧ c.mem w ∧ c.mem z := by
  simp only [hull, span, mem, Rat.min_def, Rat.max_def]
  grind

theorem mul_sound (hx : a.mem x) (hy : b.mem y) : (mul a b).mem (x*y) := by
  obtain ⟨p,q,r,s⟩ := corners (a.lo*b.lo) (a.lo*b.hi) (a.hi*b.lo) (a.hi*b.hi)
  have l := between hy p q
  have u := between hy r s
  rw [Rat.mul_comm a.lo y] at l
  rw [Rat.mul_comm a.hi y] at u
  rw [Rat.mul_comm x y]
  exact between hx l u

def away (b : Box) : Prop := 0 < b.lo ∨ b.hi < 0
def inv (b : Box) : Box := ⟨b.hi⁻¹, b.lo⁻¹⟩
def div (a b : Box) : Box := a.mul b.inv

theorem ne_zero (g : b.away) (hx : b.mem x) : x ≠ 0 := by
  unfold away at g
  unfold mem at hx
  grind

private theorem reverse (g : b.away) (hx : b.mem x) (hy : b.mem y)
    (h : x ≤ y) : y⁻¹ ≤ x⁻¹ := by
  have p : 0 < x*y := by
    unfold mem at hx hy
    cases g with
    | inl hpos => exact Rat.mul_pos (by grind) (by grind)
    | inr hneg =>
      have ht := Rat.mul_pos (a := -x) (b := -y) (by grind) (by grind)
      rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at ht
      exact ht
  apply Rat.le_of_mul_le_mul_left _ p
  rw [Rat.mul_assoc x y, Rat.mul_inv_cancel y (ne_zero g hy), Rat.mul_one,
      Rat.mul_comm x y, Rat.mul_assoc y x, Rat.mul_inv_cancel x (ne_zero g hx), Rat.mul_one]
  exact h

theorem inv_sound (g : b.away) (hx : b.mem x) : b.inv.mem (x⁻¹) := by
  have h := Rat.le_trans hx.1 hx.2
  exact ⟨reverse g hx ⟨h, Rat.le_refl⟩ hx.2, reverse g ⟨Rat.le_refl, h⟩ hx hx.1⟩

theorem div_sound (g : b.away) (hx : a.mem x) (hy : b.mem y) : (div a b).mem (x/y) := by
  rw [Rat.div_def]
  exact mul_sound hx (inv_sound g hy)

end Box

namespace Poly
variable [CommRing R]
/-- The first-kind Chebyshev recurrence, valid over integers and rationals. -/
def T (x : R) : Nat → R
  | 0 => 1
  | 1 => x
  | n + 2 => 2 * x * T x (n + 1) - T x n

@[simp] theorem T_zero (x : R) : T x 0 = 1 := by rw [T]
@[simp] theorem T_one (x : R) : T x 1 = x := by rw [T]
theorem T_step (x : R) (n : Nat) :
    T x (n+2) = 2 * x * T x (n+1) - T x n := by rw [T]

/-- Pair a coefficient list with samples beginning at index `n`. -/
def dot (f : Nat → R) : Nat → List R → R
  | _, [] => 0
  | n, c :: cs => c * f n + dot f (n+1) cs

theorem dot_step (x : R) (cs : List R) (n : Nat) :
    dot (T x) (n+2) cs = 2*x * dot (T x) (n+1) cs - dot (T x) n cs := by
  induction cs generalizing n with
  | nil => simp only [dot]; grind
  | cons c cs ih =>
    simp only [dot]
    rw [T_step x n, ih (n+1)]
    grind

/-- Horner evaluation at z = x + i y with y² = 1 - x².
The pair stores A, B in A + i y B, including when y = 0. -/
def phase (x : R) : List R → R × R
  | [] => (0, 0)
  | c :: cs =>
    let (a, b) := phase x cs
    (c + x*a - (1-x^2)*b, a + x*b)

theorem phase_real (x : R) (q : List R) :
    (phase x q).1 = dot (T x) 0 q ∧
    x*(phase x q).1 - (1-x^2)*(phase x q).2 = dot (T x) 1 q := by
  induction q with
  | nil => simp only [phase, dot]; grind
  | cons c cs ih =>
    simp only [phase, dot, T_zero, T_one]
    rw [dot_step x cs 0]
    grind

/-- The expansion has diagonal terms c² and off-diagonal terms
2 cᵢ cⱼ T_{j-i}(x) for i < j. -/
def corr (x : R) : List R → R
  | [] => 0
  | c :: cs => c^2 + 2*c * dot (T x) 1 cs + corr x cs

theorem corr_norm (x : R) (q : List R) :
    corr x q = (phase x q).1 ^ 2 + (1-x^2) * (phase x q).2 ^ 2 := by
  induction q with
  | nil => simp only [phase, corr]; grind
  | cons c cs ih =>
    simp only [phase, corr]
    rw [ih, ← (phase_real x cs).2]
    grind

theorem corr_abs_square (x y : R) (circle : x^2 + y^2 = 1) (q : List R) :
    corr x q = (phase x q).1 ^ 2 + (y * (phase x q).2) ^ 2 := by
  rw [corr_norm]
  grind

def horner (x : R) : List R → R
  | [] => 0
  | a :: l => a + x * horner x l

theorem horner_spec (x : R) (q : List R) (n : Nat) :
    dot (fun i => x^i) n q = x^n * horner x q := by
  induction q generalizing n with
  | nil => simp only [dot, horner, Semiring.mul_zero]
  | cons _ _ ih => rw [dot, horner, ih, Semiring.pow_succ]; grind

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

theorem fejer {x : R} (hx : x^2 ≤ 1) (q : List R) : 0 ≤ corr x q := by
  rw [corr_norm]
  have a : 0 ≤ (phase x q).1 ^ 2 := OrderedRing.sq_nonneg
  have b : 0 ≤ (1-x^2) * (phase x q).2 ^ 2 :=
    OrderedRing.mul_nonneg (by grind) OrderedRing.sq_nonneg
  grind

end Poly

section Metric
variable {X : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]
attribute [local instance] Semiring.natCast

def radii (Y Z W r : R) := Y + (Z-1)*r + W*r^2

theorem margins {Y Z W r : R} (hr : 0 < r) (hz : 0 ≤ Z) (hw : 0 ≤ W)
    (p : radii Y Z W r < 0) (dp : radii Y Z W r + W*r^2 < Y) :
    Y + (Z+W*r)*r < r ∧ 0 ≤ Z + 2*W*r ∧ Z + 2*W*r < 1 := by
  unfold radii at p dp
  have := OrderedRing.mul_nonneg hw (show 0 ≤ r by grind)
  refine ⟨by grind, by grind, ?_⟩
  apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right hr).mp
  grind

structure Metric (X R : Type) [Field R] [LE R] where
  d : X → X → R
  refl : ∀ x, d x x = 0
  symm : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x z ≤ d x y + d y z
  nonneg : ∀ x y, 0 ≤ d x y
  sep : ∀ x y, d x y ≤ 0 → x = y

namespace Metric
variable (M : Metric X R) (c : X) (r : R) (F : X → X) (q : R)

def inside (x : X) := M.d x c ≤ r

structure Contraction : Prop where
  radius : 0 ≤ r
  lower : 0 ≤ q
  upper : q < 1
  self : ∀ x, M.inside c r x → M.inside c r (F x)
  lip : ∀ x y, M.inside c r x → M.inside c r y → M.d (F x) (F y) ≤ q * M.d x y

theorem newton {Y Z W : R} (hr : 0 < r) (hz : 0 ≤ Z) (hw : 0 ≤ W)
    (p : radii Y Z W r < 0) (dp : radii Y Z W r + W*r^2 < Y)
    (image : ∀ x, M.inside c r x → M.d (F x) c ≤ Y + (Z+W*r)*r)
    (slope : ∀ x y, M.inside c r x → M.inside c r y →
      M.d (F x) (F y) ≤ (Z+2*W*r)*M.d x y) :
    M.Contraction c r F (Z+2*W*r) := by
  obtain ⟨h, l, u⟩ := margins hr hz hw p dp
  refine ⟨by grind, l, u, ?_, slope⟩
  intro x hx
  have := image x hx
  unfold inside
  grind

theorem krawczyk {Y η B δ : R} (hr : 0 ≤ r) (hl : 0 ≤ η+B*δ)
    (hu : η+B*δ < 1) (size : Y + (η+B*δ)*r ≤ r) (defect : M.d (F c) c ≤ Y)
    (slope : ∀ x y, M.inside c r x → M.inside c r y →
      M.d (F x) (F y) ≤ (η+B*δ)*M.d x y) : M.Contraction c r F (η+B*δ) := by
  refine ⟨hr, hl, hu, ?_, slope⟩
  intro x hx
  have hc : M.inside c r c := by unfold inside; rw [M.refl]; exact hr
  have h := slope x c hx hc
  have t := M.triangle (F x) (F c) c
  have b := OrderedRing.mul_le_mul_of_nonneg_left (show M.d x c ≤ r from hx) hl
  unfold inside
  grind

theorem unique (h : M.Contraction c r F q) {x y : X} (a : M.inside c r x)
    (b : M.inside c r y) (fx : F x = x) (fy : F y = y) : x = y := by
  have l := h.lip x y a b
  rw [fx, fy] at l
  apply M.sep
  by_cases hp : 0 < M.d x y
  · have := OrderedRing.mul_lt_mul_of_pos_right h.upper hp
    grind
  · grind

/-- Offset formulation of the Cauchy criterion and convergence on a closed ball.
The factor two is a choice of tolerance, avoiding any division of distances. -/
def CompleteBall : Prop :=
  ∀ u : Nat → X, (∀ i, M.inside c r (u i)) →
    (∀ ε : R, 0 < ε → ∃ n, ∀ i j, M.d (u (n+i)) (u (n+j)) < ε) →
    ∃ z, M.inside c r z ∧ ∀ ε : R, 0 < ε → ∃ n, ∀ i, 2*M.d (u (n+i)) z < ε

def orbit (c : X) (F : X → X) : Nat → X
  | 0 => c
  | n+1 => F (orbit c F n)

private theorem decay (arch : ∀ a b : R, 0 < a → ∃ n : Nat, b < n*a)
    (hu : q < 1) (ε : R) (he : 0 < ε) : ∃ n : Nat, q^n*(r+r) < ε := by
  apply Classical.byContradiction
  intro fail
  have drop := OrderedRing.mul_pos (show 0 < 1-q by grind) he
  obtain ⟨n,hn⟩ := arch _ (r+r) drop
  have step (k : Nat) : ε ≤ q^k*(r+r) := by
    by_cases h : q^k*(r+r) < ε
    · exact False.elim (fail ⟨k,h⟩)
    · grind
  have bound (k : Nat) : q^k*(r+r) + k*((1-q)*ε) ≤ r+r := by
    induction k with
    | zero => rw [Semiring.pow_zero, Semiring.natCast_zero]; grind
    | succ k ih =>
      have := OrderedRing.mul_le_mul_of_nonneg_left (step k) (show 0 ≤ 1-q by grind)
      rw [Semiring.pow_succ, Semiring.natCast_succ]
      grind
  have := bound n
  have := step n
  grind

theorem banach (h : M.Contraction c r F q) (complete : M.CompleteBall c r)
    (arch : ∀ a b : R, 0 < a → ∃ n : Nat, b < n*a) :
    ∃ z, M.inside c r z ∧ F z = z ∧ ∀ y, M.inside c r y → F y = y → y = z := by
  let u := orbit c F
  have iter (i : Nat) : u (i+1) = F (u i) := rfl
  have stay (i : Nat) : M.inside c r (u i) := by
    induction i with
    | zero => change M.d c c ≤ r; rw [M.refl]; exact h.radius
    | succ i ih => exact h.self _ ih
  have diam (n i j : Nat) : M.d (u (n+i)) (u (n+j)) ≤ q^n*(r+r) := by
    induction n with
    | zero =>
      rw [Nat.zero_add, Nat.zero_add, Semiring.pow_zero, Semiring.one_mul]
      have t := M.triangle (u i) c (u j)
      rw [M.symm c (u j)] at t
      have a := stay i
      have b := stay j
      unfold inside at a b
      grind
    | succ n ih =>
      rw [Nat.succ_add, Nat.succ_add, iter, iter, Semiring.pow_succ]
      have a := h.lip _ _ (stay (n+i)) (stay (n+j))
      have b := OrderedRing.mul_le_mul_of_nonneg_left ih h.lower
      grind
  have cauchy (ε : R) (he : 0 < ε) : ∃ n, ∀ i j, M.d (u (n+i)) (u (n+j)) < ε := by
    obtain ⟨n,hn⟩ := decay r q arch h.upper ε he
    exact ⟨n, fun i j => by have := diam n i j; grind⟩
  obtain ⟨z, hz, lim⟩ := complete u stay cauchy
  have fix : F z = z := by
    apply M.sep
    by_cases hp : 0 < M.d (F z) z
    · obtain ⟨n, hn⟩ := lim _ hp
      have a := hn 0
      have b := hn 1
      have t := M.triangle (F z) (F (u n)) z
      have l := h.lip z (u n) hz (stay n)
      rw [M.symm z (u n)] at l
      rw [Nat.add_zero] at a
      rw [iter] at b
      have hq := OrderedRing.mul_le_mul_of_nonneg_right
        (show q ≤ 1 by have := h.upper; grind) (M.nonneg (u n) z)
      grind
    · grind
  exact ⟨z,hz,fix,fun _ hy fy => M.unique c r F q h hy hz fy fix⟩

end Metric
end Metric

section Symmetry
variable [Field R]

theorem reindex (s : List I) (T : I → I) (perm : (s.map T).Perm s) (f : I → R) :
    total s (fun i => f (T i)) = total s f := by
  have h : total s (fun i => f (T i)) = total (s.map T) f := by
    clear perm
    induction s with
    | nil => rfl
    | cons _ _ ih => rw [List.map_cons, cons, cons, ih]
  rw [h]
  exact perm.foldr_eq' (f := fun i z => f i + z) (fun _ _ _ _ _ => by grind) 0

/-- One symmetry suffices, including on orbits with repeated points. -/
theorem orbitZero (s : List I) (T : I → I) (perm : (s.map T).Perm s)
    (f : I → R) (a : R) (ne : a ≠ 1) (eig : ∀ i, f (T i) = a*f i) :
    total s f = 0 := by
  have h := reindex s T perm f
  simp only [eig, scale] at h
  have e : (a-1)*total s f = 0 := by grind
  exact (Field.of_mul_eq_zero e).resolve_left (by grind)

/-- The interface for a finite group is its enumeration and translation law.
Only the translating element g needs to distinguish the characters. -/
theorem orthogonal (s : List I) (mul : I → I → I)
    (perm : ∀ g, (s.map (mul g)).Perm s) (χ ψ : I → R)
    (hχ : ∀ a b, χ (mul a b) = χ a * χ b) (hψ : ∀ a b, ψ (mul a b) = ψ a * ψ b)
    (g : I) (ne : χ g ≠ ψ g) (nz : ∀ a, ψ a ≠ 0) :
    total s (fun i => χ i / ψ i) = 0 := by
  have cancel (a : I) : χ a / ψ a * ψ a = χ a := Field.div_mul_cancel (nz a)
  apply orbitZero s (mul g) (perm g) _ (χ g / ψ g)
  · intro h
    have := cancel g
    rw [h, Semiring.one_mul] at this
    exact ne this.symm
  · intro i
    have z : (χ (mul g i) / ψ (mul g i) - χ g / ψ g * (χ i / ψ i)) * ψ (mul g i) = 0 := by
      have ex (a b c d : R) : a*b*(c*d) = a*c*(b*d) := by grind
      have diff (a b c : R) : (a-b)*c = a*c-b*c := by grind
      rw [diff, cancel, hχ, hψ, ex, cancel, cancel]
      grind
    have e := (Field.of_mul_eq_zero z).resolve_right (nz _)
    exact AddCommGroup.sub_eq_zero_iff.mp e

end Symmetry

/-- The checker may be incomplete. Acceptance has a proof for every input. -/
structure VerifiedCertificate (W : Type) (P : W → Prop) where
  check : W → Bool
  sound : ∀ w, check w = true → P w

theorem reflect {W : Type} {P : W → Prop} (v : VerifiedCertificate W P)
    (w : W) (pass : v.check w = true) : P w := v.sound w pass

/-- A symmetric 2 by 2 matrix with an explicit unit lower triangular factor. -/
structure Gram where
  a : Rat
  b : Rat
  c : Rat
  l : Rat
  d : Rat

def Gram.valid (w : Gram) : Prop := ∀ x y : Rat, 0 ≤ w.a*x^2 + 2*w.b*x*y + w.c*y^2

def gramCheck : VerifiedCertificate Gram Gram.valid where
  check w := decide (0 ≤ w.a ∧ 0 ≤ w.d ∧ w.b = w.a*w.l ∧ w.c = w.a*w.l^2+w.d)
  sound w pass := by
    obtain ⟨ha,hd,hb,hc⟩ := _root_.of_decide_eq_true pass
    intro x y
    have h := OrderedRing.mul_nonneg ha (show 0 ≤ (x+w.l*y)^2 from OrderedRing.sq_nonneg)
    have k := OrderedRing.mul_nonneg hd (show 0 ≤ y^2 from OrderedRing.sq_nonneg)
    rw [hb,hc]
    grind

theorem squareGap {p q z : Rat} (e : q-p = z^2) : p ≤ q := by
  have h : 0 ≤ z^2 := OrderedRing.sq_nonneg
  grind

theorem countOnes (s : List I) : total s (fun _ => (1 : Int)) = s.length := by
  induction s with
  | nil => rfl
  | cons i s ih => rw [cons, ih, List.length_cons]; omega

theorem shiftSum (f : Nat → Int) (n : Nat) :
    total (List.range n) (fun i => f (i+1)) - total (List.range n) f = f n - f 0 := by
  have aux (s : List Nat) : total s (fun i => f (i+1)) - total s f =
      total s (fun i => f (i+1) - f i) := by
    induction s with
    | nil => rfl
    | cons _ _ ih => simp only [cons]; omega
  rw [aux, telescope]

namespace Examples

theorem clockCap (C E K : Rat) (hc : 0 < C) (law : 2*C*K^2 = 3*E*(C-E)) :
    8*K^2 ≤ 3*C := by
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left hc).mp
  have h := squareGap (p := 4*E*(C-E)) (q := C^2) (z := C-2*E) (by grind)
  grind

theorem wiener (s c v a b : Rat) :
    (s*v-c^2)*b^2 ≤ v*(s*b^2-2*c*a*b+v*a^2) :=
  squareGap (z := v*a-c*b) (by grind)

theorem traceBound (s : List I) (x : I → Int) :
    total s x ^ 2 ≤ (s.length : Int) * total s (fun i => x i ^ 2) := by
  simpa only [Int.one_mul, Int.one_pow, countOnes] using cauchy s (fun _ => 1) x

theorem retain {a d : Box} {x m v u : Rat} (hx : a.mem x) (hu : d.mem u)
    (safe : d.away) (slope : v = (m-x)*u) :
    (a.cut ((Box.point m).sub ((Box.point v).div d))).mem x := by
  have h := Box.sub_sound (Box.singleton m) (Box.div_sound safe (Box.singleton v) hu)
  have e : m-v/u = x := by rw [slope, Rat.mul_div_cancel (Box.ne_zero safe hu)]; grind
  rw [e] at h
  exact Box.cut_iff.mpr ⟨hx,h⟩

theorem tensorBudget (s : List I) (t : List J) (w : I → Int) (e : I → J → Int)
    (b : Int) (cap : ∀ j ∈ t, total s (fun i => w i * e i j) ≤ b) :
    total s (fun i => w i * total t (e i)) ≤ total t (fun _ => b) := by
  simp only [← scale]
  rw [fubini]
  exact mono t cap

theorem periodicShift (f : Nat → Int) (n : Nat) (h : f n = f 0) :
    total (List.range n) (fun i => f (i+1)) = total (List.range n) f := by
  have := shiftSum f n
  omega

theorem pdeTest (y a b w r : Rat) (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : 0 ≤ w)
    (p : radii y (a+b) w r < 0) (dp : radii y (a+b) w r + w*r^2 < y) :
    y+(a+b+w*r)*r < r ∧ 0 ≤ a+b+2*w*r ∧ a+b+2*w*r < 1 :=
  margins hr (Rat.add_nonneg ha hb) hw p dp

theorem oddOrbit (s : List Rat) (sym : (s.map Neg.neg).Perm s)
    (f : Rat → Rat) (odd : ∀ x, f (-x) = -f x) : total s f = 0 := by
  apply orbitZero s Neg.neg sym f (-1) (by grind)
  intro x
  rw [odd]
  grind

theorem cosineLower (q : List Rat) (x : Rat) (lo : -1 ≤ x) (hi : x ≤ 1) :
    0 ≤ Poly.corr x q := by
  have := Rat.mul_nonneg (show 0 ≤ 1-x by grind) (show 0 ≤ 1+x by grind)
  exact Poly.fejer (by grind) q

theorem certifiedForm : Gram.valid ⟨2, -1, 2, -1/2, 3/2⟩ :=
  reflect gramCheck _ (by decide +kernel)

end Examples
end CoreCert
