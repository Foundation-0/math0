import Init

/-! Finite wire-price projection and cap saturation. All scalars are rational.
    The normalization is x = t * ell, where ell represents log 2. -/
set_option autoImplicit false
namespace ShtukaG2.Tariff

abbrev Grid := Nat → Nat → Rat

def sum : Nat → (Nat → Rat) → Rat
  | 0, _ => 0
  | k+1, f => sum k f + f k

def mixed (d : Grid) (i j : Nat) :=
  d i (j+1) + d (i+1) j - d i j - d (i+1) (j+1)

def H (d : Grid) (i j : Nat) := min (d i j) (d (i+1) (j+1))

theorem sum_le (n : Nat) {f g : Nat → Rat} (h : ∀ i, i < n → f i ≤ g i) :
    sum n f ≤ sum n g := by
  induction n with
  | zero => exact Rat.le_refl
  | succ n ih =>
    have := ih fun i hi => h i (by omega)
    have := h n (by omega)
    rw [sum, sum]
    grind

theorem sum_const (n : Nat) (c : Rat) : sum n (fun _ => c) = n*c := by
  induction n with
  | zero => simp [sum]
  | succ n ih => simp only [sum, ih, Rat.natCast_add]; grind

theorem diff_sum (n : Nat) (f : Nat → Rat) :
    sum n (fun i => f i - f (i+1)) = f 0 - f n := by
  induction n with
  | zero => simp [sum]; grind
  | succ n ih => rw [sum, ih]; grind

theorem row_sum (d : Grid) (i n : Nat) :
    sum n (mixed d i) = (d i n - d i 0) - (d (i+1) n - d (i+1) 0) := by
  induction n with
  | zero => simp [sum]; grind
  | succ n ih => rw [sum, ih]; unfold mixed; grind

theorem telescope (d : Grid) (m n : Nat) :
    sum m (fun i => sum n (mixed d i)) = d 0 n + d m 0 - d 0 0 - d m n := by
  simp only [row_sum]
  rw [diff_sum m (fun i => d i n - d i 0)]
  grind

/-- The rectangle from (a,b) to (k,l). -/
theorem rectangle {d : Grid} {n : Nat} {t : Rat}
    (cell : ∀ i j, i < n → j < n → mixed d i j ≤ t)
    (a b k l : Nat) (ha : a ≤ k) (hb : b ≤ l) (hk : k ≤ n) (hl : l ≤ n) :
    d a l + d k b - d a b - d k l ≤ ((k : Rat)-a)*((l : Rat)-b)*t := by
  let f : Grid := fun i j => d (a+i) (b+j)
  have h := sum_le (k-a) (f := fun i => sum (l-b) (mixed f i))
      (g := fun _ => sum (l-b) (fun _ => t)) fun i hi =>
    sum_le (l-b) fun j hj => cell (a+i) (b+j) (by omega) (by omega)
  rw [telescope, sum_const, sum_const] at h
  simp only [f, Nat.add_zero, Nat.add_sub_of_le ha, Nat.add_sub_of_le hb] at h
  have e : ((k-a : Nat) : Rat) + a = k := by rw [← Rat.natCast_add, Nat.sub_add_cancel ha]
  have e' : ((l-b : Nat) : Rat) + b = l := by rw [← Rat.natCast_add, Nat.sub_add_cancel hb]
  rw [show ((k-a : Nat) : Rat) = (k : Rat)-a by grind,
      show ((l-b : Nat) : Rat) = (l : Rat)-b by grind] at h
  grind

/-- Symmetry is encoded by the two undirected row pseudometrics and one cross
    table. Only the triangles used in the proof are required. -/
structure Rows (n : Nat) (g s : Rat) where
  A : Grid
  B : Grid
  d : Grid
  symA : ∀ i j, A i j = A j i
  symB : ∀ i j, B i j = B j i
  zeroA : A 0 0 = 0
  zeroB : B 0 0 = 0
  endA : A n n = 0
  endB : B n n = 0
  triA : ∀ i j k, A i k ≤ A i j + A j k
  triB : ∀ i j k, B i k ≤ B i j + B j k
  left : ∀ i k j, d i j ≤ A i k + d k j
  right : ∀ i k j, d i j ≤ d i k + B k j
  premium : 1+g ≤ d 0 n + d n 0
  vertical : d 0 0 + d n n ≤ 1
  broken : ∀ i j, A 0 i + A i n + (B 0 j + B j n) ≤ 1
  stepA : ∀ i, i < n → A i (i+1) ≤ s
  stepB : ∀ i, i < n → B i (i+1) ≤ s

variable {n : Nat} {g s t : Rat}

namespace Rows
variable (r : Rows n g s)

theorem path (i j k l : Nat) : r.d i j ≤ r.A i k + r.d k l + r.B l j := by
  have := r.left i k j
  have := r.right k l j
  grind

theorem routes (i j : Nat) : g/2 ≤ r.d i j ∧ r.d i j ≤ 1 := by
  have := r.premium
  have := r.vertical
  have := r.broken i j
  have := r.path 0 n i j
  have := r.path n 0 i j
  have := r.path i j 0 0
  have := r.path i j n n
  have := r.symA n i
  have := r.symA i 0
  have := r.symB j 0
  have := r.symB n j
  grind

theorem bounds (i j : Nat) : g/2 ≤ H r.d i j ∧ H r.d i j ≤ 1 := by
  have := r.routes i j
  have := r.routes (i+1) (j+1)
  unfold H
  grind

def Comparison (rho t : Rat) : Prop :=
  ∀ i j, i < n → j < n →
    r.A i (i+1) + (r.d i j - r.d (i+1) (j+1)).abs ≤ H r.d i j * rho →
    r.B j (j+1) ≤ H r.d i j * rho → mixed r.d i j ≤ t * H r.d i j

theorem comparison {rho : Rat} (hs : 0 ≤ s) (hr : 0 ≤ rho) (scale : g*rho = 6*s)
    (swap : r.Comparison rho t) (i j : Nat) (hi : i < n) (hj : j < n) :
    mixed r.d i j ≤ t * H r.d i j := by
  have a := r.stepA i hi
  have b := r.stepB j hj
  have := r.path i j (i+1) (j+1)
  have := r.path (i+1) (j+1) i j
  have := r.symA i (i+1)
  have := r.symB j (j+1)
  have lo := Rat.mul_le_mul_of_nonneg_right (r.bounds i j).1 hr
  have e := Rat.abs_of_nonneg (x := r.d i j - r.d (i+1) (j+1))
  have f := Rat.abs_of_nonpos (x := r.d i j - r.d (i+1) (j+1))
  apply swap i j hi hj <;> grind

def Fits (t : Rat) : Prop := ∀ i j, i < n → j < n → mixed r.d i j ≤ t * H r.d i j

theorem positive (hg : 0 < g) (fit : r.Fits t) : 0 < t := by
  apply Classical.byContradiction
  intro h
  have ht : t ≤ 0 := by grind
  have h0 (i j : Nat) (hi : i < n) (hj : j < n) : mixed r.d i j ≤ 0 := by
    have := Rat.mul_le_mul_of_nonneg_right ht
      (Rat.le_trans (show 0 ≤ g/2 by grind) (r.bounds i j).1)
    have := fit i j hi hj
    grind
  have := rectangle h0 0 0 n n (by omega) (by omega) (by omega) (by omega)
  have := r.premium
  have := r.vertical
  grind

theorem unit_cell (hg : 0 < g) (fit : r.Fits t) (i j : Nat) (hi : i < n) (hj : j < n) :
    mixed r.d i j ≤ t := by
  have := Rat.mul_le_mul_of_nonneg_left (r.bounds i j).2 (Rat.le_of_lt (r.positive hg fit))
  have := fit i j hi hj
  grind

theorem factor36 (hg : 0 < g) (fit : r.Fits t) : g ≤ n*(n*t) := by
  have := rectangle (r.unit_cell hg fit) 0 0 n n (by omega) (by omega) (by omega) (by omega)
  have := r.premium
  have := r.vertical
  grind

theorem peak (i j : Nat) (hi : i < n) : mixed r.d i j ≤ 2*s := by
  have := r.stepA i hi
  have := r.symA i (i+1)
  have := r.left i (i+1) (j+1)
  have := r.left (i+1) i j
  unfold mixed
  grind

theorem from_start (i : Nat) (hi : i ≤ n) :
    r.A i 0 ≤ i*s ∧ r.B i 0 ≤ i*s := by
  induction i with
  | zero => rw [r.zeroA, r.zeroB]; grind
  | succ i ih =>
    have := ih (by omega)
    have := r.triA (i+1) i 0
    have := r.triB (i+1) i 0
    have := r.symA i (i+1)
    have := r.symB i (i+1)
    have := r.stepA i hi
    have := r.stepB i hi
    simp only [Rat.natCast_add]
    grind

def avg (i j : Nat) : Rat :=
  (r.d i j + r.d j i + r.d (n-i) (n-j) + r.d (n-j) (n-i))/4

theorem exchange (i j : Nat) : r.avg i j = r.avg j i := by unfold avg; grind

theorem reverse (i j : Nat) (hi : i ≤ n) (hj : j ≤ n) :
    r.avg (n-i) (n-j) = r.avg i j := by
  unfold avg
  rw [Nat.sub_sub_self hi, Nat.sub_sub_self hj]
  grind

theorem corner : r.avg 0 0 ≤ 1/2 ∧ 1+g ≤ 2*r.avg 0 n := by
  have := r.premium
  have := r.vertical
  simp only [avg, Nat.sub_zero, Nat.sub_self]
  grind

def edge (i : Nat) := r.avg i 0 + r.avg i n - 2*r.avg 0 0

theorem edge_rev (i : Nat) (hi : i ≤ n) : r.edge (n-i) = r.edge i := by
  have := r.reverse i 0 hi (by omega)
  have := r.reverse i n hi (by omega)
  simp only [Nat.sub_zero, Nat.sub_self] at *
  unfold edge
  grind

theorem edge_cap (i : Nat) : r.edge i ≤ 1/2 := by
  have h (k : Nat) : r.d k 0 + r.d 0 k + r.d k n + r.d n k ≤
      2*(r.d 0 0 + r.d n n) + 1 := by
    have := r.left k 0 0
    have := r.left k n n
    have := r.right 0 0 k
    have := r.right n n k
    have := r.symA k 0
    have := r.symB n k
    have := r.broken k k
    grind
  have := h i
  have := h (n-i)
  simp only [edge, avg, Nat.sub_zero, Nat.sub_self]
  grind

theorem start_cap (i : Nat) (hi : i ≤ n) : r.avg i 0 ≤ r.avg 0 0 + i*s := by
  have tail (k : Nat) (hk : k ≤ n) :
      r.A (n-k) n ≤ k*s ∧ r.B (n-k) n ≤ k*s := by
    induction k with
    | zero =>
      rw [Nat.sub_zero, r.endA, r.endB]
      grind
    | succ k ih =>
      have := ih (by omega)
      have := r.triA (n-(k+1)) (n-k) n
      have := r.triB (n-(k+1)) (n-k) n
      have a := r.stepA (n-(k+1)) (by omega)
      have b := r.stepB (n-(k+1)) (by omega)
      rw [show n-(k+1)+1 = n-k by omega] at a b
      simp only [Rat.natCast_add]
      grind
  have := tail i hi
  have := r.from_start i hi
  have := r.left i 0 0
  have := r.right 0 0 i
  have := r.left (n-i) n n
  have := r.right n n (n-i)
  have := r.symB i 0
  have := r.symB n (n-i)
  simp only [avg, Nat.sub_zero]
  grind

theorem pair_cell (hg : 0 < g) (fit : r.Fits t)
    (i j : Nat) (hi : i < n) (hj : j < n) :
    mixed r.avg i j ≤ t ∧
    2*mixed r.avg i j ≤ t*(r.avg i j + r.avg (i+1) (j+1)) := by
  have step (a b : Nat) (ha : a < n) (hb : b < n) :
      mixed r.d a b ≤ t ∧ 2*mixed r.d a b ≤ t*(r.d a b + r.d (a+1) (b+1)) := by
    refine ⟨r.unit_cell hg fit a b ha hb, ?_⟩
    have h : H r.d a b ≤ (r.d a b + r.d (a+1) (b+1))/2 := by unfold H; grind
    have := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt (r.positive hg fit))
    have := fit a b ha hb
    grind
  have a := step i j hi hj
  have b := step j i hj hi
  have c := step (n-(i+1)) (n-(j+1)) (by omega) (by omega)
  have e := step (n-(j+1)) (n-(i+1)) (by omega) (by omega)
  clear step
  unfold mixed at a b c e ⊢
  rw [show n-(i+1)+1 = n-i by omega, show n-(j+1)+1 = n-j by omega] at c e
  unfold avg
  grind

theorem edge_linear (hg : 0 < g) (fit : r.Fits t) (i : Nat) (hi : i ≤ n-i) :
    r.edge i ≤ n*n*t/2 + (2*s-n*t)*i := by
  have h := rectangle (fun a b ha hb => (r.pair_cell hg fit a b ha hb).1)
    i 0 (n-i) n hi (by omega) (by omega) (by omega)
  have e := r.reverse i 0 (by omega) (by omega)
  have f := r.reverse i n (by omega) (by omega)
  simp only [Nat.sub_zero, Nat.sub_self] at h e f
  have eq : ((n-i : Nat) : Rat) = (n : Rat)-i := by
    have : ((n-i : Nat) : Rat)+i = n := by rw [← Rat.natCast_add, Nat.sub_add_cancel (by omega)]
    grind
  rw [eq] at h
  have := r.start_cap i (by omega)
  unfold edge
  grind

theorem node_cap (hg : 0 < g) (fit : r.Fits t) (i j : Nat) (hi : i ≤ n) (hj : j ≤ n) :
    2*r.avg i j ≤ 1-g + r.edge i + r.edge j + t*(n*((i : Rat)+j)-2*i*j) := by
  have b := fun a c ha hc => (r.pair_cell hg fit a c ha hc).1
  have := rectangle b 0 j i n (by omega) hj hi (by omega)
  have := rectangle b i 0 n j hi (by omega) (by omega) hj
  have := r.corner
  have := r.exchange 0 j
  have := r.exchange n j
  have := r.exchange 0 n
  unfold edge
  grind

end Rows

def ramp (T k : Rat) (i : Nat) := max ((1-T)/2-k*i) 0

theorem slope (T k : Rat) (hk : 0 < k) (i : Nat) :
    ramp T k i ^ 2 - ramp T k (i+1) ^ 2 ≤ k*(ramp T k i + ramp T k (i+1)) := by
  have h : ramp T k i - ramp T k (i+1) ≤ k := by
    simp only [ramp, Rat.natCast_add]
    grind
  have s : 0 ≤ ramp T k i + ramp T k (i+1) := by unfold ramp; grind
  have := Rat.mul_le_mul_of_nonneg_right h s
  grind

theorem affine_sum (n : Nat) (a b : Rat) (f : Nat → Rat) :
    sum n (fun i => a+b*f i) = n*a+b*sum n f := by
  induction n with
  | zero => simp only [sum]; grind
  | succ n ih => simp only [sum, ih, Rat.natCast_add]; grind

theorem affine_two (n : Nat) (a b c : Rat) (f h : Nat → Rat) :
    sum n (fun i => a+b*f i+c*h i) = n*a+b*sum n f+c*sum n h := by
  induction n with
  | zero => simp only [sum]; grind
  | succ n ih => simp only [sum, ih, Rat.natCast_add]; grind

theorem centered (n : Nat) :
    sum n (fun i => (n : Rat)-2*i-1) = 0 := by
  have h : ∀ m : Nat, sum m (fun i => (n : Rat)-2*i-1) = m*((n : Rat)-m) := by
    intro m
    induction m with
    | zero => simp only [sum]; grind
    | succ m ih => simp only [sum, ih, Rat.natCast_add]; grind
  rw [h]
  grind

namespace Rows
variable (r : Rows n g s)

theorem deficit (hg : 0 < g) (fit : r.Fits t) (T k : Rat)
    (ht : T = n*n*t) (hk : k = 2*s-n*t) (norm : n*k = 2-T) (pos : 0 < k)
    (i : Nat) (hi : i ≤ n) : ramp T k i + ramp T k (n-i) ≤ 1/2-r.edge i := by
  have half (j : Nat) (hj : j ≤ n-j) :
      ramp T k j + ramp T k (n-j) ≤ 1/2-r.edge j := by
    have u : (j : Rat) ≤ ((n-j : Nat) : Rat) := Rat.natCast_le_natCast.mpr hj
    have e : ((n-j : Nat) : Rat) + j = n := by
      rw [← Rat.natCast_add, Nat.sub_add_cancel (by omega)]
    have z := Rat.mul_le_mul_of_nonneg_left u (Rat.le_of_lt pos)
    have p := congrArg (fun x : Rat => x*k) e
    have := r.edge_cap j
    have := r.edge_linear hg fit j hj
    unfold ramp
    rw [hk] at *
    grind
  by_cases a : i ≤ n-i
  · exact half i a
  · have h := half (n-i) (by omega)
    rw [Nat.sub_sub_self hi, r.edge_rev i hi, Rat.add_comm] at h
    exact h

theorem edge_sum (hg : 0 < g) (fit : r.Fits t) (hn : 0 < n) (hs : n*s = 1)
    (T : Rat) (ht : T = n*n*t) :
    sum n (fun i => r.edge i + r.edge (i+1)) ≤ n*(3/4+3*T/8) := by
  have hn' : 0 < (n : Rat) := Rat.natCast_pos.mpr hn
  by_cases big : 2/3 ≤ T
  · have h := sum_le n (f := fun i => r.edge i + r.edge (i+1)) (g := fun _ => 1)
      fun i _ => by have := r.edge_cap i; have := r.edge_cap (i+1); grind
    rw [sum_const] at h
    exact Rat.le_trans h (Rat.mul_le_mul_of_nonneg_left (by grind) (Rat.le_of_lt hn'))
  let k := 2*s-n*t
  have norm : n*k = 2-T := by unfold k; grind
  have pos : 0 < k := Rat.lt_of_mul_lt_mul_left
    (show (n : Rat)*0 < n*k by grind) (Rat.le_of_lt hn')
  let p := ramp T k
  let v (i : Nat) := p i ^ 2 - p (n-i) ^ 2
  have h := sum_le n (f := fun i => v i - v (i+1))
      (g := fun i => k + (-k)*(r.edge i + r.edge (i+1))) fun i hi => by
    have a := slope T k pos i
    have b := slope T k pos (n-(i+1))
    rw [show n-(i+1)+1 = n-i by omega] at b
    have c := Rat.mul_le_mul_of_nonneg_left
      (r.deficit hg fit T k ht rfl norm pos i (by omega)) (Rat.le_of_lt pos)
    have e := Rat.mul_le_mul_of_nonneg_left
      (r.deficit hg fit T k ht rfl norm pos (i+1) hi) (Rat.le_of_lt pos)
    unfold v p
    grind
  rw [diff_sum, affine_sum] at h
  have p0 : p 0 = (1-T)/2 := by unfold p ramp; grind
  have pn : p n = 0 := by unfold p ramp; grind
  simp only [v, Nat.sub_zero, Nat.sub_self, p0, pn] at h
  have nonneg : 0 ≤ T := by
    rw [ht]
    exact Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt hn') (Rat.le_of_lt hn'))
      (Rat.le_of_lt (r.positive hg fit))
  have := Rat.mul_nonneg nonneg nonneg
  apply Rat.le_of_mul_le_mul_left _ pos
  rw [← Rat.mul_assoc k, Rat.mul_comm k (n : Rat), norm]
  grind

/-- Sum two separable edge terms and a centered tensor product. -/
theorem weighted (a b c : Rat) (f : Nat → Rat) (bound : Rat)
    (hf : sum n f ≤ n*bound) (hb : 0 ≤ b)
    (cell : ∀ i j, i < n → j < n →
      mixed r.avg i j ≤ a+b*f i+b*f j + (c*((n : Rat)-2*i-1))*((n : Rat)-2*j-1)) :
    g ≤ n*n*(a+2*b*bound) := by
  have h := sum_le n (f := fun i => sum n (mixed r.avg i))
      (g := fun i => (n*a + b*sum n f) + (n*b)*f i) fun i hi => by
    have p := sum_le n (cell i · hi ·)
    rw [affine_two n (a+b*f i) b (c*((n : Rat)-2*i-1)) f (fun j => (n : Rat)-2*j-1),
      centered] at p
    grind
  rw [telescope, affine_sum] at h
  have := r.corner
  have := r.exchange 0 n
  have := r.reverse 0 0 (by omega) (by omega)
  have := Rat.mul_le_mul_of_nonneg_left hf (Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) hb)
  simp only [Nat.sub_zero] at *
  grind

theorem uniform (hg : 0 < g) (hn : 0 < n) (hs : n*s = 1) (fit : r.Fits t) :
    8*g ≤ 7*(n*n*t) := by
  let T : Rat := n*n*t
  have hp := r.positive hg fit
  have b : 0 ≤ t/4 := by grind
  have h := r.weighted (t/4*(2-2*g+T)) (t/4) (-(t*t)/4)
      (fun i => r.edge i + r.edge (i+1)) (3/4+3*T/8) (r.edge_sum hg fit hn hs T rfl) b
      fun i j hi hj => by
    have left := Rat.mul_le_mul_of_nonneg_left (r.node_cap hg fit i j (by omega) (by omega))
      (Rat.le_of_lt hp)
    have right := Rat.mul_le_mul_of_nonneg_left (r.node_cap hg fit (i+1) (j+1) hi hj)
      (Rat.le_of_lt hp)
    simp only [Rat.natCast_add] at right
    have := (r.pair_cell hg fit i j hi hj).2
    have := Rat.mul_nonneg (Rat.le_of_lt hp) (Rat.le_of_lt hp)
    unfold T
    grind
  have hT : 0 ≤ T := Rat.mul_nonneg
    (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg) (Rat.le_of_lt hp)
  apply Rat.le_of_mul_le_mul_left _ (show 0 < 1+T/2 by grind)
  unfold T at *
  grind

theorem tariff (hg : 0 < g) (hn : 0 < n) (hs : n*s = 1) (hs' : 0 ≤ s)
    {rho ell : Rat} (hr : 0 ≤ rho) (hl : 0 < ell) (scale : g*rho = 6*s)
    (swap : r.Comparison rho t) :
    g^3 * ell / 36 * rho^2 ≤ t*ell ∧ 2*g^3 * ell / 63 * rho^2 ≤ t*ell := by
  have fit := r.comparison hs' hr scale swap
  have a := r.factor36 hg fit
  have b := r.uniform hg hn hs fit
  have prod : n*g*rho = 6 := by rw [Rat.mul_assoc, scale]; grind
  have id : n*n*(g^3*rho^2) = 36*g := by
    calc
      _ = (n*g*rho)^2*g := by grind
      _ = _ := by rw [prod]; grind
  have eq := congrArg (fun z : Rat => z*ell) id
  have := Rat.mul_le_mul_of_nonneg_right a (Rat.le_of_lt hl)
  have := Rat.mul_le_mul_of_nonneg_right b (Rat.le_of_lt hl)
  have pos : 0 < (n : Rat) := Rat.natCast_pos.mpr hn
  constructor <;> apply Rat.le_of_mul_le_mul_left _ (Rat.mul_pos pos pos) <;> grind

end Rows

namespace Two

/-- Multipliers 1 on the two outer prices and 1/2 on the four flank prices.
    The final two rows of the certificate are 2 vertical + 1/2 broken. -/
theorem mass_dual (r : Rows 2 g s) :
    H r.d 0 0 + H r.d 0 1 + H r.d 1 0 + H r.d 1 1 ≤ 5/2 := by
  have := r.left 1 0 0
  have := r.left 1 2 2
  have := r.right 0 0 1
  have := r.right 2 2 1
  have := r.symA 0 1
  have := r.symB 1 2
  have := r.broken 1 1
  have := r.vertical
  have small (i j : Nat) : H r.d i j ≤ r.d i j ∧ H r.d i j ≤ r.d (i+1) (j+1) := by
    unfold H; grind
  have a := (small 0 0).1
  have b := small 0 1
  have c := small 1 0
  have e := (small 1 1).2
  clear small
  simp only [Nat.reduceAdd] at b c e
  grind

theorem lower (r : Rows 2 1 s) (fit : r.Fits t) : 2/5 ≤ t := by
  have := Rat.mul_le_mul_of_nonneg_left (mass_dual r)
    (Rat.le_of_lt (r.positive (by grind) fit))
  have a := fit 0 0 (by decide) (by decide)
  have b := fit 0 1 (by decide) (by decide)
  have c := fit 1 0 (by decide) (by decide)
  have d := fit 1 1 (by decide) (by decide)
  have := r.premium
  have := r.vertical
  simp only [mixed, Nat.reduceAdd] at a b c d
  grind

def idx (i : Nat) : Fin 3 := ⟨min i 2, by omega⟩
def side20 (i j : Fin 3) : Nat := 5*(i.val - j.val + (j.val - i.val))
def price20 (i j : Fin 3) : Nat :=
  if i = 1 ∧ j = 1 then 16 else if i = j then 10 else
  if i = 1 ∨ j = 1 then 15 else 20

def side (i j : Fin 3) : Rat := (side20 i j : Rat)/20
def price (i j : Fin 3) : Rat := (price20 i j : Rat)/20

theorem ticks :
    (∀ i j, side20 i j = side20 j i ∧ price20 i j = price20 j i) ∧
    (∀ i j k, side20 i k ≤ side20 i j + side20 j k ∧
      price20 i k ≤ side20 i j + price20 j k ∧ price20 i k ≤ price20 i j + side20 j k ∧
      side20 i k ≤ price20 i j + price20 k j) ∧
    (∀ i j, side20 0 i + side20 i 2 + (side20 0 j + side20 j 2) ≤ 20) := by
  decide +kernel

theorem metric :
    (∀ i j, side i j = side j i ∧ price i j = price j i) ∧
    (∀ i j k, side i k ≤ side i j + side j k ∧
      price i k ≤ side i j + price j k ∧ price i k ≤ price i j + side j k ∧
      side i k ≤ price i j + price k j) ∧
    (∀ i j, side 0 i + side i 2 + (side 0 j + side j 2) ≤ 1) := by
  unfold side price
  refine ⟨fun i j => ?_, fun i j k => ?_, fun i j => ?_⟩
  · rw [(ticks.1 i j).1, (ticks.1 i j).2]; exact ⟨rfl,rfl⟩
  · obtain ⟨a,b,c,d⟩ := ticks.2.1 i j k
    have h := Rat.natCast_le_natCast.mpr a
    have u := Rat.natCast_le_natCast.mpr b
    have v := Rat.natCast_le_natCast.mpr c
    have w := Rat.natCast_le_natCast.mpr d
    simp only [Rat.natCast_add] at h u v w
    grind
  · have h := Rat.natCast_le_natCast.mpr (ticks.2.2 i j)
    simp only [Rat.natCast_add] at h
    grind

def witness : Rows 2 1 (1/2) where
  A i j := side (idx i) (idx j)
  B i j := side (idx i) (idx j)
  d i j := price (idx i) (idx j)
  symA i j := (metric.1 _ _).1
  symB i j := (metric.1 _ _).1
  zeroA := by decide +kernel
  zeroB := by decide +kernel
  endA := by decide +kernel
  endB := by decide +kernel
  triA i j k := (metric.2.1 _ _ _).1
  triB i j k := (metric.2.1 _ _ _).1
  left i k j := (metric.2.1 _ _ _).2.1
  right i k j := (metric.2.1 _ _ _).2.2.1
  premium := by decide +kernel
  vertical := by decide +kernel
  broken i j := metric.2.2 (idx i) (idx j)
  stepA i hi := by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> decide +kernel
  stepB i hi := by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> decide +kernel

theorem primal : witness.Fits (2/5) ∧
    H witness.d 0 0 + H witness.d 0 1 + H witness.d 1 0 + H witness.d 1 1 = 5/2 := by
  constructor
  · intro i j hi hj
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> decide +kernel
  · decide +kernel

theorem optimum : (∃ r : Rows 2 1 (1/2), r.Fits (2/5)) ∧
    ∀ r : Rows 2 1 (1/2), ∀ u, r.Fits u → 2/5 ≤ u :=
  ⟨⟨witness, primal.1⟩, fun r _ => lower r⟩

end Two

namespace Saturation

theorem squeeze {a b c d u : Rat} (ha : a ≤ c) (hb : b ≤ d)
    (sub : u ≤ a+b) (tight : u = c+d) : a = c ∧ b = d ∧ a+b = u := by grind

/-- Only the complementary instances of the join axioms are needed. -/
theorem complementary {X : Type} (top : X) (join : X → X → X) (compl : X → X)
    (cover : ∀ z, join z (compl z) = top) (mu c : X → Rat)
    (sub : ∀ a b, mu (join a b) ≤ mu a + mu b)
    (cap : ∀ z, mu z ≤ c z) (tight : ∀ z, mu top = c z + c (compl z))
    (z : X) : mu z = c z ∧ mu (compl z) = c (compl z) ∧ mu z + mu (compl z) = mu top := by
  have h := sub z (compl z)
  rw [cover] at h
  exact squeeze (cap z) (cap _) h (tight z)

theorem modular {X : Type} (join meet : X → X → X) (mu c : X → Rat)
    (sat : ∀ z, mu z = c z)
    (law : ∀ a b, c (join a b) + c (meet a b) = c a + c b) (a b : X) :
    mu (join a b) + mu (meet a b) = mu a + mu b := by simp only [sat, law]

/-- Coordinates are the two singleton ranks and the total. Empty rank is zero. -/
structure Rank where
  a : Rat
  b : Rat
  u : Rat

def Poly (x : Rank) : Prop :=
  0 ≤ x.a ∧ 0 ≤ x.b ∧ x.a ≤ x.u ∧ x.b ≤ x.u ∧ x.u ≤ 1 ∧ x.u ≤ x.a + x.b

def vertex : Rank := ⟨1,1,1⟩
def mix (p : Rat) (x y : Rank) : Rank :=
  ⟨p*x.a+(1-p)*y.a, p*x.b+(1-p)*y.b, p*x.u+(1-p)*y.u⟩

theorem corner_coordinate {p a b : Rat} (hp : 0 < p) (hq : p < 1)
    (ha : a ≤ 1) (hb : b ≤ 1) (e : p*a+(1-p)*b = 1) : a = 1 ∧ b = 1 := by
  have q : 0 < 1-p := by grind
  have := Rat.mul_le_mul_of_nonneg_left ha (Rat.le_of_lt hp)
  have := Rat.mul_le_mul_of_nonneg_left hb (Rat.le_of_lt q)
  exact ⟨Rat.le_antisymm ha (Rat.le_of_mul_le_mul_left (by grind) hp),
    Rat.le_antisymm hb (Rat.le_of_mul_le_mul_left (by grind) q)⟩

theorem extreme (x y : Rank) (hx : Poly x) (hy : Poly y)
    (p : Rat) (hp : 0 < p) (hq : p < 1) (e : mix p x y = vertex) :
    x = vertex ∧ y = vertex := by
  have := corner_coordinate hp hq (Rat.le_trans hx.2.2.1 hx.2.2.2.2.1)
    (Rat.le_trans hy.2.2.1 hy.2.2.2.2.1) (congrArg Rank.a e)
  have := corner_coordinate hp hq (Rat.le_trans hx.2.2.2.1 hx.2.2.2.2.1)
    (Rat.le_trans hy.2.2.2.1 hy.2.2.2.2.1) (congrArg Rank.b e)
  have := corner_coordinate hp hq hx.2.2.2.2.1 hy.2.2.2.2.1 (congrArg Rank.u e)
  unfold vertex
  cases x; cases y; grind

theorem counterexample : Poly vertex ∧ (∀ x, Poly x → x.u ≤ vertex.u) ∧
    vertex.a + vertex.b ≠ vertex.u ∧
    (∀ x y, Poly x → Poly y → ∀ p, 0 < p → p < 1 → mix p x y = vertex →
      x = vertex ∧ y = vertex) :=
  ⟨by unfold Poly vertex; grind, fun _ h => h.2.2.2.2.1, by unfold vertex; grind, extreme⟩

end Saturation

namespace Displacement

/-- With z = (m-1)/(m+1), the atanh expansion of log m is bounded by
    twice the geometric series. Truncation plus a geometric tail gives
    rational enclosures even when the logarithm is irrational. -/
def series (z : Rat) : Nat → Rat
  | 0 => 0
  | i+1 => series z i + (2*z*(z*z)^i)/(2*i+1)

theorem geometric (z : Rat) (hz : 0 < z) (n : Nat) :
    series z n * (1-z*z) ≤ 2*z*(1-(z*z)^n) ∨ 1 ≤ z := by
  by_cases high : 1 ≤ z
  · exact .inr high
  left
  have low : 0 ≤ 1-z*z := by
    have := Rat.mul_le_mul_of_nonneg_left (show z ≤ 1 by grind) (Rat.le_of_lt hz)
    grind
  induction n with
  | zero => simp only [series, Rat.pow_zero]; grind
  | succ n ih =>
    have u := Rat.pow_nonneg (Rat.mul_nonneg (Rat.le_of_lt hz) (Rat.le_of_lt hz)) (n := n)
    have v := Rat.mul_nonneg (show 0 ≤ 2*z by grind) u
    have a : 0 < 2*(n : Rat)+1 := by grind
    have b : (2*z*(z*z)^n)/(2*n+1) ≤ 2*z*(z*z)^n := by
      apply Rat.le_of_mul_le_mul_right _ a
      rw [Rat.div_mul_cancel (by grind)]
      have := Rat.mul_le_mul_of_nonneg_left (show (1 : Rat) ≤ 2*n+1 by grind) v
      grind
    have := Rat.mul_le_mul_of_nonneg_right b low
    rw [series, Rat.pow_succ]
    grind

/-- Rational certificate after bounding L by the geometric majorant.
    The identity z(m+1)=m-1 is cleared in the hypotheses below. -/
theorem lower {m L : Rat} (hm : 1 < m) (upper : 2*m*L ≤ m*m-1) :
    0 < (m-1)^2/(2*m) ∧ (m-1)^2/(2*m) ≤ m-1-L := by
  have pos : 0 < 2*m := by grind
  have u : 0 < m-1 := by grind
  constructor
  · have h := Rat.mul_pos u u
    exact (Rat.lt_div_iff pos).mpr (by grind)
  · apply Rat.le_of_mul_le_mul_right _ pos
    rw [Rat.div_mul_cancel (by grind)]
    grind

theorem truncation {m z : Rat} (hm : 1 < m) (hz : 0 < z) (lt : z < 1)
    (link : (m+1)*z = m-1) (n : Nat) :
    0 < (m-1)^2/(2*m) ∧ (m-1)^2/(2*m) ≤ m-1-series z n := by
  apply lower hm
  have a := (geometric z hz n).resolve_right (by grind)
  have b := Rat.mul_nonneg (show 0 ≤ 2*z by grind)
    (Rat.pow_nonneg (Rat.mul_nonneg (Rat.le_of_lt hz) (Rat.le_of_lt hz)) (n := n))
  have h := Rat.mul_le_mul_of_nonneg_left (show series z n * (1-z*z) ≤ 2*z by grind)
    (Rat.mul_nonneg (show 0 ≤ m+1 by grind) (show 0 ≤ m+1 by grind))
  have e : (m+1)*(m+1)*(1-z*z) = 4*m := by
    calc
      _ = (m+1)^2 - ((m+1)*z)^2 := by grind
      _ = _ := by rw [link]; grind
  have f := congrArg (fun x : Rat => x * series z n) e
  have k := congrArg (fun x : Rat => (m+1)*x) link
  grind

theorem all_truncations (m : Rat) (hm : 1 < m) (n : Nat) :
    0 < (m-1)^2/(2*m) ∧
    (m-1)^2/(2*m) ≤ m-1-series ((m-1)/(m+1)) n := by
  have pos : 0 < m+1 := by grind
  apply truncation hm
  · exact (Rat.lt_div_iff pos).mpr (by grind)
  · exact (Rat.div_lt_iff pos).mpr (by grind)
  · rw [Rat.mul_comm, Rat.div_mul_cancel (by grind)]

end Displacement
end ShtukaG2.Tariff
