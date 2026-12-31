import Init

/-!
A lower bound for monochromatic seven-cliques from two flag inequalities.
All integrals here are finite sums. Edge entries may be rational probabilities.
-/
namespace Mixed
set_option maxHeartbeats 1500000

set_option maxRecDepth 4096
class Domain (V : Type) where
  points : List V

variable {V : Type} [Domain V]
abbrev W (V : Type) := V → Rat
abbrev Kernel (V : Type) := V → V → Rat
def NN (w : W V) := ∀ x, 0 ≤ w x
def S (f : W V) := (Domain.points.map f).sum
def E (w f : W V) := S fun x => w x * f x
def cut (w : W V) (c : Kernel V) (x : V) : W V := fun z => w z * c x z
def deg (w : W V) (c : Kernel V) : W V := fun x => S (cut w c x)
def K (c : Kernel V) : Nat → W V → Rat
  | 0, _ => 1
  | n+1, w => E w fun x => K c n (cut w c x)

structure Pair (c b : Kernel V) : Prop where
  red : ∀ x y, 0 ≤ c x y
  blue : ∀ x y, 0 ≤ b x y
  split : ∀ x y, c x y + b x y = 1
  sym : ∀ x y, c x y = c y x
  symB : ∀ x y, b x y = b y x

variable {c b : Kernel V} {w v : W V}

omit [Domain V] in
theorem Pair.flip (h : Pair c b) : Pair b c :=
  ⟨h.blue, h.red, fun x y => (Rat.add_comm ..).trans (h.split x y), h.symB, h.sym⟩

omit [Domain V] in
theorem Pair.ub (h : Pair c b) (x y : V) : c x y ≤ 1 := by
  have := h.split x y
  have := h.blue x y
  grind

theorem addLe {a b c d : Rat} (h : a ≤ b) (g : c ≤ d) : a + c ≤ b + d := by grind
theorem mulLe {a b c d : Rat} (h : a ≤ b) (g : c ≤ d) (hc : 0 ≤ c) (hb : 0 ≤ b) :
    a*c ≤ b*d :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h hc) (Rat.mul_le_mul_of_nonneg_left g hb)

theorem S_mono {f g : W V} (h : ∀ x, f x ≤ g x) : S f ≤ S g := by
  unfold S
  induction (Domain.points (V := V)) with
  | nil => exact Rat.le_refl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons]; exact addLe (h x) ih

theorem S_add (f g : W V) : S (fun x => f x + g x) = S f + S g := by
  unfold S
  induction (Domain.points (V := V)) with
  | nil => simp only [List.map_nil, List.sum_nil]; grind
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; grind

theorem S_scale (r : Rat) (f : W V) : S (fun x => r * f x) = r * S f := by
  unfold S
  induction (Domain.points (V := V)) with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; grind

theorem S_nn (h : NN w) : 0 ≤ S w := by
  unfold S
  induction (Domain.points (V := V)) with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have := h x
    grind

theorem S_swap (f : V → V → Rat) :
    S (fun x => S (f x)) = S (fun y => S fun x => f x y) := by
  have aux (l : List V) :
      (l.map fun x => S (f x)).sum = S (fun y => (l.map fun x => f x y).sum) := by
    induction l with
    | nil => simp only [List.map_nil, List.sum_nil]; simpa using (S_scale 0 (fun _ : V => 1)).symm
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      rw [S_add]
  exact aux Domain.points

theorem E_mono (hw : NN w) {f g : W V} (h : ∀ x, f x ≤ g x) : E w f ≤ E w g :=
  S_mono fun x => Rat.mul_le_mul_of_nonneg_left (h x) (hw x)
theorem E_add (w f g : W V) : E w (fun x => f x + g x) = E w f + E w g := by
  unfold E
  simp only [Rat.mul_add, S_add]
theorem E_scale (w f : W V) (r : Rat) : E w (fun x => r * f x) = r * E w f := by
  unfold E
  rw [← S_scale]
  congr 1
  funext x
  grind
theorem E_const (w : W V) (r : Rat) : E w (fun _ => r) = r * S w := by
  unfold E
  rw [← S_scale]
  congr 1
  funext x
  grind
theorem E_exchange (v w : W V) (f : V → V → Rat) :
    E v (fun x => E w (f x)) = E w (fun y => E v fun x => f x y) := by
  unfold E
  simp only [← S_scale]
  rw [S_swap]
  congr 1
  funext y
  congr 1
  funext x
  grind

omit [Domain V] in
theorem cutNN (h : Pair c b) (hw : NN w) (x : V) : NN (cut w c x) :=
  fun z => Rat.mul_nonneg (hw z) (h.red x z)
omit [Domain V] in
theorem cutLe (h : Pair c b) (hw : NN w) (x z : V) : cut w c x z ≤ w z := by
  simpa [cut] using Rat.mul_le_mul_of_nonneg_left (h.ub x z) (hw z)
theorem split (h : Pair c b) (w : W V) (x : V) : deg w c x + deg w b x = S w := by
  unfold deg
  rw [← S_add]
  congr 1
  funext z
  simp only [cut, ← Rat.mul_add, h.split, Rat.mul_one]
omit [Domain V] in
theorem commute (w : W V) (c b : Kernel V) (x y : V) :
    cut (cut w c x) b y = cut (cut w b y) c x := by
  funext z
  unfold cut
  grind

theorem K_nn (h : Pair c b) (hw : NN w) (n : Nat) : 0 ≤ K c n w := by
  induction n generalizing w with
  | zero => rw [K]; decide
  | succ n ih =>
    rw [K]
    exact S_nn fun x => Rat.mul_nonneg (hw x) (ih (cutNN h hw x))

theorem K_mono (h : Pair c b) (hw : NN w) (hv : NN v) (hle : ∀ x, w x ≤ v x)
    (n : Nat) : K c n w ≤ K c n v := by
  induction n generalizing w v with
  | zero => exact Rat.le_refl
  | succ n ih =>
    rw [K, K]
    exact S_mono fun x => mulLe (hle x)
      (ih (cutNN h hw x) (cutNN h hv x) fun z =>
        Rat.mul_le_mul_of_nonneg_right (hle z) (h.red x z))
      (K_nn h (cutNN h hw x) n) (hv x)

theorem K_scale (c : Kernel V) (w : W V) (r : Rat) (n : Nat) :
    K c n (fun x => r*w x) = r^n * K c n w := by
  induction n generalizing w with
  | zero => simp [K]
  | succ n ih =>
    rw [K, K, Rat.pow_succ]
    unfold E
    rw [← S_scale]
    congr 1
    funext x
    have he : cut (fun z => r*w z) c x = fun z => r * cut w c x z := by
      funext z
      unfold cut
      grind
    dsimp only
    rw [he, ih]
    grind


/-- A vertex statistic summed over ordered cliques of size n+1. -/
def root (w : W V) (c : Kernel V) (n : Nat) (f : W V) :=
  E w fun x => f x * K c n (cut w c x)

theorem moveRoot (h : Pair c b) (w f : W V) (n : Nat) :
    E w (fun x => root (cut w c x) c n f) = root w c (n+1) f := by
  have eq (v : W V) (x : V) (g : W V) :
      E (cut v c x) g = E v (fun z => c x z * g z) := by
    simp only [E, cut, Rat.mul_assoc]
  unfold root
  simp only [eq, K]
  rw [E_exchange]
  congr 1
  funext z
  rw [← E_scale]
  congr 1
  funext x
  rw [commute w c c x z, h.sym x z]
  grind


theorem ofEq {a b : Rat} (e : a = b) : a ≤ b := e ▸ Rat.le_refl

/-- Keep the opposite-colour restriction on just one vertex. The auxiliary
vertex and the clique may be sampled from different measures. -/
theorem opp (h : Pair c b) (hw : NN w) (hv : NN v) (n : Nat) :
    E w (fun y => K c (n+1) (cut v b y)) ≤ root v c n (deg w b) := by
  have hp (y : V) :
      K c (n+1) (cut v b y) ≤ E v (fun z => b y z * K c n (cut v c z)) := by
    rw [K]
    unfold E
    apply S_mono
    intro z
    dsimp only [cut]
    rw [← Rat.mul_assoc]
    apply Rat.mul_le_mul_of_nonneg_left _ (cutNN h.flip hv y z)
    exact K_mono h (cutNN h (cutNN h.flip hv y) z) (cutNN h hv z)
      (fun a => Rat.mul_le_mul_of_nonneg_right (cutLe h.flip hv y a) (h.red z a)) n
  refine Rat.le_trans (E_mono hw hp) ?_
  rw [E_exchange]
  apply ofEq
  unfold root
  congr 1
  funext z
  rw [Rat.mul_comm (deg w b z)]
  change _ = _ * E w (b z)
  rw [← E_scale]
  congr 1
  funext x
  rw [h.symB x z, Rat.mul_comm]

theorem disjoint (h : Pair c b) (hw : NN w) (n : Nat) :
    root w c n (deg w c) + E w (fun y => K c (n+1) (cut w b y)) ≤
      S w * K c (n+1) w := by
  refine Rat.le_trans (addLe Rat.le_refl (opp h hw hw n)) ?_
  unfold root
  rw [← E_add, K, ← E_scale]
  apply E_mono hw
  intro x
  rw [← Rat.add_mul, split h]
  exact Rat.le_refl

theorem mixed (h : Pair c b) (hw : NN w) (n : Nat) :
    E w (fun x => E w fun y => K c (n+1) (cut (cut w c x) b y)) ≤
      root w c (n+1) (deg w b) := by
  rw [← moveRoot h]
  exact E_mono hw fun x => opp h hw (cutNN h hw x) n

def A : Rat := 14554831 / 10^12
def B : Rat := 8280981029 / 250000000000000
def F : Rat := 33828353 / 10^14
def target : Rat := 10336 / 10^12
def d : Rat := 10304 / 100000
def e : Rat := 1 / 10^9
def drop : Rat := 1 / 10^23

/-- The two pre-existing bounds, stated homogeneously so zero mass is allowed. -/
def Six (c b : Kernel V) := ∀ w : W V, NN w →
  B * (S w)^6 ≤ K c 6 w + K b 6 w
def FiveSeven (c b : Kernel V) := ∀ w : W V, NN w →
  A * (S w)^7 ≤ (S w)^2 * K c 5 w + K b 7 w

theorem tangent (n : Nat) {x a : Rat} (hx : 0 ≤ x) (ha : 0 ≤ a) :
    a^(n+1) + (n+1 : Rat)*a^n*(x-a) ≤ x^(n+1) := by
  induction n with
  | zero => simp; grind
  | succ n ih =>
    have sq : 0 ≤ (x-a)^2 := Lean.Grind.OrderedRing.sq_nonneg
    have hp := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ (n:Rat)+1 by grind)
      (Rat.pow_nonneg (n := n) ha)) sq
    have h := Rat.mul_le_mul_of_nonneg_right ih hx
    simp only [Rat.pow_succ, Rat.natCast_add] at *
    grind


def p : Rat := 534210334 / 10^9

theorem scalar67 {r s : Rat} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    F * (r+s)^7 ≤ A * r^7 + B * s^7 := by
  have hm : 0 ≤ r+s := by grind
  have h1 := Rat.mul_le_mul_of_nonneg_left
    (tangent 6 hr (Rat.mul_nonneg (show 0 ≤ p by decide +kernel) hm))
    (show 0 ≤ A by decide +kernel)
  have h2 := Rat.mul_le_mul_of_nonneg_left
    (tangent 6 hs (Rat.mul_nonneg (show 0 ≤ 1-p by decide +kernel) hm))
    (show 0 ≤ B by decide +kernel)
  have u := Rat.mul_nonneg hr (Rat.pow_nonneg (n := 6) hm)
  have v := Rat.mul_nonneg hs (Rat.pow_nonneg (n := 6) hm)
  unfold A B F p at *
  grind

theorem F67 (h : Pair c b) (hw : NN w) (six : Six c b) (five : FiveSeven c b) :
    F * (S w)^7 ≤ S w * K c 6 w + K b 7 w := by
  have point (x : V) : F * (S w)^7 ≤
      S w * (deg w c x * K c 5 (cut w c x)) + K b 7 (cut w c x) +
      (S w * K c 6 (cut w b x) + deg w b x * K b 6 (cut w b x)) := by
    have hr : 0 ≤ deg w c x := S_nn (cutNN h hw x)
    have hb : 0 ≤ deg w b x := S_nn (cutNN h.flip hw x)
    have sum := split h w x
    have sc := scalar67 hr hb
    rw [sum] at sc
    have ht := five _ (cutNN h hw x)
    have hs := Rat.mul_le_mul_of_nonneg_left (six _ (cutNN h.flip hw x)) hb
    have h1 := Rat.mul_nonneg hb (Rat.mul_nonneg hr (K_nn h (cutNN h hw x) 5))
    have h2 := Rat.mul_nonneg hr (K_nn h (cutNN h.flip hw x) 6)
    unfold deg at *
    refine Rat.le_trans sc ?_
    rw [← sum]
    grind
  have le := E_mono hw point
  rw [E_const, E_add, E_add, E_add, E_scale, E_scale] at le
  have a := Rat.mul_le_mul_of_nonneg_left (disjoint h hw 5) (S_nn hw)
  have z := disjoint h.flip hw 6
  unfold root at a z
  by_cases hp : 0 < S w
  · apply Rat.le_of_mul_le_mul_right _ hp
    grind
  · have hm := S_nn hw
    have h0 : S w = 0 := by grind
    rw [h0]
    have := K_nn h.flip hw 7
    grind


def M (c b : Kernel V) (w : W V) := K c 7 w + K b 7 w
/-- Squared distance from one half, regardless of the mean degree. -/
def var (t : Rat) := (t - 1/2)^2
def D (w : W V) (c : Kernel V) := E w fun x => var (deg w c x)
def slope : Rat := 21/16 + 35/2*d^2 + 21*d^4

/-- The even part of the seventh power is cubic in squared bias. -/
theorem highPoint {t u : Rat} (hs : t + u = 1) :
    target + F * slope * (var t - d^2) ≤ F * t^7 + F * u^7 := by
  have h0 : 0 ≤ var t := Lean.Grind.OrderedRing.sq_nonneg
  have q := tangent 1 h0 (show 0 ≤ d^2 by decide +kernel)
  have r := tangent 2 h0 (show 0 ≤ d^2 by decide +kernel)
  have hu : u = 1-t := by grind
  rw [hu]
  unfold var d F slope target at *
  unfold d
  grind

private theorem combine {a b c d x y i j k : Rat}
    (h : (i - j)*1+k ≤ a + b + (c + d)) (l : j ≤ k)
    (p : a + d ≤ 1*x) (q : c + b ≤ 1*y) : i ≤ x+y := by grind

theorem high (h : Pair c b) (hw : NN w) (mass : S w = 1)
    (six : Six c b) (red : FiveSeven c b) (blue : FiveSeven b c)
    (hd : d^2 ≤ D w c) : target ≤ M c b w := by
  have sh : Six b c := fun v hv => by rw [Rat.add_comm]; exact six v hv
  have hp (x : V) :
      (target - F*slope*d^2) + F*slope*var (deg w c x) ≤
        (deg w c x * K c 6 (cut w c x) + K b 7 (cut w c x)) +
        (deg w b x * K b 6 (cut w b x) + K c 7 (cut w b x)) := by
    have a := highPoint ((split h w x).trans mass)
    refine Rat.le_trans ?_ (addLe (F67 h (cutNN h hw x) six red)
      (F67 h.flip (cutNN h.flip hw x) sh blue))
    unfold deg at *
    grind
  have he := E_mono hw hp
  rw [E_add, E_const, mass, E_scale, E_add, E_add, E_add] at he
  have lm := Rat.mul_le_mul_of_nonneg_left hd (show 0 ≤ F*slope by decide +kernel)
  have hm := disjoint h hw 6
  have hn := disjoint h.flip hw 6
  rw [mass] at hm hn
  unfold D at lm
  unfold root at hm hn
  unfold M
  exact combine he lm hm hn

def u (w : W V) (c b : Kernel V) (x y : V) := S (cut (cut w c x) b y)
theorem meanU (h : Pair c b) (w : W V) (mass : S w = 1) :
    E w (fun x => E w (u w c b x)) = 1/4 - D w c := by
  have eq (x : V) :
      E w (u w c b x) = E w (fun z => c x z * deg w b z) := by
    have aux : u w c b x = fun y => E w (fun z => c x z * b y z) := by
      funext y
      unfold u E cut
      simp only [Rat.mul_assoc]
    rw [aux]
    rw [E_exchange]
    congr 1
    funext z
    change _ = _ * E w (b z)
    rw [← E_scale]
    congr 1
    funext y
    rw [h.symB y z]
  simp only [eq]
  rw [E_exchange]
  suffices he : E w (fun z => E w fun x => c x z * deg w b z) + D w c =
      E w (fun _ => 1/4) by
    rw [E_const, mass] at he
    grind
  unfold D
  rw [← E_add]
  congr 1
  funext z
  have he : E w (fun x => c x z * deg w b z) = deg w b z * E w (c z) := by
    rw [← E_scale]
    congr 1
    funext x
    rw [h.sym x z, Rat.mul_comm]
  rw [he]
  have hz := (split h w z).trans mass
  change deg w b z * deg w c z + var (deg w c z) = _
  unfold var
  have eh : deg w b z = 1 - deg w c z := by grind
  rw [eh]
  grind


/-- A common quadratic majorant of both colour degrees. -/
def g (t : Rat) := (1/2 + d/2) + (1/(2*d))*var t
def cost (w : W V) (c : Kernel V) : W V := fun x => g (deg w c x)

theorem price {t s : Rat} (ht : 0 ≤ t) (hs : 0 ≤ s) (eq : t+s = 1) :
    t ≤ g t ∧ s ≤ g t ∧ g t ≤ 2 := by
  have h1 : 0 ≤ (t-1/2-d)^2 := Lean.Grind.OrderedRing.sq_nonneg
  have h2 : 0 ≤ (t-1/2+d)^2 := Lean.Grind.OrderedRing.sq_nonneg
  have h3 := Rat.mul_nonneg ht (show 0 ≤ 1-t by grind)
  unfold g var d at *
  grind

theorem prices (h : Pair c b) (hw : NN w) (mass : S w = 1) (x : V) :
    deg w c x ≤ cost w c x ∧ deg w b x ≤ cost w c x ∧ cost w c x ≤ 2 :=
  price (S_nn (cutNN h hw x)) (S_nn (cutNN h.flip hw x)) ((split h w x).trans mass)

theorem cost_mean (hd : D w c ≤ d^2) (mass : S w = 1) :
    E w (cost w c) ≤ 1/2+d := by
  unfold cost g
  rw [E_add, E_const, mass, E_scale]
  unfold D d at *
  grind

def a : Rat := 1/4 - d^2
def L : Rat := B * a^6

theorem root_mono (h : Pair c b) (hw : NN w) (n : Nat) {f g : W V} (le : ∀ x, f x ≤ g x) :
    root w c n f ≤ root w c n g :=
  E_mono hw fun x => Rat.mul_le_mul_of_nonneg_right (le x) (K_nn h (cutNN h hw x) n)

/-- The mixed neighbourhood puts a lower bound on the cost paid at a
clique vertex, without a stationarity hypothesis. -/
theorem low (h : Pair c b) (hw : NN w) (mass : S w = 1)
    (six : Six c b) (hd : D w c ≤ d^2) :
    L ≤ root w c 6 (cost w c) + root w b 6 (cost w c) := by
  let k := B*6*a^5
  have pt (x y : V) :
      (L - k*a) + k*u w c b x y ≤
      K c 6 (cut (cut w c x) b y) + K b 6 (cut (cut w c x) b y) := by
    have hv := cutNN h.flip (cutNN h hw x) y
    have ht := Rat.mul_le_mul_of_nonneg_left
      (tangent 5 (S_nn hv) (show 0 ≤ a by decide +kernel)) (show 0 ≤ B by decide +kernel)
    refine Rat.le_trans ?_ (six _ hv)
    unfold u L
    dsimp only [k]
    grind
  have hav := E_mono hw fun x => E_mono hw (pt x)
  simp only [E_add, E_const, mass, Rat.mul_one, E_scale] at hav
  have sec : E w (fun x => E w fun y => K b 6 (cut (cut w c x) b y)) ≤ root w b 6 (deg w c) := by
    rw [E_exchange]
    simp only [commute w c b]
    exact mixed h.flip hw 5
  have fst := mixed h hw 5
  have ma := root_mono h hw 6 (f := deg w b) (g := cost w c) fun x => (prices h hw mass x).2.1
  have mb := root_mono h.flip hw 6 (f := deg w c) (g := cost w c) fun x => (prices h hw mass x).1
  refine Rat.le_trans ?_ (addLe (Rat.le_trans fst ma) (Rat.le_trans sec mb))
  refine Rat.le_trans ?_ hav
  rw [meanU h w mass]
  have hp := Rat.mul_le_mul_of_nonneg_left (show a ≤ 1/4 - D w c by unfold a; grind)
    (show 0 ≤ k by unfold k; decide +kernel)
  grind


def q : Rat := 1-2*e
def tilt (w f : W V) : W V := fun x => w x * (1-e*f x)
def Good (f : W V) := ∀ x, 0 ≤ f x ∧ f x ≤ 2

omit [Domain V] in
theorem tiltNN {f : W V} (hw : NN w) (hf : Good f) : NN (tilt w f) := by
  intro x
  apply Rat.mul_nonneg (hw x)
  have := hf x
  unfold e
  grind

theorem tilt_mass (w f : W V) : S (tilt w f) = S w - e * E w f := by
  have hh : tilt w f = fun x => w x + (-e) * (w x * f x) := by
    funext x
    unfold tilt
    grind
  rw [hh, S_add, S_scale]
  unfold E
  grind

private theorem peel {r y z l : Rat} (hu : r ≤ 2)
    (hl : 0 ≤ l) (hz : z + l ≤ y) :
    (1-e*r)*z + (e*r*y + q*l) ≤ y := by
  have h1 : 0 ≤ 1-e*r := by unfold e; grind
  have h2 : q ≤ 1-e*r := by unfold q e; grind
  have t := Rat.mul_le_mul_of_nonneg_left hz h1
  have u := Rat.mul_le_mul_of_nonneg_right h2 hl
  grind

theorem rootNN (h : Pair c b) (hw : NN w) {f : W V} (hf : Good f) (n : Nat) :
    0 ≤ root w c n f :=
  S_nn fun x => Rat.mul_nonneg (hw x)
    (Rat.mul_nonneg (hf x).1 (K_nn h (cutNN h hw x) n))

/-- Charge the change to one of the n+1 positions. Every preceding
position retains at least q times its old mass. -/
theorem loss (h : Pair c b) (hw : NN w) {f : W V} (hf : Good f) (n : Nat) :
    K c (n+1) (tilt w f) + ((n:Rat)+1)*e*q^n * root w c n f ≤ K c (n+1) w := by
  induction n generalizing w with
  | zero =>
    simp only [K, root, E_const, Rat.one_mul, Rat.pow_zero, Rat.mul_one, tilt_mass]
    grind
  | succ n ih =>
    let t := ((n:Rat)+1)*e*q^n
    have qt : 0 ≤ q := by decide +kernel
    have ht : 0 ≤ t := Rat.mul_nonneg
      (Rat.mul_nonneg (by grind) (by decide +kernel)) (Rat.pow_nonneg qt)
    have pt (x : V) :
        (1-e*f x)*K c (n+1) (cut (tilt w f) c x) +
        (e*(f x*K c (n+1) (cut w c x)) + (q*t)*root (cut w c x) c n f) ≤
          K c (n+1) (cut w c x) := by
      have eq : cut (tilt w f) c x = tilt (cut w c x) f := by
        funext z
        unfold cut tilt
        grind
      rw [eq, ← Rat.mul_assoc e, Rat.mul_assoc q]
      exact peel (hf x).2
        (Rat.mul_nonneg ht (rootNN h (cutNN h hw x) hf n)) (ih (cutNN h hw x))
    have r := E_mono hw pt
    rw [E_add, E_add, E_scale, E_scale, moveRoot h] at r
    have eq : E w (fun x => (1-e*f x)*K c (n+1) (cut (tilt w f) c x)) =
        K c (n+1+1) (tilt w f) := by
      conv => rhs; rw [K]
      unfold E tilt
      simp only [Rat.mul_assoc]
    rw [eq] at r
    have hq : q^(n+1) ≤ 1 := by
      clear r eq pt t ht ih
      induction n with
      | zero => rw [Rat.pow_one]; decide +kernel
      | succ n hi =>
        rw [Rat.pow_succ]
        simpa using mulLe hi (show q ≤ 1 by decide +kernel) qt (show (0:Rat) ≤ 1 by decide)
    have hg := Rat.mul_le_mul_of_nonneg_right hq
      (Rat.mul_nonneg (show 0 ≤ e by decide +kernel) (rootNN h hw hf (n+1)))
    change K c (n+1+1) (tilt w f) + (e * root w c (n+1) f +
      q*t * root w c (n+1) f) ≤ K c (n+1+1) w at r
    dsimp only [t] at r
    rw [Rat.natCast_add, Rat.pow_succ]
    rw [Rat.pow_succ] at hg
    grind


theorem margin :
    7*e*(1/2+d)*target + drop ≤ 7*e*q^6*L := by decide +kernel

theorem normalize (c b : Kernel V) {z : Rat} (hv : NN v) (pos : 0 < S v)
    (ih : ∀ w : W V, NN w → S w = 1 → z ≤ M c b w) :
    z*(S v)^7 ≤ M c b v := by
  have inv := Rat.inv_mul_cancel (S v) (Rat.ne_of_gt pos)
  have bound := ih (fun x => (S v)⁻¹*v x)
    (fun x => Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr pos)) (hv x))
    ((S_scale _ _).trans inv)
  unfold M at *
  rw [K_scale, K_scale] at bound
  have eq : (S v)⁻¹ ^ 7 * (S v)^7 = 1 := by
    calc
      _ = ((S v)⁻¹ * S v)^7 := by grind
      _ = 1 := by rw [inv]; decide +kernel
  refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_right bound (Rat.pow_nonneg (Rat.le_of_lt pos))) ?_
  rw [← Rat.mul_add, Rat.mul_comm _ ((S v)^7), ← Rat.mul_assoc, Rat.mul_comm _ ((S v)⁻¹ ^ 7), eq,
    Rat.one_mul]
  exact Rat.le_refl

theorem stepScalar {m s m' z : Rat} (hz : 0 ≤ z) (ht : z ≤ target)
    (hs : 0 < s) (lb : 1 - e*(1/2+d) ≤ s)
    (ih : z*s^7 ≤ m') (loss : m' + 7*e*q^6*L ≤ m) :
    z + drop ≤ m := by
  have bern := tangent 6 (Rat.le_of_lt hs) (show (0:Rat) ≤ 1 by decide)
  have h1 : 1-7*e*(1/2+d) ≤ s^7 := by
    have h0 := lb
    simp only [show (1:Rat)^7 = 1 by decide +kernel, show (1:Rat)^6 = 1 by decide +kernel] at bern
    grind
  have h2 := Rat.mul_le_mul_of_nonneg_left h1 hz
  have h3 := Rat.mul_le_mul_of_nonneg_left ht (show 0 ≤ 7*e*(1/2+d) by decide +kernel)
  have h4 := margin
  grind

theorem boost (h : Pair c b) (six : Six c b) (red : FiveSeven c b) (blue : FiveSeven b c)
    {z : Rat} (hz : 0 ≤ z) (ht : z+drop ≤ target)
    (ih : ∀ w : W V, NN w → S w = 1 → z ≤ M c b w)
    (hw : NN w) (mass : S w = 1) : z+drop ≤ M c b w := by
  cases (show d^2 ≤ D w c ∨ D w c ≤ d^2 from Rat.le_total) with
  | inl hd => exact Rat.le_trans ht (high h hw mass six red blue hd)
  | inr hd =>
    let f := cost w c
    have hf : Good f := fun x => ⟨Rat.le_trans (S_nn (cutNN h hw x)) (prices h hw mass x).1,
      (prices h hw mass x).2.2⟩
    have lb : 1-e*(1/2+d) ≤ S (tilt w f) := by
      have he := Rat.mul_le_mul_of_nonneg_left (cost_mean hd mass) (show 0 ≤ e by decide +kernel)
      rw [tilt_mass, mass]
      unfold f
      grind
    have hs : 0 < S (tilt w f) := by
      have : 0 < 1-e*(1/2+d) := by decide +kernel
      grind
    have ht' : z ≤ target := by
      have : 0 ≤ drop := by decide +kernel
      grind
    refine stepScalar hz ht' hs lb (normalize c b (tiltNN hw hf) hs ih) ?_
    have hl := Rat.mul_le_mul_of_nonneg_left (low h hw mass six hd)
      (show 0 ≤ 7*e*q^6 by decide +kernel)
    have rc := loss h hw hf 6
    have bc := loss h.flip hw hf 6
    unfold M f at *
    grind

/-- Finite iteration works over the rationals without any compactness step. -/
theorem seven (h : Pair c b) (six : Six c b) (red : FiveSeven c b) (blue : FiveSeven b c)
    (hw : NN w) (mass : S w = 1) : 10336 / 10^12 ≤ K c 7 w + K b 7 w := by
  have iter (n : Nat) (hle : (n:Rat)*drop ≤ target) :
      ∀ v : W V, NN v → S v = 1 → (n:Rat)*drop ≤ M c b v := by
    induction n with
    | zero =>
      intro v hv _
      have hx := K_nn h hv 7
      have hy := K_nn h.flip hv 7
      unfold M
      grind
    | succ n ih =>
      have hn : 0 ≤ (n:Rat)*drop := Rat.mul_nonneg Rat.natCast_nonneg (by decide +kernel)
      have eq : ((n+1:Nat):Rat)*drop = (n:Rat)*drop + drop := by rw [Rat.natCast_add]; grind
      rw [eq] at hle ⊢
      have ht : (n:Rat)*drop ≤ target := by
        have : 0 ≤ drop := by decide +kernel
        grind
      exact fun _ hv m => boost h six red blue hn hle (ih ht) hv m
  have eq : ((1033600000000000:Nat):Rat)*drop = target := by decide +kernel
  have hi := iter 1033600000000000 (ofEq eq) w hw mass
  rw [eq] at hi
  exact hi

theorem benchmark :
    (77755207:Rat)/10^16 * (13293/10000) < target ∧
    (77755207:Rat)/10^16 < 77760569514/10^19 ∧
    (77760569514:Rat)/10^19 * (1329/1000) < target := by decide +kernel

#print axioms seven
#print axioms margin
#print axioms benchmark

theorem cap (h : Pair c b) (hv : NN v) (m : S v ≤ 1) (n : Nat) :
    K c n v ≤ 1 := by
  induction n generalizing v with
  | zero => rw [K]; exact Rat.le_refl
  | succ n ih =>
    have le := E_mono hv (g := fun _ => 1) fun x =>
      ih (cutNN h hv x) (Rat.le_trans (S_mono (cutLe h hv x)) m)
    rw [E_const, Rat.one_mul] at le
    exact Rat.le_trans le m

def pairs : Nat → Rat
  | 0 => 0
  | n+1 => pairs n + n

theorem pairsNN (n : Nat) : 0 ≤ pairs n := by
  induction n with
  | zero => rw [pairs]; exact Rat.le_refl
  | succ n ih => rw [pairs]; grind

/-- Change the kernel by at most delta in weighted row sum. A sample of
n labels incurs at most one row error for each unordered pair. -/
theorem stability {z : W V} {r : Kernel V} (h : Pair c b) (mass : S w = 1)
    (hr : ∀ i j, 0 ≤ r i j) (rc : ∀ i j, r i j ≤ c i j)
    {δ : Rat} (hd : 0 ≤ δ) (gap : ∀ i, deg w c i - deg w r i ≤ δ)
    (n : Nat) (hz : NN z) (zv : ∀ i, z i ≤ v i) (vw : ∀ i, v i ≤ w i) :
    K c n v ≤ K r n z + (n:Rat)*(S v-S z) + pairs n*δ := by
  induction n generalizing v z with
  | zero => simp only [K, pairs]; grind
  | succ n ih =>
    have hv : NN v := fun i => Rat.le_trans (hz i) (zv i)
    have m : S v ≤ 1 := Rat.le_trans (S_mono vw) (ofEq mass)
    have g (x : V) : S (cut v c x) - S (cut z r x) ≤ S v-S z+δ := by
      have le : S (fun i => cut v c x i + (z i + cut w r x i)) ≤
                S (fun i => v i + (cut z r x i + cut w c x i)) := by
        apply S_mono
        intro i
        have l1 := Rat.mul_le_mul_of_nonneg_right (zv i) (show 0 ≤ 1-c x i by
          have := h.ub x i; grind)
        have l2 := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans (zv i) (vw i))
          (show 0 ≤ c x i-r x i by have := rc x i; grind)
        dsimp only [cut]
        grind
      simp only [S_add] at le
      have eq := gap x
      unfold deg at eq
      grind
    let err := (n:Rat)*(S v-S z+δ) + pairs n*δ
    have en : 0 ≤ err := by
      have := S_mono zv
      have q := Rat.mul_nonneg (pairsNN n) hd
      have t := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (show 0 ≤ S v-S z+δ by grind)
      unfold err
      grind
    have pt (x : V) :
        v x * K c n (cut v c x) ≤
          z x * K r n (cut z r x) + ((v x + (-1)*z x) + err * v x) := by
      have hz' : NN (cut z r x) := fun i => Rat.mul_nonneg (hz i) (hr x i)
      have zv' : ∀ i, cut z r x i ≤ cut v c x i :=
        fun i => mulLe (zv i) (rc x i) (hr x i) (hv i)
      have vw' : ∀ i, cut v c x i ≤ w i :=
        fun i => Rat.le_trans (cutLe h hv x i) (vw i)
      have hi := ih hz' zv' vw'
      have le := Rat.mul_le_mul_of_nonneg_left (g x) (Rat.natCast_nonneg (a := n))
      have aux : K c n (cut v c x) ≤ K r n (cut z r x) + err := by
        unfold err
        grind
      have l1 := Rat.mul_le_mul_of_nonneg_left aux (hz x)
      have l2 := Rat.mul_le_mul_of_nonneg_left
        (cap h (cutNN h hv x) (Rat.le_trans (S_mono vw') (ofEq mass)) n)
        (show 0 ≤ v x - z x by have := zv x; grind)
      have l3 := Rat.mul_le_mul_of_nonneg_left (zv x) en
      grind
    have r1 := S_mono pt
    simp only [S_add, S_scale] at r1
    have r2 := Rat.mul_le_mul_of_nonneg_left m en
    rw [K, K, pairs, Rat.natCast_add]
    unfold E
    unfold err at r1 r2
    grind


def off [DecidableEq V] (c : Kernel V) (x y : V) : Rat :=
  if x = y then 0 else c x y

omit [Domain V] in
private theorem atMostOne [DecidableEq V] (i : V) (l : List V) (hl : l.Nodup)
    (f : W V) (hf : ∀ j, i ≠ j → f j = 0) {δ : Rat} (hd : 0 ≤ δ) (hi : f i ≤ δ) :
    (l.map f).sum ≤ δ := by
  induction l with
  | nil => simpa only [List.map_nil, List.sum_nil] using hd
  | cons x xs ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.sum_cons]
    by_cases eq : i=x
    · subst x
      have zero : (xs.map f).sum = 0 := by
        have nx := hl.1
        clear ih hl
        induction xs with
        | nil => rfl
        | cons y ys rec =>
          simp only [List.mem_cons, not_or] at nx
          rw [List.map_cons, List.sum_cons, hf _ nx.1, rec nx.2]
          grind
      rw [zero]
      grind
    · rw [hf x eq]
      have := ih hl.2
      grind

/-- For a loopless blue kernel the other output kernel is red with
diagonal removed. Both counts then use only distinct labels. -/
theorem finite [DecidableEq V] (nd : (Domain.points (V := V)).Nodup)
    (h : Pair c b) (six : Six c b) (red : FiveSeven c b) (blue : FiveSeven b c)
    (hw : NN w) (mass : S w = 1) {δ : Rat} (hd : 0 ≤ δ) (atom : ∀ i, w i ≤ δ) :
    10336 / 10^12 - 21*δ ≤ K (off c) 7 w + K b 7 w := by
  have hr (x y : V) : 0 ≤ off c x y := by
    unfold off
    split
    · exact Rat.le_refl
    · exact h.red x y
  have rc (x y : V) : off c x y ≤ c x y := by
    unfold off
    split
    · exact h.red x y
    · exact Rat.le_refl
  have diff (x : V) : deg w c x - deg w (off c) x ≤ δ := by
    let f := fun y => w y*c x y + (-1)*(w y*off c x y)
    have hf (y : V) (hxy : x ≠ y) : f y = 0 := by
      simp only [f, off, hxy, ↓reduceIte]
      grind
    have hx : f x ≤ δ := by
      have := Rat.mul_le_mul_of_nonneg_left (h.ub x x) (hw x)
      have := atom x
      simp only [f, off]
      grind
    have le : S f ≤ δ := atMostOne x _ nd f hf hd hx
    unfold f at le
    rw [S_add, S_scale] at le
    unfold deg cut
    grind
  have hst := stability h mass hr rc hd diff 7 hw (fun _ => Rat.le_refl) (fun _ => Rat.le_refl)
  rw [show pairs 7 = 21 by decide +kernel] at hst
  have seven_le := seven h six red blue hw mass
  grind

#print axioms finite
end Mixed



namespace Mixed
variable {V : Type} [Domain V] {c b : Kernel V} {w : W V}

theorem fiveHomogeneous (h : Pair c b)
    (h5 : ∀ v : W V, NN v → S v = 1 → A ≤ K c 5 v + K b 7 v) :
    FiveSeven c b := by
  intro v hv
  by_cases pos : 0 < S v
  · have inv := Rat.inv_mul_cancel (S v) (Rat.ne_of_gt pos)
    have lo := h5 (fun x => (S v)⁻¹*v x)
      (fun x => Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr pos)) (hv x))
      ((S_scale _ _).trans inv)
    rw [K_scale, K_scale] at lo
    refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_right lo (Rat.pow_nonneg (Rat.le_of_lt pos))) ?_
    have eq (n : Nat) : ((S v)⁻¹*S v)^(n+1) = 1 := by
      rw [inv]
      induction n with
      | zero => decide +kernel
      | succ n ih => rw [Rat.pow_succ, ih]; decide +kernel
    calc
      _ = ((S v)⁻¹*S v)^(4+1) * (S v)^2 * K c 5 v + ((S v)⁻¹*S v)^(6+1) * K b 7 v := by grind
      _ ≤ _ := by rw [eq, eq]; grind
  · have hn := S_nn hv
    have hz : S v = 0 := by grind
    rw [hz]
    have := K_nn h.flip hv 7
    grind

theorem sixHomogeneous (h : Pair c b)
    (h6 : ∀ v : W V, NN v → S v = 1 → B ≤ K c 6 v + K b 6 v) : Six c b := by
  intro v hv
  by_cases pos : 0 < S v
  · have inv := Rat.inv_mul_cancel (S v) (Rat.ne_of_gt pos)
    have lo := h6 (fun x => (S v)⁻¹*v x)
      (fun x => Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr pos)) (hv x))
      ((S_scale _ _).trans inv)
    rw [K_scale, K_scale] at lo
    refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_right lo (Rat.pow_nonneg (Rat.le_of_lt pos))) ?_
    calc
      _ = ((S v)⁻¹*S v)^6 * (K c 6 v + K b 6 v) := by grind
      _ ≤ _ := by rw [inv]; grind
  · have hn := S_nn hv
    have hz : S v = 0 := by grind
    rw [hz]
    have := K_nn h hv 6
    have := K_nn h.flip hv 6
    grind

/-- Any violation forces a violation of a previous bound on the same
kernel with some rational probability weights. -/
theorem obstruction (h : Pair c b) (hw : NN w) (mass : S w = 1)
    (bad : K c 7 w + K b 7 w < 10336 / 10^12) :
    ∃ v : W V, NN v ∧ S v = 1 ∧
      (K c 6 v + K b 6 v < 8280981029 / 250000000000000 ∨
       K c 5 v + K b 7 v < 14554831 / 10^12 ∨
       K b 5 v + K c 7 v < 14554831 / 10^12) := by
  apply Classical.byContradiction
  intro no
  apply (Rat.not_le.mpr bad)
  exact seven h
    (sixHomogeneous h fun v hv m => Rat.not_lt.mp fun lt => no ⟨v, hv, m, .inl lt⟩)
    (fiveHomogeneous h fun v hv m => Rat.not_lt.mp fun lt => no ⟨v, hv, m, .inr (.inl lt)⟩)
    (fiveHomogeneous h.flip fun v hv m => Rat.not_lt.mp fun lt => no ⟨v, hv, m, .inr (.inr lt)⟩)
    hw mass

#print axioms obstruction
end Mixed
