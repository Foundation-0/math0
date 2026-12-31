import Init

/-!
A rational certificate for the two-frequency transfer in signed autoconvolution.
The arithmetic uses lengths and frequencies in thousandths. See README for
the two geometric inputs (window mass and earlier-frequency envelopes).
-/
namespace SignedWindow

def benchmark : Rat := 100000000009 / 75000000000
def target : Rat := 1000000000000 / 749999999769
def excess : Rat := 231 / 10^12

theorem normalization : 1 - 1 / target = 1/4 + excess := by decide +kernel

theorem improvement : benchmark < target ∧
    target - benchmark = 5450000000693 / 18749999994225000000000 ∧
    17 * (benchmark - 4/3) < 5 * (target - 4/3) := by decide +kernel

structure Window where
  lo : Nat
  hi : Nat
  height : Nat
  inner : Nat
  outer : Nat
  copies : Nat
  mass : Nat
  dx : Int
  dy : Int
  cuts : List Nat
  caps : List Nat

structure Band where
  left : Nat
  right : Nat
  height : Nat

def bands : List Band := [
  ⟨1771,1840,360⟩, ⟨1840,1930,530⟩, ⟨1930,2100,730⟩, ⟨2100,2400,960⟩,
  ⟨2400,3000,1010⟩, ⟨3000,4100,1080⟩, ⟨4100,5700,1080⟩, ⟨5700,7020,1153⟩]

def windows : List Window := [
  ⟨1000,1025,600,165,314,1,50,1,10,[3,3,3,3,3,3,3,3],[4109,3787,3418,2846,2119,1277,624,355]⟩,
  ⟨1025,1050,600,180,322,1,49,1,10,[3,3,3,3,3,3,3,3],[4187,3859,3482,2900,2159,1301,636,362]⟩,
  ⟨1050,1075,600,150,324,1,49,1,10,[3,3,3,3,3,3,3,3],[4091,3771,3403,2833,2110,1271,622,353]⟩,
  ⟨1075,1100,600,165,330,1,49,0,10,[3,3,3,3,3,3,3,3],[4120,3797,3427,2853,2125,1280,626,356]⟩,
  ⟨1100,1125,598,130,336,1,60,0,10,[4,4,4,4,4,4,4,4],[4154,3828,3454,2876,2142,1291,631,359]⟩,
  ⟨1125,1150,596,130,340,1,60,-1,10,[4,4,4,4,4,4,4,4],[4132,3808,3436,2861,2130,1284,628,357]⟩,
  ⟨1150,1175,592,130,344,1,59,-2,10,[4,4,4,4,4,4,4,4],[4113,3791,3421,2848,2121,1278,625,355]⟩,
  ⟨1175,1200,587,130,342,1,48,-2,10,[3,3,3,3,3,3,4,4],[3925,3617,3264,2718,2024,1220,596,339]⟩,
  ⟨1200,1225,581,130,346,1,48,-3,10,[3,3,3,3,3,3,4,4],[3914,3607,3255,2710,2018,1216,595,338]⟩,
  ⟨1225,1250,574,130,356,1,58,-4,10,[4,4,4,4,4,4,4,4],[4079,3759,3392,2825,2103,1268,620,353]⟩,
  ⟨1250,1275,566,130,360,1,58,-4,10,[4,4,4,4,4,4,4,4],[4074,3754,3388,2821,2101,1266,619,352]⟩,
  ⟨1275,1300,557,130,364,1,58,-5,10,[4,4,4,4,4,4,4,5],[4071,3752,3386,2819,2099,1265,619,352]⟩,
  ⟨1300,1325,546,130,368,1,58,-6,10,[4,4,4,4,4,4,4,5],[4071,3752,3386,2819,2099,1265,619,352]⟩,
  ⟨1325,1350,534,130,370,1,57,-7,10,[4,4,4,4,4,4,4,5],[4015,3700,3339,2780,2070,1248,610,347]⟩,
  ⟨1350,1375,520,130,374,1,57,-8,10,[4,4,4,4,4,4,4,5],[4019,3703,3342,2783,2072,1249,611,348]⟩,
  ⟨1375,1400,505,130,378,1,57,-9,10,[4,4,4,4,4,4,4,5],[4025,3709,3347,2787,2075,1251,612,348]⟩,
  ⟨1400,1425,488,130,382,1,57,-10,10,[4,4,4,4,4,4,4,5],[4032,3716,3354,2792,2079,1253,613,349]⟩,
  ⟨1425,1450,469,130,384,1,56,-10,9,[4,4,4,4,4,4,4,5],[3984,3671,3313,2759,2054,1238,606,345]⟩,
  ⟨1450,1475,448,150,390,1,56,-10,6,[4,4,4,4,4,4,4,5],[4052,3734,3370,2806,2090,1259,616,351]⟩,
  ⟨1475,1500,424,150,384,1,46,-10,6,[3,3,3,3,3,3,4,4],[3781,3484,3145,2618,1950,1175,575,327]⟩,
  ⟨1500,1525,397,165,398,1,55,-10,4,[4,4,4,4,4,4,4,4],[4077,3757,3391,2823,2102,1267,620,353]⟩,
  ⟨1525,1550,367,180,396,1,45,-10,3,[3,3,3,3,3,3,4,4],[3917,3610,3258,2713,2020,1217,596,339]⟩,
  ⟨1550,1575,332,180,398,1,45,-10,2,[3,3,3,3,3,3,4,4],[3874,3570,3222,2683,1998,1204,589,335]⟩,
  ⟨1575,1600,291,195,404,1,44,-10,1,[3,3,3,3,3,3,3,4],[3944,3635,3280,2731,2034,1226,600,341]⟩,
  ⟨1600,1625,240,175,400,2,80,-10,2,[3,3,3,3,3,3,4,4],[3734,3441,3106,2586,1925,1161,568,323]⟩,
  ⟨1625,1650,172,175,405,2,82,-10,0,[3,3,3,3,3,3,4,4],[3770,3474,3135,2611,1944,1172,573,326]⟩]

def unitScale : Nat := 10^8

-- Taylor through degree ten and twice the eleventh term, in Horner form.
def expCap (p q : Nat) : Nat :=
  let v := 2*p^11 + q*(11*p^10 + q*(110*p^9 + q*(990*p^8 +
    q*(7920*p^7 + q*(55440*p^6 + q*(332640*p^5 + q*(1663200*p^4 +
    q*(6652800*p^3 + q*(19958400*p^2 + q*(39916800*p + 39916800*q))))))))))
  let d := 39916800*q^11
  (unitScale*v + d - 1) / d

def cell (w : Window) (g : Band) (k cap : Nat) : Bool :=
  let h := w.outer - w.inner
  let r := 2100*w.lo - 742500
  let p := 12567*(w.height + g.height)*h
  let q := 10^9*k
  let phase := 79*(w.hi^2 + g.right^2)*h^2
  let spread := 79*(w.height^2 + g.height^2)*h^2
  let den := 10^12*k^2
  let e := expCap p (2*q)
  let d4 := 30*unitScale*den
  let d5 := 192*unitScale*den
  let t5 := 5*expCap (3*p) (5*q)*phase
  let c := d5 - t5
  let loss := expCap p (5*q)*(d4 + e*spread)
  k > 0 && cap > 0 && p ≤ 4*q && 2*w.hi*h < 10^6*k &&
  e*phase < d4 && t5 < d5 &&
  231*cap*d5 < 10^6*c &&
  231*10^16*d5*loss*2880*(w.copies*k)^4 <
    649*r*g.left^2*c*d4*unitScale*w.mass^5

def passes (w : Window) : Bool :=
  w.inner < w.outer && w.outer ≤ 500 && (w.copies == 1 || w.copies == 2) &&
  0 < w.mass && w.mass < 250 && (w.dx != 0 || w.dy != 0) &&
  360000 ≤ w.height^2 + (w.lo - 1050)^2 &&
  w.cuts.length == bands.length && w.caps.length == bands.length &&
  (bands.zip (w.cuts.zip w.caps)).all (fun t => cell w t.1 t.2.1 t.2.2)

def cover (start : Nat) : List Window → Bool
  | [] => start == 1650
  | w :: ws => start == w.lo && start + 25 == w.hi && cover w.hi ws

theorem partition : cover 1000 windows = true ∧
    windows.length * bands.length = 208 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem allCells : windows.all passes = true := by decide +kernel

theorem verified (w : Window) (hw : w ∈ windows) : passes w = true :=
  List.all_eq_true.mp allCells w hw

open Lean.Grind
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
    [Std.LawfulOrderLT R] [OrderedRing R]


theorem squareNonnegative (x : R) : 0 ≤ x^2 := by
  rcases (Std.le_total : 0 ≤ x ∨ x ≤ 0) with h|h
  · have := OrderedRing.mul_nonneg h h
    grind
  · have hx : 0 ≤ -x := by grind
    have := OrderedRing.mul_nonneg hx hx
    grind

/-- 180 times the integral of (u² - su + t)² from 0 to m. -/
def integral180 (m s t : R) : R :=
  36*m^5 - 90*s*m^4 + 60*(s^2+2*t)*m^3 - 180*s*t*m^2 + 180*t^2*m

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem quarticIdentity (m s t : R) :
    integral180 m s t = m^5 + 15*m^3*(s-m)^2 + 5*m*(6*t-3*s*m+2*m^2)^2 := by
  unfold integral180
  grind

theorem fifth (u v : R) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    5*v^4*u ≤ u^5 + 4*v^5 := by
  have hp : 0 ≤ u^3 + 2*u^2*v + 3*u*v^2 + 4*v^3 := by
    have := OrderedRing.mul_nonneg (squareNonnegative u) hu
    have := OrderedRing.mul_nonneg (squareNonnegative u) hv
    have := OrderedRing.mul_nonneg hu (squareNonnegative v)
    have := OrderedRing.mul_nonneg (squareNonnegative v) hv
    grind
  have := OrderedRing.mul_nonneg (squareNonnegative (u-v)) hp
  grind

theorem quarticMinimum (m s t : R) (hm : 0 ≤ m) :
    m^5 ≤ integral180 m s t := by
  rw [quarticIdentity]
  have h3 : 0 ≤ m^3 := by
    have := OrderedRing.mul_nonneg (squareNonnegative m) hm
    grind
  have := OrderedRing.mul_nonneg h3 (squareNonnegative (s-m))
  have := OrderedRing.mul_nonneg hm (squareNonnegative (6*t-3*s*m+2*m^2))
  grind

theorem transport (x y u v : R) (hx : u^2 ≤ 4*x^2) (hy : v^2 ≤ 4*y^2) :
    (u*v)^2 ≤ 16*(x*y)^2 := by
  have := OrderedRing.mul_le_mul_of_nonneg_left hx (squareNonnegative v)
  have := OrderedRing.mul_le_mul_of_nonneg_left hy (squareNonnegative x)
  grind

def count : Nat → R
  | 0 => 0
  | n+1 => count n + 1

theorem sumFifth (xs : List R) (v : R) (hv : 0 ≤ v) (hx : ∀ x ∈ xs, 0 ≤ x) :
    5*v^4*xs.sum ≤ (xs.map (· ^ 5)).sum + 4*(count xs.length : R)*v^5 := by
  induction xs with
  | nil => simp only [List.sum_nil, List.map_nil, List.length_nil, count]
           grind
  | cons x xs ih =>
    have := ih (fun z hz => hx z (List.mem_cons_of_mem _ hz))
    have := fifth x v (hx x (by simp)) hv
    simp only [List.sum_cons, List.map_cons, List.length_cons, count]
    grind

theorem pool (xs : List R) (v : R) (hv : 0 ≤ v) (hx : ∀ x ∈ xs, 0 ≤ x)
    (h : (count xs.length : R)*v ≤ xs.sum) :
    (count xs.length : R)*v^5 ≤ (xs.map (· ^ 5)).sum := by
  have h4 : 0 ≤ v^4 := by
    have := squareNonnegative (v^2)
    grind
  have := OrderedRing.mul_le_mul_of_nonneg_left h h4
  have := sumFifth xs v hv hx
  grind

/-- Add the cell estimates before mixing the quadratures. Entries record
cell mass and actual mass saved, in that order. -/
theorem accumulate (cells : List (R × R)) (A : R)
    (localBound : ∀ c ∈ cells, A*c.1^5 ≤ 2880*c.2) :
    A*((cells.map Prod.fst).map (· ^ 5)).sum ≤ 2880*(cells.map Prod.snd).sum := by
  induction cells with
  | nil => simp only [List.map_nil, List.sum_nil]
           grind
  | cons c cs ih =>
    have := ih (fun z hz => localBound z (List.mem_cons_of_mem _ hz))
    have := localBound c (by simp)
    simp only [List.map_cons, List.sum_cons]
    grind

theorem removable (cells : List (R × R)) (v A δ : R) (hv : 0 ≤ v) (hA : 0 ≤ A)
    (masses : ∀ c ∈ cells, 0 ≤ c.1)
    (window : (count cells.length : R)*v ≤ (cells.map Prod.fst).sum)
    (localBound : ∀ c ∈ cells, A*c.1^5 ≤ 2880*c.2)
    (budget : 2880*δ < A*((count cells.length : R)*v^5)) :
    δ < (cells.map Prod.snd).sum := by
  have hx : ∀ x ∈ cells.map Prod.fst, 0 ≤ x := by
    intro x h
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
    exact masses c hc
  have p := pool (cells.map Prod.fst) v hv hx (by simpa using window)
  rw [List.length_map] at p
  have := OrderedRing.mul_le_mul_of_nonneg_left p hA
  have := accumulate cells A localBound
  grind

/-- The previous tests are charged only the amount removed after mixing. -/
theorem tubeBudget (δ L c ε error : R) (hc : 0 < c)
    (scaled : c*error ≤ δ*L) (budget : δ*L < ε*c) : error < ε := by
  apply Classical.byContradiction
  intro h
  have := OrderedRing.mul_le_mul_of_nonneg_left (show ε ≤ error by grind)
    (show 0 ≤ c by grind)
  grind

section Descent
variable {M Z : Type}

/-- For a fixed crossing of the original measure, E is the family of admissible
replacements with the retained tube constraints. An arc split selects a half
containing the original crossing. A witness asks for an exact match at z
before appending the relaxed condition at z to the previous tests. -/
inductive Barrier (hit near : Z → M → Prop) : (M → Prop) → Prop
  | empty {E} (dead : ∀ μ, E μ → False) : Barrier hit near E
  | narrow {E F} (retain : ∀ μ, E μ → F μ) (child : Barrier hit near F) :
      Barrier hit near E
  | witness {E} (z : Z)
      (child : (∃ μ, E μ ∧ hit z μ) → Barrier hit near (fun μ => E μ ∧ near z μ)) :
      Barrier hit near E

theorem descent {hit near : Z → M → Prop} {E : M → Prop}
    (somePoint : Nonempty Z) (tree : Barrier hit near E)
    (replace : ∀ z, ∃ μ, E μ ∧ hit z μ ∧ ∀ p, near p μ) : False := by
  induction tree with
  | empty dead =>
    obtain ⟨z⟩ := somePoint
    obtain ⟨μ, h, _⟩ := replace z
    exact dead μ h
  | narrow retain _ ih =>
    apply ih
    intro z
    obtain ⟨μ, h, hz⟩ := replace z
    exact ⟨μ, retain μ h, hz⟩
  | witness z _ ih =>
    obtain ⟨μ, h, hz, _⟩ := replace z
    apply ih ⟨μ, h, hz⟩
    intro p
    obtain ⟨ν, he, hp, ha⟩ := replace p
    exact ⟨ν, ⟨he, ha z⟩, hp, ha⟩

end Descent
end SignedWindow
#print axioms SignedWindow.normalization
#print axioms SignedWindow.improvement
#print axioms SignedWindow.partition
#print axioms SignedWindow.allCells
#print axioms SignedWindow.verified
#print axioms SignedWindow.squareNonnegative
#print axioms SignedWindow.quarticIdentity
#print axioms SignedWindow.fifth
#print axioms SignedWindow.quarticMinimum
#print axioms SignedWindow.transport
#print axioms SignedWindow.sumFifth
#print axioms SignedWindow.pool
#print axioms SignedWindow.accumulate
#print axioms SignedWindow.removable
#print axioms SignedWindow.tubeBudget
#print axioms SignedWindow.descent
