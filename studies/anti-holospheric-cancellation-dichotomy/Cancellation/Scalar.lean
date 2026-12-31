import Cancellation.Chart

namespace Cancellation.Gaussian

theorem subMul (a b c : Rat) : (a-b)*c = a*c-b*c := by grind
theorem mulSwap (a b c : Rat) : a*b*c = a*c*b := by grind

abbrev G := Rat × Rat

def normSq (z : G) := z.1*z.1 + z.2*z.2
def denom (z : G) := (1+z.1)*(1+z.1) + z.2*z.2
def pole : G := (-1,0)
def C (z : G) : G := ((1-normSq z)/denom z, (-2*z.2)/denom z)

/-- The real and imaginary components of w(1+z) = 1-z. -/
def graph (z w : G) : Prop :=
  w.1*(1+z.1) - w.2*z.2 = 1-z.1 ∧ w.1*z.2 + w.2*(1+z.1) = -z.2

theorem flip (z w : G) (g : graph z w) : graph w z := by
  unfold graph at *
  grind

theorem positive (z : G) (h : z ≠ pole) : 0 < denom z := by
  have h₁ := squareNonneg (1+z.1)
  have h₂ := squareNonneg z.2
  unfold denom
  apply Classical.byContradiction
  intro hn
  have ha : (1+z.1)*(1+z.1) = 0 := by grind
  have hb : z.2*z.2 = 0 := by grind
  rw [Rat.mul_eq_zero] at ha hb
  apply h
  exact Prod.ext (by change z.1 = -1; grind) (by change z.2 = 0; grind)

theorem solve (z : G) (h : z ≠ pole) : graph z (C z) := by
  have hn : denom z ≠ 0 := by have := positive z h; grind
  have a : (C z).1 * denom z = 1 - normSq z := Rat.div_mul_cancel hn
  have b : (C z).2 * denom z = -2*z.2 := Rat.div_mul_cancel hn
  have l : ((C z).1*(1+z.1) - (C z).2*z.2 - (1-z.1)) * denom z = 0 := by
    rw [subMul, subMul, mulSwap, mulSwap (C z).2, a, b]
    unfold denom normSq
    grind
  have r : ((C z).1*z.2 + (C z).2*(1+z.1) + z.2) * denom z = 0 := by
    rw [Rat.add_mul, Rat.add_mul, mulSwap, mulSwap (C z).2, a, b]
    unfold denom normSq
    grind
  rw [Rat.mul_eq_zero] at l r
  unfold graph
  grind

theorem obstruction (z : G) : (¬ ∃ w, graph z w) ↔ z = pole := by
  constructor
  · intro h
    apply Classical.byContradiction
    exact fun hn => h ⟨_, solve z hn⟩
  · rintro rfl ⟨w,h⟩
    simp only [graph, pole] at h
    grind

theorem regular (z w : G) (h : graph z w) : z ≠ pole :=
  fun e => (obstruction z).mpr e ⟨w,h⟩

theorem components (z w : G) (h : graph z w) :
    w.1 * denom z = 1 - normSq z ∧ w.2 * denom z = -2*z.2 := by
  unfold graph at h
  unfold denom normSq
  obtain ⟨a,b⟩ := h
  have a₁ := congrArg (· * (1+z.1)) a
  have a₂ := congrArg (· * z.2) a
  have b₁ := congrArg (· * (1+z.1)) b
  have b₂ := congrArg (· * z.2) b
  grind

theorem unique (z w : G) (h : graph z w) : C z = w := by
  have hn := positive z (regular _ _ h)
  have a := components _ _ h
  have b := components _ _ (solve z (regular _ _ h))
  apply Prod.ext <;> grind

theorem roundTrip (z : G) (h : z ≠ pole) : C (C z) = z :=
  unique _ _ (flip _ _ (solve _ h))

theorem diskTest (z w : G) (h : graph z w) :
    (normSq z ≤ 1 ↔ 0 ≤ w.1) ∧ (normSq z = 1 ↔ w.1 = 0) := by
  have hd := positive z (regular _ _ h)
  have e := (components z w h).1
  have s : 0 ≤ w.1 * denom z ↔ 0 ≤ w.1 := by
    constructor
    · intro ha
      apply Classical.byContradiction
      intro hn
      have := Rat.mul_pos (show 0 < -w.1 by grind) hd
      grind
    · exact fun ha => Rat.mul_nonneg ha (by grind)
  grind

def disk (z : G) := normSq z ≤ 1 ∧ z ≠ pole
def halfPlane (z : G) := 0 ≤ z.1

theorem passive : Bijection halfPlane disk C C := by
  constructor
  · intro z hz
    have hn : z ≠ pole := by
      intro eq
      rw [eq] at hz
      simp only [halfPlane, pole] at hz
      grind
    have g := flip _ _ (solve z hn)
    exact ⟨⟨(diskTest _ _ g).1.mpr hz, regular _ _ g⟩, roundTrip _ hn⟩
  · rintro z ⟨h,hn⟩
    exact ⟨(diskTest _ _ (solve z hn)).1.mp h, roundTrip _ hn⟩

def circle (z : G) := normSq z = 1 ∧ z ≠ pole
def project (t : Rat) := C (0,-t)
def recover (z : G) := z.2 / (1+z.1)

theorem circlePole (z : G) (h : normSq z = 1) : 1+z.1 = 0 ↔ z = pole := by
  unfold normSq at h
  constructor
  · intro he
    have hy : z.2*z.2 = 0 := by grind
    rw [Rat.mul_eq_zero] at hy
    exact Prod.ext (by change z.1 = -1; grind) (by change z.2 = 0; grind)
  · intro he
    simp only [he, pole]
    grind

theorem parameter (z w : G) (hz : circle z) (g : graph z w) :
    w = (0,-recover z) := by
  have h := (diskTest _ _ g).2.mp hz.1
  have hn : 1+z.1 ≠ 0 := fun e => hz.2 ((circlePole _ hz.1).mp e)
  have hr : recover z * (1+z.1) = z.2 := Rat.div_mul_cancel hn
  unfold graph at g
  exact Prod.ext h (by change w.2 = -recover z; grind)

theorem circleChart : Bijection (fun _ : Rat => True) circle project recover := by
  constructor
  · intro t _
    have hn : ((0,-t) : G) ≠ pole := by simp only [pole]; grind
    have g : graph (project t) (0,-t) := flip _ _ (solve _ hn)
    have hz : circle (project t) := ⟨(diskTest _ _ g).2.mpr rfl, regular _ _ g⟩
    have hp := parameter _ _ hz g
    simp only [Prod.mk.injEq] at hp
    exact ⟨hz, by grind⟩
  · intro z hz
    have e := parameter _ _ hz (solve _ hz.2)
    exact ⟨trivial, by unfold project; rw [← e, roundTrip _ hz.2]⟩

def neg (z : G) : G := (-z.1,-z.2)
def scattering (z : G) := neg (C z)
def impedance (s : G) := C (neg s)

theorem negNeg (z : G) : neg (neg z) = z := by
  apply Prod.ext <;> simp [neg]

theorem impedanceChart :
    Bijection halfPlane (fun s => normSq s ≤ 1 ∧ s ≠ (1,0)) scattering impedance := by
  constructor
  · intro z hz
    obtain ⟨⟨h,hn⟩,he⟩ := passive.forward z hz
    refine ⟨⟨?_,?_⟩,?_⟩
    · simp only [scattering, neg, normSq] at *
      grind
    · intro e
      apply hn
      have hh := congrArg neg e
      unfold scattering at hh
      rw [negNeg] at hh
      rw [hh]
      simp [neg,pole]
    · unfold impedance scattering
      rw [negNeg,he]
  · rintro s ⟨h,hn⟩
    have d : disk (neg s) := by
      constructor
      · simp only [normSq, neg] at *
        grind
      · intro e
        apply hn
        have hh := congrArg neg e
        rw [negNeg] at hh
        rw [hh]
        simp [neg,pole]
    obtain ⟨hp,he⟩ := passive.backward _ d
    exact ⟨hp, by unfold scattering impedance; rw [he, negNeg]⟩

/-- On the intersection of both port charts, ZY = 1. -/
theorem reciprocal (s : G) (hy : s ≠ pole) (hz : neg s ≠ pole) :
    let z := impedance s
    let y := C s
    z.1*y.1 - z.2*y.2 = 1 ∧ z.1*y.2 + z.2*y.1 = 0 := by
  have a := solve s hy
  have b : graph (neg s) (impedance s) := solve _ hz
  let y := C s
  let z := impedance s
  have e : graph s y := a
  have f : graph (neg s) z := b
  simp only [graph, neg] at e f
  have p : (z.1*y.1-z.2*y.2-1)*(1+s.1) - (z.1*y.2+z.2*y.1)*s.2 = 0 := by
    have := congrArg (z.1 * ·) e.1
    have := congrArg (z.2 * ·) e.2
    grind
  have q : (z.1*y.1-z.2*y.2-1)*s.2 + (z.1*y.2+z.2*y.1)*(1+s.1) = 0 := by
    have := congrArg (z.1 * ·) e.2
    have := congrArg (z.2 * ·) e.1
    grind
  have hd := positive s hy
  have r : (z.1*y.1-z.2*y.2-1)*denom s = 0 := by
    have := congrArg (· * (1+s.1)) p
    have := congrArg (· * s.2) q
    unfold denom
    grind
  have t : (z.1*y.2+z.2*y.1)*denom s = 0 := by
    have := congrArg (· * (1+s.1)) q
    have := congrArg (· * s.2) p
    unfold denom
    grind
  rw [Rat.mul_eq_zero] at r t
  change z.1*y.1-z.2*y.2 = 1 ∧ z.1*y.2+z.2*y.1 = 0
  grind

end Cancellation.Gaussian
