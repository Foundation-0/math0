prelude
import Circle

namespace Bands
open Lean.Grind Std Circle

structure Mat (K : Type) where
  a : K
  b : K
  c : K
  d : K

variable {K : Type} [CommRing K]

def det (m : Mat K) := m.a*m.d - m.b*m.c
def tr (m : Mat K) := m.a + m.d
def mul (m n : Mat K) : Mat K :=
  ⟨m.a*n.a + m.b*n.c, m.a*n.b + m.b*n.d, m.c*n.a + m.d*n.c, m.c*n.b + m.d*n.d⟩
def shear (s : K) : Mat K := ⟨1,0,s,1⟩

/-- A Jacobi site of potential V uses t = E - V. -/
def site (t : K) : Mat K := ⟨t,-1,1,0⟩

def word : List K → Mat K
  | [] => ⟨1,0,0,1⟩
  | t::ts => mul (site t) (word ts)

theorem det_mul (m n : Mat K) : det (mul m n) = det m * det n := by
  unfold det mul
  dsimp
  grind

theorem det_word (ts : List K) : det (word ts) = 1 := by
  induction ts with
  | nil => simp only [word, det]; grind
  | cons t ts ih =>
    rw [word, det_mul, ih]
    simp only [det, site]
    grind

/-- Transport only the first arc into the new angular frame. -/
def loop (m n : Mat K) (s : K) :=
  mul (mul (mul (shear (-s)) m) (shear s)) n

theorem det_loop {m n : Mat K} (hm : det m = 1) (hn : det n = 1) (s : K) :
    det (loop m n s) = 1 := by
  simp only [loop, det_mul, hm, hn]
  simp only [det, shear]
  grind

theorem characteristic {m : Mat K} (hm : det m = 1) (z : K) :
    (z-m.a)*(z-m.d)-m.b*m.c = z^2-tr m*z+1 := by
  unfold det at hm
  unfold tr
  grind

def slope (m n : Mat K) := m.b*(n.a-n.d) + (m.d-m.a)*n.b

theorem trace_law (m n : Mat K) (s : K) :
    tr (loop m n s) = tr (mul m n) + slope m n*s - m.b*n.b*s^2 := by
  simp only [tr, loop, shear, mul, slope]
  grind

/-- One change of frame applied to the whole word leaves every root fixed. -/
theorem common_frame (m : Mat K) (s : K) :
    tr (mul (mul (shear (-s)) m) (shear s)) = tr m := by
  simp only [tr, mul, shear]
  grind

structure Form (K : Type) where
  a : K
  b : K
  c : K

def eval (f : Form K) (u v : K) := f.a*u^2 + f.b*u*v + f.c*v^2

/-- Homogenise the two gaps 2 + e T, where e = ±1 and s = k v/(u+v). -/
def gap (m n : Mat K) (k e : K) : Form K :=
  let a := 2+e*tr (mul m n)
  let l := e*slope m n*k
  ⟨a,2*a+l,a+l-e*m.b*n.b*k^2⟩

theorem gap_law (m n : Mat K) (k e u v s : K) (h : s*(u+v) = k*v) :
    eval (gap m n k e) u v = (2+e*tr (loop m n s))*(u+v)^2 := by
  rw [trace_law]
  simp only [eval, gap]
  grind

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

def Test (f : Form K) : Prop :=
  0 ≤ f.a ∧ 0 ≤ f.c ∧ (0 ≤ f.b ∨ f.b^2 ≤ 4*f.a*f.c)

def Copositive (f : Form K) : Prop := ∀ u v, 0 ≤ u → 0 ≤ v → 0 ≤ eval f u v

theorem copositive_iff (f : Form K) : Copositive f ↔ Test f := by
  constructor
  · intro h
    have ha : 0 ≤ f.a := by
      have := h 1 0 (by grind) (by grind)
      unfold eval at this
      grind
    have hc : 0 ≤ f.c := by
      have := h 0 1 (by grind) (by grind)
      unfold eval at this
      grind
    refine ⟨ha,hc,?_⟩
    by_cases hb : 0 ≤ f.b
    · exact .inl hb
    right
    have hw := h (2*f.c-f.b) (2*f.a-f.b) (by grind) (by grind)
    have id : eval f (2*f.c-f.b) (2*f.a-f.b) =
        (f.a+f.c-f.b)*(4*f.a*f.c-f.b^2) := by unfold eval; grind
    rw [id] at hw
    have := (OrderedRing.mul_nonneg_iff.mp hw)
    grind
  · rintro ⟨ha,hc,hb⟩ u v hu hv
    have h₁ := OrderedRing.mul_nonneg ha (OrderedRing.sq_nonneg (a:=u))
    have h₂ := OrderedRing.mul_nonneg hc (OrderedRing.sq_nonneg (a:=v))
    rcases hb with hb|hb
    · have := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hb hu) hv
      unfold eval
      grind
    by_cases he : f.a = 0
    · have he' : f.b = 0 := by
        by_cases h : f.b = 0
        · exact h
        have := OrderedRing.sq_pos h
        rw [he] at hb
        grind
      unfold eval
      rw [he, he']
      grind
    have id : (4*f.a)*eval f u v =
        (2*f.a*u+f.b*v)^2 + (4*f.a*f.c-f.b^2)*v^2 := by unfold eval; grind
    have := OrderedRing.sq_nonneg (a:=2*f.a*u+f.b*v)
    have := OrderedRing.mul_nonneg (show 0 ≤ 4*f.a*f.c-f.b^2 by grind)
      (OrderedRing.sq_nonneg (a:=v))
    have h : 0 ≤ (4*f.a)*eval f u v := by rw [id]; grind
    have := OrderedRing.mul_nonneg_iff.mp h
    grind

def Safe (m n : Mat K) (k : K) : Prop := Test (gap m n k 1) ∧ Test (gap m n k (-1))

theorem local_test (m n : Mat K) (k u v s : K) (h : s*(u+v) = k*v) (hne : u+v ≠ 0) :
    PSD (tr (loop m n s)) ↔ 0 ≤ eval (gap m n k 1) u v ∧ 0 ≤ eval (gap m n k (-1)) u v := by
  rw [psd_iff, gap_law _ _ _ _ _ _ _ h, gap_law _ _ _ _ _ _ _ h]
  have := OrderedRing.sq_pos hne
  rw [OrderedRing.mul_nonneg_iff, OrderedRing.mul_nonneg_iff]
  grind

theorem all_shears (m n : Mat K) (k : K)
    (ratio : ∀ u v : K, u+v ≠ 0 → ∃ s : K, s*(u+v) = k*v) :
    (∀ u v s : K, 0 ≤ u → 0 ≤ v → u+v ≠ 0 → s*(u+v) = k*v → PSD (tr (loop m n s))) ↔
      Safe m n k := by
  unfold Safe
  rw [← copositive_iff, ← copositive_iff]
  constructor
  · intro h
    have both : ∀ u v : K, 0 ≤ u → 0 ≤ v →
        0 ≤ eval (gap m n k 1) u v ∧ 0 ≤ eval (gap m n k (-1)) u v := by
      intro u v hu hv
      by_cases he : u+v = 0
      · have hz : u = 0 := by grind
        have hz' : v = 0 := by grind
        rw [hz,hz']
        unfold eval
        grind
      obtain ⟨s,hs⟩ := ratio u v he
      exact (local_test m n k u v s hs he).mp (h u v s hu hv he hs)
    exact ⟨fun u v hu hv => (both u v hu hv).1,fun u v hu hv => (both u v hu hv).2⟩
  · rintro ⟨hp,hm⟩ u v s hu hv hn hs
    exact (local_test _ _ _ _ _ _ hs hn).mpr ⟨hp u v hu hv,hm u v hu hv⟩

theorem rational_test (m n : Mat Rat) (k : Rat) :
    (∀ u v s : Rat, 0 ≤ u → 0 ≤ v → u+v ≠ 0 → s*(u+v) = k*v → PSD (tr (loop m n s))) ↔
      Safe m n k :=
  all_shears m n k fun u v h => ⟨k*v/(u+v), Rat.div_mul_cancel h⟩


/-- The missing endpoint is forced by finite ratios. A negative last
coefficient supplies a finite witness even over a non-Archimedean ring. -/
theorem open_edge (f : Form K)
    (h : ∀ u v, 0 < u → 0 ≤ v → 0 ≤ eval f u v) : Copositive f := by
  have ha : 0 ≤ f.a := by
    have := h 1 0 (by grind) (by grind)
    unfold eval at this
    grind
  have hc : 0 ≤ f.c := by
    by_cases hc : 0 ≤ f.c
    · exact hc
    have witness : ∃ v, f.a < v ∧ -f.c < v-f.b := by
      by_cases hb : 0 ≤ f.b
      · exact ⟨f.a+f.b-f.c+1,by grind⟩
      exact ⟨f.a-f.c+1,by grind⟩
    obtain ⟨v,hv,hb⟩ := witness
    have hp := OrderedRing.mul_nonneg ha (show 0 ≤ v-f.b+f.c by grind)
    have hq := OrderedRing.mul_pos (show 0 < v-f.a by grind) (show 0 < v-f.b by grind)
    have he : (v-f.a)*(v-f.b)+f.a*(v-f.b+f.c) = v^2-f.b*v+f.a*f.c := by grind
    have hw := h (-f.c) v (by grind) (by grind)
    have id : eval f (-f.c) v = f.c*(v^2-f.b*v+f.a*f.c) := by unfold eval; grind
    rw [id, OrderedRing.mul_nonneg_iff] at hw
    grind
  intro u v hu hv
  by_cases he : u = 0
  · have := OrderedRing.mul_nonneg hc (OrderedRing.sq_nonneg (a:=v))
    rw [he]
    unfold eval
    grind
  exact h u v (by grind) hv

section
variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]

def shift (k R a : F) := k*a^2/(R^2+a^2)

theorem shift_eq (k R a : F) (hR : R ≠ 0) :
    shift k R a * (R^2+a^2) = k*a^2 := by
  have := OrderedRing.sq_pos hR
  have := OrderedRing.sq_nonneg (a:=a)
  exact Field.div_mul_cancel (by grind)

theorem finite_ratio (rad : HasRadicals F) {R u v : F} (hR : R ≠ 0)
    (hu : 0 < u) (hv : 0 ≤ v) (k : F) :
    ∃ a, shift k R a * (u+v) = k*v := by
  have hd : R^2*v/u*u = R^2*v := Field.div_mul_cancel (by grind)
  have hn : 0 ≤ R^2*v/u := by
    have h := OrderedRing.mul_nonneg (OrderedRing.sq_nonneg (a:=R)) hv
    rw [← hd, OrderedRing.mul_nonneg_iff] at h
    grind
  obtain ⟨a,ha⟩ := rad _ hn
  rw [← ha] at hd
  refine ⟨a,?_⟩
  have hs := shift_eq k R a hR
  have hz : (shift k R a*(u+v)-k*v)*(R^2+a^2) = 0 := by grind
  have := zero_product hz
  have := OrderedRing.sq_pos hR
  have := OrderedRing.sq_nonneg (a:=a)
  grind

/-- Sharp test at one fixed radius, quantifying only over actual pitches.
The two arcs may be arbitrary Jacobi words. -/
theorem every_pitch (rad : HasRadicals F) (m n : Mat F) (k R : F) (hR : R ≠ 0) :
    (∀ a x y, Root (tr (loop m n (shift k R a))) x y → UnitRoot x y) ↔ Safe m n k := by
  constructor
  · intro h
    have both : ∀ u v : F, 0 < u → 0 ≤ v →
        0 ≤ eval (gap m n k 1) u v ∧ 0 ≤ eval (gap m n k (-1)) u v := by
      intro u v hu hv
      obtain ⟨a,hs⟩ := finite_ratio rad hR hu hv k
      exact (local_test m n k u v _ hs (by grind)).mp ((all_roots rad _).mp (h a))
    exact ⟨(copositive_iff _).mp (open_edge _ fun u v hu hv => (both u v hu hv).1),
      (copositive_iff _).mp (open_edge _ fun u v hu hv => (both u v hu hv).2)⟩
  · rintro ⟨hp,hm⟩ a
    apply (all_roots rad _).mpr
    have hr := OrderedRing.sq_pos hR
    have hu := OrderedRing.sq_nonneg (a:=R)
    have hv := OrderedRing.sq_nonneg (a:=a)
    exact (local_test _ _ _ _ _ _ (shift_eq k R a hR) (by grind)).mpr
      ⟨(copositive_iff _).mpr hp _ _ hu hv, (copositive_iff _).mpr hm _ _ hu hv⟩

end
end Bands

#print axioms Bands.det_mul
#print axioms Bands.det_word
#print axioms Bands.det_loop
#print axioms Bands.characteristic
#print axioms Bands.trace_law
#print axioms Bands.common_frame
#print axioms Bands.gap_law
#print axioms Bands.copositive_iff
#print axioms Bands.local_test
#print axioms Bands.all_shears
#print axioms Bands.rational_test
#print axioms Bands.open_edge
#print axioms Bands.shift_eq
#print axioms Bands.finite_ratio
#print axioms Bands.every_pitch
