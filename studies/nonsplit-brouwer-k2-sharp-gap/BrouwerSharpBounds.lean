/-
  Algebraic core of the sharp non-split gap at k = 2. Zero imports, no Classical.choice.

  Formalized here: the exact inequality forcing gap_2 > 2 - sqrt 2 on every two-hub graph
  (a pendants at one hub, t >= 2 common neighbours; t = 2 is Q_{a,0} = C4 + a pendants),
  the k-to-(k+1) cone identity with its endpoint shift, the limiting P3 eigenpair, and the
  integer thresholds of the d2-large lemma.
  NOT formalized: the spectral theorem, Ky Fan, HMT's S_2 <= m+3, and the finite C++ search.
-/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace BrouwerSharp
open Lean.Grind
/-- Monotonicity of multiplication by nonnegative elements; true in the reals. Taken as an explicit
    hypothesis because core Lean derives it from the strict version only via Classical.choice. -/
class MulMono (K : Type) [CommRing K] [LE K] : Prop where
  mono : ∀ {a b c : K}, a ≤ b → 0 ≤ c → a * c ≤ b * c
section Ordered
variable {K : Type} [CommRing K] [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K] [MulMono K]

theorem mono_left {a b c : K} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  rw [CommSemiring.mul_comm c a, CommSemiring.mul_comm c b]; exact MulMono.mono h hc

/-- kappa plays sqrt 2 - 1 (kappa > 0, kappa^2 + 2 kappa = 1), u = 1 - y^2, s = 1 - y.
    For y >= kappa the two-hub polynomial u(a+y) - t y (a+t+2y) is strictly negative. -/
theorem two_hub_neg (kappa y u a t : K) (hk : 0 < kappa)
    (h1 : kappa * kappa + (1+1) * kappa = 1) (hu : u + y * y = 1)
    (hy : kappa ≤ y) (ha : 0 ≤ a) (ht : (1+1 : K) ≤ t) :
    u * (a + y) < (t * y) * (a + y + (t + y)) := by
  have y0 : 0 < y := Std.lt_of_lt_of_le hk hy
  have y0' : 0 ≤ y := Std.le_of_lt y0
  have one0 : (0:K) < 1 := OrderedRing.zero_lt_one
  have two0 : (0:K) < 1+1 := by
    have h := OrderedAdd.add_lt_add one0 one0
    rwa [Semiring.add_zero] at h
  have t0 : 0 < t := Std.lt_of_lt_of_le two0 ht
  have sq : kappa * kappa ≤ y * y :=
    Std.IsPreorder.le_trans _ _ _ (mono_left hy (Std.le_of_lt hk))
      (MulMono.mono hy y0')
  have lin : (1+1) * kappa ≤ (1+1) * y := mono_left hy (Std.le_of_lt two0)
  have hle : u + y * y ≤ (1+1) * y + y * y := by
    rw [hu, Semiring.add_comm ((1+1) * y)]
    have h := OrderedAdd.add_le_add sq lin
    rwa [h1] at h
  have hu2 : u ≤ (1+1) * y := (OrderedAdd.add_le_left_iff (y*y)).mpr hle
  have ay : 0 ≤ a + y := by
    have h := OrderedAdd.add_le_add ha y0'
    rwa [Semiring.add_zero] at h
  have ty : 0 < t + y := by
    have h := OrderedAdd.add_lt_add t0 y0
    rwa [Semiring.add_zero] at h
  have big : a + y < a + y + (t + y) := by
    have h := (OrderedAdd.add_lt_right_iff (a + y)).mp ty
    rwa [Semiring.add_zero] at h
  have big0 : 0 ≤ a + y + (t + y) := Std.IsPreorder.le_trans _ _ _ ay (Std.le_of_lt big)
  have s1 : u * (a + y) ≤ ((1+1) * y) * (a + y) := MulMono.mono hu2 ay
  have s2 : ((1+1) * y) * (a + y) < ((1+1) * y) * (a + y + (t + y)) :=
    OrderedRing.mul_lt_mul_of_pos_left big (OrderedRing.mul_pos two0 y0)
  have s3 : ((1+1) * y) * (a + y + (t + y)) ≤ (t * y) * (a + y + (t + y)) :=
    MulMono.mono (MulMono.mono ht y0') big0
  exact Std.lt_of_le_of_lt s1 (Std.lt_of_lt_of_le s2 s3)

/-- Every root y of the two-hub polynomial satisfies y < sqrt 2 - 1. Since gap_2 = 1 - y at the
    root y = 1 - r_3, this is gap_2 > 2 - sqrt 2 for all a >= 0, t >= 2. -/
theorem two_hub_root_lt (kappa y u a t : K) (hk : 0 < kappa)
    (h1 : kappa * kappa + (1+1) * kappa = 1) (hu : u + y * y = 1)
    (ha : 0 ≤ a) (ht : (1+1 : K) ≤ t)
    (root : u * (a + y) = (t * y) * (a + y + (t + y))) : y < kappa := by
  have no : ¬ kappa ≤ y := fun h => by
    have hn := two_hub_neg kappa y u a t hk h1 hu h ha ht
    rw [root] at hn
    exact Std.lt_irrefl hn
  exact Std.lt_iff_le_and_not_ge.mpr ⟨(Std.le_total (a := kappa) (b := y)).resolve_left no, no⟩

/-- Q_{p,0}: the case t = 2, for every p >= 0. -/
theorem Q_root_lt (kappa y u p : K) (hk : 0 < kappa)
    (h1 : kappa * kappa + (1+1) * kappa = 1) (hu : u + y * y = 1) (hp : 0 ≤ p)
    (root : u * (p + y) = ((1+1) * y) * (p + y + ((1+1) + y))) : y < kappa :=
  two_hub_root_lt kappa y u p (1+1) hk h1 hu hp (Std.IsPreorder.le_refl _) root
end Ordered

section Cone
variable {K : Type} [CommRing K]
def nc : Nat → K
  | 0 => 0
  | n+1 => nc n + 1
def tri : Nat → K
  | 0 => 0
  | n+1 => tri n + nc (n+1)
def S (f : Nat → K) : Nat → K
  | 0 => 0
  | n+1 => S f n + f n
/-- g is the Brouwer gap at level k of a graph with m edges and spectrum f 0, f 1, ... -/
def HasGap (m : K) (f : Nat → K) (k : Nat) (g : K) : Prop := m + tri k = S f k + g
/-- Spectrum of K_1 join H, h = |V(H)|: h+1, then f i + 1 for i < h-1, then 0. -/
def cone (h : Nat) (f : Nat → K) : Nat → K
  | 0 => nc h + 1
  | i+1 => if i + 1 < h then f i + 1 else 0

theorem lcomm (a b c : K) : a + (b + c) = b + (a + c) := by
  rw [← Semiring.add_assoc, Semiring.add_comm a b, Semiring.add_assoc]

theorem S_cone (h : Nat) (f : Nat → K) : ∀ k, k + 1 ≤ h → S (cone h f) (k+1) = nc h + 1 + S f k + nc k
  | 0, _ => by
    show (0:K) + (nc h + 1) = nc h + 1 + 0 + 0
    rw [Semiring.add_zero, Semiring.add_zero, Semiring.add_comm, Semiring.add_zero]
  | k+1, hk => by
    have ih := S_cone h f k (Nat.le_of_succ_le hk)
    have e : cone h f (k+1) = f k + 1 := ite_eq_left hk
    show S (cone h f) (k+1) + cone h f (k+1) = nc h + 1 + (S f k + f k) + (nc k + 1)
    rw [ih, e]; simp only [Semiring.add_assoc, Semiring.add_comm, lcomm]

/-- gap_{k+1}(K_1 join H) = gap_k(H) for k+1 <= h. -/
theorem cone_gap (h k : Nat) (f : Nat → K) (m g : K) (hk : k + 1 ≤ h) (H : HasGap m f k g) :
    HasGap (m + nc h) (cone h f) (k+1) g := by
  show m + nc h + (tri k + (nc k + 1)) = S (cone h f) (k+1) + g
  rw [S_cone h f k hk]
  have e : m + nc h + (tri k + (nc k + 1)) = (m + tri k) + (nc h + (nc k + 1)) := by simp only [Semiring.add_assoc, Semiring.add_comm, lcomm]
  rw [e, show m + tri k = S f k + g from H]; simp only [Semiring.add_assoc, Semiring.add_comm, lcomm]

/-- Endpoint shift: gap_{h+1}(K_1 join H) = gap_h(H) + 1, h = n+1, using lambda_h(H) = 0. -/
theorem cone_gap_endpoint (n : Nat) (f : Nat → K) (m g : K) (hz : f n = 0)
    (H : HasGap m f (n+1) g) : HasGap (m + nc (n+1)) (cone (n+1) f) (n+2) (g + 1) := by
  have e0 : cone (n+1) f (n+1) = 0 := ite_eq_right (Nat.lt_irrefl _)
  show m + nc (n+1) + (tri (n+1) + (nc n + 1 + 1)) = S (cone (n+1) f) (n+1) + cone (n+1) f (n+1) + (g+1)
  rw [e0, Semiring.add_zero, S_cone (n+1) f n (Nat.le_refl _)]
  have H' : m + tri (n+1) = S f n + g := by
    have : m + tri (n+1) = S f n + f n + g := H
    rwa [hz, Semiring.add_zero] at this
  have e : m + nc (n+1) + (tri (n+1) + (nc n + 1 + 1)) = (m + tri (n+1)) + (nc (n+1) + (nc n + 1 + 1)) := by simp only [Semiring.add_assoc, Semiring.add_comm, lcomm]
  rw [e, H']; simp only [Semiring.add_assoc, Semiring.add_comm, lcomm]

/-- L(P3) + diag(1,0,1) = [[2,-1,0],[-1,2,-1],[0,-1,2]] has eigenvector (1,-s,1), value 2+s, s^2 = 2.
    The middle row, sign-cleared, is 1 + 2s + 1 = (2+s)s. -/
theorem P3_middle_row (s : K) (hs : s * s = 1 + 1) : 1 + (s + s) + 1 = ((1+1) + s) * s := by
  rw [Semiring.right_distrib, Semiring.right_distrib, Semiring.one_mul, hs]; simp only [Semiring.add_assoc, Semiring.add_comm, lcomm]
end Cone

/-- (12 - d)^2 > 4 (1 + sqrt 2) d for 1 <= d <= 5, squared into integers. -/
theorem d2_threshold : ∀ d : Fin 6, 1 ≤ d.val →
    4 * d.val < (12 - d.val)^2 ∧ 2 * (4 * d.val)^2 < ((12 - d.val)^2 - 4 * d.val)^2 := by decide
end BrouwerSharp
/-- info: 'BrouwerSharp.two_hub_neg' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BrouwerSharp.two_hub_neg
/-- info: 'BrouwerSharp.two_hub_root_lt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BrouwerSharp.two_hub_root_lt
/-- info: 'BrouwerSharp.Q_root_lt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BrouwerSharp.Q_root_lt
/-- info: 'BrouwerSharp.S_cone' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BrouwerSharp.S_cone
/-- info: 'BrouwerSharp.cone_gap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BrouwerSharp.cone_gap
/-- info: 'BrouwerSharp.cone_gap_endpoint' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BrouwerSharp.cone_gap_endpoint
/-- info: 'BrouwerSharp.P3_middle_row' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BrouwerSharp.P3_middle_row
/-- info: 'BrouwerSharp.d2_threshold' does not depend on any axioms -/
#guard_msgs in
#print axioms BrouwerSharp.d2_threshold
