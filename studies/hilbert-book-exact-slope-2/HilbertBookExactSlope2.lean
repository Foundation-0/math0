import Init
set_option maxHeartbeats 2000000

private theorem mulR {a b c : Int} (h : a ≤ b) (k : 0 ≤ c) : a*c ≤ b*c :=
  Int.mul_le_mul_of_nonneg_right h k

def sm : Nat → (Int → Int) → Int
  | 0, _ => 0
  | n+1, f => sm n f + f n

def b (i x S T U : Int) := x + (2*i^2-2)*S - 4*i*T + 2*U
def pair (D t i x S T U : Int) :=
  (D*x-t)^2 + (D*x+b i x S T U-t)^2

theorem step (D t i x S T U B : Int) (hi : 0 ≤ i) (hj : i ≤ B) (hb : 1 ≤ B) :
    (8*D^2+8*D-48)*x^2 - 16*D*x*t + 7*t^2 +
    8*D*x*((2*i^2-2)*S-4*i*T+2*U) - 768*B^4*(S^2+T^2+U^2)
    ≤ 4*pair D t i x S T U := by
  have h := Int.mul_le_mul hj hj hi (by omega)
  have g := Int.mul_le_mul hb hb (by decide) (by omega)
  have m : i ≤ B^2 := by
    have := Int.mul_le_mul_of_nonneg_left hb (show 0 ≤ B by omega)
    grind
  have aux (a y : Int) (ha : -4*B^2 ≤ a) (ha' : a ≤ 4*B^2) :
      (a*y)^2 ≤ 16*B^4*y^2 := by
    have := mulR
      (Int.mul_nonneg (show 0 ≤ 4*B^2-a by omega) (show 0 ≤ 4*B^2+a by omega))
      (Int.sq_nonneg y)
    grind
  have hi2 := Int.sq_nonneg i
  have h1 := aux (2*i^2-2) S (by grind) (by grind)
  have h2 := aux (-4*i) T (by grind) (by grind)
  have h3 := aux 2 U (by grind) (by grind)
  have four (a c d e : Int) : (a+c+d+e)^2 ≤ 4*(a^2+c^2+d^2+e^2) := by
    have := Int.sq_nonneg (a-c)
    have := Int.sq_nonneg (d-e)
    have := Int.sq_nonneg (a+c-d-e)
    grind
  have h4 := four x ((2*i^2-2)*S) (-4*i*T) (2*U)
  have h5 := Int.sq_nonneg (4*b i x S T U-t)
  unfold pair
  unfold b at *
  grind

theorem bulk (n : Nat) (x : Int → Int) (D t S T U B : Int)
    (hn : (n : Int) ≤ B) (hb : 1 ≤ B) :
    (8*D^2+8*D-48)*sm n (fun i => x i ^ 2) - 16*D*sm n x*t + 7*n*t^2 +
    8*D*((2*sm n (fun i => i^2*x i)-2*sm n x)*S -
      4*sm n (fun i => i*x i)*T+2*sm n x*U) -
    768*n*B^4*(S^2+T^2+U^2) ≤ 4*sm n (fun i => pair D t i (x i) S T U) := by
  induction n with
  | zero => simp [sm]
  | succ n ih =>
    have := ih (by omega)
    have := step D t n (x n) S T U B (by omega) (by omega) hb
    simp only [sm, Int.natCast_succ]
    grind

def tail3 (C d t S T U : Int) :=
  (C*S+d*T-t)^2 + (C*S+d*U-t)^2 + (C*S-d*(T+U)-t)^2

theorem finish (r R B C d D Q S T U t E : Int)
    (hd : 6 < D) (hc : 4*d^2 ≤ C^2)
    (he : 32*D+768*r*B^4 ≤ 4*d^2) (hD : D = R*C)
    (hr : (12+8*R)^2 ≤ 11*(7*r+4))
    (h : (8*D^2+8*D-48)*Q - 16*D*S*t + 7*r*t^2 +
      8*D*((2*U-2*S)*S-4*T*T+2*S*U) -
      768*r*B^4*(S^2+T^2+U^2) ≤ 4*E) :
    (2*D^2+2*D-12)*Q+2*t^2 ≤ E + tail3 C d t S T U := by
  subst D
  have j := mulR hc (Int.sq_nonneg S)
  have k := mulR he
    (show 0 ≤ S^2+T^2+U^2 by
      have := Int.sq_nonneg S
      have := Int.sq_nonneg T
      have := Int.sq_nonneg U
      omega)
  have l := mulR hr (Int.sq_nonneg t)
  have m := Int.sq_nonneg (11*C*S-(12+8*R)*t)
  have p := Int.mul_nonneg (show 0 ≤ R*C by omega) (Int.sq_nonneg (S+U))
  have q := Int.mul_nonneg (show 0 ≤ R*C by omega) (Int.sq_nonneg U)
  have w := Int.sq_nonneg (d*(T+U))
  unfold tail3
  grind

theorem sqUp {x y : Int} (h : 0 ≤ x) (k : x ≤ y) : x^2 ≤ y^2 := by
  have := Int.mul_le_mul k k h (by omega)
  grind

theorem strike (n : Nat) (hn : 1369 ≤ n) :
    let r : Int := n
    let R : Int := n.sqrt + 2
    let d := 32*R^2*r^2
    let C := R*r^2*d
    let D := R*C
    6 < D ∧ 0 < d ∧ 2*r^2*d ≤ C ∧
    r*(C+r^2*d)^2 ≤ D^2 ∧ (D-1)^2+r*(2*r^2)^2 ≤ D^2 ∧
    ∀ (x : Int → Int) (t : Int),
      let Q := sm n (fun i => x i ^ 2)
      let S := sm n x
      let T := sm n (fun i => i*x i)
      let U := sm n (fun i => i^2*x i)
      (2*D^2+2*D-12)*Q+2*t^2 ≤
        sm n (fun i => pair D t i (x i) S T U) + tail3 C d t S T U := by
  intro r R d C D
  have lo := Int.ofNat_le.mpr (Nat.sqrt_le n)
  have hi := Int.ofNat_lt.mpr (Nat.lt_succ_sqrt n)
  simp only [Int.natCast_mul, Int.natCast_succ] at lo hi
  have hR : 39 ≤ R := by
    by_cases h : (n.sqrt:Int) ≤ 36
    · have := sqUp (show 0 ≤ (n.sqrt:Int)+1 by omega) (show (n.sqrt:Int)+1 ≤ 37 by omega)
      grind
    omega
  have hr : 1 ≤ r := by omega
  have low : (R-2)^2 ≤ r := by unfold r R; grind
  have hi' : r ≤ (R-1)^2 := by unfold r R; grind
  have a : 1 ≤ r^2 := by have := sqUp (by decide) hr; grind
  have b : 1 ≤ r^4 := by have := sqUp (by decide) a; grind
  have c : r ≤ R^2 := by grind
  have e := mulR c (show 0 ≤ r^4 by omega)
  have f := Int.mul_le_mul hr b (by decide) (by omega)
  have g := Int.mul_le_mul c a (by decide) (by omega)
  have i := mulR (sqUp (by omega) c) (show 0 ≤ r^4 by omega)
  have o := mulR hr (show 0 ≤ r by omega)
  have p := mulR (show r ≤ r^2 by grind) (show 0 ≤ r^4 by omega)
  have j : 0 < d := by unfold d; grind
  have k := mulR (show 2 ≤ R by omega)
    (Int.mul_nonneg (show 0 ≤ r^2 by omega) (show 0 ≤ d by omega))
  have l := mulR a (show 0 ≤ d by omega)
  have m : 2*d ≤ C := by unfold C; grind
  have u := sqUp (show 0 ≤ 2*d by omega) m
  have v := Int.mul_nonneg (show 0 ≤ R by omega) (show 0 ≤ 13*R-500 by omega)
  have w := mulR hi' (Int.sq_nonneg (C+r^2*d))
  have z := sqUp (Int.mul_nonneg (show 0 ≤ R-1 by omega)
    (show 0 ≤ C+r^2*d by grind))
    (show (R-1)*(C+r^2*d) ≤ D by unfold D C; grind)
  have ii : r*r^4 ≤ R^4*r^4 := by grind
  have de : D = 32*(R^4*r^4) := by unfold D C d; grind
  have dd : d^2 = 32*D := by unfold D C d; grind
  have bd : 32*(r*r^4) ≤ D := by omega
  have hd : 6 < D := by omega
  refine ⟨hd, j, by unfold C; grind, by grind, by grind, ?_⟩
  intro x t Q S T U
  exact finish r R r C d D Q S T U t _ hd (by grind) (by grind) rfl
    (by grind) (bulk n x D t S T U r (by omega) hr)
