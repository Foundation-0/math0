import BookEnergy

namespace SmallBook
set_option maxHeartbeats 1500000

theorem binary_form (a b c s t : Int) (ha : 0 < a) (h : b^2 ≤ a*c) :
    0 ≤ a*s^2 - 2*b*s*t + c*t^2 := by
  apply Int.le_of_mul_le_mul_left _ ha
  have := scale h (Int.sq_nonneg t)
  have := Int.sq_nonneg (a*s-b*t)
  grind

/-- Row constraints, coercivity on the orthogonal complement of the
diagonal, and the remaining two-variable determinant test. -/
def bounds (e r m n D C d L : Int) : Prop :=
  0 < D ∧ 4*r^5 ≤ 2*D ∧ 0 ≤ d ∧ d*r ≤ C ∧ r*(C+d*r)^2 ≤ D^2 ∧
  0 < L ∧ 4*D ≤ d^2 ∧ 1 ≤ L*D - 4*L^2*r^6 ∧
  0 < L*surplus r m D C ∧
  (L*(2*D+m*C))^2 ≤ (L*surplus r m D C)*(L*(n-e)-r-1)

instance (e r m n D C d L : Int) : Decidable (bounds e r m n D C d L) := by
  unfold bounds
  infer_instance

theorem build (e : Int) (r h z n : Nat) (D C d L : Int)
    (hn : n = r+(r+(1+(1+(h+z)))))
    (cert : bounds e r ((h:Int)+2) n D C d L) :
    0 < D ∧ Rows n r D (matrix r h D C d) ∧ Uniform e n r D (matrix r h D C d) := by
  obtain ⟨hd,hs,hp,hc,hb,hl,hc',hq,ha,hdet⟩ := cert
  refine ⟨hd, hn.symm ▸ matrix_rows r h z D C d hd hs hp hc hb, L, hl, ?_⟩
  intro x t
  have b := binary_form _ _ _ (total r x) t ha hdet
  have q := scale hq (norm_nn r x)
  have p := energy_bound r h z D C d L t x hd hl hc'
  have eq : (n:Int) = 2*(r:Int)+((h:Int)+2)+z := by omega
  rw [eq] at b
  rw [hn]
  grind

def root (r : Nat) : Int := (Nat.sqrt (1000000*r) : Int) + 2
def radius (r : Nat) := root r * 10000000000000*(r:Int)^6
def center (r : Nat) := 10000000000000000*(r:Int)^6
def slope (r : Nat) := 10000000000*(r:Int)^4

def success (e : Int) (r h z n : Nat) :=
  n = r+(r+(1+(1+(h+z)))) ∧
  bounds e r ((h:Int)+2) n (radius r) (center r) (slope r) 1000000

instance (e : Int) (r h z n : Nat) : Decidable (success e r h z n) := by
  unfold success
  infer_instance

theorem construct {e : Int} {r h z n : Nat} (p : success e r h z n) :
    0 < radius r ∧ Rows n r (radius r) (matrix r h (radius r) (center r) (slope r)) ∧
    Uniform e n r (radius r) (matrix r h (radius r) (center r) (slope r)) :=
  build e r h z n _ _ _ _ p.1 p.2

end SmallBook
