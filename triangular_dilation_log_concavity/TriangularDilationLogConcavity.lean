import Init

abbrev Row := Int → Int
def det (a : Row) (j : Int) := a j ^ 2 - a (j-1) * a (j+1)
def ramp (w : Row) (m i r : Int) := (m-r)*w i + r*w (i+1)
def grid (w : Row) (m j : Int) := ramp w m (j/m) (j%m)
def D (m x y z : Int) := (m*y)^2 - ((m-1)*y+x)*((m-1)*y+z)
def knot (w : Row) (m i : Int) := D m (w (i-1)) (w i) (w (i+1))

theorem affine (m x y z : Int) :
    D m x y z = y^2-x*z+(m-1)*y*(2*y-x-z) := by unfold D; grind

variable (w : Row) {m : Int} (hm : 0 < m)
include hm

theorem block (i r : Int) (h : 0 ≤ r) (k : r ≤ m) :
    grid w m (r+m*i) = ramp w m i r := by
  have aux (a b : Int) (u : 0 ≤ b) (v : b < m) :
      grid w m (b+m*a) = ramp w m a b := by
    simp [grid, Int.add_mul_ediv_left _ _ (show m ≠ 0 by omega),
      Int.add_mul_emod_self_left, Int.ediv_eq_zero_of_lt u v, Int.emod_eq_of_lt u v]
  by_cases e : r = m
  · rw [show r+m*i = 0+m*(i+1) by grind, aux _ _ (by omega) hm]
    simp [ramp, e]
  exact aux i r h (by omega)

theorem onGrid (i : Int) : det (grid w m) (m*i) = knot w m i := by
  have a := block w hm (i-1) (m-1) (by omega) (by omega)
  have b := block w hm i 0 (by omega) (by omega)
  have c := block w hm i 1 (by omega) (by omega)
  grind [det, ramp, knot, D]

theorem inside (i r : Int) (h : 0 < r) (k : r < m) :
    det (grid w m) (r+m*i) = (w (i+1)-w i)^2 := by
  have a := block w hm i (r-1) (by omega) (by omega)
  have b := block w hm i r (by omega) (by omega)
  have c := block w hm i (r+1) (by omega) (by omega)
  grind [det, ramp]

theorem criterion : (∀ j, 0 ≤ det (grid w m) j) ↔ ∀ i, 0 ≤ knot w m i := by
  constructor
  · intro h i
    rw [← onGrid w hm]
    exact h _
  intro h j
  have u := Int.emod_nonneg j (show m ≠ 0 by omega)
  have v := Int.emod_lt_of_pos j hm
  conv => rhs; arg 2; rw [← Int.emod_add_mul_ediv j m]
  by_cases e : j%m = 0
  · rw [e, Int.zero_add, onGrid w hm]
    exact h _
  rw [inside w hm _ _ (by omega) v]
  exact Int.sq_nonneg _

omit hm

def Half (n : Int) (p q a : Row) : Prop :=
  (∀ i, i < 0 → a i = 0) ∧
  (∀ i, 0 ≤ i → i ≤ n → 0 ≤ a (i-1) ∧ a (i-1) < a i) ∧
  (∀ i, 0 ≤ i → i < n → ∃ c : Int, 0 < c ∧ ∀ m, knot a m i = c*(p i-q i*m))

theorem build (p q : Row) (hp : ∀ i, 0 ≤ q i ∧ q i < p i) (n : Nat) :
    ∃ a, Half n p q a := by
  induction n with
  | zero =>
    exact ⟨fun i => if i = 0 then 1 else 0, by unfold Half; grind⟩
  | succ n ih =>
    obtain ⟨a, hz, ha, hd⟩ := ih
    obtain ⟨u,v⟩ := ha n (by omega) (by omega)
    let y := a n
    let d := y-a (n-1)
    let k := p n*y-q n*d
    have hy : 0 < y := by unfold y; omega
    have hd' : 0 < d := by unfold d y; omega
    obtain ⟨hq,hs⟩ := hp n
    have sp : 0 < p n := by omega
    have hk : 0 < k := by
      have e := Int.mul_lt_mul_of_pos_right hs hy
      have f := Int.mul_le_mul_of_nonneg_left (show d ≤ y by unfold d; omega) hq
      unfold k
      omega
    let b : Row := fun i => if i ≤ n then k*a i else k*y+p n*y*d
    refine ⟨b, ?_, ?_, ?_⟩
    · unfold b; grind
    · intro i h g
      by_cases l : i ≤ n
      · obtain ⟨f,r⟩ := ha i h l
        have := Int.mul_nonneg (Int.le_of_lt hk) f
        have := Int.mul_lt_mul_of_pos_left r hk
        unfold b; grind
      have := Int.mul_pos hk hy
      have := Int.mul_pos (Int.mul_pos sp hy) hd'
      unfold b y; grind
    · intro i h g
      by_cases bnd : i < n
      · obtain ⟨c,hc,e⟩ := hd i h bnd
        refine ⟨k*k*c, Int.mul_pos (Int.mul_pos hk hk) hc, fun m => ?_⟩
        unfold b
        have := e m
        grind [knot, D]
      rw [show i = n by omega]
      refine ⟨k*y*d*d, Int.mul_pos (Int.mul_pos (Int.mul_pos hk hy) hd') hd', fun m => ?_⟩
      unfold b k d y
      grind [knot, D]

def mirror (n : Int) (a : Row) : Row := fun i => a (min i (2*n-i))

theorem spectrum (n : Int) (p q a : Row) (h : Half n p q a) (hn : 0 ≤ n)
    (m : Int) (hm : 0 < m) :
    (∀ j, 0 ≤ det (grid (mirror n a) m) j) ↔
      ∀ i, 0 ≤ i → i < n → q i*m ≤ p i := by
  obtain ⟨hz,ha,hd⟩ := h
  let b := mirror n a
  have left (i : Int) (e : i ≤ n) : b i = a i := by unfold b mirror; grind
  have sym (i : Int) : b (2*n-i) = b i := by unfold b mirror; grind
  have test (i : Int) (hi : i < n) : 0 ≤ knot b m i ↔ (0 ≤ i → q i*m ≤ p i) := by
    rw [knot, left _ (by omega), left _ (by omega), left _ (by omega)]
    by_cases l : 0 ≤ i
    · obtain ⟨c,hc,e⟩ := hd i l hi
      change 0 ≤ knot a m i ↔ _
      rw [e, show (0:Int) = c*0 by simp, Int.mul_le_mul_left hc]
      simp [l, Int.sub_nonneg]
    simp [D, hz i (by omega), hz (i-1) (by omega), l]
  rw [criterion _ hm]
  constructor
  · exact fun g i l r => (test i r).mp (g i) l
  intro g
  have ok (i : Int) (u : i < n) := (test i u).mpr (fun l => g i l u)
  intro i
  change 0 ≤ knot b m i
  by_cases l : i < n
  · exact ok i l
  by_cases r : n < i
  · have e := ok (2*n-i) (by omega)
    have := sym (i+1)
    have := sym (i-1)
    have := sym i
    grind [knot, D]
  have z : i = n := by omega
  subst i
  obtain ⟨u,v⟩ := ha n hn (by omega)
  have f := Int.mul_pos (show 0 < a n-a (n-1) by omega)
    (show 0 < (2*m-1)*a n+a (n-1) from
      Int.add_pos_of_pos_of_nonneg (Int.mul_pos (by omega) (by omega)) u)
  have := sym (n-1)
  have := left n (by omega)
  have := left (n-1) (by omega)
  grind [knot, D]
