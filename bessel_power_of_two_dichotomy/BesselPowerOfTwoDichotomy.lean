import Init
def C : Nat → Nat → Int
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => C n k + C n (k+1)
theorem mark (n k : Nat) : (↑k+1 : Int)*C (n+1) (k+1) = (↑n+1)*C n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [C]
  | succ n ih =>
    cases k with
    | zero => have := ih 0; simp only [C, Int.natCast_zero] at *; grind
    | succ k =>
      have h := ih k; have g := ih (k+1)
      rw [C] at h
      rw [C, C.eq_3 n k]; clear ih; grind
theorem stripOdd (k : Nat) (x t : Int) (h : (2:Int)^k ∣ x*(2*t+1)) : (2:Int)^k ∣ x := by
  induction k generalizing x with
  | zero => exact Int.one_dvd _
  | succ k ih =>
    rw [Int.pow_succ] at *
    obtain ⟨v,hv⟩ := h
    have hx : x = 2*(2^k*v-x*t) := by grind
    obtain ⟨w,hw⟩ := ih (2^k*v-x*t) ⟨v, by grind⟩
    exact ⟨w, by grind⟩
theorem strip (b k i : Nat) (z : Int) (hi : 0 < i) (lt : i < 2^(b+1))
    (h : (2:Int)^b*2^k ∣ ↑i*z) : (2:Int)^k ∣ z := by
  by_cases he : i%2 = 1
  · apply stripOdd k z (↑(i/2))
    obtain ⟨v,hv⟩ := h
    have : (i:Int) = 2*↑(i/2)+1 := by omega
    exact ⟨2^b*v, by grind⟩
  cases b with
  | zero => omega
  | succ b =>
    have ei : (i:Int) = 2*↑(i/2) := by omega
    rw [Nat.pow_succ] at lt
    rw [Int.pow_succ, ei, Int.mul_comm ((2:Int)^b) 2, Int.mul_assoc, Int.mul_assoc 2 (↑(i/2))] at h
    exact strip b k (i/2) z (by omega) (by omega)
      (Int.dvd_of_mul_dvd_mul_left (by decide : (2:Int) ≠ 0) h)

def Exact (a x : Int) := ∃ t : Int, x = a*(2*t+1)
theorem bump {a x y : Int} (h : Exact a x) (g : 2*a ∣ y) : Exact a (y+x) := by
  obtain ⟨v,hv⟩ := h
  obtain ⟨w,hw⟩ := g
  exact ⟨v+w, by grind⟩
def oddProd : Nat → Int
  | 0 => 1
  | k+1 => (2*k+1)*oddProd k
theorem scale {a x : Int} (h : Exact a x) (k : Nat) : Exact a (oddProd k*x) := by
  induction k with
  | zero => simpa [oddProd] using h
  | succ k ih =>
    obtain ⟨u,hu⟩ := ih
    rw [oddProd, Int.mul_assoc, hu]
    exact ⟨2*k*u+k+u, by grind⟩
def A (n k : Nat) := oddProd k * C (n+k) (2*k)

def H : Nat → List Int → Int
  | 0, _ => 1
  | _+1, [] => 0
  | k+1, x::l => x*H k (x::l) + H (k+1) l
theorem diffH (x y : Int) (l : List Int) (k : Nat) :
    H (k+1) (x::l) - H (k+1) (y::l) = (x-y)*H k (x::y::l) := by
  induction k with
  | zero => simp [H]; grind
  | succ k ih =>
    rw [H, H.eq_3 (k+1) y l, H.eq_3 k x (y::l)]; grind
def D (n r : Nat) (l : List Int) : Nat → Int
  | 0 => A n r
  | j+1 => 2^(j+1)*A n (r+(j+1))*H (j+1) l + D n r l j
def Y (n : Nat) (t : Int) : Nat → Int
  | 0 => A n 0
  | j+1 => A n (j+1)*t^(j+1) + Y n t j
theorem start (n i : Nat) (x : Int) : D n 0 [x] i = Y n (2*x) i := by
  have h (j : Nat) : H j [x] = x^j := by
    induction j with
    | zero => simp [H]
    | succ j ih => rw [H, H, ih, Int.pow_succ]; grind
  induction i with
  | zero => rfl
  | succ i ih => rw [D, Y, h, ih, Int.mul_pow, Nat.zero_add]; grind
theorem diffD (n r : Nat) (x y : Int) (l : List Int) (k : Nat) :
    D n r (x::l) (k+1) - D n r (y::l) (k+1) = 2*(x-y)*D n (r+1) (x::y::l) k := by
  induction k with
  | zero => simp [D, H]; grind
  | succ k ih =>
    have e := diffH x y l (k+1)
    rw [D, D.eq_2 n r (y::l), D.eq_2 n (r+1), Int.pow_succ]; grind

def lift (a : Int) (f : Int → Int) : Nat → Int
  | 0 => 0
  | k+1 => let r := lift a f k; if a*2^(k+1) ∣ f r then r else r+2^k
theorem hensel (a : Int) (ha : a ≠ 0) (f : Int → Int) (h : a ∣ f 0)
    (g : ∀ x y, Exact (a*(x-y)) (f x-f y)) (k : Nat) (x : Int) :
    a*2^k ∣ f x ↔ (2:Int)^k ∣ x-lift a f k := by
  have root : a*2^k ∣ f (lift a f k) := by
    induction k with
    | zero => simpa [lift] using h
    | succ k ih =>
      let r := lift a f k
      obtain ⟨v,hv⟩ := ih
      obtain ⟨u,hu⟩ := g (r+2^k) r
      rw [lift]
      split
      · assumption
      next no =>
        rw [Int.pow_succ] at no ⊢
        by_cases he : v = 2*(v/2)
        · exact False.elim (no ⟨v/2, by grind⟩)
        have ev : v = 2*(v/2)+1 := by omega
        exact ⟨v/2+u+1, by grind⟩
  obtain ⟨u,hu⟩ := g x (lift a f k)
  constructor
  · intro hx
    have e := Int.dvd_sub hx root
    rw [hu, Int.mul_assoc] at e
    exact stripOdd _ _ _ (Int.dvd_of_mul_dvd_mul_left ha e)
  · rintro ⟨t,ht⟩
    obtain ⟨w,hw⟩ := root
    exact ⟨t*(2*u+1)+w, by grind⟩

structure Band where
  d : Nat
  prev : Nat
  e : Nat
  big : 1 < d
  dy : ∃ r : Nat, d = 2^r
  split : Exact (2*d*2^e) (↑prev+1)
namespace Band
variable (b : Band)
abbrev M := (2:Int)^b.e
theorem small (j s i : Nat) (hs : s < i) (hi : i < 2*b.d*2^j) :
    2*b.M ∣ 2^j*C (b.prev+1+s) i := by
  induction s generalizing i with
  | succ s ih =>
    cases i with
    | zero => omega
    | succ i =>
      rw [Nat.add_succ, C, Int.mul_add]
      exact Int.dvd_add (ih i (by omega) (by omega)) (ih _ (by omega) hi)
  | zero =>
    obtain ⟨r,hr⟩ := b.dy
    rw [hr, Nat.mul_comm 2, Nat.mul_right_comm, ← Nat.pow_add, ← Nat.pow_succ] at hi
    rw [Int.mul_comm, ← Int.pow_succ]
    apply strip (r+j) (b.e+1) i _ (by omega) hi
    obtain ⟨u,hu⟩ := b.split
    rw [hr, Int.natCast_pow] at hu
    cases i with
    | zero => omega
    | succ i =>
      rw [Int.pow_add, Int.pow_succ, Int.natCast_succ, Int.mul_left_comm (↑i+1), Nat.add_zero, mark]
      exact ⟨(2*u+1)*C b.prev i, by grind⟩
theorem row (i : Nat) (h : i < 2*b.d) : Exact 1 (C b.prev i) := by
  induction i with
  | zero => exact ⟨0, by simp [C]⟩
  | succ i ih =>
    obtain ⟨u,hu⟩ := ih (by omega)
    have g := b.small 0 0 (i+1) (by omega) (by simpa using h)
    simp only [Nat.add_zero, Int.pow_zero, Int.one_mul, C.eq_3] at g
    obtain ⟨v,hv⟩ := g
    exact ⟨b.M*v-u-1, by grind⟩
theorem pivot (s : Nat) (h : s < 2*b.d) : Exact b.M (C (b.prev+1+s) (2*b.d)) := by
  have hd := b.big
  generalize ht : 2*b.d = t at *
  cases t with
  | zero => omega
  | succ i =>
    induction s with
    | zero =>
      obtain ⟨u,hu⟩ := b.split
      obtain ⟨v,hv⟩ := b.row i (by omega)
      have eq : (i:Int)+1 = 2*b.d := by omega
      refine ⟨2*u*v+u+v, Int.eq_of_mul_eq_mul_left (a := (i:Int)+1) (by omega) ?_⟩
      rw [Nat.add_zero, mark, hu, hv, eq]; unfold M; grind
    | succ s ih =>
      rw [Nat.add_succ, C]
      apply bump (ih (by omega))
      simpa using b.small 0 s i (by omega) (by simp; omega)
theorem gap (r n : Nat) (hr : 0 < r) (hi : r < b.d) (hn : n+r = b.prev+1)
    (l : List Int) (k : Nat) : (2:Int) ∣ D n r l k := by
  induction k with
  | zero =>
    rw [D, A, hn]
    apply Int.dvd_mul_of_dvd_right
    have g := b.small 0 0 (2*r) (by omega) (by simp; omega)
    simpa using Int.dvd_trans (Int.dvd_mul_right 2 b.M) g
  | succ k ih =>
    rw [D, Int.pow_succ]
    exact Int.dvd_add (Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_left ⟨2^k, by grind⟩)) ih

variable {n s : Nat} (hn : n+b.d = b.prev+1+s) (hs : s < 2*b.d)
include hn hs
theorem lead : Exact b.M (A n b.d) := by
  unfold A; rw [hn]; exact scale (b.pivot s hs) _
theorem tail (j : Nat) : 2*b.M ∣ 2^(j+1)*A n (b.d+(j+1)) := by
  have hd := b.big
  have lt : 2*(b.d+(j+1)) < 2*b.d*2^(j+1) := by
    induction j with
    | zero => simp; omega
    | succ j ih => rw [Nat.pow_succ, ← Nat.mul_assoc]; omega
  unfold A
  rw [Int.mul_left_comm, ← Nat.add_assoc n, hn, Nat.add_assoc (b.prev+1)]
  exact Int.dvd_mul_of_dvd_right (b.small _ _ _ (by omega) lt)
theorem unit (l : List Int) (k : Nat) : Exact b.M (D n b.d l k) := by
  induction k with
  | zero => exact b.lead hn hs
  | succ k ih => exact bump ih (Int.dvd_mul_of_dvd_left (b.tail hn hs k))
def F (n : Nat) (l : List Int) (x : Int) := D n (b.d-1) (x::l) (n-b.d+1)
theorem slope (l : List Int) (x y : Int) :
    Exact (2*b.M*(x-y)) (b.F n l x - b.F n l y) := by
  unfold F
  rw [diffD, show b.d-1+1 = b.d by have := b.big; omega]
  obtain ⟨u,hu⟩ := b.unit hn hs (x::y::l) (n-b.d)
  exact ⟨u, by grind⟩
theorem jet (l : List Int) (x : Int) :
    ∃ t : Int, b.F n l x = A n (b.d-1)+2*b.M*(H 1 (x::l)+2*t) := by
  unfold F; generalize n-b.d = k
  have hd := b.big
  induction k with
  | zero =>
    obtain ⟨u,hu⟩ := b.lead hn hs
    rw [D, D, show b.d-1+(0+1) = b.d by omega]
    exact ⟨u*H 1 (x::l), by grind⟩
  | succ k ih =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨v,hv⟩ := b.tail hn hs k
    rw [D, Int.pow_succ, show b.d-1+(k+1+1) = b.d+(k+1) by omega]
    exact ⟨u+v*H (k+2) (x::l), by grind⟩
theorem law (l : List Int) (z : Int) (hz : 2*b.M ∣ A n (b.d-1)-z) (k : Nat) (x : Int) :
    2*b.M*2^k ∣ b.F n l x-z ↔ (2:Int)^k ∣ x-lift (2*b.M) (fun y => b.F n l y-z) k := by
  apply hensel _ (Int.mul_ne_zero (by decide) (Int.pow_ne_zero (by decide))) (fun y => b.F n l y-z)
  · obtain ⟨u,hu⟩ := b.jet hn hs l 0
    obtain ⟨v,hv⟩ := hz
    exact ⟨v+H 1 (0::l)+2*u, by grind⟩
  · intro x y
    rw [show ∀ a c : Int, a-z-(c-z) = a-c by intros; grind]
    exact b.slope hn hs l x y
theorem sharp (l : List Int) (z : Int) (hz : 2*b.M ∣ A n (b.d-1)-z) (k : Nat) :
    let r := lift (2*b.M) (fun y => b.F n l y-z) (k+1)
    Exact (2*b.M*2^k) (b.F n l (r+2^k)-z) := by
  intro r
  obtain ⟨u,hu⟩ := (b.law hn hs l z hz (k+1) r).mpr ⟨0, by simp [r]⟩
  obtain ⟨v,hv⟩ := b.slope hn hs l (r+2^k) r
  rw [Int.pow_succ] at hu
  exact ⟨u+v, by grind⟩
omit hs
theorem base (lo : 0 < s) (hi : s+1 < 2*b.d) : 2*b.M ∣ A n (b.d-1) := by
  have := b.big
  unfold A
  rw [show n+(b.d-1) = b.prev+1+(s-1) by omega]
  apply Int.dvd_mul_of_dvd_right
  simpa using b.small 0 (s-1) (2*(b.d-1)) (by omega) (by simp; omega)
theorem edge (h : s = 0 ∨ s+1 = 2*b.d) : Exact 1 (A n (b.d-1)) := by
  have := b.big
  apply scale
  rcases h with h|h
  · rw [show n+(b.d-1) = b.prev by omega]
    exact b.row _ (by omega)
  rw [show n+(b.d-1) = b.prev+1+2*(b.d-1) by omega]
  suffices ∀ i, i < 2*b.d → Exact 1 (C (b.prev+1+i) i) from this _ (by omega)
  intro i hi
  induction i with
  | zero => exact ⟨0, by simp [C]⟩
  | succ i ih =>
    have g : 2*b.M ∣ C (b.prev+1+i) (i+1) := by
      simpa using b.small 0 i (i+1) (by omega) (by simp; omega)
    rw [Nat.add_succ, C, Int.add_comm]
    apply bump (ih (by omega))
    obtain ⟨u,hu⟩ := g
    exact ⟨b.M*u, by grind⟩
end Band
