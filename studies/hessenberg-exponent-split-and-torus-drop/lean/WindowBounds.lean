import Init

namespace WindowBounds

def total : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | k+1, f => total k f + f k

theorem sumPair {k p : Nat} {f g : Nat → Nat}
    (h : ∀ y, y < k → f y + g y ≤ p) :
    total k f + total k g ≤ k*p := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    have prev := ih (fun i hi => h i (by omega))
    have head := h k (by omega)
    rw [total, total, Nat.succ_mul]
    omega

theorem sliceStep {q m b c : Nat}
    (hc : c < q) (hs : q*b ≤ (m*q+1)*c) : b ≤ m*c := by
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm m q, Nat.mul_assoc] at hs
  apply Classical.byContradiction
  intro h
  have h' := Nat.mul_le_mul_left q (show m*c+1 ≤ b by omega)
  rw [Nat.mul_succ] at h'
  omega

def exitAt (S : Nat → Nat) (q y : Nat) : Nat := S y - S (y+q)

theorem windowLoss {n q p m : Nat} (hn : n = m*q+1) (hq : m*p=q)
    (S F : Nat → Nat)
    (cap : ∀ y, y ≤ n → F y ≤ p)
    (slide : ∀ y, y < n → F (y+1) + S y = F y + S (y+q))
    (mass : total n (fun y => F (y+1)) = q*q) :
    total n (exitAt S q) ≤ p := by
  have h := sumPair (k := n) (p := p) (f := exitAt S q) (g := fun y => F (y+1))
    (by
      intro y hy
      have h₁ := cap y (by omega)
      have h₂ := cap (y+1) (by omega)
      have h₃ := slide y hy
      unfold exitAt
      omega)
  have budget : n*p = q*q+p := by
    rw [hn, Nat.add_mul, Nat.one_mul, Nat.mul_comm m q, Nat.mul_assoc, hq]
  omega

def Near (n q : Nat) (a : Int) : Prop :=
  ∃ z : Int, (a - (n : Int)*z).natAbs ≤ q

theorem ratioStep {n q p m : Nat} {a : Int} (hn : n = m*q+1) (hq : m*p=q)
    (h : Near n p ((q : Int)*a)) : Near n q a := by
  obtain ⟨z,hz⟩ := h
  refine ⟨a - (m : Int)*z, ?_⟩
  have eq : a - (n : Int)*(a - (m : Int)*z) =
      -((m : Int)*((q : Int)*a - (n : Int)*z)) := by
    rw [Int.mul_sub, Int.mul_sub, Int.mul_left_comm (n : Int) (m : Int) z,
        ← Int.mul_assoc (m : Int) (q : Int) a, ← Int.natCast_mul, hn,
        Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
    omega
  rw [eq, Int.natAbs_neg, Int.natAbs_mul]
  exact Nat.le_trans (Nat.mul_le_mul_left m hz) (Nat.le_of_eq hq)

theorem pairBound {n q p m r : Nat} {a z : Int}
    (hn : n = m*q+1) (hq : m*p=q) (hp : p < q) (hd : 2*q < n)
    (hr : r < n) (div : (q : Int)*a = (n : Int)*z + (r : Int))
    (S F : Nat → Nat)
    (cap : ∀ y, y ≤ n → F y ≤ p)
    (slide : ∀ y, y < n → F (y+1) + S y = F y + S (y+q))
    (mass : total n (fun y => F (y+1)) = q*q)
    (overlap : total n (exitAt S q) + (q-r) + (q-(n-r)) = q) :
    Near n q a := by
  have h := windowLoss hn hq S F cap slide mass
  apply ratioStep hn hq
  by_cases small : r ≤ p
  · exact ⟨z, by omega⟩
  · refine ⟨z+1, ?_⟩
    rw [Int.mul_add, Int.mul_one]
    omega

theorem coeffStep {m q n : Nat} (hm : 2 ≤ m) (hn : n = m*q+1)
    {x y prev c : Int} (hx : x.natAbs < q) (hy : y.natAbs < q)
    (hp : prev.natAbs ≤ 1)
    (he : (m : Int)*x + y = (m : Int)*prev + (n : Int)*c) :
    c.natAbs ≤ 1 := by
  have hx' := Nat.mul_le_mul_left m (show x.natAbs + 1 ≤ q by omega)
  rw [Nat.mul_succ] at hx'
  have hp' := Nat.mul_le_mul_left m hp
  rw [Nat.mul_one] at hp'
  have h₁ := Int.natAbs_add_le ((m : Int)*x) y
  have h₂ := Int.natAbs_add_le ((m : Int)*x+y) (-((m : Int)*prev))
  rw [show (m : Int)*x + y + -((m : Int)*prev) = (n : Int)*c by omega,
      Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_mul] at h₂
  rw [Int.natAbs_mul] at h₁
  change ((m : Int)*x + y).natAbs ≤ m*x.natAbs + y.natAbs at h₁
  change n*c.natAbs ≤ ((m : Int)*x + y).natAbs + m*prev.natAbs at h₂
  have hq' := Nat.mul_le_mul_right q hm
  apply Classical.byContradiction
  intro h
  have h₃ := Nat.mul_le_mul_left n (show 2 ≤ c.natAbs by omega)
  omega

def shiftedNum (a b : Int) : Int :=
  (a-b)*(b*b-2*((a-b)*(a-b)))

theorem cubicBox {a b : Int} (hb : 0 < b) (ha : 0 ≤ a) (hab : a ≤ 2*b) :
    (shiftedNum a b).natAbs ≤ b.natAbs ^ 3 := by
  have hz : (a-b).natAbs ≤ b.natAbs := by omega
  have hz2 := Nat.mul_le_mul hz hz
  have h₁ := Int.natAbs_mul_self (a := a-b)
  have h₂ := Int.natAbs_mul_self (a := b)
  have he : (b*b-2*((a-b)*(a-b))).natAbs ≤ b.natAbs*b.natAbs := by omega
  rw [shiftedNum, Int.natAbs_mul, Nat.pow_succ, Nat.pow_succ, Nat.pow_one,
      Nat.mul_comm (_ * _)]
  exact Nat.mul_le_mul hz he

end WindowBounds

namespace WindowBounds

abbrev Vec := Nat → Int
abbrev Mat := Nat → Vec

def sumZ : Nat → Vec → Int
  | 0, _ => 0
  | k+1, f => sumZ k f + f k

def dot (d : Nat) (x y : Vec) : Int := sumZ d (fun i => x i * y i)
def rowMul (d : Nat) (c : Vec) (A : Mat) : Vec :=
  fun j => sumZ d (fun i => c i * A i j)
def span (d : Nat) (A : Mat) (x : Vec) : Prop :=
  ∃ c : Vec, ∀ j, j < d → rowMul d c A j = x j
def axial (i : Nat) (b : Int) : Vec := fun j => if j = i then b else 0
def small (d q : Nat) (x : Vec) : Prop := ∀ i, i < d → (x i).natAbs < q
def nz (d : Nat) (x : Vec) : Prop := ∃ i, i < d ∧ x i ≠ 0

def skip (i j : Nat) : Nat := if j < i then j else j+1
def cut (A : Mat) (i j : Nat) : Mat := fun u v => A (skip i u) (skip j v)
def det : Nat → Mat → Int
  | 0, _ => 1
  | k+1, A => sumZ (k+1) (fun i =>
      (-1 : Int)^(i+k) * A i k * det k (cut A i k))

def M (R m : Nat) : Mat := fun i j =>
  if j = i+1 then 1 else if j ≤ i then
    (-1 : Int)^(i-j) * (m : Int)^(R-(i-j)) else 0
def g (R m : Nat) : Vec := fun j =>
  if j = 0 then 1 else
    (-1 : Int)^j * (m : Int)^(R+1-j) * ((m : Int)^(R+1)+1)^(j-1)

def relation (b h k q : Nat) (A : Mat) : Prop :=
  ∃ x : Vec, nz k x ∧ small k q x ∧
    ∀ i, i < h → (b : Int) ∣ dot k (A i) x
def forces (b h k q : Nat) : Prop := ∀ A : Mat, relation b h k q A
def exactD (b h q k : Nat) : Prop :=
  forces b h k q ∧ ¬ forces b h (k-1) q

def packed (d n q B : Nat) (P : Mat) : Prop :=
  ∀ u v, u < B → v < B → u ≠ v →
    ∃ i, i < d ∧ ¬ Near n (q-1) (P u i - P v i)
def modSmall (d n q : Nat) (v : Vec) : Prop :=
  ∀ i, i < d → Near n (q-1) (v i)
def cyclicDrop (d n q : Nat) : Prop :=
  ∀ c : Vec, ∃ t : Nat, 0 < t ∧ t < n ∧
    modSmall d n q (fun i => (t : Int) * c i)

def latticeGoals (R m : Nat) : Prop :=
  let d := R+1
  let q := m^R
  let n := m^(R+1)+1
  let N := n^R
  let A := M R m
  (∀ k, 1 ≤ k → k ≤ d → det k A = ((m : Int)^(d-k) * (n : Int)^(k-1))) ∧
  det R (cut A R 0) = 1 ∧
  (∀ c, small d q (rowMul d c A) → ¬ nz d c) ∧
  (small d (q+1) (A 0) ∧ A 0 0 = (q : Int)) ∧
  (∀ x, span d A x ↔ (N : Int) ∣ dot d x (g R m)) ∧
  (∀ i, i < d → ∀ b, span d A (axial i b) ↔
    ((n : Int)^(if i = 0 then R else d-i)) ∣ b) ∧
  (∀ b, (∀ i, i < d → span d A (axial i b)) ↔ (N : Int) ∣ b) ∧
  exactD N 1 q (R+2)

def torusGoals (R m : Nat) : Prop :=
  let d := R+1
  let q := m^R
  let n := m^(R+1)+1
  (∀ k B P, k ≤ R → packed k n q B P → B ≤ m^k) ∧
  (∀ B P, packed d n q B P → B ≤ n) ∧
  (R = 1 → forces n R d (q+1) ∧ ¬ forces n R d q) ∧
  (2 ≤ R → cyclicDrop d n q ∧ exactD n R q d)

end WindowBounds

namespace WindowBounds

theorem totalCongr {n : Nat} {f g : Nat → Nat}
    (h : ∀ i, i < n → f i = g i) : total n f = total n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, total, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem totalAdd (n : Nat) (f g : Nat → Nat) :
    total n (fun i => f i + g i) = total n f + total n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih]; omega

theorem totalConst (n c : Nat) : total n (fun _ => c) = n*c := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, Nat.succ_mul]

theorem totalSwap (n k : Nat) (f : Nat → Nat → Nat) :
    total n (fun i => total k (f i)) = total k (fun j => total n (fun i => f i j)) := by
  induction n with
  | zero => simp [total, totalConst]
  | succ n ih => simp only [total, ih, totalAdd]

theorem totalPick (n u c : Nat) :
    total n (fun i => if i = u then c else 0) = if u < n then c else 0 := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih]; split <;> split <;> split <;> omega

theorem totalReindex (n : Nat) (f inv : Nat → Nat)
    (bound : ∀ x, f x < n) (bound' : ∀ x, inv x < n)
    (left : ∀ x, x < n → inv (f x) = x) (right : ∀ x, x < n → f (inv x) = x)
    (g : Nat → Nat) :
    total n (fun i => g (f i)) = total n g := by
  let t := fun i j => if j = f i then g (f i) else 0
  calc
    _ = total n (fun i => total n (t i)) := by
      apply totalCongr
      intro i _
      simp only [t, totalPick, ite_eq_left (bound i)]
    _ = total n (fun j => total n (fun i => t i j)) := totalSwap n n t
    _ = total n g := by
      apply totalCongr
      intro j hj
      have e : total n (fun i => t i j) = total n (fun i => if i = inv j then g j else 0) := by
        apply totalCongr
        intro i hi
        dsimp [t]
        by_cases he : j = f i
        · rw [ite_eq_left he, he, left i hi, ite_eq_left rfl]
        · have hn : i ≠ inv j := by
            intro hh
            rw [hh, right j hj] at he
            exact he rfl
          rw [ite_eq_right he, ite_eq_right hn]
      rw [e, totalPick, ite_eq_left (bound' j)]

def mult (n a x : Nat) := a*x%n

theorem totalMult {n a b : Nat} (hn : 0 < n) (hab : a*b%n = 1) (g : Nat → Nat) :
    total n (fun i => g (mult n a i)) = total n g := by
  have inv (u v : Nat) (h : u*v%n = 1) (x : Nat) (hx : x < n) :
      mult n u (mult n v x) = x := by
    unfold mult
    rw [Nat.mul_mod_mod, ← Nat.mul_assoc, ← Nat.mod_mul_mod, h,
        Nat.one_mul, Nat.mod_eq_of_lt hx]
  exact totalReindex n (mult n a) (mult n b) (fun _ => Nat.mod_lt _ hn)
    (fun _ => Nat.mod_lt _ hn) (inv b a (by rw [Nat.mul_comm, hab])) (inv a b hab) g

def bit (t x : Nat) := if x < t then 1 else 0

theorem totalBit (n t : Nat) : total n (bit t) = min n t := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih]; unfold bit; split <;> omega

def win (q : Nat) (S : Nat → Nat) (y : Nat) := total q (fun i => S (y+i))

theorem winSlide (S : Nat → Nat) (q y : Nat) :
    win q S (y+1) + S y = win q S y + S (y+q) := by
  induction q with
  | zero => simp [win, total]
  | succ q ih =>
    simp only [win, total] at *
    rw [show y+1+q = y+(q+1) by omega]
    omega

theorem totalPeriod {n : Nat} (S : Nat → Nat) (per : ∀ y, S (y+n) = S y) (y : Nat) :
    total n (fun i => S (y+i)) = total n S := by
  change win n S y = _
  induction y with
  | zero => simp [win]
  | succ y ih =>
    have h := winSlide S n y
    rw [per, ih] at h
    omega

theorem winMass {n q : Nat} (S : Nat → Nat) (per : ∀ y, S (y+n) = S y)
    (h : total n S = q) : total n (fun y => win q S (y+1)) = q*q := by
  unfold win
  rw [totalSwap n q (fun i j => S (i+1+j))]
  calc
    _ = total q (fun _ => q) := by
      apply totalCongr
      intro j _
      rw [← h] -- specialize the periodic sum after commuting indices
      simp only [Nat.add_assoc, Nat.add_comm _ (1+j)]
      simpa only [Nat.add_assoc] using totalPeriod S per (1+j)
    _ = q*q := totalConst q q

end WindowBounds

namespace WindowBounds

def hits (n q a x : Nat) := bit q (mult n a x)

theorem shiftedBit {q n x r : Nat} (hd : 2*q < n) (hx : x < n) (hr : r < n) :
    bit q x - bit q ((x+r)%n) + bit (q-r) x = bit (min q (n-r)) x := by
  by_cases h : x+r < n
  · rw [Nat.mod_eq_of_lt h]
    unfold bit
    split <;> split <;> split <;> split <;> omega
  · rw [Nat.mod_eq_sub_mod (by omega : x+r ≥ n),
        Nat.mod_eq_of_lt (by omega : x+r-n < n)]
    unfold bit
    split <;> split <;> split <;> split <;> omega

theorem exactOverlap {n q a b : Nat} (hd : 2*q < n) (hab : a*b%n = 1) :
    let r := mult n a q
    total n (exitAt (hits n q a) q) + (q-r) + (q-(n-r)) = q := by
  intro r
  have hn : 0 < n := by omega
  have hr : r < n := Nat.mod_lt _ hn
  have t (k : Nat) : total n (fun i => bit k (mult n a i)) = min n k := by
    rw [totalMult hn hab, totalBit]
  have eq : total n (exitAt (hits n q a) q) + total n (fun i => bit (q-r) (mult n a i)) =
      total n (fun i => bit (min q (n-r)) (mult n a i)) := by
    rw [← totalAdd]
    apply totalCongr
    intro i _
    have step : mult n a (i+q) = (mult n a i + r)%n := by
      unfold r mult
      rw [Nat.mul_add, Nat.add_mod (a*i) (a*q)]
    unfold exitAt hits
    rw [step]
    exact shiftedBit hd (Nat.mod_lt _ hn) hr
  rw [t, t] at eq
  omega

theorem normalizedRatio {n q p m a b : Nat}
    (hn : n = m*q+1) (hq : m*p=q) (hp : p < q) (hd : 2*q < n)
    (hab : a*b%n = 1)
    (cap : ∀ y, y < n → win q (hits n q a) y ≤ p) : Near n q (a : Int) := by
  have pos : 0 < n := by omega
  have per : ∀ y, hits n q a (y+n) = hits n q a y := by
    intro y
    unfold hits mult
    rw [Nat.mul_add, Nat.mul_comm a n, Nat.add_mul_mod_self_left]
  have card : total n (hits n q a) = q := by
    unfold hits
    rw [totalMult pos hab, totalBit]
    omega
  have cap' : ∀ y, y ≤ n → win q (hits n q a) y ≤ p := by
    intro y hy
    by_cases hy' : y < n
    · exact cap y hy'
    · rw [show y = n by omega]
      have e : win q (hits n q a) n = win q (hits n q a) 0 := by
        unfold win
        apply totalCongr
        intro i _
        rw [Nat.zero_add, Nat.add_comm, per]
      rw [e]
      exact cap 0 pos
  have div : (q : Int)*(a : Int) =
      (n : Int)*(↑(a*q/n) : Int) + (mult n a q : Int) := by
    unfold mult
    rw [← Int.natCast_mul, ← Int.natCast_mul, ← Int.natCast_add,
        Nat.add_comm (n * _), Nat.mod_add_div, Nat.mul_comm]
  exact pairBound hn hq hp hd (Nat.mod_lt _ pos) div (hits n q a) (win q (hits n q a))
    cap' (fun y _ => winSlide _ _ y) (winMass _ per card) (exactOverlap hd hab)

end WindowBounds
