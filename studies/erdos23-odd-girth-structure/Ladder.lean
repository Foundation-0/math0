/-
A weighted cut theorem for every Möbius ladder M_(4k), k ≥ 2.

The theorem takes nonnegative integral column weights. Extend the 2k columns
by swapping the rails after one turn. A straight seam costs the two parallel
products. Moving the top endpoint of the seam to the opposite side trades one
product for a rung and a rail on the other side. We allow both directions and
both rails. The last theorem, `ladder_cut`, constructs a Boolean colouring
with the required weighted cost. Lifting that colouring to a graph admitting
a homomorphism into the ladder lies outside this file.
-/

namespace OddGirth.Ladder

structure Column where
  x : Nat
  y : Nat

def swap (a : Column) : Column := ⟨a.y, a.x⟩
def mass (a : Column) := a.x + a.y
def seam (a b : Column) := a.x*b.x + a.y*b.y
def flip (a b c : Column) := b.y*(a.y+b.x) + b.x*c.x

def Cheap (t : Nat) (a b c : Column) : Prop :=
  seam a b ≤ t*t ∨ flip a b c ≤ t*t ∨ flip c b a ≤ t*t ∨
  flip (swap a) (swap b) (swap c) ≤ t*t ∨ flip (swap c) (swap b) (swap a) ≤ t*t

def total (f : Nat → Column) (i : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => mass (f i) + total f (i+1) n

private theorem amgm (x y : Nat) : 4*x*y ≤ (x+y)*(x+y) := by
  rcases Nat.le_total x y with h | h
  · have a : 4*x*y + (y-x)*(y-x) = (x+y)*(x+y) := by
      generalize ht : y-x = t
      have e : y = x+t := by omega
      rw [e]
      grind only
    omega
  · have a : 4*x*y + (x-y)*(x-y) = (x+y)*(x+y) := by
      generalize ht : x-y = t
      have e : x = y+t := by omega
      rw [e]
      grind only
    omega

private theorem largeSum {t x y : Nat} (h : t*t < x*y) : 2*t < x+y := by
  apply Nat.mul_self_lt_mul_self_iff.mp
  calc
    _ = 4*(t*t) := by grind only
    _ < 4*(x*y) := by omega
    _ = 4*x*y := by rw [Nat.mul_assoc]
    _ ≤ _ := amgm x y

private theorem bound {t : Nat} {a b : Column} (h : t*t < seam a b) :
    2*t < mass a + mass b := by
  apply largeSum
  apply Nat.lt_of_lt_of_le h
  unfold mass seam
  simp only [Nat.add_mul, Nat.mul_add]
  omega

private theorem change {t : Nat} {a b : Column}
    (h : t*t < seam a b) (ha : a.y ≤ a.x) (hb : b.x ≤ b.y) :
    8*t < 3*(mass a + mass b) := by
  have half : 2*seam a b ≤ mass a * mass b := by
    have step : a.x*b.x + a.y*b.y ≤ a.x*b.y + a.y*b.x := by
      have h1 : a.x = a.y + (a.x-a.y) := by omega
      have h2 : b.y = b.x + (b.y-b.x) := by omega
      generalize hz : a.x - a.y = z at h1
      generalize hw : b.y - b.x = w at h2
      rw [h1, h2]
      simp only [Nat.add_mul, Nat.mul_add]
      omega
    unfold mass seam
    simp only [Nat.add_mul, Nat.mul_add]
    omega
  apply Nat.mul_self_lt_mul_self_iff.mp
  have p := amgm (mass a) (mass b)
  rw [Nat.mul_assoc] at p
  have eq1 : 8*t*(8*t) = 64*(t*t) := by grind only
  have eq2 : 3*(mass a + mass b)*(3*(mass a + mass b)) =
      9*((mass a + mass b)*(mass a + mass b)) := by grind only
  rw [eq1, eq2]
  omega

private theorem leftMax {t : Nat} {a b : Column}
    (h : t*t < seam a b) (ha : a.y ≤ a.x) : 2*t < a.x + mass b := by
  apply largeSum
  apply Nat.lt_of_lt_of_le h
  unfold mass seam
  rw [Nat.mul_add]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ha) _

private theorem rightMax {t : Nat} {a b : Column}
    (h : t*t < seam a b) (hb : b.y ≤ b.x) : 2*t < b.x + mass a := by
  apply leftMax _ hb
  unfold seam at *
  rwa [Nat.mul_comm b.x, Nat.mul_comm b.y]

/-- Write a=(x,y), b=(u,v), c=(r,s), with x and v on the heavier rails
and x ≥ v. Two overlapping windows give y+u ≤ t and v+r ≤ t. -/
private theorem localFlip {t : Nat} {p a b c s : Column}
    (ha : a.y ≤ a.x) (hb : b.x ≤ b.y) (hc : c.x ≤ c.y) (hx : b.y ≤ a.x)
    (hpa : t*t < seam p a) (hab : t*t < seam a b)
    (hbc : t*t < seam b c) (hcs : t*t < seam c s)
    (w : mass p + mass a + mass b + mass c ≤ 5*t)
    (v : mass a + mass b + mass c + mass s ≤ 5*t) :
    flip a b c ≤ t*t := by
  have h1 := rightMax hpa ha
  have h2 : 2*t < b.y + mass c := by
    apply largeSum
    apply Nat.lt_of_lt_of_le hbc
    unfold mass seam
    rw [Nat.mul_add]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hb) _
  have h3 : 2*t < a.x + (b.x + a.y) := by
    apply largeSum
    apply Nat.lt_of_lt_of_le hab
    unfold seam
    rw [Nat.mul_add, Nat.mul_comm a.x a.y]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hx) _
  have h4 : 2*t < c.y + mass s := by
    apply largeSum
    apply Nat.lt_of_lt_of_le hcs
    unfold mass seam
    rw [Nat.mul_add]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hc) _
  unfold mass at *
  have hy : a.y + b.x ≤ t := by omega
  have hz : b.y + c.x ≤ t := by omega
  apply Nat.le_trans _ (Nat.mul_le_mul hz hy)
  unfold flip
  rw [Nat.add_mul, Nat.mul_comm b.x c.x]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)) _

private theorem totalSnoc (f : Nat → Column) (i n : Nat) :
    total f i (n+1) = total f i n + mass (f (i+n)) := by
  induction n generalizing i with
  | zero => simp [total]
  | succ n ih =>
    rw [total, ih, total, show i+1+n = i+(n+1) by omega, Nat.add_assoc (mass (f i))]

private theorem totalWindow {f : Nat → Column} {m : Nat}
    (twist : ∀ i, f (i+m) = swap (f i)) (i : Nat) :
    total f i m = total f 0 m := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have step := totalSnoc f i m
    rw [total, twist, show mass (swap (f i)) = mass (f i) by
      simp [mass, swap, Nat.add_comm]] at step
    omega

private theorem totalSwap (f : Nat → Column) (i m : Nat) :
    total (fun j => swap (f j)) i m = total f i m := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
    simp only [total, ih]
    simp [swap, mass, Nat.add_comm]

private theorem pairLower {f : Nat → Column} {t : Nat}
    (bad : ∀ j, t*t < seam (f j) (f (j+1))) (i n : Nat) :
    n*2*t ≤ total f i (n*2) := by
  induction n generalizing i with
  | zero => simp [total]
  | succ n ih =>
    rw [Nat.succ_mul, Nat.add_mul, total, total]
    have lower := ih (i+1+1)
    have step := bound (bad i)
    omega

private theorem fourUpper {f : Nat → Column} {t n : Nat}
    (bad : ∀ j, t*t < seam (f j) (f (j+1)))
    (twist : ∀ j, f (j+(n*2+4)) = swap (f j))
    (weight : total f 0 (n*2+4) = (n*2+5)*t) (i : Nat) :
    mass (f i) + mass (f (i+1)) + mass (f (i+2)) + mass (f (i+3)) ≤ 5*t := by
  have lower := pairLower bad (i+4) n
  have window := (totalWindow twist i).trans weight
  rw [total, total, total, total, Nat.add_mul (n*2) 5 t] at window
  simp only [Nat.add_assoc, Nat.reduceAdd] at window
  omega

/-- Sum of the two endpoint masses over n successive seams. -/
private def chain (f : Nat → Column) (i : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => mass (f i) + mass (f (i+1)) + chain f (i+1) n

private theorem chainTotal (f : Nat → Column) (i n : Nat) :
    chain f i n + mass (f i) = 2*total f i n + mass (f (i+n)) := by
  induction n generalizing i with
  | zero => simp [chain, total]
  | succ n ih =>
    have step := ih (i+1)
    rw [show i+1+n = i+(n+1) by omega] at step
    rw [chain, total]
    omega

private theorem chainLower {f : Nat → Column} {t : Nat}
    (bad : ∀ j, t*t < seam (f j) (f (j+1))) (i n : Nat) :
    2*(n*t) ≤ chain f i n := by
  induction n generalizing i with
  | zero => simp [chain]
  | succ n ih =>
    rw [Nat.succ_mul n t, chain]
    have tail := ih (i+1)
    have step := bound (bad i)
    omega

private theorem chainChange {f : Nat → Column} {t : Nat}
    (bad : ∀ j, t*t < seam (f j) (f (j+1))) (i n : Nat)
    (start : (f i).y ≤ (f i).x)
    (finish : (f (i+(n+1))).x ≤ (f (i+(n+1))).y) :
    6*((n+1)*t) + 2*t < 3*chain f i (n+1) := by
  induction n generalizing i with
  | zero =>
    have step := change (bad i) start finish
    simp only [chain, Nat.add_zero]
    omega
  | succ n ih =>
    rw [Nat.succ_mul (n+1), chain]
    rcases Nat.le_total (f (i+1)).x (f (i+1)).y with h | h
    · have step := change (bad i) start h
      have tail := chainLower bad (i+1) (n+1)
      omega
    · rw [show i+(n+1+1) = (i+1)+(n+1) by omega] at finish
      have tail := ih (i+1) h finish
      have step := bound (bad i)
      omega

/-- Two adjacent changes would force a third on the remaining arc. -/
private theorem noReturn {f : Nat → Column} {t n : Nat}
    (bad : ∀ j, t*t < seam (f j) (f (j+1)))
    (twist : ∀ j, f (j+(n+3)) = swap (f j))
    (weight : total f 0 (n+3) = (n+4)*t) (i : Nat)
    (ha : (f i).y ≤ (f i).x)
    (hb : (f (i+1)).x ≤ (f (i+1)).y) :
    (f (i+2)).x < (f (i+2)).y := by
  apply Nat.lt_of_not_le
  intro h
  have flipBad : t*t < seam (swap (f (i+1))) (swap (f (i+2))) := by
    unfold seam swap
    rw [Nat.add_comm]
    exact bad (i+1)
  have first := change (bad i) ha hb
  have second := change flipBad hb h
  simp only [mass, swap] at second
  have last := chainChange bad (i+2) n h (by
    rw [show i+2+(n+1) = i+(n+3) by omega, twist]
    exact ha)
  have result := chainTotal f i (n+3)
  rw [chain, chain, totalWindow twist, weight, twist] at result
  rw [Nat.add_mul] at last
  rw [Nat.add_mul] at result
  unfold mass at first result
  simp only [Nat.add_assoc, Nat.reduceAdd] at first second result
  simp only [swap] at result
  omega

private theorem locate (f : Nat → Column) (i n : Nat)
    (start : (f i).y ≤ (f i).x)
    (finish : (f (i+(n+1))).x ≤ (f (i+(n+1))).y) :
    ∃ j, i ≤ j ∧ (f j).y ≤ (f j).x ∧ (f (j+1)).x ≤ (f (j+1)).y := by
  induction n generalizing i with
  | zero => exact ⟨i, Nat.le_refl i, start, finish⟩
  | succ n ih =>
    rcases Nat.le_total (f (i+1)).x (f (i+1)).y with h | h
    · exact ⟨i, Nat.le_refl i, start, h⟩
    rw [show i+(n+1+1) = i+1+(n+1) by omega] at finish
    obtain ⟨j, hj, ha, hb⟩ := ih (i+1) h finish
    exact ⟨j, by omega, ha, hb⟩

private theorem seamSwap (a b : Column) : seam (swap a) (swap b) = seam a b := by
  unfold seam swap
  rw [Nat.add_comm]

private theorem cheapSwap {t : Nat} {a b c : Column} :
    Cheap t (swap a) (swap b) (swap c) → Cheap t a b c := by
  unfold Cheap
  rw [seamSwap]
  intro h
  rcases h with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))

private theorem reverseSwap (a b : Column) : seam (swap b) (swap a) = seam a b := by
  rw [seamSwap]
  unfold seam
  rw [Nat.mul_comm b.x, Nat.mul_comm b.y]

private theorem swappedMass (a : Column) : mass (swap a) = mass a := by
  exact Nat.add_comm _ _

/-- Start two columns in so that two predecessors are available. Locate a
change of heavier rail and choose the direction of the local argument. -/
private theorem oriented {f : Nat → Column} {t n : Nat}
    (twist : ∀ j, f (j+(n*2+4)) = swap (f j))
    (weight : total f 0 (n*2+4) = (n*2+5)*t)
    (start : (f 2).y ≤ (f 2).x)
    (high : ∀ i, ¬ Cheap t (f i) (f (i+1)) (f (i+2))) : False := by
  have bad : ∀ j, t*t < seam (f j) (f (j+1)) :=
    fun j => Nat.lt_of_not_le (fun h => high j (Or.inl h))
  obtain ⟨j, hj, he, hf⟩ := locate f 2 (n*2+3) start (by rw [twist]; exact start)
  obtain ⟨i, hi⟩ : ∃ i, j = i+2 := ⟨j-2, by omega⟩
  subst j
  have hr : (f (i+4)).x ≤ (f (i+4)).y :=
    Nat.le_of_lt (noReturn (n := n*2+1) bad twist weight (i+2) he hf)
  have hl : (f (i+1)).y ≤ (f (i+1)).x := by
    apply Nat.le_of_not_lt
    intro h
    have step := noReturn (f := fun i => swap (f i)) (n := n*2+1) (t := t)
      (fun u => by rw [seamSwap]; exact bad u)
      (fun u => by rw [twist]) (by rw [totalSwap]; exact weight) (i+1) (Nat.le_of_lt h) he
    exact Nat.not_lt_of_ge hf step
  have w := fourUpper bad twist weight
  rcases Nat.le_total (f (i+3)).y (f (i+2)).x with h | h
  · have price := localFlip he hf hr h (bad (i+1)) (bad (i+2)) (bad (i+3)) (bad (i+4))
      (w (i+1)) (w (i+2))
    exact high (i+2) (Or.inr (Or.inl price))
  · have price := localFlip (t := t)
      (p := swap (f (i+4))) (a := swap (f (i+3))) (b := swap (f (i+2)))
      (c := swap (f (i+1))) (s := swap (f i)) hf he hl h
      (by rw [reverseSwap]; exact bad (i+3))
      (by rw [reverseSwap]; exact bad (i+2))
      (by rw [reverseSwap]; exact bad (i+1))
      (by rw [reverseSwap]; exact bad i)
      (by
        simp only [swappedMass]
        have r := w (i+1)
        simp only [Nat.add_assoc, Nat.reduceAdd] at r
        omega)
      (by
        simp only [swappedMass]
        have r := w i
        omega)
    exact high (i+1) (Or.inr (Or.inr (Or.inr (Or.inr price))))

private theorem reduceIndex {f : Nat → Column} {t m : Nat} (hm : 0 < m)
    (twist : ∀ i, f (i+m) = swap (f i)) (i : Nat)
    (cheap : Cheap t (f i) (f (i+1)) (f (i+2))) :
    ∃ j, j < m ∧ Cheap t (f j) (f (j+1)) (f (j+2)) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rcases Nat.lt_or_ge i m with h | h
    · exact ⟨i, h, cheap⟩
    obtain ⟨j, e⟩ : ∃ j, i = j+m := ⟨i-m, by omega⟩
    subst i
    apply ih j (by omega)
    rw [show j+m+1 = j+1+m by omega, show j+m+2 = j+2+m by omega,
      twist, twist, twist] at cheap
    exact cheapSwap cheap

/-- In scaled columns of total mass (2k+1)t, at least one of the indicated
seam or one-endpoint-flip prices is at most t². -/
theorem ladder {k t : Nat} (hk : 2 ≤ k) (f : Nat → Column)
    (twist : ∀ i, f (i+2*k) = swap (f i))
    (weight : total f 0 (2*k) = (2*k+1)*t) :
    ∃ i, i < 2*k ∧ Cheap t (f i) (f (i+1)) (f (i+2)) := by
  apply Classical.byContradiction
  intro none
  have high : ∀ i, ¬ Cheap t (f i) (f (i+1)) (f (i+2)) :=
    fun i h => none (reduceIndex (by omega) twist i h)
  obtain ⟨n, eq⟩ : ∃ n, 2*k = n*2+4 := ⟨k-2, by omega⟩
  rw [eq] at twist weight
  rcases Nat.le_total (f 2).y (f 2).x with start | start
  · exact oriented twist weight start high
  · exact oriented (f := fun i => swap (f i)) (n := n) (t := t)
      (fun i => by rw [twist]) (by rw [totalSwap]; exact weight) start
      (fun i h => high i (cheapSwap h))

def scale (s : Nat) (a : Column) : Column := ⟨s*a.x, s*a.y⟩

private theorem totalScale (s : Nat) (f : Nat → Column) (i n : Nat) :
    total (fun j => scale s (f j)) i n = s * total f i n := by
  induction n generalizing i with
  | zero => simp [total]
  | succ n ih =>
    simp only [total, ih]
    simp only [mass, scale, Nat.mul_add]

private theorem seamScale (s : Nat) (a b : Column) :
    seam (scale s a) (scale s b) = s*s*seam a b := by
  unfold seam scale
  grind only

private theorem flipScale (s : Nat) (a b c : Column) :
    flip (scale s a) (scale s b) (scale s c) = s*s*flip a b c := by
  unfold flip scale
  grind only

private theorem swapScale (s : Nat) (a : Column) :
    swap (scale s a) = scale s (swap a) := rfl

/-- Both directions and both rails are listed for symmetry. Reversing the
columns has the same cost as interchanging the rails. -/
def prices (a b c : Column) : List Nat :=
  [seam a b, flip a b c, flip c b a,
    flip (swap a) (swap b) (swap c), flip (swap c) (swap b) (swap a)]

/-- For the original integer masses, there is a listed price d satisfying
(2k+1)² d ≤ N², where N is their total. -/
theorem ladder_unscaled {k : Nat} (hk : 2 ≤ k) (f : Nat → Column)
    (twist : ∀ i, f (i+2*k) = swap (f i)) :
    ∃ i, i < 2*k ∧ ∃ d, d ∈ prices (f i) (f (i+1)) (f (i+2)) ∧
      (2*k+1)^2 * d ≤ (total f 0 (2*k))^2 := by
  let s := 2*k+1
  have res := ladder (t := total f 0 (2*k)) hk (fun j => scale s (f j))
    (fun j => by rw [twist]; rfl) (totalScale s f 0 (2*k))
  obtain ⟨i, hi, price⟩ := res
  refine ⟨i, hi, ?_⟩
  simp only [Cheap, swapScale, seamScale, flipScale] at price
  simp only [prices, List.mem_cons, List.not_mem_nil, or_false, Nat.pow_two]
  rcases price with h | h | h | h | h
  · exact ⟨_, Or.inl rfl, h⟩
  · exact ⟨_, Or.inr (Or.inl rfl), h⟩
  · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), h⟩
  · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inl rfl))), h⟩
  · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr rfl))), h⟩

/- A colour at a column is an ordered pair of Boolean values, one per rail.
A step charges the rung at the left and the two rails going to the right. -/

abbrev Colour := Bool × Bool

def charge (a b : Column) (u v : Colour) : Nat :=
  (if u.1 = u.2 then a.x*a.y else 0) +
  (if u.1 = v.1 then a.x*b.x else 0) +
  (if u.2 = v.2 then a.y*b.y else 0)

def cost (f : Nat → Column) (χ : Nat → Colour) (i : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => charge (f i) (f (i+1)) (χ i) (χ (i+1)) + cost f χ (i+1) n

private theorem realizePrice {a b c : Column} {d : Nat} (h : d ∈ prices a b c) :
    ∃ u, charge a b (false, true) u + charge b c u (true, false) = d := by
  simp only [prices, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h
  · exact ⟨(false, true), by simp [h, charge, seam]⟩
  · exact ⟨(true, true), by simp [h, charge, flip]; grind only⟩
  · exact ⟨(false, false), by simp [h, charge, flip]; grind only⟩
  · exact ⟨(false, false), by simp [h, charge, flip, swap]; grind only⟩
  · exact ⟨(true, true), by simp [h, charge, flip, swap]; grind only⟩

private def stripe (i : Nat) (u : Colour) (j : Nat) : Colour :=
  if j = i then (false, true) else if j = i+1 then u else
    if (j-i)%2 = 0 then (true, false) else (false, true)

private theorem tailZero (f : Nat → Column) (u : Colour) (i j n : Nat)
    (h : i+2 ≤ j) : cost f (stripe i u) j n = 0 := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [cost, ih _ (by omega), Nat.add_zero]
    by_cases p : (j-i)%2 = 0
    · have a : stripe i u j = (true, false) := by
        unfold stripe
        rw [if_neg (by omega), if_neg (by omega), if_pos p]
      have b : stripe i u (j+1) = (false, true) := by
        unfold stripe
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      simp [charge, a, b]
    · have a : stripe i u j = (false, true) := by
        unfold stripe
        rw [if_neg (by omega), if_neg (by omega), if_neg p]
      have b : stripe i u (j+1) = (true, false) := by
        unfold stripe
        rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      simp [charge, a, b]

private theorem stripeCost {f : Nat → Column} {i d k : Nat} (hk : 2 ≤ k)
    (h : d ∈ prices (f i) (f (i+1)) (f (i+2))) :
    ∃ χ : Nat → Colour, χ (i+2*k) = (χ i).swap ∧ cost f χ i (2*k) = d := by
  obtain ⟨u, hu⟩ := realizePrice h
  refine ⟨stripe i u, ?_, ?_⟩
  · have e : stripe i u (i+2*k) = (true, false) := by
      unfold stripe
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    rw [e]
    simp [stripe]
  · have e₀ : stripe i u i = (false, true) := by simp [stripe]
    have e₁ : stripe i u (i+1) = u := by simp [stripe]
    have e₂ : stripe i u (i+1+1) = (true, false) := by
      unfold stripe
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    obtain ⟨n, en⟩ : ∃ n, 2*k = n+2 := ⟨2*k-2, by omega⟩
    rw [en, cost, cost, tailZero _ _ _ _ _ (by omega), Nat.add_zero, e₀, e₁, e₂]
    exact hu

private theorem chargeSwap (a b : Column) (u v : Colour) :
    charge (swap a) (swap b) u.swap v.swap = charge a b u v := by
  unfold charge swap
  simp only [Prod.fst_swap, Prod.snd_swap]
  simp only [eq_comm (a := u.snd) (b := u.fst), Nat.mul_comm a.y a.x]
  omega

private theorem costSnoc (f : Nat → Column) (χ : Nat → Colour) (i n : Nat) :
    cost f χ i (n+1) = cost f χ i n +
      charge (f (i+n)) (f (i+n+1)) (χ (i+n)) (χ (i+n+1)) := by
  induction n generalizing i with
  | zero => simp [cost]
  | succ n ih =>
    rw [cost, ih, cost, show i+1+n = i+(n+1) by omega, Nat.add_assoc]
    omega

private theorem costAgree (f : Nat → Column) (χ ψ : Nat → Colour) (i n : Nat)
    (agree : ∀ j, i ≤ j → χ j = ψ j) : cost f χ i n = cost f ψ i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [cost, cost, agree i (Nat.le_refl i), agree _ (by omega), ih _ (by
      intro j hj; exact agree _ (by omega))]

/-- Move the starting index down one at a time, preserving the boundary
condition and moving the final step to the front at unchanged cost. -/
private theorem rotate {f : Nat → Column} {m : Nat}
    (hm : 0 < m) (twist : ∀ j, f (j+m) = swap (f j)) (i : Nat) (χ : Nat → Colour)
    (endpoints : χ (i+m) = (χ i).swap) :
    ∃ ψ : Nat → Colour, ψ m = (ψ 0).swap ∧ cost f ψ 0 m = cost f χ i m := by
  induction i generalizing χ with
  | zero => exact ⟨χ, by simpa using endpoints, rfl⟩
  | succ i ih =>
    let θ : Nat → Colour := fun j => if j = i then (χ (i+m)).swap else χ j
    have head : θ i = (χ (i+m)).swap := by simp [θ]
    have rest : ∀ j, i+1 ≤ j → θ j = χ j := by
      intro j hj
      simp [θ, show j ≠ i by omega]
    have edge : θ (i+m) = (θ i).swap := by
      rw [rest _ (by omega), head, Prod.swap_swap]
    obtain ⟨ψ, e, w⟩ := ih θ edge
    refine ⟨ψ, e, w.trans ?_⟩
    have eq := costSnoc f θ i m
    rw [cost, costAgree f θ χ (i+1) m rest, twist, show i+m+1 = i+1+m by omega,
      twist, edge, rest (i+1+m) (by omega), endpoints, rest (i+1) (by omega),
      chargeSwap] at eq
    omega

/-- An actual two-colouring of the weighted ladder. The boundary equation
means the rails exchange roles at the end of the 2k columns. -/
theorem ladder_cut {k : Nat} (hk : 2 ≤ k) (f : Nat → Column)
    (twist : ∀ i, f (i+2*k) = swap (f i)) :
    ∃ χ : Nat → Colour, χ (2*k) = (χ 0).swap ∧
      (2*k+1)^2 * cost f χ 0 (2*k) ≤ (total f 0 (2*k))^2 := by
  obtain ⟨i, _, d, hd, cheap⟩ := ladder_unscaled hk f twist
  obtain ⟨χ, e, p⟩ := stripeCost (f := f) (i := i) hk hd
  obtain ⟨ψ, twistψ, same⟩ := rotate (by omega) twist i χ e
  exact ⟨ψ, twistψ, by rw [same, p]; exact cheap⟩

#print axioms ladder
#print axioms ladder_unscaled
#print axioms ladder_cut
end OddGirth.Ladder
