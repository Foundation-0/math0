/-
A threshold with five votes for each row of the circular construction.
Vertices are given in sweep order. Their sectors are numbered modulo m.
-/
namespace OddGirth.Threshold

structure Vertex (m : Nat) where
  sector : Fin m
  weight : Nat
  positive : 0 < weight

variable {m : Nat}

def mass (i : Nat) : List (Vertex m) → Nat
  | [] => 0
  | v :: vs => (if v.sector.val = i then v.weight else 0) + mass i vs

/-- For indices i < m, successor is (i+1) modulo m. -/
def successor (m i : Nat) := if i+1 < m then i+1 else 0

private def predecessor (m i : Nat) := if i = 0 then m-1 else i-1

def top (early : List (Vertex m)) (i : Nat) := mass i early

def bottom (late : List (Vertex m)) (i : Nat) := mass (successor m i) late

def vote (early late : List (Vertex m)) (i : Nat) : Nat :=
  if bottom late i ≤ top early i then 1 else 0

def sum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sum f n + f n

def topVotes (early late : List (Vertex m)) := sum (vote early late) m

def bottomVotes (early late : List (Vertex m)) :=
  sum (fun i => if top early i < bottom late i then 1 else 0) m

private theorem total (early late : List (Vertex m)) :
    topVotes early late + bottomVotes early late = m := by
  have go (n : Nat) : sum (vote early late) n +
      sum (fun i => if top early i < bottom late i then 1 else 0) n = n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have h : vote early late n +
          (if top early n < bottom late n then 1 else 0) = 1 := by
        unfold vote
        split <;> split <;> omega
      rw [sum, sum]
      omega
  exact go m

private theorem massAppend (i : Nat) (l : List (Vertex m)) (v : Vertex m) :
    mass i (l ++ [v]) = mass i l + (if v.sector.val = i then v.weight else 0) := by
  induction l with
  | nil => simp [mass]
  | cons a l ih =>
    simp only [List.cons_append, mass, ih, Nat.add_assoc]

private theorem massPositive (i : Nat) (l : List (Vertex m))
    (h : ∃ v ∈ l, v.sector.val = i) : 0 < mass i l := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    obtain ⟨v,mem,eq⟩ := h
    rcases List.mem_cons.mp mem with hv | hv
    · subst v
      rw [mass, if_pos eq]
      have pos := a.positive
      omega
    · have pos := ih ⟨v,hv,eq⟩
      rw [mass]
      omega

private theorem start (l : List (Vertex m))
    (all : ∀ i, i < m → ∃ v ∈ l, v.sector.val = i) : topVotes [] l = 0 := by
  have go (n : Nat) (hn : n ≤ m) : sum (vote [] l) n = 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have h : successor m n < m := by unfold successor; split <;> omega
      have pos : 0 < bottom l n := massPositive _ _ (all _ h)
      have old := ih (by omega)
      rw [sum, old]
      simp [vote, top, mass]
      omega
  exact go m (Nat.le_refl m)

private theorem finish (l : List (Vertex m)) : topVotes l [] = m := by
  have go (n : Nat) : sum (vote l []) n = n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [sum, ih]; simp [vote, bottom, mass]
  exact go m

private theorem unchanged (early late : List (Vertex m)) (v : Vertex m)
    (i : Nat) (hi : i < m) (hs : i ≠ v.sector.val)
    (hp : i ≠ predecessor m v.sector.val) :
    vote (early ++ [v]) late i = vote early (v :: late) i := by
  have h : v.sector.val ≠ successor m i := by
    unfold predecessor at hp
    unfold successor
    split at hp <;> split <;> omega
  unfold vote top bottom
  rw [massAppend, if_neg (Ne.symm hs), Nat.add_zero, mass,
    if_neg h, Nat.zero_add]

/-- Sweeping one vertex increases the top-vote count by at most two,
since only its own sector and its predecessor can change their vote. -/
theorem step (early late : List (Vertex m)) (v : Vertex m) :
    topVotes (early ++ [v]) late ≤ topVotes early (v :: late) + 2 := by
  let old := vote early (v :: late)
  let new := vote (early ++ [v]) late
  let a := v.sector.val
  let b := predecessor m a
  have account (r i : Nat) : (if r < i+1 then 1 else 0) =
      (if r < i then 1 else 0) + (if i = r then 1 else 0) := by
    split <;> split <;> split <;> omega
  have go (n : Nat) (hn : n ≤ m) :
      sum new n ≤ sum old n + (if a < n then 1 else 0) + (if b < n then 1 else 0) := by
    induction n with
    | zero => simp [sum]
    | succ n ih =>
      have prev := ih (by omega)
      have one : new n ≤ 1 := by unfold new vote; split <;> omega
      have bound : new n ≤ old n + (if n = a then 1 else 0) +
          (if n = b then 1 else 0) := by
        by_cases ha : n = a
        · rw [if_pos ha]
          omega
        · by_cases hb : n = b
          · rw [if_pos hb]
            omega
          · have same : new n = old n := unchanged early late v n (by omega) ha hb
            omega
      rw [sum, sum, account a n, account b n]
      omega
  have last := go m (Nat.le_refl m)
  change sum new m ≤ sum old m + 2
  split at last <;> split at last <;> omega

/-- A top vote cannot be lost by moving a vertex from late to early. -/
theorem monotone (early late : List (Vertex m)) (v : Vertex m) :
    topVotes early (v :: late) ≤ topVotes (early ++ [v]) late := by
  have go (n : Nat) :
      sum (vote early (v :: late)) n ≤ sum (vote (early ++ [v]) late) n := by
    induction n with
    | zero => exact Nat.le_refl 0
    | succ n ih =>
      rw [sum, sum]
      apply Nat.add_le_add ih
      unfold vote
      split
      · next h =>
        have h' : bottom late n ≤ top (early ++ [v]) n := by
          unfold bottom top at *
          rw [mass] at h
          rw [massAppend]
          omega
        rw [if_pos h']
        exact Nat.le_refl _
      · exact Nat.zero_le _
  exact go m

private theorem cross (q : Nat) (hq : q ≤ m) (early late : List (Vertex m))
    (below : topVotes early late < q) :
    ∃ a b, early ++ late = a ++ b ∧ q ≤ topVotes a b ∧ topVotes a b ≤ q+1 := by
  induction late generalizing early with
  | nil =>
    rw [finish] at below
    omega
  | cons v tail ih =>
    have eq : early ++ v :: tail = (early ++ [v]) ++ tail := by simp
    by_cases h : topVotes (early ++ [v]) tail < q
    · rw [eq]
      exact ih (early ++ [v]) h
    · have hstep := step early tail v
      exact ⟨early ++ [v], tail, eq, by omega, by omega⟩

/-- For any positive target q with 2q+1 columns available, a prefix
threshold gives q or q+1 top votes and at least q bottom votes.
The lists take/drop use the same threshold for all sectors. -/
theorem balanced (q : Nat) (hq : 0 < q) (hm : 2*q+1 ≤ m) (vs : List (Vertex m))
    (all : ∀ i, i < m → ∃ v ∈ vs, v.sector.val = i) :
    ∃ j, j ≤ vs.length ∧
      q ≤ topVotes (vs.take j) (vs.drop j) ∧
      topVotes (vs.take j) (vs.drop j) ≤ q+1 ∧
      q ≤ bottomVotes (vs.take j) (vs.drop j) := by
  have lo : topVotes [] vs < q := by rw [start vs all]; exact hq
  obtain ⟨a,b,eq,h₁,h₂⟩ := cross q (by omega) [] vs lo
  rw [List.nil_append] at eq
  refine ⟨a.length, ?_⟩
  rw [eq, List.take_left, List.drop_left, List.length_append]
  have h := total a b
  exact ⟨by omega,h₁,h₂,by omega⟩

theorem five_each (hm : 11 ≤ m) (vs : List (Vertex m))
    (all : ∀ i, i < m → ∃ v ∈ vs, v.sector.val = i) :
    ∃ j, j ≤ vs.length ∧
      5 ≤ topVotes (vs.take j) (vs.drop j) ∧
      topVotes (vs.take j) (vs.drop j) ≤ 6 ∧
      5 ≤ bottomVotes (vs.take j) (vs.drop j) :=
  balanced 5 (by decide) hm vs all

#print axioms step
#print axioms monotone
#print axioms balanced
#print axioms five_each
end OddGirth.Threshold
/-
The arithmetic of the two-row reduction in Circular.md, in integer units.
A column stores the voted row, the mass x in that row and the other mass y.
Either row may win a tie. Each pair surplus is the sum of the two masses
less 2t. A change means that the two columns vote for different rows.
-/
namespace OddGirth.Prism

structure Column where
  vote : Bool
  x : Nat
  y : Nat
  heavy : y ≤ x

def mass (a : Column) := a.x + a.y

def seam (a b : Column) :=
  if a.vote = b.vote then a.x*b.x + a.y*b.y else a.x*b.y + a.y*b.x

/-- At a change AB followed by two equal votes BC, flip B's smaller cell. -/
def flip (a b c : Column) := b.x*(a.y+b.y) + b.y*c.y

def surplus (t : Nat) (a b : Column) := mass a + mass b - 2*t

private theorem amgm (x y : Nat) : 4*(x*y) ≤ (x+y)*(x+y) := by
  rcases Nat.le_total x y with h | h
  · obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le h
    have e : 4*(x*(x+z)) + z*z = (x+(x+z))*(x+(x+z)) := by grind only
    omega
  · obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le h
    have e : 4*((y+z)*y) + z*z = (y+z+y)*(y+z+y) := by grind only
    omega

private theorem sumTwo {x y t : Nat} (h : t*t ≤ x*y) : 2*t ≤ x+y := by
  apply Nat.mul_self_le_mul_self_iff.mp
  rw [show 2*t*(2*t) = 4*(t*t) by grind only]
  exact Nat.le_trans (Nat.mul_le_mul_left 4 h) (amgm _ _)

/-- Two times the square of t in the product gives a sum at least 14t/5. -/
private theorem sumDouble {x y t : Nat} (h : 2*(t*t) ≤ x*y) : 14*t ≤ 5*(x+y) := by
  apply Nat.mul_self_le_mul_self_iff.mp
  rw [show 14*t*(14*t) = 196*(t*t) by grind only,
      show 5*(x+y)*(5*(x+y)) = 25*((x+y)*(x+y)) by grind only]
  have := amgm x y
  omega

private theorem seamComm (a b : Column) : seam a b = seam b a := by
  unfold seam
  simp only [eq_comm (a := a.vote)]
  split <;> grind only

private theorem seamBound (a b : Column) : seam a b ≤ a.x * mass b := by
  unfold seam mass
  rw [Nat.mul_add]
  split
  · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ a.heavy) _
  · have := Nat.mul_le_mul_right b.x a.heavy
    omega

private theorem across {a b : Column} (h : a.vote ≠ b.vote) (order : b.x ≤ a.x) :
    seam a b ≤ a.x * (a.y + b.y) := by
  rw [seam, if_neg h, Nat.mul_add, Nat.mul_comm a.x a.y]
  have := Nat.mul_le_mul_left a.y order
  omega

theorem one_change {a b : Column} {t : Nat} (h : a.vote ≠ b.vote)
    (e : t*t ≤ seam a b) : 4*t ≤ 5*surplus t a b := by
  have half : 2*(t*t) ≤ mass a * mass b := by
    rw [seam, if_neg h] at e
    have step : a.x*b.y + a.y*b.x ≤ a.x*b.x + a.y*b.y := by
      obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le a.heavy
      obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le b.heavy
      rw [hu, hv]
      simp only [Nat.add_mul, Nat.mul_add]
      omega
    simp only [mass, Nat.add_mul, Nat.mul_add]
    omega
  have := sumDouble half
  unfold surplus
  omega

/-- The three pairs around a change have total surplus at least 5t/3.
The squared comparison uses 73/15 below twice the square root of six. -/
theorem three_pairs {p a b c : Column} {t : Nat}
    (h : a.vote ≠ b.vote) (order : b.x ≤ a.x)
    (pa : t*t ≤ seam p a) (ab : t*t ≤ seam a b) (bc : t*t ≤ seam b c) :
    5*t ≤ 3*(surplus t p a + surplus t a b + surplus t b c) := by
  rw [seamComm] at pa
  have hx := Nat.le_trans pa (seamBound _ _)
  have hr := Nat.le_trans ab (across h order)
  have hb := Nat.le_trans bc (seamBound _ _)
  let u := 2*a.x
  let v := mass p + 2*(a.y+b.y)
  have six : 6*(t*t) ≤ u*v := by
    rw [show u*v = 2*(a.x*mass p) + 4*(a.x*(a.y+b.y)) by unfold u v; grind only]
    omega
  have left : 73*t ≤ 15*(u+v) := by
    apply Nat.mul_self_le_mul_self_iff.mp
    rw [show 73*t*(73*t) = 5329*(t*t) by grind only,
        show 15*(u+v)*(15*(u+v)) = 225*((u+v)*(u+v)) by grind only]
    have := amgm u v
    omega
  have right := sumDouble (t := t) (x := 2*b.x) (y := mass c) (by
    rw [Nat.mul_assoc]
    omega)
  unfold u v at left
  unfold surplus mass at *
  omega

/-- The flip adds the fifth AM-GM comparison needed for a 2t surplus. -/
theorem four_pairs {p a b c d : Column} {t : Nat}
    (h : a.vote ≠ b.vote) (order : b.x ≤ a.x)
    (pa : t*t ≤ seam p a) (ab : t*t ≤ seam a b) (bc : t*t ≤ seam b c)
    (cd : t*t ≤ seam c d) (fl : t*t ≤ flip a b c) :
    2*t ≤ surplus t p a + surplus t a b + surplus t b c + surplus t c d := by
  rw [seamComm] at pa
  have s₁ := sumTwo (Nat.le_trans pa (seamBound _ _))
  have s₂ := sumTwo (Nat.le_trans ab (across h order))
  have s₃ := sumTwo (Nat.le_trans bc (seamBound _ _))
  have s₄ := sumTwo (Nat.le_trans cd (seamBound _ _))
  have s₅ : 2*t ≤ b.x+c.y+(a.y+b.y) := by
    apply sumTwo
    apply Nat.le_trans fl
    unfold flip
    rw [Nat.add_mul, Nat.mul_comm b.y c.y]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)) _
  unfold surplus mass at *
  omega

/- Elementary interval sums on a periodic sequence. -/
def span (f : Nat → Nat) (i : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => f i + span f (i+1) n

private theorem join (f : Nat → Nat) (i m n : Nat) :
    span f i (m+n) = span f i m + span f (i+m) n := by
  induction m generalizing i with
  | zero => simp [span]
  | succ m ih =>
    rw [Nat.succ_add, span, ih, span, show i+1+m = i+(m+1) by omega, Nat.add_assoc]

private theorem rotate {f : Nat → Nat} {m : Nat}
    (per : ∀ i, f (i+m) = f i) (i : Nat) : span f i m = span f 0 m := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have s := join f i m 1
    simp only [span, Nat.add_zero, per] at s
    omega

private theorem within {i n j l : Nat} (f : Nat → Nat) (a : i ≤ j) (b : j+l ≤ i+n) :
    span f j l ≤ span f i n := by
  rw [show n = (j-i)+(l+(i+n-(j+l))) by omega, join, show i+(j-i) = j by omega, join f j]
  omega

private theorem doubleSum (f : Nat → Nat) (i m l : Nat) :
    span (fun j => span f j l) i m = span (fun j => span f j m) i l := by
  have shift (i m l : Nat) :
      span (fun j => span f j (l+1)) i m =
        span f i m + span (fun j => span f j l) (i+1) m := by
    induction m generalizing i with
    | zero => rfl
    | succ m ih =>
      rw [span, ih]; simp only [span]
      omega
  induction l generalizing i with
  | zero =>
    induction m generalizing i with
    | zero => rfl
    | succ m ih => simp only [span, Nat.zero_add] at ih ⊢; exact ih (i+1)
  | succ l ih => rw [shift, ih]; rfl

def votes (v : Nat → Bool) (b : Bool) (i : Nat) := if v i = b then 1 else 0
private def jumps (v : Nat → Bool) (i : Nat) := if v i = v (i+1) then 0 else 1

private theorem different {v : Nat → Bool} {i n : Nat} (h : v i ≠ v (i+n)) :
    ∃ j, i ≤ j ∧ j < i+n ∧ v j ≠ v (j+1) := by
  induction n generalizing i with
  | zero => exact False.elim (h rfl)
  | succ n ih =>
    by_cases e : v i = v (i+1)
    · rw [e, show i+(n+1) = i+1+n by omega] at h
      obtain ⟨j, hj, hj', f⟩ := ih h
      exact ⟨j, by omega, by omega, f⟩
    · exact ⟨i, by omega, by omega, e⟩

private theorem parity (v : Nat → Bool) (i n : Nat) :
    span (jumps v) i n % 2 = if v i = v (i+n) then 0 else 1 := by
  induction n generalizing i with
  | zero => simp [span]
  | succ n ih =>
    have e := ih (i+1)
    rw [span, jumps, show i+(n+1) = i+1+n by omega]
    cases h : v i <;> cases h' : v (i+1) <;> cases h'' : v (i+1+n) <;>
      simp [h', h''] at e ⊢ <;> omega

/-- If no (l+1)-term constant block of vote b exists, the two endpoints of
every l-edge arc contribute at most its jump count. Sum over the period. -/
private theorem run {v : Nat → Bool} {m l : Nat} {b : Bool}
    (per : ∀ i, v (i+m) = v i)
    (enough : l * span (jumps v) 0 m < 2 * span (votes v b) 0 m) :
    ∃ i, i < m ∧ ∀ j, j ≤ l → v (i+j) = b := by
  apply Classical.byContradiction
  intro none
  have localBound (i : Nat) (hi : i < m) :
      votes v b i + votes v b (i+l) ≤ span (jumps v) i l := by
    obtain ⟨j, hj, hne⟩ : ∃ j, j ≤ l ∧ v (i+j) ≠ b := by
      apply Classical.byContradiction
      exact fun h => none ⟨i, hi, fun j hj => Classical.byContradiction (fun hn => h ⟨j, hj, hn⟩)⟩
    have left := parity v i j
    have right := parity v (i+j) (l-j)
    rw [show i+j+(l-j) = i+l by omega] at right
    have split := join (jumps v) i j (l-j)
    rw [show j+(l-j)=l by omega] at split
    unfold votes
    split <;> split <;> split at left <;> split at right <;> first | omega | grind
  have agg (i n : Nat) (hi : i+n ≤ m) :
      span (votes v b) i n + span (votes v b) (i+l) n ≤
        span (fun j => span (jumps v) j l) i n := by
    induction n generalizing i with
    | zero => exact Nat.le_refl 0
    | succ n ih =>
      rw [span, span, span, show i+l+1 = i+1+l by omega]
      have a := ih (i+1) (by omega)
      have c := localBound i (by omega)
      omega
  have a := agg 0 m (by omega)
  rw [rotate (f := votes v b) (m := m) (fun i => by simp [votes, per]) (0+l), doubleSum] at a
  have total (i n : Nat) :
      span (fun j => span (jumps v) j m) i n = n * span (jumps v) 0 m := by
    induction n generalizing i with
    | zero => simp [span]
    | succ n ih =>
      rw [span, ih, rotate (f := jumps v) (m := m) (fun j => by
        simp [jumps, show j+m+1=j+1+m by omega, per]) i, Nat.succ_mul, Nat.add_comm]
  rw [total] at a
  omega

/-- A bridge begins and ends in the middle of opposite constant blocks of
length 2r+1. The two bridges together partition the cyclic list of pairs. -/
private def Bridge (v : Nat → Bool) (r i n : Nat) : Prop :=
  v i ≠ v (i+n) ∧ (∀ j, j ≤ 2*r → v (i+j) = v i) ∧
    (∀ j, j ≤ 2*r → v (i+n+j) = v (i+n))

private theorem bridges {v : Nat → Bool} {m r : Nat}
    (per : ∀ i, v (i+m) = v i)
    (large : ∀ b, 2*r * span (jumps v) 0 m < 2 * span (votes v b) 0 m) :
    ∃ i n, n ≤ m ∧ Bridge v r i n ∧ Bridge v r (i+n) (m-n) := by
  obtain ⟨i, hi, a⟩ := run per (large true)
  obtain ⟨j, hj, b⟩ := run per (large false)
  obtain ⟨l, hl, hu, d⟩ : ∃ l, i ≤ l ∧ l ≤ i+m ∧ ∀ t, t ≤ 2*r → v (l+t) = false := by
    rcases Nat.le_total i j with h | h
    · exact ⟨j, h, by omega, b⟩
    · refine ⟨j+m, by omega, by omega, fun t ht => ?_⟩
      rw [show j+m+t = j+t+m by omega, per, b t ht]
  have s : v i = true := a 0 (by omega)
  have e : v l = false := d 0 (by omega)
  refine ⟨i, l-i, by omega, ?_⟩
  unfold Bridge
  rw [show i+(l-i) = l by omega, show l+(m-(l-i)) = i+m by omega, per, s, e]
  exact ⟨⟨by decide, a, d⟩, ⟨by decide, d, fun t ht => by
    rw [show i+m+t = i+t+m by omega, per, a t ht]⟩⟩

private theorem middle {v : Nat → Bool} {r i n : Nat}
    (h : Bridge v r i n) (rpos : 0 < r)
    (few : span (jumps v) (i+r) n ≤ 2) :
    ∃ j, i+2*r ≤ j+1 ∧ j+1 < i+n ∧
      v j = v (j+1) ∧ v (j+1) ≠ v (j+2) ∧ v (j+2) = v (j+3) := by
  obtain ⟨e, a, b⟩ := h
  have hn : 2*r < n := by
    apply Nat.lt_of_not_le
    intro h
    exact e (a n (by omega)).symm
  have par := parity v (i+r) n
  rw [show i+r+n=i+n+r by omega, a r (by omega), b r (by omega), if_neg e] at par
  have diff : v (i+2*r) ≠ v (i+2*r+(n-2*r)) := by
    rw [show i+2*r+(n-2*r) = i+n by omega, a _ (by omega)]
    exact e
  obtain ⟨l, hl, hu, w⟩ := different diff
  obtain ⟨j, rfl⟩ : ∃ j, l=j+1 := ⟨l-1, by omega⟩
  have size := within (i := i+r) (n := n) (j := j) (l := 3) (jumps v) (by omega) (by omega)
  simp only [span, jumps, if_neg w, Nat.add_zero] at size
  exact ⟨j, hl, by omega, by split at size <;> first | assumption | omega, w,
    by split at size <;> split at size <;> first | assumption | omega⟩

def side (f : Nat → Column) (i : Nat) := (f i).vote
private def excess (f : Nat → Column) (t i : Nat) := surplus t (f i) (f (i+1))

/-- The straight cut across each pair and the two possible flips next to a
change. The flipped cell lies on a run of at least two equal votes. -/
def Expensive (f : Nat → Column) (t : Nat) : Prop :=
  (∀ i, t*t < seam (f i) (f (i+1))) ∧
  (∀ i, side f i ≠ side f (i+1) → side f (i+1) = side f (i+2) →
    t*t ≤ flip (f i) (f (i+1)) (f (i+2))) ∧
  (∀ i, side f i = side f (i+1) → side f (i+1) ≠ side f (i+2) →
    t*t ≤ flip (f (i+2)) (f (i+1)) (f i))

private theorem positive {a b : Column} {t : Nat} (h : t*t < seam a b) :
    2*t < mass a + mass b := by
  have h₁ := Nat.lt_of_lt_of_le h (seamBound _ _)
  have h₂ := Nat.lt_of_lt_of_le h₁ (Nat.mul_le_mul_right (mass b) (Nat.le_add_right a.x a.y))
  apply Nat.mul_self_lt_mul_self_iff.mp
  rw [show 2*t*(2*t) = 4*(t*t) by grind only]
  have := amgm (mass a) (mass b)
  change t*t < mass a * mass b at h₂
  omega

private theorem charge {f : Nat → Column} {t : Nat}
    (e : Expensive f t) (i n : Nat) :
    4*t * span (jumps (side f)) i n ≤ 5 * span (excess f t) i n := by
  induction n generalizing i with
  | zero => simp [span]
  | succ n ih =>
    have step := ih (i+1)
    rw [span, span, Nat.mul_add, jumps]
    split
    · simp only [Nat.mul_zero]
      omega
    · rename_i h
      have main : 4*t ≤ 5*excess f t i := one_change h (Nat.le_of_lt (e.1 i))
      rw [Nat.mul_one]
      omega

private theorem shortArc {f : Nat → Column} {t i n : Nat}
    (e : Expensive f t) (arc : Bridge (side f) 1 i n) :
    5*t ≤ 3 * span (excess f t) (i+1) n ∧
    (span (jumps (side f)) (i+1) n = 1 ∨ 12*t ≤ 5 * span (excess f t) (i+1) n) := by
  by_cases few : span (jumps (side f)) (i+1) n ≤ 2
  · have odd := parity (side f) (i+1) n
    rw [show i+1+n=i+n+1 by omega, arc.2.1 1 (by decide), arc.2.2 1 (by decide), if_neg arc.1] at odd
    refine ⟨?_, Or.inl (by omega)⟩
    obtain ⟨j, lo, hi, _, h, _⟩ := middle arc (by decide) few
    have part := within (i := i+1) (n := n) (j := j) (l := 3) (excess f t) (by omega) (by omega)
    simp only [span, excess, Nat.add_assoc, Nat.reduceAdd] at part
    have a (j : Nat) := Nat.le_of_lt (e.1 j)
    rcases Nat.le_total (f (j+2)).x (f (j+1)).x with o|o
    · have := three_pairs h o (a j) (a (j+1)) (a (j+2))
      simp only [Nat.add_assoc, Nat.reduceAdd] at this
      omega
    · have step := three_pairs (t := t) (p := f (j+3)) (a := f (j+2)) (b := f (j+1))
        (c := f j) (Ne.symm h) o (by rw [seamComm]; exact a (j+2))
        (by rw [seamComm]; exact a (j+1)) (by rw [seamComm]; exact a j)
      unfold surplus at step part
      omega
  · have x := Nat.le_trans (Nat.mul_le_mul_left (4*t) (show 3 ≤ span (jumps (side f)) (i+1) n by omega))
      (charge e (i+1) n)
    exact ⟨by omega, Or.inr (by omega)⟩

private theorem longArc {f : Nat → Column} {t i n : Nat} (e : Expensive f t)
    (arc : Bridge (side f) 2 i n) (few : span (jumps (side f)) (i+2) n ≤ 2) :
    2*t < span (excess f t) (i+2) n := by
  obtain ⟨j, lo, hi, l, h, r⟩ := middle arc (by decide) few
  obtain ⟨u, rfl⟩ : ∃ u, j=u+1 := ⟨j-1, by omega⟩
  have part := within (i := i+2) (n := n) (j := u) (l := 5) (excess f t) (by omega) (by omega)
  simp only [span, excess, Nat.add_assoc, Nat.reduceAdd] at part
  have a (j : Nat) := Nat.le_of_lt (e.1 j)
  rcases Nat.le_total (f (u+3)).x (f (u+2)).x with o|o
  · have extra := positive (e.1 u)
    have four := four_pairs h o (a (u+1)) (a (u+2)) (a (u+3)) (a (u+4)) (e.2.1 (u+2) h r)
    simp only [surplus, Nat.add_assoc, Nat.reduceAdd] at four part
    omega
  · have extra := positive (e.1 (u+4))
    have four := four_pairs (t := t) (p := f (u+4)) (a := f (u+3)) (b := f (u+2))
        (c := f (u+1)) (d := f u) (Ne.symm h) o (by rw [seamComm]; exact a (u+3))
        (by rw [seamComm]; exact a (u+2)) (by rw [seamComm]; exact a (u+1))
        (by rw [seamComm]; exact a u) (e.2.2 (u+1) l h)
    simp only [surplus, Nat.add_assoc, Nat.reduceAdd] at four part extra
    omega

private theorem combined {f : Nat → Nat} {m : Nat} (per : ∀ j, f (j+m) = f j)
    {n : Nat} (hn : n ≤ m) (i r : Nat) :
    span f (i+r) n + span f (i+n+r) (m-n) = span f 0 m := by
  rw [show i+n+r=i+r+n by omega, ← join, show n+(m-n)=m by omega, rotate per]

private theorem excessTotal {f : Nat → Column} {t m : Nat}
    (e : Expensive f t) (per : ∀ i, f (i+m) = f i)
    (weight : span (fun j => mass (f j)) 0 m = (m+2)*t) :
    span (excess f t) 0 m = 4*t := by
  have total (i n : Nat) :
      span (excess f t) i n + mass (f i) + 2*(n*t) =
        2*span (fun j => mass (f j)) i n + mass (f (i+n)) := by
    induction n generalizing i with
    | zero => simp [span]
    | succ n ih =>
      have a := ih (i+1)
      rw [show i+1+n=i+(n+1) by omega] at a
      have b := positive (e.1 i)
      rw [span, span, Nat.succ_mul n t, excess, surplus]
      omega
  have a := total 0 m
  rw [per, weight, Nat.add_mul] at a
  omega

/-- Given at least five votes per row and total mass (m+2)t, some straight
seam costs at most t² or a permitted flip costs strictly less than t².
For odd m these prices correspond to the cuts in Circular.md. -/
theorem prism {f : Nat → Column} {m t : Nat} (ht : 0 < t)
    (per : ∀ i, f (i+m) = f i)
    (balance : ∀ b, 5 ≤ span (votes (side f) b) 0 m)
    (weight : span (fun j => mass (f j)) 0 m = (m+2)*t) :
    ¬ Expensive f t := by
  intro e
  have vper (j : Nat) : side f (j+m) = side f j := by simp [side, per]
  have jper (j : Nat) : jumps (side f) (j+m) = jumps (side f) j := by
    simp [jumps, show j+m+1=j+1+m by omega, vper]
  have sper (j : Nat) : excess f t (j+m) = excess f t j := by
    simp [excess, show j+m+1=j+1+m by omega, per]
  have s := excessTotal e per weight
  -- A first count forces both votes to have runs of at least three.
  have count : span (jumps (side f)) 0 m ≤ 4 := by
    have a := charge e 0 m
    rw [s] at a
    have b := parity (side f) 0 m
    rw [vper, if_pos rfl] at b
    have c : span (jumps (side f)) 0 m ≤ 5 := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*t by omega)
      omega
    omega
  -- Split at the middle of opposite triples. A bridge with three or more
  -- jumps would cost 12t/5 and the other costs at least 5t/3.
  have two : span (jumps (side f)) 0 m = 2 := by
    obtain ⟨i,n,hn,p,q⟩ := bridges (r := 1) vper (fun b => by have := balance b; omega)
    have a := shortArc e p
    have b := shortArc e q
    have c := combined sper hn i 1
    have d := combined jper hn i 1
    omega
  -- Both runs now have length at least five. The middle columns split
  -- the period into two disjoint sets of pairs, each costing over 2t.
  obtain ⟨i,n,hn,p,q⟩ := bridges (r := 2) vper (fun b => by have := balance b; omega)
  have c := combined sper hn i 2
  have d := combined jper hn i 2
  have a := longArc e p (by omega)
  have b := longArc e q (by omega)
  omega

#print axioms one_change
#print axioms three_pairs
#print axioms four_pairs
#print axioms prism
end OddGirth.Prism
/-
From the weighted column inequalities to an actual periodic cut.
This section combines the threshold and the cyclic inequalities above.
-/
namespace OddGirth.Prism

/-- Restore the physical rows from the heavy and light entries.
A true vote means the top cell was selected. -/
def upper (a : Column) := if a.vote then a.x else a.y

def lower (a : Column) := if a.vote then a.y else a.x

abbrev Colour := Bool × Bool

/-- The left rung, then the upper and lower rail edges going right. -/
def payment (a b : Column) (u v : Colour) : Nat :=
  (if u.1 = u.2 then upper a * lower a else 0) +
  (if u.1 = v.1 then upper a * upper b else 0) +
  (if u.2 = v.2 then lower a * lower b else 0)

def cost (f : Nat → Column) (χ : Nat → Colour) (m : Nat) :=
  span (fun j => payment (f j) (f (j+1)) (χ j) (χ (j+1))) 0 m

def weight (f : Nat → Column) (m : Nat) := span (fun j => mass (f j)) 0 m

private theorem spanLast (f : Nat → Nat) (i n : Nat) :
    span f i (n+1) = span f i n + f (i+n) := by
  induction n generalizing i with
  | zero => simp [span]
  | succ n ih =>
    rw [span, ih, span, show i+1+n=i+(n+1) by omega, Nat.add_assoc]

private theorem spanRotate {f : Nat → Nat} {m : Nat}
    (per : ∀ j, f (j+m) = f j) (i : Nat) : span f i m = span f 0 m := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h := spanLast f i m
    rw [span, per] at h
    omega

private theorem spanScale (s : Nat) (f : Nat → Nat) (i n : Nat) :
    span (fun j => s * f j) i n = s * span f i n := by
  induction n generalizing i with
  | zero => simp [span]
  | succ n ih => rw [span, ih, span, Nat.mul_add]

/-- A stripe leaves one intermediate column free. All rails away from
the two adjacent pairs are alternating, including the wraparound. -/
private def patternAt (u : Colour) (d : Nat) : Colour :=
  if d = 0 then (false,true) else if d = 1 then u else
  if d % 2 = 0 then (true,false) else (false,true)

private def stripe (m i : Nat) (u : Colour) (j : Nat) :=
  patternAt u ((m - i%m + j) % m)

private theorem periodic (m i : Nat) (u : Colour) (j : Nat) :
    stripe m i u (j+m) = stripe m i u j := by
  unfold stripe
  rw [← Nat.add_assoc, Nat.add_mod_right]

private theorem atOffset {m : Nat} (hm : 3 ≤ m) (odd : m % 2 = 1)
    (i : Nat) (u : Colour) (d : Nat) (hd : d ≤ m) :
    stripe m i u (i+d) = patternAt u d := by
  unfold stripe
  rw [show m-i%m+(i+d) = i+(m-i%m+d) by omega, ← Nat.mod_add_mod i m]
  have h := Nat.mod_lt i (show 0 < m by omega)
  rw [show i%m+(m-i%m+d) = m+d by omega, Nat.add_mod_left]
  rcases Nat.eq_or_lt_of_le hd with eq | lt
  · rw [eq, Nat.mod_self]
    simp [patternAt, show m ≠ 0 by omega, show m ≠ 1 by omega, odd]
  · rw [Nat.mod_eq_of_lt lt]

private theorem lateZero (a b : Column) (u : Colour) {d : Nat} (hd : 2 ≤ d) :
    payment a b (patternAt u d) (patternAt u (d+1)) = 0 := by
  have ha : d ≠ 0 := by omega
  have hb : d ≠ 1 := by omega
  by_cases p : d%2=0
  · simp [patternAt, ha, hb, p, show (d+1)%2 ≠ 0 by omega, payment]
  · simp [patternAt, ha, hb, p, show (d+1)%2 = 0 by omega, payment]

private theorem stripeCost {m : Nat} (hm : 3 ≤ m) (odd : m%2=1)
    (f : Nat → Column) (per : ∀ j, f (j+m) = f j) (i : Nat) (u : Colour) :
    cost f (stripe m i u) m =
      payment (f i) (f (i+1)) (false,true) u +
      payment (f (i+1)) (f (i+2)) u (true,false) := by
  let χ := stripe m i u
  let fee := fun j => payment (f j) (f (j+1)) (χ j) (χ (j+1))
  have perFee (j : Nat) : fee (j+m) = fee j := by
    unfold fee χ
    rw [show j+m+1=j+1+m by omega, per, per, periodic, periodic]
  have tail (n d : Nat) (hd : 2 ≤ d) (hn : d+n ≤ m) : span fee (i+d) n = 0 := by
    induction n generalizing d with
    | zero => rfl
    | succ n ih =>
      rw [span, show i+d+1=i+(d+1) by omega, ih _ (by omega) (by omega), Nat.add_zero]
      unfold fee χ
      rw [show i+d+1=i+(d+1) by omega, atOffset hm odd i u d (by omega),
        atOffset hm odd i u (d+1) (by omega)]
      exact lateZero _ _ _ hd
  have a : χ i = (false,true) := atOffset hm odd i u 0 (by omega)
  have b : χ (i+1) = u := atOffset hm odd i u 1 (by omega)
  have c : χ (i+2) = (true,false) := atOffset hm odd i u 2 (by omega)
  change span fee 0 m = _
  rw [← spanRotate perFee i]
  have peel (n : Nat) : span fee i (n+2) = fee i + (fee (i+1) + span fee (i+2) n) := rfl
  rw [show span fee i m = span fee i (m-2+2) by rw [Nat.sub_add_cancel (by omega)],
    peel, tail _ _ (by omega) (by omega), Nat.add_zero]
  unfold fee
  rw [a, b, show i+1+1=i+2 by omega, c]

private theorem front (a b c : Column) :
    payment a b (false,true) (false,true) + payment b c (false,true) (true,false) =
      seam a b := by
  cases ha : a.vote <;> cases hb : b.vote <;>
    simp [payment, upper, lower, seam, ha, hb] <;> omega

private theorem forward {a b c : Column}
    (ab : a.vote ≠ b.vote) (bc : b.vote = c.vote) :
    payment a b (false,true) (!b.vote,!b.vote) + payment b c (!b.vote,!b.vote) (true,false)
      = flip a b c := by
  cases ha : a.vote <;> cases hb : b.vote <;> cases hc : c.vote <;>
    simp [payment, upper, lower, flip, ha, hb, hc] at * <;> grind only

private theorem backward {a b c : Column}
    (ab : a.vote = b.vote) (bc : b.vote ≠ c.vote) :
    payment a b (false,true) (b.vote,b.vote) + payment b c (b.vote,b.vote) (true,false)
      = flip c b a := by
  cases ha : a.vote <;> cases hb : b.vote <;> cases hc : c.vote <;>
    simp [payment, upper, lower, flip, ha, hb, hc] at * <;> grind only

/-- A cheap seam or either permitted flip gives one Boolean per cell
with the correct periodic boundary condition. -/
theorem normalizedCut {m t : Nat} (hm : 3 ≤ m) (odd : m%2=1)
    (f : Nat → Column) (per : ∀ j, f (j+m) = f j) (cheap : ¬ Expensive f t) :
    ∃ χ : Nat → Colour, (∀ j, χ (j+m) = χ j) ∧ cost f χ m ≤ t*t := by
  apply Classical.byContradiction
  intro h
  have high (i : Nat) (u : Colour) : t*t <
      payment (f i) (f (i+1)) (false,true) u +
      payment (f (i+1)) (f (i+2)) u (true,false) := by
    rw [← stripeCost hm odd f per]
    exact Nat.lt_of_not_ge (fun le => h ⟨_, periodic m i u, le⟩)
  apply cheap
  refine ⟨fun i => ?_, fun i ab bc => ?_, fun i ab bc => ?_⟩
  · have a := high i (false,true)
    rwa [front] at a
  · have a := high i (!(f (i+1)).vote, !(f (i+1)).vote)
    rw [forward ab bc] at a
    exact Nat.le_of_lt a
  · have a := high i ((f (i+1)).vote, (f (i+1)).vote)
    rw [backward ab bc] at a
    exact Nat.le_of_lt a

private def scale (s : Nat) (a : Column) : Column :=
  ⟨a.vote, s * a.x, s * a.y, Nat.mul_le_mul_left s a.heavy⟩

private theorem paymentScale (s : Nat) (a b : Column) (u v : Colour) :
    payment (scale s a) (scale s b) u v = s^2 * payment a b u v := by
  have top (c : Column) : upper (scale s c) = s * upper c := by
    unfold upper scale
    simp only
    split <;> rfl
  have bot (c : Column) : lower (scale s c) = s * lower c := by
    unfold lower scale
    simp only
    split <;> rfl
  simp only [payment, top, bot]
  split <;> split <;> split <;> grind only

private theorem zeroCut {m : Nat} (hm : 3 ≤ m) (f : Nat → Column)
    (per : ∀ i, f (i+m) = f i) (z : weight f m = 0) (χ : Nat → Colour) :
    cost f χ m = 0 := by
  have first (i : Nat) : mass (f i) = 0 := by
    have p (j : Nat) : mass (f (j+m)) = mass (f j) := by rw [per]
    have h := spanRotate (f := fun j => mass (f j)) p i
    unfold weight at z
    rw [z] at h
    rcases m with _ | n
    · omega
    rw [span] at h
    omega
  have empty (i : Nat) : upper (f i) = 0 ∧ lower (f i) = 0 := by
    have q := first i
    unfold mass at q
    unfold upper lower
    split <;> omega
  have go (n i : Nat) :
      span (fun j => payment (f j) (f (j+1)) (χ j) (χ (j+1))) i n = 0 := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih =>
      rw [span, ih]
      simp [payment, (empty i).1, (empty i).2]
  exact go m 0

/-- For any balanced odd prism with integral cell weights, a periodic cut
has cost at most the square of the total weight divided by (m+2)². -/
theorem prismCut {m : Nat} (hm : 3 ≤ m) (odd : m%2 = 1)
    (f : Nat → Column) (per : ∀ i, f (i+m) = f i)
    (balance : ∀ b, 5 ≤ span (votes (side f) b) 0 m) :
    ∃ χ : Nat → Colour, (∀ j, χ (j+m) = χ j) ∧
      (m+2)^2 * cost f χ m ≤ (weight f m)^2 := by
  rcases Nat.eq_zero_or_pos (weight f m) with z | pos
  · refine ⟨fun _ => (false,false), fun _ => rfl, ?_⟩
    rw [zeroCut hm f per z, Nat.mul_zero]
    exact Nat.zero_le _
  let g := fun j => scale (m+2) (f j)
  have pg (i : Nat) : g (i+m) = g i := by unfold g; rw [per]
  have wg : span (fun j => mass (g j)) 0 m = (m+2) * weight f m := by
    have e (j : Nat) : mass (g j) = (m+2) * mass (f j) := by
      simp [g, mass, scale, Nat.mul_add]
    simp only [e, spanScale, weight]
  have cheap : ¬ Expensive g (weight f m) := prism pos pg balance wg
  obtain ⟨χ,period,bound⟩ := normalizedCut hm odd g pg cheap
  refine ⟨χ, period, ?_⟩
  simp only [cost, g, paymentScale, spanScale] at bound
  rw [Nat.pow_two (weight f m)]
  exact bound

#print axioms normalizedCut
#print axioms prismCut
end OddGirth.Prism

namespace OddGirth.Prism

open OddGirth.Threshold (Vertex)

variable {m : Nat}

def totalWeight : List (Vertex m) → Nat
  | [] => 0
  | v :: vs => v.weight + totalWeight vs

private theorem totalAppend (a b : List (Vertex m)) :
    totalWeight (a ++ b) = totalWeight a + totalWeight b := by
  induction a with
  | nil => simp [totalWeight]
  | cons x a ih => simp [totalWeight, ih, Nat.add_assoc]

private theorem sectorSum (vs : List (Vertex m)) :
    Threshold.sum (fun i => Threshold.mass i vs) m = totalWeight vs := by
  induction vs with
  | nil =>
    have zero (n : Nat) : Threshold.sum (fun _ => 0) n = 0 := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Threshold.sum, ih]
    exact zero m
  | cons v vs ih =>
    have go (n : Nat) :
        Threshold.sum (fun i => Threshold.mass i (v :: vs)) n =
        (if v.sector.val < n then v.weight else 0) +
          Threshold.sum (fun i => Threshold.mass i vs) n := by
      induction n with
      | zero => simp [Threshold.sum]
      | succ n prev =>
        rw [Threshold.sum, Threshold.sum, prev,
          Threshold.mass]
        split <;> split <;> split <;> omega
    rw [go, if_pos v.sector.isLt, ih, totalWeight]

private theorem agreeSum (f g : Nat → Nat) (n : Nat)
    (h : ∀ i, i < n → f i = g i) : span f 0 n = Threshold.sum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [spanLast, Threshold.sum, Nat.zero_add, h n (by omega),
      ih (fun i hi => h i (by omega))]

private theorem spanAdd (f g : Nat → Nat) (i n : Nat) :
    span (fun j => f j + g j) i n = span f i n + span g i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [span, span, span, ih]
    omega

private def pack (a b : Nat) : Column :=
  if h : b ≤ a then ⟨true, a, b, h⟩ else ⟨false, b, a, by omega⟩

/-- The prefix supplies the top row. The suffix supplies the bottom
row shifted one column to the left, with cyclic wraparound. -/
def columns (early late : List (Vertex m)) (i : Nat) :=
  pack (Threshold.top early (i%m)) (Threshold.bottom late (i%m))

theorem originalRows (hm : 0 < m) (early late : List (Vertex m)) (i : Nat) :
    upper (columns early late i) = Threshold.mass (i%m) early ∧
    lower (columns early late i) = Threshold.mass ((i+1)%m) late := by
  have next : Threshold.successor m (i%m) = (i+1)%m := by
    have small := Nat.mod_lt i hm
    rw [← Nat.mod_add_mod i m]
    unfold Threshold.successor
    split
    · next h => exact (Nat.mod_eq_of_lt h).symm
    · rw [show i%m+1=m by omega, Nat.mod_self]
  unfold columns Threshold.top Threshold.bottom
  rw [next]
  unfold pack
  split <;> simp [upper, lower]

private theorem columnPeriod (early late : List (Vertex m)) (i : Nat) :
    columns early late (i+m) = columns early late i := by
  unfold columns
  rw [Nat.add_mod_right]

private theorem packMass (a : Column) : mass a = upper a + lower a := by
  unfold mass upper lower
  split <;> omega

theorem columnsWeight (hm : 0 < m) (early late : List (Vertex m)) :
    weight (columns early late) m = totalWeight (early ++ late) := by
  have count (vs : List (Vertex m)) :
      span (fun i => Threshold.mass (i%m) vs) 0 m = totalWeight vs := by
    rw [← sectorSum vs]
    apply agreeSum
    intro i hi
    rw [Nat.mod_eq_of_lt hi]
  have after : span (fun i => Threshold.mass ((i+1)%m) late) 0 m = totalWeight late := by
    let f := fun i => Threshold.mass (i%m) late
    have p (i : Nat) : f (i+m) = f i := by unfold f; rw [Nat.add_mod_right]
    have shift (n i : Nat) : span (fun j => f (j+1)) i n = span f (i+1) n := by
      induction n generalizing i with
      | zero => rfl
      | succ n ih => rw [span, span, ih]
    exact (shift m 0).trans ((spanRotate p 1).trans (count late))
  have eq (j : Nat) : mass (columns early late j) =
      Threshold.mass (j%m) early + Threshold.mass ((j+1)%m) late := by
    rw [packMass, (originalRows hm early late j).1, (originalRows hm early late j).2]
  simp only [weight, eq, spanAdd, count, after, totalAppend]

private theorem voteCount (early late : List (Vertex m)) (b : Bool) :
    span (votes (side (columns early late)) b) 0 m =
      (if b then Threshold.topVotes early late else Threshold.bottomVotes early late) := by
  cases b
  · change _ = Threshold.bottomVotes early late
    apply agreeSum
    intro i hi
    unfold votes side columns
    rw [Nat.mod_eq_of_lt hi]
    unfold pack
    split <;> simp <;> omega
  · change _ = Threshold.topVotes early late
    apply agreeSum
    intro i hi
    unfold votes side columns Threshold.vote
    rw [Nat.mod_eq_of_lt hi]
    unfold pack
    split <;> simp_all

/-- One common threshold and an actual cut of its completed prism.
The period is odd and at least eleven. No divisibility of the total
weight by m+2 is needed. -/
theorem thresholdCut (hm : 11 ≤ m) (odd : m%2 = 1)
    (vs : List (Vertex m)) (all : ∀ i, i < m → ∃ v ∈ vs, v.sector.val = i) :
    ∃ j, j ≤ vs.length ∧
      ∃ χ : Nat → Colour, (∀ i, χ (i+m) = χ i) ∧
        (m+2)^2 * cost (columns (vs.take j) (vs.drop j)) χ m ≤ (totalWeight vs)^2 := by
  obtain ⟨j, hj, top, _, bot⟩ := Threshold.five_each hm vs all
  refine ⟨j,hj,?_⟩
  have balance (b : Bool) : 5 ≤ span (votes (side (columns (vs.take j) (vs.drop j))) b) 0 m := by
    rw [voteCount]
    cases b
    · exact bot
    · exact top
  have result := prismCut (by omega) odd _ (columnPeriod (vs.take j) (vs.drop j)) balance
  rw [columnsWeight (by omega), List.take_append_drop] at result
  exact result

#print axioms originalRows
#print axioms columnsWeight
#print axioms thresholdCut
end OddGirth.Prism
