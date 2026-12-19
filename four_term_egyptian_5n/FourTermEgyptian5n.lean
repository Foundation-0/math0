import Init

namespace Four

-- Denominators are sorted. The equation is cleared of fractions.
def Rep (n x y z w : Nat) : Prop :=
  0 < x ∧ x ≤ y ∧ y ≤ z ∧ z ≤ w ∧
  5 * (x*y*z*w) = n * (y*z*w + x*z*w + x*y*w + x*y*z)

private theorem via {a b c d : Nat} (h : a ≤ b) (l : c = a) (r : b = d) :
    c ≤ d := l.symm ▸ r ▸ h

private theorem squares (a b : Nat) :
    ∃ g, 2*a*b+g = a*a+b*b ∧ (g = 0 → a = b) := by
  rcases Nat.le_total a b with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    exact ⟨d*d, by grind only, by simp only [Nat.mul_eq_zero]; omega⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    exact ⟨d*d, by grind only, by simp only [Nat.mul_eq_zero]; omega⟩

private theorem sq (a b : Nat) : 2*a*b ≤ a*a+b*b := by
  obtain ⟨g, eg, _⟩ := squares a b
  exact Nat.le.intro eg

-- The secant inequality for 1/x after multiplication by x.
private theorem chord {x L U : Nat} (lo : L ≤ x) (hi : x ≤ U) :
    x*x + L*U ≤ (L+U)*x := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le lo
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hi
  have e : (L+(L+a+b))*(L+a) = (L+a)*(L+a)+L*(L+a+b)+a*b := by grind
  omega

private theorem pos4 {x y z w : Nat} (hx : 0 < x) (hy : x ≤ y)
    (hz : y ≤ z) (hw : z ≤ w) : 0 < x*y*z*w :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hx (by omega)) (by omega)) (by omega)

-- Sum (5x - 4n)^2 / x over the four denominators.
private theorem floorSum {n x y z w : Nat} (r : Rep n x y z w) :
    16*n ≤ 5*(x+y+z+w) := by
  obtain ⟨hx, hy, hz, hw, e⟩ := r
  have pos := pos4 hx hy hz hw
  have h := Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_right (y*z*w) (sq (5*x) (4*n)))
    (Nat.mul_le_mul_right (x*z*w) (sq (5*y) (4*n)))) (Nat.add_le_add
    (Nat.mul_le_mul_right (x*y*w) (sq (5*z) (4*n)))
    (Nat.mul_le_mul_right (x*y*z) (sq (5*w) (4*n))))
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (by decide : 0 < 5) pos)
  apply Nat.le_of_add_le_add_right (b := 80*n*(x*y*z*w))
  exact via h (by grind only) (by grind only)

private theorem sumCap {n x y z w L U : Nat} (r : Rep n x y z w)
    (a : L ≤ x) (b : w ≤ U) :
    n*(x+y+z+w) + 5*L*U ≤ 4*n*(L+U) := by
  obtain ⟨hx, hy, hz, hw, e⟩ := r
  have h := Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_right (y*z*w) (chord a (show x ≤ U by omega)))
    (Nat.mul_le_mul_right (x*z*w) (chord (show L ≤ y by omega) (show y ≤ U by omega))))
    (Nat.add_le_add
    (Nat.mul_le_mul_right (x*y*w) (chord (show L ≤ z by omega) (show z ≤ U by omega)))
    (Nat.mul_le_mul_right (x*y*z) (chord (show L ≤ w by omega) b)))
  apply Nat.le_of_mul_le_mul_right _ (pos4 hx hy hz hw)
  exact via (Nat.mul_le_mul_left n h) (by grind only) (by grind only)

-- Tangency at M forces equality if x ≤ X and the sum is fixed.
private theorem touch {n x y z w X M : Nat} (r : Rep n x y z w)
    (hn : 0 < n) (lt : X < M) (idn : 5*X*M = n*(M+3*X))
    (s : x+y+z+w = X+3*M) (a : x ≤ X) :
    x = X ∧ y = M ∧ z = M ∧ w = M := by
  obtain ⟨hx, hy, hz, hw, e⟩ := r
  obtain ⟨g, gy, hg⟩ := squares y M
  have h := Nat.add_le_add (Nat.mul_le_mul_right (z*w) (Nat.le_of_eq gy))
    (Nat.add_le_add (Nat.mul_le_mul_right (y*w) (sq z M))
      (Nat.mul_le_mul_right (y*z) (sq w M)))
  have k : n*(6*x*M+M*M)*y+n*x*g ≤ (n*x*(y+z+w)+5*x*M*M)*y := by
    clear gy hg idn s
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (by omega : 0 < z) (by omega : 0 < w))
    exact via (Nat.add_le_add_right (Nat.mul_le_mul_left (n*x) h) (n*M*M*(y*z*w)))
      (by grind only) (by grind only)
  obtain ⟨d, ed⟩ := Nat.exists_eq_add_of_le a
  obtain ⟨b, eb⟩ := Nat.exists_eq_add_of_le lt
  have E : (n*(6*x*M+M*M)*y+n*x*g)*X =
      (n*x*(y+z+w)+5*x*M*M)*y*X + n*x*g*X + n*y*d*(M*(b+1)+X*(b+1+d)) := by
    clear e h gy hg k
    grind only
  have v := Nat.mul_le_mul_right X k
  have zero : n*x*g*X = 0 ∧ n*y*d*(M*(b+1)+X*(b+1+d)) = 0 := by omega
  have hp := Nat.mul_pos (by omega : 0 < M) (by omega : 0 < b+1)
  simp only [Nat.mul_eq_zero] at zero
  have := hg (by omega)
  omega

private theorem threeCap {n x y z w L U : Nat} (r : Rep n x y z w)
    (a : L ≤ y) (b : w ≤ U) (s : y+z+w = L+2*U) :
    5*U*(x*L) ≤ 2*n*(x*L) + n*U*(x+L) := by
  obtain ⟨hx, hy, hz, hw, e⟩ := r
  have h := Nat.add_le_add
    (Nat.mul_le_mul_right (z*w) (chord a (show y ≤ U by omega)))
    (Nat.add_le_add
      (Nat.mul_le_mul_right (y*w) (chord (show L ≤ z by omega) (show z ≤ U by omega)))
      (Nat.mul_le_mul_right (y*z) (chord (show L ≤ w by omega) b)))
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos
    (Nat.mul_pos (by omega : 0 < y) (by omega : 0 < z)) (by omega : 0 < w))
  apply Nat.le_of_add_le_add_right (b := n*x*(y+z+w)*(y*z*w))
  exact via (Nat.add_le_add_right (Nat.mul_le_mul_left (n*x) h) (n*L*U*(y*z*w)))
    (by grind only) (by grind only)

-- A is the lower endpoint for all four terms, B for the other three at x = X+1.
private theorem isolate {n X M U A B x y z w : Nat}
    (hn : 0 < n) (lt : X < M) (idn : 5*X*M = n*(M+3*X))
    (rounding : 16*n ≤ 5*(X+3*M) ∧ 5*(X+3*M) < 16*n+5)
    (ha : A+3*U = X+3*M) (hb : X+1+B+2*U = X+3*M)
    (room : X+3*M ≤ 4*B+3) (coef : 2*n ≤ 5*U)
    (gap : 4*n*(A+U) < n*(X+3*M+1)+5*A*U)
    (sep : 2*n*((X+1)*B)+n*U*(X+1+B) < 5*U*((X+1)*B))
    (r : Rep n x y z w) (cap : w ≤ U) :
    x = X ∧ y = M ∧ z = M ∧ w = M := by
  have f := floorSum r
  have r₀ := r
  obtain ⟨hx, hy, hz, hw, _⟩ := r₀
  have c := sumCap r (show A ≤ x by omega) cap
  have s : x+y+z+w = X+3*M := by
    by_cases l : x+y+z+w ≤ X+3*M
    · omega
    · have := Nat.mul_le_mul_left n (show X+3*M+1 ≤ x+y+z+w by omega)
      omega
  by_cases l : x ≤ X
  · exact touch r hn lt idn s l
  obtain ⟨L, eq⟩ := Nat.exists_eq_add_of_le (show 2*U ≤ y+z+w by omega)
  have hc := threeCap r (show L ≤ y by omega) cap (by omega)
  have v : x+L = X+1+B := by omega
  rw [v] at hc
  have prod : (X+1)*B ≤ x*L := by
    have ch := chord (show X+1 ≤ x by omega) (show x ≤ B by omega)
    apply Nat.le_of_add_le_add_left (a := x*x)
    exact via ch rfl (by grind only)
  obtain ⟨d, ed⟩ := Nat.exists_eq_add_of_le prod
  rw [ed, Nat.mul_add, Nat.mul_add (2*n)] at hc
  have := Nat.mul_le_mul_right d coef
  omega

def N (d t : Nat) := d*((5*t+4)*(15*t+11))
def X (d t : Nat) := d*((4*t+3)*(15*t+11))
def M (d t : Nat) := d*((4*t+3)*(15*t+12))

private theorem step {d : Nat} (hd : 0 < d) (t : Nat) : X d t < M d t := by
  apply Nat.mul_lt_mul_of_pos_left _ hd
  exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)

theorem witness {d : Nat} (hd : 0 < d) (t : Nat) :
    Rep (N d t) (X d t) (M d t) (M d t) (M d t) := by
  refine ⟨Nat.mul_pos hd (Nat.mul_pos (by omega) (by omega)), Nat.le_of_lt (step hd t),
    Nat.le_refl _, Nat.le_refl _, ?_⟩
  unfold X N M
  grind only

private theorem extra {a b : Nat} (p : Nat) (e : a+1+p = b) : a < b :=
  Nat.lt_of_add_one_le (Nat.le.intro e)

-- b, s, j and u express the two strict polynomial inequalities as sums of naturals.
theorem rigidity {d t h x y z w : Nat} (hd : 0 < d) (lim : d ≤ 4)
    (range : h*(h+1) ≤ d*t) (r : Rep (N d t) x y z w) (cap : w ≤ M d t+h) :
    x = X d t ∧ y = M d t ∧ z = M d t ∧ w = M d t := by
  obtain ⟨b, eb⟩ := Nat.exists_eq_add_of_le range
  obtain ⟨s, es⟩ := Nat.exists_eq_add_of_le (show 1 ≤ d by omega)
  let A := d*(60*t*t+86*t+33)+3*(h*h+b)
  let B := d*(60*t*t+91*t+35)+2*(h*h+b)+s
  refine isolate (n := N d t) (A := A) (B := B)
    (Nat.mul_pos hd (Nat.mul_pos (by omega) (by omega))) (step hd t)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ r cap
  all_goals clear r cap
  · unfold X M N
    grind only
  · have e : 5*(X d t+3*M d t) = 16*N d t+d := by
      unfold X M N
      grind only
    omega
  · unfold A X M
    grind only
  · unfold B X M
    grind only
  · have u := Nat.le_mul_self h
    have eq : X d t+3*M d t+4*(h*h+b)+2+3*s = 4*B+3+4*h := by
      unfold X M B
      grind only
    omega
  · unfold N M
    exact Nat.le.intro (k := d*(150*t*t+235*t+92)+5*h) (by grind only)
  · have lt := Nat.mul_le_mul_right t lim
    have tmp := Nat.le_mul_self h
    rw [Nat.mul_add, Nat.mul_one] at range
    obtain ⟨j, ej⟩ := Nat.exists_eq_add_of_le (show h ≤ 2*t by omega)
    apply extra (d*(15*t*t+30*t*j+54*t+23*j)+43+44*s+15*(b+h))
    unfold A X M N
    grind only
  · obtain ⟨u, eu⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_self t)
    apply extra (d*((450*b+150*h)*t*t+150*t*(u+s*t*t)+(1390*b+730*h*h+940*h)*t+
      586*d*t+235*s*t+252*b+78*h+276*s) + s*(10*h*h+5*h)+183+184*s)
    unfold B X M N
    grind only

theorem threshold {d : Nat} (hd : 0 < d) (lim : d ≤ 4) (t c : Nat) :
    (∃ x y z w, Rep (N d t) x y z w ∧ w ≤ c) ↔ M d t ≤ c := by
  constructor
  · rintro ⟨x, y, z, w, r, cap⟩
    by_cases h : w ≤ M d t
    · have := rigidity hd lim (h := 0) (Nat.zero_le _) r h
      omega
    · omega
  · exact fun h => ⟨_, _, _, _, witness hd t, h⟩

theorem boundary (t : Nat) :
    ∃ a, Rep (N 5 t) a a a a ∧ a < M 5 t := by
  let a := 4*((5*t+4)*(15*t+11))
  refine ⟨a, ⟨Nat.mul_pos (by decide) (Nat.mul_pos (by omega) (by omega)),
    Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, ?_⟩, ?_⟩
  · unfold a N
    grind only
  · unfold a M
    exact extra (5*t+3) (by grind only)

end Four
