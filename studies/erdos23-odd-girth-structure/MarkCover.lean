/-
From cycle marks to one fractional cover on the graph. The marking lemma
itself is on paper in Harmonic.md. Here marks have squared weights
a(v)^2 / K. Edge charges are numerators over the common denominator g^2 D.
-/
namespace OddGirth.MarkCover

variable {α : Type}
def total (l : List α) (f : α → Nat) : Nat :=
  match l with
  | [] => 0
  | v :: t => f v + total t f

private theorem changeFn (l : List α) (f h : α → Nat)
    (hyp : ∀ v ∈ l, f v = h v) : total l f = total l h := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [total, total, hyp a (by simp), ih (fun v hv => hyp v (by simp [hv]))]

private theorem monotone (l : List α) (f h : α → Nat)
    (hyp : ∀ v ∈ l, f v ≤ h v) : total l f ≤ total l h := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a t ih =>
    exact Nat.add_le_add (hyp a (by simp)) (ih (fun v hv => hyp v (by simp [hv])))

private theorem mul (l : List α) (f : α → Nat) (x : Nat) :
    total l (fun v => x * f v) = x * total l f := by
  induction l <;> simp_all [total, Nat.mul_add]

private theorem add (l : List α) (f h : α → Nat) :
    total l (fun v => f v + h v) = total l f + total l h := by
  induction l <;> simp_all [total] <;> omega

private theorem swap (l s : List α) (f : α → α → Nat) :
    total l (fun v => total s (f v)) = total s (fun u => total l (fun v => f v u)) := by
  induction l with
  | nil =>
    simp only [total]
    induction s with
    | nil => rfl
    | cons a t ih => rw [total, ← ih]
  | cons a t ih =>
    simp only [total, add, ih]

private theorem cross {a b x y m n D : Nat}
    (hx : x*m = D) (hy : y*n = D) :
    2*D*a*b ≤ (a^2*x)*n + (b^2*y)*m := by
  have eq : (a^2*x)*n * ((b^2*y)*m) = D^2*a^2*b^2 := by
    calc
      _ = (x*m)*(y*n)*a^2*b^2 := by grind only
      _ = _ := by rw [hx, hy, Nat.pow_two D]
  have ag (p q : Nat) : 4*(p*q) ≤ (p+q)^2 := by
    rcases Nat.le_total p q with h|h
    · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
      apply Nat.le.intro (k := r*r)
      grind only
    · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
      apply Nat.le.intro (k := r*r)
      grind only
  apply Nat.mul_self_le_mul_self_iff.mp
  rw [← Nat.pow_two, ← Nat.pow_two,
    show (2*D*a*b)^2 = 4*(D^2*a^2*b^2) by grind only, ← eq]
  exact ag _ _

theorem cauchy (C : List α) (a d r : α → Nat) (D : Nat)
    (recip : ∀ v ∈ C, d v * r v = D) :
    D*(total C a)^2 ≤ total C (fun v => (a v)^2 * d v) * total C r := by
  have aux (v : α) (mem : v ∈ C) :
      2*D*a v * total C a ≤ (a v)^2*d v * total C r +
        r v * total C (fun u => (a u)^2 * d u) := by
    rw [← mul, ← mul C r, ← mul C (fun u => (a u)^2 * d u), ← add]
    apply monotone
    intro u hu
    rw [Nat.mul_comm (r v)]
    exact cross (recip v mem) (recip u hu)
  let m := total C (fun v => (a v)^2 * d v)
  have h' : total C (fun v => (2*D*total C a)*a v) ≤
      total C (fun v => total C r * ((a v)^2*d v) + m * r v) := by
    apply monotone
    intro v hv
    unfold m
    rw [Nat.mul_right_comm (2*D), Nat.mul_comm (total C r),
        Nat.mul_comm (total C (fun v => (a v)^2 * d v)) (r v)]
    exact aux v hv
  rw [mul, add, mul C (fun v => (a v)^2*d v), mul] at h'
  change 2*D*total C a * total C a ≤ total C r*m + m*total C r at h'
  rw [Nat.mul_comm (total C r), show 2*D*total C a * total C a = 2*(D*(total C a)^2) by grind only] at h'
  change D*(total C a)^2 ≤ m*total C r
  omega

def degree (V : List α) (adj : α → α → Bool) (w : α → Nat) (v : α) :=
  total V (fun u => if adj v u then w u else 0)

/-- The cycle marks are the one graph-theoretic input to the implication. -/
def Marked (V C : List α) (adj : α → α → Bool) (g : Nat) :=
  ∃ (a : α → Nat) (K : Nat), 0 < K ∧ g^2*K ≤ (total C a)^2 ∧
    ∀ u ∈ V, total C (fun v => if adj u v then (a v)^2 else 0) ≤ 2*K

theorem harmonic {V C : List α} {adj : α → α → Bool} {g D : Nat}
    (sym : ∀ u v, adj u v = adj v u) (w r : α → Nat)
    (recip : ∀ v ∈ C, degree V adj w v * r v = D)
    (marks : Marked V C adj g) :
    g^2*D ≤ 2*total V w*total C r := by
  obtain ⟨a,K,hK,score,capacity⟩ := marks
  have bound : total C (fun v => (a v)^2 * degree V adj w v) ≤ 2*K*total V w := by
    let f (v u : α) := (a v)^2 * (if adj v u then w u else 0)
    have eq : total C (fun v => (a v)^2 * degree V adj w v) =
        total C (fun v => total V (f v)) := by
      apply changeFn
      intro v _
      exact (mul V (fun u => if adj v u then w u else 0) ((a v)^2)).symm
    rw [eq, swap, ← mul]
    apply monotone
    intro u hu
    have z := Nat.mul_le_mul_left (w u) (capacity u hu)
    rw [← mul, Nat.mul_comm (w u) (2*K)] at z
    apply Nat.le_trans _ z
    apply monotone
    intro v _
    unfold f
    rw [sym v u]
    split <;> simp [Nat.mul_comm]
  have h := Nat.le_trans (Nat.mul_le_mul_left D score)
    (Nat.le_trans (cauchy C a _ _ D recip) (Nat.mul_le_mul_right (total C r) bound))
  apply Nat.le_of_mul_le_mul_left _ hK
  rw [show K*(g^2*D) = D*(g^2*K) by grind only,
      show K*(2*total V w*total C r) = 2*K*total V w*total C r by grind only]
  exact h

def charge (W : Nat) (r : α → Nat) (u v : α) := W*(r u+r v)

def along (z : α → α → Nat) (first : α) : List α → Nat
  | [] => 0
  | a :: t => z first a + along z a t

private theorem around (w : Nat) (r : α → Nat) (a last : α) (l : List α) :
    along (charge w r) a (l ++ [last]) =
      w*(r a+r last) + 2*w*total l r := by
  induction l generalizing a with
  | nil => simp [along, charge, total]
  | cons v t ih =>
    simp only [List.cons_append, along, ih, charge, total]
    grind only

def orderedCost (V : List α) (adj : α → α → Bool) (w : α → Nat)
    (z : α → α → Nat) :=
  total V (fun u => total V (fun v => if adj u v then w u * w v * z u v else 0))

theorem coverCost {V : List α} {adj : α → α → Bool} {D : Nat}
    (sym : ∀ u v, adj u v = adj v u) (w r : α → Nat)
    (recip : ∀ v ∈ V, degree V adj w v * r v ≤ D) :
    orderedCost V adj w (charge (total V w) r) ≤ 2*(total V w)^2*D := by
  let W := total V w
  let f (u v : α) := w u * W * r u * (if adj u v then w v else 0)
  have each (u : α) (hu : u ∈ V) : total V (f u) ≤ W*D*w u := by
    calc
      _ = w u*W*r u * degree V adj w u :=
        mul V (fun v => if adj u v then w v else 0) _
      _ = W * (degree V adj w u * r u) * w u := by grind only
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left W (recip u hu))
  have bound := monotone V _ _ each
  rw [mul] at bound
  have splitCost : orderedCost V adj w (charge W r) =
      total V (fun u => total V (f u)) + total V (fun u => total V (fun v => f v u)) := by
    unfold orderedCost
    rw [← add]
    apply changeFn
    intro u _
    rw [← add]
    apply changeFn
    intro v _
    unfold f charge
    rw [sym v u]
    split <;> grind only
  rw [splitCost, ← swap V V f]
  change total V (fun v => total V (f v)) ≤ W*D*W at bound
  rw [show 2*(total V w)^2*D = W*D*W + W*D*W by unfold W; grind only]
  exact Nat.add_le_add bound bound

/-- One charge function works for every marked cycle. The common
denominator is g²D and orderedCost charges both directions. -/
theorem fractionalCover {V : List α} {adj : α → α → Bool} {g D : Nat}
    (sym : ∀ u v, adj u v = adj v u) (w r : α → Nat)
    (recip : ∀ v ∈ V, degree V adj w v * r v = D) :
    orderedCost V adj w (charge (total V w) r) ≤ 2*(total V w)^2*D ∧
    ∀ (a : α) (l : List α), (∀ v ∈ a :: l, v ∈ V) → Marked V (a :: l) adj g →
      g^2*D ≤ along (charge (total V w) r) a (l ++ [a]) := by
  refine ⟨coverCost sym w r (fun v hv => Nat.le_of_eq (recip v hv)), ?_⟩
  intro a l sub marks
  have h := harmonic sym w r (fun v hv => recip v (sub v hv)) marks
  rw [around, show total V w*(r a+r a)+2*total V w*total l r =
      2*total V w*total (a :: l) r by rw [total]; grind only]
  exact h

#print axioms cauchy
#print axioms harmonic
#print axioms coverCost
#print axioms fractionalCover
end OddGirth.MarkCover
