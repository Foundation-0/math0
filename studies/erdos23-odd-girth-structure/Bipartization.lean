/- A uniform odd-girth cut bound using integer layer counts.
The comparison profile at radius i is
  (60 t² - 13 t⁴ + t⁶)/48, where t = i/k.
No trigonometric functions, graph libraries or external certificates are used.
-/
namespace OddGirth

private def L (k : Nat) := 48*(k*k)^3

private def T (k i : Nat) : Nat :=
  let b := i*i
  let r := k*k - b
  b*(48*b^2 + 107*b*r + 60*r^2)

private def D (k i : Nat) : Nat :=
  let b := i*i
  let r := k*k - b
  4*i*(37*b^2 + 94*b*r + 60*r^2)

private theorem numerator {k i : Nat} (hi : i ≤ k) :
    T k i + 13*(k*k)*(i*i)^2 = 60*(k*k)^2*(i*i) + (i*i)^3 := by
  have h := Nat.mul_self_le_mul_self hi
  unfold T
  dsimp only
  generalize k*k = a at *
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show i*i+r-i*i = r by omega]
  grind only

private theorem derivative {k i : Nat} (hi : i ≤ k) :
    D k i + 104*i*(k*k)*(i*i) = 240*i*(k*k)^2 + 12*i*(i*i)^2 := by
  have h := Nat.mul_self_le_mul_self hi
  unfold D
  dsimp only
  generalize k*k = a at *
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show i*i+r-i*i = r by omega]
  grind only

private theorem jump {k n : Nat} (hn : n+2 ≤ k) :
    T k (n+2) ≤ T k n + D k (n+1) := by
  have hp := numerator hn
  have hb := numerator (show n ≤ k by omega)
  have hd := derivative (show n+1 ≤ k by omega)
  let i := n+1
  have h : i*i ≤ k*k := Nat.mul_self_le_mul_self (by unfold i; omega)
  have e : T k (n+2) + 4*i*(26*(k*k)) =
      T k n + D k (n+1) + 12*i + 4*i*(10*(i*i)) := by
    unfold i
    grind only
  have h₁ : 12*i + 4*i*(10*(i*i)) ≤ 4*i*(26*(k*k)) := by
    have h₂ : i*i + 1 ≤ k*k := Nat.mul_self_lt_mul_self_iff.mpr (by unfold i; omega)
    rw [show 12*i = 4*i*3 by grind only, ← Nat.mul_add]
    apply Nat.mul_le_mul_left
    omega
  omega

private theorem barrier {k i : Nat} (hi : i ≤ k) :
    k^2*(D k i)^2 ≤ 10*T k i*(2*L k - T k i) := by
  have h := Nat.mul_self_le_mul_self hi
  unfold T D L
  dsimp only
  rw [Nat.pow_two k]
  generalize k*k = a at *
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show i*i+r-i*i = r by omega]
  have z : 2*(48*(i*i+r)^3) - i*i*(48*(i*i)^2 + 107*(i*i)*r + 60*r^2) =
      48*(i*i)^3 + 181*(i*i)^2*r + 228*(i*i)*r^2 + 96*r^3 := by
    apply Nat.sub_eq_of_eq_add
    grind only
  rw [z]
  let b := i*i
  apply Nat.le.intro (k := 1136*b^6 + 5040*b^5*r + 8198*b^4*r^2 +
    5744*b^3*r^3 + 1440*b^2*r^4)
  unfold b
  grind only

private theorem increase {a b c : Nat} (ab : a ≤ b) (bc : b ≤ c) :
    a*(2*c-a) ≤ b*(2*c-b) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ab
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le bc
  rw [show 2*(a+d+e)-a = a+2*d+2*e by omega,
      show 2*(a+d+e)-(a+d) = a+d+2*e by omega]
  apply Nat.le.intro (k := d*d + 2*d*e)
  grind only

private theorem four_prod (x y : Nat) : 4*x*y ≤ (x+y)^2 := by
  rcases Nat.le_total x y with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    apply Nat.le.intro (k := d*d)
    grind only
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    apply Nat.le.intro (k := d*d)
    grind only

private theorem growth {k N i S x y : Nat} (hk : 0 < k) (hi : i ≤ k)
    (hS : S ≤ N) (hT : T k i * N ≤ L k * S)
    (bad : 5*S*(2*N-S) < 2*k^2*x*y) :
    D k i * N < L k * (x+y) := by
  have pos : 0 < L k := Nat.mul_pos (by decide) (Nat.pow_pos (Nat.mul_pos hk hk))
  have mono := increase hT (Nat.mul_le_mul_left _ hS)
  rw [show 2*(L k*N)-T k i*N = (2*L k-T k i)*N by
        rw [Nat.sub_mul, Nat.mul_assoc],
      show 2*(L k*N)-L k*S = L k*(2*N-S) by
        rw [Nat.mul_sub, Nat.mul_left_comm]] at mono
  have big : 10*S*(2*N-S) < k^2*(x+y)^2 := by
    have a := Nat.mul_le_mul_left (k^2) (four_prod x y)
    rw [show k^2*(4*x*y) = 2*(2*k^2*x*y) by grind only] at a
    rw [show 10*S*(2*N-S) = 2*(5*S*(2*N-S)) by grind only]
    omega
  apply Nat.mul_self_lt_mul_self_iff.mp
  apply Nat.lt_of_mul_lt_mul_left (a := k^2)
  calc
    _ = (k^2*(D k i)^2)*(N*N) := by grind only
    _ ≤ (10*T k i*(2*L k-T k i))*(N*N) := Nat.mul_le_mul_right _ (barrier hi)
    _ = 10*(T k i*N*((2*L k-T k i)*N)) := by grind only
    _ ≤ 10*(L k*S*(L k*(2*N-S))) := Nat.mul_le_mul_left _ mono
    _ = (L k*L k)*(10*S*(2*N-S)) := by grind only
    _ < (L k*L k)*(k^2*(x+y)^2) := Nat.mul_lt_mul_of_pos_left big (Nat.mul_pos pos pos)
    _ = _ := by grind only

/-- Some distance ball has small boundary, charged against the difference
between the squares of the original and residual orders. -/
theorem cheap_layer (k N : Nat) (x S : Nat → Nat) (hk : 0 < k) (hx : 0 < x 0)
    (hzero : S 0 = x 0) (hstep : ∀ i, S (i+1) = S i + x (i+1))
    (hcap : ∀ i, S i ≤ N) :
    ∃ i, i < k ∧ 2*k^2*x i*x (i+1) ≤ 5*S i*(2*N - S i) := by
  apply Classical.byContradiction
  intro hn
  have bad (i : Nat) (hi : i < k) :
      5*S i*(2*N-S i) < 2*k^2*x i*x (i+1) :=
    Nat.lt_of_not_ge (fun h => hn ⟨i, hi, h⟩)
  have first : T k 1 * N < L k * S 1 := by
    have h := bad 0 hk
    change 5*S 0*(2*N-S 0) < 2*k^2*x 0*x 1 at h
    rw [hzero, Nat.mul_right_comm 5, Nat.mul_right_comm (2*k^2)] at h
    have r := Nat.lt_of_mul_lt_mul_right h
    have r' : 5*N < 2*k^2*S 1 := by
      have a := hcap 0
      rw [hzero] at a
      have b := Nat.mul_le_mul_left (2*k^2)
        (show x 1 ≤ S 1 from by rw [hstep 0]; exact Nat.le_add_left _ _)
      omega
    have u := numerator (show 1 ≤ k from hk)
    simp only [Nat.mul_one, Nat.one_pow] at u
    have q : T k 1 ≤ 120*(k*k)^2 := by
      have v : 0 < (k*k)^2 := Nat.pow_pos (Nat.mul_pos hk hk)
      omega
    calc
      _ ≤ 120*(k*k)^2*N := Nat.mul_le_mul_right _ q
      _ = 24*(k*k)^2*(5*N) := by grind only
      _ < 24*(k*k)^2*(2*k^2*S 1) := Nat.mul_lt_mul_of_pos_left r'
          (Nat.mul_pos (by decide) (Nat.pow_pos (Nat.mul_pos hk hk)))
      _ = _ := by unfold L; grind only
  have go (j : Nat) (hj : j ≤ k) : T k j * N < L k * S j := by
    induction j using Nat.strongRecOn with
    | ind j ih =>
      match j with
      | 0 =>
        have h0 : 0 < L k * S 0 := by
          rw [hzero]
          exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (Nat.mul_pos hk hk))) hx
        simpa [T] using h0
      | 1 => exact first
      | n+2 =>
        have a := ih n (by omega) (by omega)
        have b := ih (n+1) (by omega) (by omega)
        have c := growth hk (show n+1 ≤ k by omega) (hcap (n+1))
          (Nat.le_of_lt b) (bad (n+1) (by omega))
        have d := Nat.mul_le_mul_right N (jump hj)
        rw [Nat.add_mul] at d
        rw [hstep (n+1), hstep n, Nat.add_assoc, Nat.mul_add]
        omega
  have h := go k (Nat.le_refl k)
  have eq : T k k = L k := by simp [T, L]; grind only
  rw [eq] at h
  exact Nat.not_lt_of_ge (Nat.mul_le_mul_left (L k) (hcap k)) h

#print axioms cheap_layer
end OddGirth
/-
From a cheap-layer estimate to bipartization. Vertex lists may have
repetitions. Costs count ordered pairs of occurrences, so on an enumeration
without repeats they count each monochromatic edge twice.
-/

namespace OddGirth

variable {α : Type u}

/-- A walk of the indicated length in a Boolean adjacency relation. -/
inductive Walk (adj : α → α → Bool) (root : α) : α → Nat → Prop where
  | nil : Walk adj root root 0
  | step {x y : α} {i : Nat} :
    Walk adj root x i → adj x y = true → Walk adj root y (i+1)

/-- No closed walk of length 1, 3, ..., 2k−1. -/
def NoShortOdd (adj : α → α → Bool) (k : Nat) : Prop :=
  ∀ (v : α) (i : Nat), i < k → Walk adj v v (i+i+1) → False

namespace Balls

variable {adj : α → α → Bool} {u v r : α} {m n k : Nat}

private theorem joinWalk (p : Walk adj r u m) (q : Walk adj u v n) :
    Walk adj r v (m+n) := by
  induction q with
  | nil => exact p
  | step _ e ih => exact .step ih e

private theorem reverseWalk (hs : ∀ a b, adj a b = adj b a)
    (p : Walk adj u v n) : Walk adj v u n := by
  induction p with
  | nil => exact .nil
  | @step a b i _ e ih =>
    have q : Walk adj b a 1 := .step .nil (by rw [hs b a]; exact e)
    rw [Nat.add_comm]
    exact joinWalk q ih

private theorem least {P : Nat → Prop} {i : Nat} (h : P i) :
    ∃ j, P j ∧ ∀ l, P l → j ≤ l := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases small : ∃ j, j < i ∧ P j
    · obtain ⟨j, hj, hp⟩ := small
      exact ih j hj hp
    · exact ⟨i, h, fun l hl => Nat.le_of_not_gt fun hlt => small ⟨l, hlt, hl⟩⟩

/-- Distances are capped at k+1, including for unreachable vertices. -/
private theorem layers (hs : ∀ a b, adj a b = adj b a)
    (hg : NoShortOdd adj k) (root : α) :
    ∃ d : α → Nat, d root = 0 ∧
      ∀ a b, adj a b = true →
        d a ≤ d b + 1 ∧ d b ≤ d a + 1 ∧ (d a < k → d a ≠ d b) := by
  let P := fun (a : α) (i : Nat) => i = k+1 ∨ Walk adj root a i
  have ex (a : α) : ∃ i, P a i ∧ ∀ j, P a j → i ≤ j :=
    least (i := k+1) (Or.inl rfl)
  let d := fun a => Classical.choose (ex a)
  have spec (a : α) : P a (d a) ∧ ∀ j, P a j → d a ≤ j :=
    Classical.choose_spec (ex a)
  have bound (a : α) : d a ≤ k+1 := (spec a).2 (k+1) (.inl rfl)
  have path (a : α) (h : d a < k) : Walk adj root a (d a) :=
    (spec a).1.resolve_left (by omega)
  have near (a b : α) (e : adj a b = true) : d b ≤ d a + 1 := by
    rcases (spec a).1 with eq | w
    · exact Nat.le_trans (bound b) (by omega)
    · exact (spec b).2 _ (.inr (.step w e))
  refine ⟨d, Nat.eq_zero_of_le_zero ((spec root).2 0 (.inr .nil)), ?_⟩
  intro a b e
  refine ⟨near b a (by rw [hs b a]; exact e), near a b e, ?_⟩
  intro h eq
  have q := reverseWalk hs (path b (by omega))
  rw [← eq] at q
  apply hg root (d a) h
  rw [show d a + d a + 1 = (d a + 1) + d a by omega]
  exact joinWalk (.step (path a h) e) q

/-- Sum over a list with multiplicities. -/
def total (f : α → Nat) : List α → Nat
  | [] => 0
  | a :: l => f a + total f l

def pairs (f : α → α → Nat) (l : List α) : Nat :=
  total (fun a => total (f a) l) l

private theorem add (f g : α → Nat) (l : List α) :
    total (fun a => f a + g a) l = total f l + total g l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [total, ih]; omega

private theorem mul (c : Nat) (f : α → Nat) (l : List α) :
    total (fun a => c * f a) l = c * total f l := by
  induction l with
  | nil => simp [total]
  | cons a l ih => simp only [total, ih, Nat.mul_add]

private theorem mono {f g : α → Nat} (h : ∀ a, f a ≤ g a) (l : List α) :
    total f l ≤ total g l := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a l ih => exact Nat.add_le_add (h a) ih

private theorem totalFilter (p : α → Bool) (f : α → Nat) (l : List α) :
    total (fun a => if p a then f a else 0) l = total f (l.filter p) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : p a <;> simp [total, h, ih]

private theorem pairsAdd (f g : α → α → Nat) (l : List α) :
    pairs (fun a b => f a b + g a b) l = pairs f l + pairs g l := by
  simp only [pairs, add]

private theorem pairsMul (c : Nat) (f : α → α → Nat) (l : List α) :
    pairs (fun a b => c * f a b) l = c * pairs f l := by
  simp only [pairs, mul]

private theorem product (f g : α → Nat) (l : List α) :
    pairs (fun a b => f a * g b) l = total f l * total g l := by
  unfold pairs
  simp only [mul]
  rw [Nat.mul_comm (total f l)]
  rw [show (fun a => f a * total g l) = (fun a => total g l * f a) from
    funext fun a => Nat.mul_comm _ _]
  exact mul (total g l) f l

private theorem pairsFilter (p : α → Bool) (f : α → α → Nat) (l : List α) :
    pairs (fun a b => if p a then (if p b then f a b else 0) else 0) l =
      pairs f (l.filter p) := by
  have zero : total (fun _ : α => 0) l = 0 := by
    induction l with
    | nil => rfl
    | cons a l ih => simp [total, ih]
  have row (a : α) :
      total (fun b => if p a then (if p b then f a b else 0) else 0) l =
      if p a then total (f a) (l.filter p) else 0 := by
    cases p a <;> simp [zero, totalFilter]
  simp only [pairs, row, totalFilter]

end Balls

def defect (adj : α → α → Bool) (χ : α → Bool) (a b : α) : Nat :=
  if adj a b = true ∧ χ a = χ b then 1 else 0

def orderedCost (adj : α → α → Bool) (χ : α → Bool) (l : List α) : Nat :=
  Balls.pairs (defect adj χ) l

namespace Balls

variable {adj : α → α → Bool} {d : α → Nat} {i k : Nat}

private def on (d : α → Nat) (i : Nat) (a : α) := if d a = i then 1 else 0

private def within (d : α → Nat) (i : Nat) (a : α) := if d a ≤ i then 1 else 0

private def outside (d : α → Nat) (i : Nat) (a : α) := decide (i < d a)

private def extend (d : α → Nat) (i : Nat) (χ : α → Bool) (flip : Bool) (a : α) :=
  if i < d a then χ a else if d a % 2 = 0 then flip else !flip

private theorem countZero (d : α → Nat) (l : List α) :
    total (within d 0) l = total (on d 0) l := by
  have h : within d 0 = on d 0 := by
    funext a
    simp [within, on]
  rw [h]

private theorem countStep (d : α → Nat) (l : List α) (i : Nat) :
    total (within d (i+1)) l = total (within d i) l + total (on d (i+1)) l := by
  have h : within d (i+1) = fun a => within d i a + on d (i+1) a := by
    funext a
    unfold within on
    split <;> split <;> split <;> omega
  rw [h, add]

private theorem size (d : α → Nat) (l : List α) (i : Nat) :
    (l.filter (outside d i)).length + total (within d i) l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : i < d a
    · have keep : outside d i a = true := by simp [outside, h]
      rw [List.filter_cons_of_pos keep]
      simp only [List.length_cons, total, within, if_neg (Nat.not_le.mpr h)]
      omega
    · have skip : ¬outside d i a = true := by simp [outside, h]
      rw [List.filter_cons_of_neg skip]
      simp only [List.length_cons, total, within, if_pos (Nat.le_of_not_gt h)]
      omega

/-- Inside the ball both colorings are proper. Across its boundary
each ordered edge contributes to exactly one orientation. -/
private theorem point (hi : i < k)
    (edges : ∀ a b, adj a b = true →
      d a ≤ d b + 1 ∧ d b ≤ d a + 1 ∧ (d a < k → d a ≠ d b))
    (χ : α → Bool) (a b : α) :
    defect adj (extend d i χ false) a b + defect adj (extend d i χ true) a b ≤
      2 * (if outside d i a then (if outside d i b then defect adj χ a b else 0) else 0)
      + on d i a * on d (i+1) b + on d (i+1) a * on d i b := by
  by_cases e : adj a b = true
  · obtain ⟨ha,hb,ne⟩ := edges a b e
    by_cases pa : i < d a
    · by_cases pb : i < d b
      · simp only [outside, decide_eq_true_eq, if_pos pa, if_pos pb, defect, extend]
        omega
      · have da : d a = i+1 := by omega
        have db : d b = i := by omega
        cases hc : χ a <;> by_cases h : i % 2 = 0 <;>
          simp [defect, extend, e, da, db, hc, h, on]
    · by_cases pb : i < d b
      · have da : d a = i := by omega
        have db : d b = i+1 := by omega
        cases hc : χ b <;> by_cases h : i % 2 = 0 <;>
          simp [defect, extend, e, da, db, hc, h, on]
      · have diff := ne (by omega)
        have par : d a % 2 ≠ d b % 2 := by omega
        by_cases p : d a % 2 = 0
        · have q : d b % 2 ≠ 0 := by omega
          simp [defect, extend, pa, pb, p, q]
        · have q : d b % 2 = 0 := by omega
          simp [defect, extend, pa, pb, p, q]
  · simp [defect, e]

private theorem chooseFlip (l : List α) (hi : i < k)
    (edges : ∀ a b, adj a b = true →
      d a ≤ d b + 1 ∧ d b ≤ d a + 1 ∧ (d a < k → d a ≠ d b))
    (χ : α → Bool) :
    ∃ ψ, orderedCost adj ψ l ≤ orderedCost adj χ (l.filter (outside d i))
      + total (on d i) l * total (on d (i+1)) l := by
  have both := mono (fun a => mono (point hi edges χ a) l) l
  change pairs (fun a b => defect adj (extend d i χ false) a b +
    defect adj (extend d i χ true) a b) l ≤
    pairs (fun a b =>
      2 * (if outside d i a then (if outside d i b then defect adj χ a b else 0) else 0)
      + on d i a * on d (i+1) b + on d (i+1) a * on d i b) l at both
  rw [pairsAdd, pairsAdd, pairsAdd, pairsMul, pairsFilter, product, product,
    Nat.mul_comm (total (on d (i+1)) l)] at both
  unfold orderedCost
  rcases Nat.le_total (pairs (defect adj (extend d i χ false)) l)
    (pairs (defect adj (extend d i χ true)) l) with h | h
  · exact ⟨extend d i χ false, by omega⟩
  · exact ⟨extend d i χ true, by omega⟩

end Balls

open Balls

/-- Graph reduction for arbitrary coefficients. The auxiliary sequence S
counts vertices in balls and x counts vertices in individual layers. -/
theorem bipartize_of_layers (k A B : Nat)
    (cheap : ∀ (N : Nat) (x S : Nat → Nat),
       0 < x 0 → S 0 = x 0 → (∀ i, S (i+1) = S i + x (i+1)) →
       (∀ i, S i ≤ N) →
       ∃ i, i < k ∧ A*x i*x (i+1) ≤ B*S i*(2*N - S i))
    (adj : α → α → Bool) (hs : ∀ a b, adj a b = adj b a)
    (hg : NoShortOdd adj k) (l : List α) :
    ∃ χ, A * orderedCost adj χ l ≤ B * l.length^2 := by
  generalize hn : l.length = n
  induction n using Nat.strongRecOn generalizing l with
  | ind n ih =>
    cases l with
    | nil =>
      refine ⟨fun _ => false, ?_⟩
      simp [orderedCost, pairs, total]
    | cons root tail =>
      let l := root :: tail
      obtain ⟨d,zero,edges⟩ := layers hs hg root
      let x := fun i => total (on d i) l
      let S := fun i => total (within d i) l
      have pos : 0 < x 0 := by simp [x,l,total,on,zero]; omega
      have cover (i : Nat) : (l.filter (outside d i)).length + S i = n :=
        (size d l i).trans hn
      have cap (i : Nat) : S i ≤ n := by have h := cover i; omega
      obtain ⟨i,hi,fee⟩ := cheap n x S pos (countZero d l) (countStep d l) cap
      let rest := l.filter (outside d i)
      have sm : rest.length + S i = n := cover i
      have hasRoot : 0 < S i := by simp [S,l,total,within,zero]; omega
      obtain ⟨χ,hχ⟩ := ih rest.length (by omega) rest rfl
      obtain ⟨ψ,hψ⟩ := chooseFlip l hi edges χ
      refine ⟨ψ, ?_⟩
      change orderedCost adj ψ l ≤ orderedCost adj χ rest + x i * x (i+1) at hψ
      change A * orderedCost adj ψ l ≤ B * n^2
      have eqn : B*n^2 = B*rest.length^2 + B*S i*(2*n-S i) := by
        rw [← sm, show 2*(rest.length + S i) - S i = 2*rest.length + S i by omega]
        grind only
      rw [eqn]
      apply Nat.le_trans (Nat.mul_le_mul_left A hψ)
      rw [Nat.mul_add, ← Nat.mul_assoc A (x i)]
      exact Nat.add_le_add hχ fee

/-- Unconditional graph bound. On a list of distinct vertices this gives
at most 5 N² / (4 k²) monochromatic unordered edges. -/
theorem bipartize_odd_girth
    (k : Nat) (hk : 0 < k) (adj : α → α → Bool)
    (hs : ∀ a b, adj a b = adj b a) (hg : NoShortOdd adj k) (l : List α) :
    ∃ χ, 2*k^2 * orderedCost adj χ l ≤ 5 * l.length^2 :=
  bipartize_of_layers k (2*k^2) 5 (fun N x S => cheap_layer k N x S hk) adj hs hg l

#print axioms bipartize_of_layers
#print axioms bipartize_odd_girth

end OddGirth
namespace OddGirth

variable {α : Type u}

/-- A simple cycle is recorded by a sequence on positions 0 through n.
Positions below n are distinct and the final position repeats the first. -/
def SimpleCycle (adj : α → α → Bool) (n : Nat) (f : Nat → α) : Prop :=
  3 ≤ n ∧ f 0 = f n ∧
  (∀ j, j < n → adj (f j) (f (j+1)) = true) ∧
  (∀ a b, a < b → b < n → f a ≠ f b)

def NoShortOddCycle (adj : α → α → Bool) (k : Nat) : Prop :=
  ∀ i, i < k → ∀ f, ¬ SimpleCycle adj (i+i+1) f

namespace Balls

variable {adj : α → α → Bool} {a b : α} {n k : Nat}

private theorem trace (w : Walk adj a b n) :
    ∃ f : Nat → α, f 0 = a ∧ f n = b ∧
      ∀ i, i < n → adj (f i) (f (i+1)) = true := by
  induction w with
  | nil => exact ⟨fun _ => a, rfl, rfl, by omega⟩
  | @step x y j _ e ih =>
    obtain ⟨f, first, last, edge⟩ := ih
    let g := fun i => if i = j+1 then y else f i
    have agree (i : Nat) (hi : i ≤ j) : g i = f i := if_neg (by omega)
    refine ⟨g, (agree 0 (by omega)).trans first, if_pos rfl, ?_⟩
    intro i hi
    by_cases h : i = j
    · subst i
      rw [agree j (by omega), last, show g (j+1) = y from if_pos rfl]
      exact e
    · rw [agree i (by omega), agree (i+1) (by omega)]
      exact edge i (by omega)

private theorem segment {f : Nat → α}
    (edge : ∀ i, i < n → adj (f i) (f (i+1)) = true)
    (r s : Nat) (hr : r ≤ s) (hs : s ≤ n) : Walk adj (f r) (f s) (s-r) := by
  induction s with
  | zero =>
    have h : r = 0 := by omega
    subst r
    exact .nil
  | succ s ih =>
    by_cases h : r = s+1
    · subst r
      rw [Nat.sub_self]
      exact .nil
    · rw [show s+1-r = (s-r)+1 by omega]
      exact .step (ih (by omega) (by omega)) (edge s (by omega))

/-- A shortest forbidden odd closed walk would be a simple cycle. -/
theorem noShortWalk (loopless : ∀ v, adj v v = false) (girth : NoShortOddCycle adj k) :
    NoShortOdd adj k := by
  intro v i
  induction i using Nat.strongRecOn generalizing v with
  | ind i ih =>
    intro hi walk
    obtain ⟨f,first,last,edge⟩ := trace walk
    by_cases h : i = 0
    · subst i
      have e := edge 0 (by decide)
      rw [first, last, loopless] at e
      contradiction
    apply girth i hi f
    refine ⟨by omega, first.trans last.symm, edge, ?_⟩
    intro a b hab hb eq
    by_cases odd : (b-a) % 2 = 1
    · have w := segment edge a b (by omega) (by omega)
      rw [eq] at w
      let j := (b-a)/2
      have len : b-a = j+j+1 := by unfold j; omega
      rw [len] at w
      exact ih j (by omega) (f b) (by omega) w
    · have p := segment edge 0 a (by omega) (by omega)
      have q := segment edge b (i+i+1) (by omega) (by omega)
      rw [eq, first] at p
      rw [last] at q
      have w := joinWalk p q
      let j := (a+(i+i+1-b))/2
      have len : a-0+(i+i+1-b) = j+j+1 := by unfold j; omega
      rw [len] at w
      exact ih j (by omega) v (by omega) w

end Balls

/-- The same bound with the hypothesis stated in terms of simple cycles. -/
theorem odd_girth_bipartization
    (k : Nat) (hk : 0 < k) (adj : α → α → Bool)
    (sym : ∀ a b, adj a b = adj b a) (loopless : ∀ a, adj a a = false)
    (girth : NoShortOddCycle adj k) (l : List α) :
    ∃ χ, 2*k^2 * orderedCost adj χ l ≤ 5 * l.length^2 :=
  bipartize_odd_girth k hk adj sym (Balls.noShortWalk loopless girth) l

#print axioms odd_girth_bipartization

end OddGirth
