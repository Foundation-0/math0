import Init

/-!
Strict weighted simplexes. An entry w of the list stands for weight w+1.
Stripping one copy of the leading variable gives a disjoint recursion.
All volumes here are integer inequalities proved by finite differences.
-/

namespace WittWall

def layers (w : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | r+1 => f (r+1) + layers w f (r-w)
termination_by r => r
decreasing_by omega

def count : List Nat → Nat → Nat
  | [] => fun r => if r = 0 then 0 else 1
  | w :: ws => layers w (count ws)

def mass : List Nat → Nat
  | [] => 0
  | w :: ws => w+1 + mass ws

def scale : List Nat → Nat
  | [] => 1
  | w :: ws => ((ws.length+1)*(w+1)) * scale ws

theorem count_zero (ws : List Nat) : count ws 0 = 0 := by
  cases ws <;> simp [count, layers]

theorem power_step (x w n : Nat) :
    (x+w)^(n+1) ≤ x^(n+1) + (n+1)*w*(x+w)^n ∧
    x^(n+1) + (n+1)*w*x^n ≤ (x+w)^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Nat.pow_le_pow_left (Nat.le_add_right x w) (n+1)
    constructor
    · have a := Nat.mul_le_mul_right x ih.1
      have b := Nat.mul_le_mul_right ((n+1)*w)
        (Nat.mul_le_mul_left ((x+w)^n) (Nat.le_add_right x w))
      rw [Nat.pow_succ (x+w) (n+1), Nat.mul_add, Nat.pow_succ x (n+1),
          Nat.add_mul (n+1), Nat.one_mul, Nat.add_mul]
      rw [Nat.add_mul] at a
      rw [← Nat.pow_succ, ← Nat.add_one] at b
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] at a b ⊢
      omega
    · have a := Nat.mul_le_mul_right x ih.2
      have b := Nat.mul_le_mul_right w h
      rw [Nat.pow_succ (x+w) (n+1), Nat.mul_add, Nat.pow_succ x (n+1),
          Nat.add_mul (n+1), Nat.one_mul, Nat.add_mul]
      rw [Nat.add_mul] at a
      rw [Nat.pow_succ x n] at a b ⊢
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] at a b ⊢
      omega

theorem volume (ws : List Nat) (r : Nat) (hr : 0 < r) :
    r^ws.length ≤ scale ws * count ws r ∧
    scale ws * count ws r ≤ (r + mass ws)^ws.length := by
  induction ws generalizing r with
  | nil => simp [scale, count, Nat.ne_of_gt hr]
  | cons w ws ih =>
    induction r using Nat.strongRecOn with
    | ind r rec =>
      cases r with
      | zero => omega
      | succ r =>
        let k := (ws.length+1)*(w+1)
        have a := Nat.mul_le_mul_left k (ih (r+1) hr).1
        have b := Nat.mul_le_mul_left k (ih (r+1) hr).2
        have low : (r-w)^(ws.length+1) ≤ k * (scale ws * count (w::ws) (r-w)) ∧
            k * (scale ws * count (w::ws) (r-w)) ≤ (r+1+mass ws)^(ws.length+1) := by
          by_cases he : r ≤ w
          · rw [Nat.sub_eq_zero_of_le he, count_zero, Nat.zero_pow (by omega)]
            simp
          · have q := rec (r-w) (by omega) (by omega)
            rw [mass, show r-w + (w+1+mass ws) = r+1+mass ws by omega, scale, Nat.mul_assoc] at q
            exact q
        have upper := (power_step (r+1+mass ws) (w+1) ws.length).2
        have lower : (r+1)^(ws.length+1) ≤ (r-w)^(ws.length+1) + k*(r+1)^ws.length := by
          by_cases he : w ≤ r
          · have t := (power_step (r-w) (w+1) ws.length).1
            rw [show r-w+(w+1) = r+1 by omega] at t
            exact t
          · have e : r+1 ≤ k := Nat.le_trans (by omega : r+1 ≤ w+1)
              (Nat.le_mul_of_pos_left _ (by omega))
            rw [Nat.pow_succ']
            exact Nat.le_add_left_of_le (Nat.mul_le_mul_right _ e)
        rw [List.length_cons, scale, mass, show r+1+(w+1+mass ws) = r+1+mass ws+(w+1) by omega,
            show count (w::ws) (r+1) = count ws (r+1) + count (w::ws) (r-w) by
              simp only [count, layers], Nat.mul_assoc, Nat.mul_add (scale ws),
              Nat.mul_add ((ws.length+1)*(w+1)) _ (scale ws * count (w::ws) (r-w))]
        unfold k at *
        omega

/-- The estimate is uniform in the weights. -/
theorem gap {x w n q : Nat} (h : (q+1)*n*w < x) :
    q*(x+w)^n < (q+1)*x^n := by
  cases n with
  | zero => simp
  | succ n =>
    have a := Nat.mul_le_mul_left (q+1) (power_step x w n).1
    rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc] at a
    have b := Nat.mul_lt_mul_of_pos_right
      (Nat.lt_of_lt_of_le h (Nat.le_add_right x w))
      (Nat.pow_pos (n := n) (by omega : 0 < x+w))
    rw [Nat.mul_comm (x+w), ← Nat.pow_succ, ← Nat.add_one] at b
    rw [Nat.succ_mul q ((x+w)^(n+1))] at a
    omega

theorem dimension_test (ws : List Nat) {q N g : Nat} (hg : 0 < g)
    (test : q*(g+mass ws)^ws.length < (N*g)^ws.length) :
    q * count ws g < count ws (N*g+1) := by
  have h := Nat.mul_le_mul_left q (volume ws g hg).2
  rw [Nat.mul_left_comm] at h
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt h
    (Nat.lt_of_lt_of_le test (Nat.le_trans
      (Nat.pow_le_pow_left (Nat.le_succ _) _) (volume ws (N*g+1) (by omega)).1)))

/-- Integer encoding of coefficient vectors, with no linearity hypothesis on the tests. -/
theorem collision {p C R : Nat} (hp : 1 < p) (h : R < C)
    (J : Fin (p^C) → Fin (p^R)) : ∃ x y, x ≠ y ∧ J x = J y := by
  apply Classical.byContradiction
  intro hn
  have d : ((List.finRange (p^C)).map J).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact (List.nodup_finRange _).imp fun {x y} ne eq => hn ⟨x, y, ne, eq⟩
  have le := d.length_le_of_subset (l₂ := List.finRange (p^R))
    (fun {x} _ => List.mem_finRange x)
  simp only [List.length_map, List.length_finRange] at le
  exact Nat.not_le.mpr (Nat.pow_lt_pow_right hp h) le

/-- A literal obstruction for any family of q jets at all positive normalized orders. -/
theorem line_obstruction (ws : List Nat) {p A q N : Nat} (hp : 1 < p) (ha : 0 < A)
    (few : q < N^ws.length) :
    ∃ δ : Nat, 0 < δ ∧ ∀ J : Fin (p^count ws (N*(δ*A)+1)) → Fin (p^(q*count ws (δ*A))),
      ∃ x y, x ≠ y ∧ J x = J y := by
  let δ := (q+1)*ws.length*mass ws+1
  have h := Nat.le_mul_of_pos_right δ ha
  have big : (q+1)*ws.length*mass ws < δ*A := h
  refine ⟨δ, Nat.succ_pos _, fun J => collision hp (dimension_test ws (by omega) ?_) J⟩
  rw [Nat.mul_pow]
  exact Nat.lt_of_lt_of_le (gap big) (Nat.mul_le_mul_right _ few)

def powers (n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => powers n k + (k+1)^n

/-- The last digit splits the inclusive budget into whole layers. -/
theorem slices (ws : List Nat) (a N : Nat) :
    powers ws.length N * (a+1)^ws.length ≤
      scale ws * count (a::ws) (N*(a+1)+1) := by
  induction N with
  | zero => simp [powers]
  | succ N ih =>
    have l := (volume ws ((N+1)*(a+1)+1) (by omega)).1
    have b := Nat.le_trans (Nat.pow_le_pow_left (Nat.le_succ _) _) l
    rw [Nat.mul_pow] at b
    have e : (N+1)*(a+1)-a = N*(a+1)+1 := by rw [Nat.succ_mul]; omega
    rw [powers, Nat.add_mul, Nat.add_comm,
      show count (a::ws) ((N+1)*(a+1)+1) =
        count ws ((N+1)*(a+1)+1) + count (a::ws) (N*(a+1)+1) by
          simp only [count, layers, e], Nat.mul_add]
    exact Nat.add_le_add b ih

theorem fixed_order (ws : List Nat) {a q N : Nat}
    (h : q*(a+1+mass ws)^ws.length < powers ws.length N * (a+1)^ws.length) :
    q * count (a::ws) (a+1) < count (a::ws) (N*(a+1)+1) := by
  have b := Nat.mul_le_mul_left q (volume ws (a+1) (by omega)).2
  rw [Nat.mul_left_comm] at b
  rw [show count (a::ws) (a+1) = count ws (a+1) by
      rw [count, layers, Nat.sub_self, layers, Nat.add_zero]]
  exact Nat.lt_of_mul_lt_mul_left
    (Nat.lt_of_le_of_lt b (Nat.lt_of_lt_of_le h (slices ws a N)))

def digits (p : Nat) : Nat → List Nat
  | 0 => []
  | m+1 => (p^m-1)::digits p m

theorem digit_length (p m : Nat) : (digits p m).length = m := by
  induction m <;> simp_all [digits]

theorem digit_mass {p : Nat} (hp : 1 < p) (m : Nat) :
    (p-1) * mass (digits p m) + 1 = p^m := by
  induction m with
  | zero => simp [digits, mass]
  | succ m ih =>
    have h : 0 < p^m := Nat.pow_pos (by omega)
    rw [digits, mass, Nat.sub_add_cancel h, Nat.mul_add, Nat.add_assoc, ih,
        Nat.pow_succ', Nat.sub_mul, Nat.one_mul, Nat.sub_add_cancel]
    exact Nat.le_mul_of_pos_left _ (by omega)

/-- No limit in p is needed. The prime bound is explicit. -/
theorem witt_fixed_order {p m N q : Nat} (hp : 1 < p) (few : q < powers m N)
    (large : (q+1)*m ≤ p-1) :
    ∀ J : Fin (p^count (digits p (m+1)) (N*p^m+1)) →
      Fin (p^(q*count (digits p (m+1)) (p^m))), ∃ x y, x ≠ y ∧ J x = J y := by
  intro J
  apply collision hp _ J
  have b := digit_mass hp m
  have a := Nat.mul_le_mul_right (mass (digits p m)) large
  have g := gap (q := q) (x := p^m) (n := m) (w := mass (digits p m)) (by omega)
  have h := Nat.lt_of_lt_of_le g (Nat.mul_le_mul_right _ few)
  have e : p^m-1+1 = p^m := Nat.sub_add_cancel (Nat.pow_pos (by omega))
  have t := fixed_order (digits p m) (a := p^m-1) (q := q) (N := N)
    (by rw [digit_length, e]; exact h)
  rw [e] at t
  exact t

/-- Strict count after adjoining a coordinate of weight one.
This sums all positive residual orders r - weight(column). -/
def residual (ws : List Nat) (r : Nat) := count (0::ws) r

theorem residual_step (ws : List Nat) (r : Nat) :
    residual ws (r+1) = count ws (r+1) + residual ws r := by
  simp only [residual, count, layers, Nat.sub_zero]

/-- A finite cutoff suffices for both determinant costs. The additive
overhead L may depend on an ideal membership witness. -/
theorem determinant_budget (ws : List Nat) {N z d : Nat}
    (hz : 0 < z)
    (hc : (d+1+mass ws)^(ws.length+1) <
      (N^(ws.length+1)+1)*z^(ws.length+1)) :
    residual ws d < (N^(ws.length+1)+1)*residual ws z ∧
    d*count ws (d+1) <
      (ws.length+1)*(N^(ws.length+1)+1)*residual ws z := by
  have l := (volume (0::ws) z hz).1
  rw [List.length_cons, scale, Nat.mul_one, ← residual] at l
  have u := Nat.lt_of_lt_of_le hc (Nat.mul_le_mul_left _ l)
  constructor
  · have a : (ws.length+1)*scale ws*residual ws d ≤ (d+1+mass ws)^(ws.length+1) := by
      cases d with
      | zero => simp [residual, count_zero]
      | succ d =>
        have b := (volume (0::ws) (d+1) (by omega)).2
        rw [mass, List.length_cons, scale, Nat.mul_one, ← residual, ← Nat.add_assoc] at b
        exact b
    have e := Nat.lt_of_le_of_lt a u
    rw [Nat.mul_left_comm (_^_+1)] at e
    exact Nat.lt_of_mul_lt_mul_left e
  · have a := Nat.mul_le_mul (show d ≤ d+1+mass ws by omega) (volume ws (d+1) (by omega)).2
    rw [← Nat.pow_succ', Nat.mul_left_comm d] at a
    have e := Nat.lt_of_le_of_lt a u
    rw [show (N^(ws.length+1)+1)*((ws.length+1)*scale ws*residual ws z) =
      scale ws*((ws.length+1)*(N^(ws.length+1)+1)*residual ws z) by
        simp only [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm]] at e
    exact Nat.lt_of_mul_lt_mul_left e

/-- Explicit slack. For a fixed a the intermediate ratio is N + 1/a.
The choice of a depends only on dimension and N, before fixing the prime. -/
theorem cutoff (ws : List Nat) {N a : Nat} (hn : 0 < N)
    (ha : (N^(ws.length+1)+1)*(ws.length+1)*2 < a) (L : Nat) :
    ∃ x, 0 < x ∧
      (N*(a*x)+x+L+1+mass ws)^(ws.length+1) <
        (N^(ws.length+1)+1)*(a*x)^(ws.length+1) := by
  let x := L+1+mass ws
  let k := ws.length+1
  let q := N^k
  have hx : 0 < x := by unfold x; omega
  refine ⟨x,hx,?_⟩
  have h : (q+1)*k*(x+x) < N*(a*x) := by
    rw [show x+x = 2*x by omega, ← Nat.mul_assoc]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ha hx) (Nat.le_mul_of_pos_left _ hn)
  have e := gap h
  have b := Nat.lt_of_mul_lt_mul_left (a := q)
    (b := (N*(a*x)+(x+x))^k) (c := (q+1)*(a*x)^k)
    (by rw [Nat.mul_left_comm q (q+1), show q*(a*x)^k = (N*(a*x))^k from
           (Nat.mul_pow N (a*x) k).symm]; exact e)
  rw [show N*(a*x)+x+L+1+mass ws = N*(a*x)+(x+x) by unfold x; omega]
  exact b

end WittWall
