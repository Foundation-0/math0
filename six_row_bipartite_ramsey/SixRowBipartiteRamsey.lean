import Init
set_option maxHeartbeats 4000000

abbrev C := Fin 6 → Bool
abbrev E := Fin 6 × Fin 6
def edges : List E :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),
   (2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]
def S {α : Type} (l : List α) (f : α → Nat) := (l.map f).sum
def N (w : List C) (e : E) (b : Bool) :=
  S w fun x => if x e.1 = b ∧ x e.2 = b then 1 else 0
def A (l : List E) (w : List C) (f : Nat → Nat) :=
  S l fun e => f (N w e true) + f (N w e false)
def cross (p : C) (e : E) := if p e.1 = p e.2 then 0 else 1
def cut (l : List E) (p : C) (w : List C) :=
  S l fun e => cross p e * N w e true
def mk (a b c d e f : Bool) : C := fun i =>
  match i.val with | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => f
theorem six {P : C → Prop} (h : ∀ a b c d e f, P (mk a b c d e f)) (x : C) : P x := by
  have t : mk (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = x := by
    funext i; revert i
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  rw [← t]; apply h

theorem width : ∀ p, S edges (cross p) ≤ 9 := by apply six; decide +kernel
theorem localBound : ∀ x p, 6 ≤ A edges [x] id ∧
    (A edges [x] id = 6 → cut edges p [x] % 2 = 0) := by
  apply six; intro a b c d e f; apply six
  revert a b c d e f; decide +kernel

theorem plus (l : List E) (p : C) (v w : List C) :
    A l (v ++ w) id = A l v id + A l w id ∧
    cut l p (v ++ w) = cut l p v + cut l p w := by
  induction l with
  | nil => simp [A, S, cut]
  | cons e l ih =>
    simp only [A, cut, S, N, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, id_eq, Nat.mul_add] at *
    omega

theorem mass (p : C) (w : List C) : 6*w.length ≤ A edges w id ∧
    (A edges w id = 6*w.length → cut edges p w % 2 = 0) := by
  induction w with
  | nil => simp [cut, N, S, edges]
  | cons x w ih =>
    obtain ⟨h,g⟩ := plus edges p [x] w
    rw [List.singleton_append] at h g
    have := localBound x p
    rw [List.length_cons, h, g]
    omega

def D (w : List C) (i : Fin 6) := S w fun x => (x i).toNat
def side (w : List C) : C := fun i => decide (D w i % 2 = 1)
theorem parity (w : List C) (e : E) :
    N w e false + D w e.1 + D w e.2 = w.length + N w e true := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    simp only [D, S, N, List.map_cons, List.sum_cons, List.length_cons] at *
    cases x e.1 <;> cases x e.2 <;> simp <;> omega

def over (q x : Nat) := x - q
theorem gap (w : List C) (q : Nat) (h : w.length % 2 = 1) (l : List E) :
    let c := S l (cross (side w))
    let r := cut l (side w) w
    let a := A l w id + l.length
    let b := 2*A l w (over q) + 2*q*l.length + c
    a + q*c ≤ b + r ∧ a + r ≤ b + q*c := by
  induction l with
  | nil => simp [A, S, cut]
  | cons e l ih =>
    have t := parity w e
    have u : cross (side w) e = 0 → (N w e true + N w e false) % 2 = 1 := by
      simp [cross, side]
      omega
    simp only [A, cut, S, over, List.map_cons, List.sum_cons, List.length_cons, id_eq,
      Nat.mul_add, Nat.mul_one] at ih ⊢
    have v : cross (side w) e = 0 ∨ cross (side w) e = 1 := by unfold cross; split <;> simp
    rcases v with v | v <;> rw [v] <;> simp only [Nat.mul_zero, Nat.zero_mul, Nat.mul_one,
      Nat.one_mul] <;> omega

theorem forced (w : List C) (q : Nat) (h : w.length = 5*q) (o : q%2 = 1) :
    4 ≤ A edges w (over q) := by
  have g := gap w q (by omega) edges
  have m := mass (side w) w
  have u := width (side w)
  rw [show edges.length = 15 by rfl] at g
  apply Nat.le_of_not_lt; intro e
  have v : S edges (cross (side w)) = 9 := by omega
  rw [v] at g
  omega

def Conv (f d : Nat → Nat) := (∀ i, f (i+1) = f i + d i) ∧
  ∀ i j, i ≤ j → d i ≤ d j
variable {f d : Nat → Nat}

theorem line (h : Conv f d) (q x : Nat) :
    f q + x*d (q-1) + over q x * (d q - d (q-1)) ≤ f x + q*d (q-1) := by
  have sl (i j : Nat) (a : i ≤ j) :
      f i + j*d i ≤ f j + i*d i ∧ ∀ k, j ≤ k+1 → f j + i*d k ≤ f i + j*d k := by
    induction a with
    | refl => exact ⟨Nat.le_refl _, fun _ _ => Nat.le_refl _⟩
    | @step j hj ih =>
      rw [h.1, Nat.succ_mul]
      constructor
      · have := h.2 i j hj
        omega
      · intro k hk
        rw [Nat.succ_mul]
        have := h.2 j k (by omega)
        have := ih.2 k (by omega)
        omega
  unfold over
  rcases Nat.le_total x q with a | a
  · rw [Nat.sub_eq_zero_of_le a, Nat.zero_mul, Nat.add_zero]
    exact (sl x q a).2 _ (by omega)
  · have u := (sl q x a).1
    have z := h.2 (q-1) q (by omega)
    rw [show d q = d (q-1) + (d q - d (q-1)) by omega, Nat.mul_add, Nat.mul_add] at u
    rw [Nat.sub_mul]
    have := Nat.mul_le_mul_right (d q - d (q-1)) a
    omega

theorem linesBound (h : Conv f d) (q : Nat) (w : List C) (l : List E) :
    let m := A l w id
    let z := A l w (over q)
    let r := l.length * (2*q)
    m ≤ r + z ∧ l.length*(2*f q) + m*d (q-1) + z*(d q - d (q-1)) ≤
      A l w f + r*d (q-1) := by
  induction l with
  | nil => simp [S, A]
  | cons e l ih =>
    have := line h q (N w e true)
    have := line h q (N w e false)
    simp only [A, S, List.map_cons, List.sum_cons, List.length_cons, id_eq, Nat.succ_mul,
      Nat.add_mul, over] at *
    omega

def value (n : Nat) (f : Nat → Nat) :=
  let q := n/5
  let r := 6*(n%5)
  if n%10 = 5 then 4*f (q-1) + 22*f q + 4*f (q+1)
  else (30-r)*f q + r*f (q+1)

theorem lower (h : Conv f d) (w : List C) : value w.length f ≤ A edges w f := by
  let q := w.length/5
  let r := 6*(w.length%5)
  have m := (mass (fun _ => false) w).1
  have g := linesBound h q w edges
  rw [show edges.length = 15 by rfl] at g
  have u := Nat.mul_le_mul_right (d (q-1)) m
  have z := h.2 (q-1) q (by omega)
  change (if w.length%10 = 5 then 4*f (q-1) + 22*f q + 4*f (q+1)
          else (30-r)*f q + r*f (q+1)) ≤ _
  rw [h.1 q]
  split
  · have v := Nat.mul_le_mul_right (d q - d (q-1)) (forced w q (by omega) (by omega))
    have t := h.1 (q-1)
    rw [show q-1+1 = q by omega] at t
    rw [show 6*w.length = 15*(2*q) by omega] at u
    rw [Nat.mul_sub] at v
    omega
  · have v := Nat.mul_le_mul_right (d q - d (q-1))
      (show r ≤ A edges w (over q) by omega)
    rw [show 6*w.length = 15*(2*q)+r by omega, Nat.add_mul] at u
    rw [Nat.mul_sub] at v
    rw [Nat.sub_mul, Nat.mul_add]
    have := Nat.mul_le_mul_right (f q) (show r ≤ 30 by omega)
    omega

def cols (l : List Nat) : List C := l.map fun x i => x.testBit i.val
def block := cols [7,41,50,28,11,21,49,38,26,44]
def rest (s : Nat) := if s < 5 then block.take s else
  if s = 5 then cols [7,11,21,50,44] else block.drop (10-s)
def build (a s : Nat) := (List.replicate a block).flatten ++ rest s

theorem small (g : Nat → Nat) : ∀ s : Fin 10, A edges (rest s) g = value s g := by
  have t (w : List C) (e : E) (b : Bool) (k : Nat) (h : N w e b = k) : g (N w e b) = g k := congrArg g h
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, Fin.val_succ, Fin.val_zero]
  repeat' apply And.intro
  all_goals
    simp (disch := decide +kernel) [A, S, edges, value, fun w e b => t w e b 0,
      fun w e b => t w e b 1, fun w e b => t w e b 2] <;> omega

theorem attain (n : Nat) (f : Nat → Nat) :
    (build (n/10) (n%10)).length = n ∧ A edges (build (n/10) (n%10)) f = value n f := by
  let s : Fin 10 := ⟨n%10, by omega⟩
  let a := n/10
  have hs : s.val = n%10 := rfl
  have size : ∀ i : Fin 10, (rest i).length = i.val := by decide +kernel
  have inc : ∀ e ∈ edges, ∀ b, N block e b = 2 := by decide +kernel
  have step (e : E) (he : e ∈ edges) (b : Bool) (k : Nat) :
      N (build k s) e b = 2*k + N (rest s) e b := by
    induction k with
    | zero => simp [build]
    | succ k ih =>
      have t (x y : List C) : N (x ++ y) e b = N x e b + N y e b := by simp [N, S]
      rw [show build (k+1) s = block ++ build k s by simp [build, List.replicate_succ], t, inc e he b, ih]
      omega
  constructor
  · change (build a s).length = n
    unfold build
    rw [List.length_append, List.length_flatten, List.map_replicate, List.sum_replicate_nat,
      show block.length = 10 by rfl, size]
    omega
  · have ht : A edges (build a s) f = A edges (rest s) (fun x => f (2*a+x)) := by
      unfold A S
      congr 1; apply List.map_congr_left; intro e he
      rw [step e he, step e he]
    rw [ht, small]
    unfold value; dsimp only
    rw [show s.val % 10 = n%10 by omega, show s.val % 5 = n%5 by omega,
      show 2*a+s.val/5 = n/5 by omega, show 2*a+(s.val/5+1) = n/5+1 by omega]
    split
    · rw [show 2*a+(s.val/5-1) = n/5-1 by omega]
    · rfl

def bin : Nat → Nat → Nat
  | 0, _ => 1
  | _+1, 0 => 0
  | t+1, x+1 => bin (t+1) x + bin t x

def Exact (n : Nat) (f : Nat → Nat) : Prop :=
    let w := build (n/10) (n%10)
    w.length = n ∧ A edges w f = value n f ∧
    ∀ v : List C, v.length = n → value n f ≤ A edges v f

theorem sharp (n : Nat) (h : Conv f d) : Exact n f :=
  ⟨(attain n f).1, (attain n f).2, fun v hv => hv ▸ lower h v⟩

theorem ramsey (n t : Nat) : Exact n (bin (t+1)) := by
  apply sharp (d := bin t)
  refine ⟨fun i => by rw [bin], ?_⟩
  intro i j h
  induction h with
  | refl => exact Nat.le_refl _
  | @step j hj ih => cases t <;> simp only [bin] at * <;> omega
