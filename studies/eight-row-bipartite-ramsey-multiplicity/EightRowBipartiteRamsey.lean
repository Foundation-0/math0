-- Eight.lean
import Init
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {α β : Type}
def B : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | x+1, t+1 => B x (t+1) + B x t
theorem one (x) : B x 1 = x := by induction x <;> simp [B, *]
def S (l : List α) (f : α → Nat) := (l.map f).sum
theorem add (l : List α) (f g : α → Nat) :
    S l (fun i => f i + g i) = S l f + S l g := by
  induction l <;> simp_all [S] <;> omega
theorem mul (l : List α) (f : α → Nat) (k : Nat) :
    S l (fun i => f i * k) = S l f * k := by
  induction l <;> simp_all [S, Nat.add_mul]
theorem con (l : List α) (k : Nat) : S l (fun _ => k) = l.length * k := by
  induction l <;> simp_all [S, Nat.succ_mul, Nat.add_comm]
theorem mono {l : List α} {f g : α → Nat} (h : ∀ i ∈ l, f i ≤ g i) : S l f ≤ S l g := by
  induction l <;> simp_all [S] <;> omega
theorem swap (x : List α) (y : List β) (f : α → β → Nat) :
    S x (fun i => S y (f i)) = S y (fun j => S x (fun i => f i j)) := by
  induction x with
  | nil => simp [show ∀ g : α → Nat, S [] g = 0 by intros; rfl, con]
  | cons a l ih =>
    simp only [show ∀ (b : α) L g, S (b::L) g = g b + S L g by intros; rfl, add, ih]
def P : List α → List (α × α)
  | [] => []
  | i::l => l.map (i, ·) ++ P l
def I (b : Bool) := if b then 1 else 0
theorem two (l : List α) (f : α → Bool) :
    B (S l (fun i => I (f i))) 2 = S (P l) (fun p => I (f p.1 && f p.2)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    unfold S at *
    cases h : f a <;> simp [P, h, I, Function.comp_def, Nat.add_comm 1, B, one, List.sum_append] at *
    all_goals have hz : (l.map (fun _ => 0)).sum = 0 := by simpa [S] using con l 0
    all_goals omega
def W (x : List α) (y : List β) (f : α → β → Bool) :=
  (P y).map fun p => S x fun i => I (f i p.1 && f i p.2)
def L (x : List α) (y : List β) (f : α → β → Bool) :=
  W x y f ++ W x y (fun i j => !(f i j))
theorem smap (x : List α) (f : α → β) (g : β → Nat) :
    S (x.map f) g = S x (fun a => g (f a)) := by simp [S, Function.comp_def]
theorem app (x y : List α) (f : α → Nat) : S (x ++ y) f = S x f + S y f := by
  simp [S, List.sum_append]
theorem dual (x : List α) (y : List β) (f : α → β → Bool) :
    S (W x y f) (B · 2) = S (W y x (fun j i => f i j)) (B · 2) := by
  simp only [W, smap, two]
  rw [swap]
  simp [Bool.and_left_comm, Bool.and_comm]
def splitMin (n : Nat) := B (n/2) 2 + B (n-n/2) 2
theorem balance (l : List α) (h : l.length ≤ 8) (f : α → Bool) :
    splitMin l.length ≤ S (P l) (fun p => I (f p.1 == f p.2)) := by
  have e : ∀ a b, I (a == b) = I (a && b) + I (!a && !b) := by decide
  have d : S l (fun i => I (f i)) + S l (fun i => I (!f i)) = l.length := by
    rw [← add]; simp only [show ∀ a, I a + I (!a) = 1 by decide, con, Nat.mul_one]
  simp only [e, add, ← two l f, ← two l (fun i => !f i)]
  have z : ∀ a b : Fin 9, a.val + b.val ≤ 8 →
      splitMin (a.val + b.val) ≤ B a.val 2 + B b.val 2 := by decide +kernel
  rw [← d]
  exact z ⟨S l (fun i => I (f i)), by omega⟩ ⟨S l (fun i => I (!f i)), by omega⟩ (by simp; omega)
theorem mass (x : List α) (y : List β) (f : α → β → Bool) (h : y.length ≤ 8) :
    x.length * splitMin y.length ≤ S (L x y f) id := by
  have e : ∀ a b, I (a == b) = I (a && b) + I (!a && !b) := by decide
  simp only [L, app, W, smap, id_eq]
  rw [← add, ← con]
  simp only [← add, ← e]
  rw [swap]
  exact mono fun i _ => balance y h (f i)
abbrev Grid := List (Nat → Bool)
def rows := List.range 8
def loads (x : Grid) := L x rows (fun i j => i j)
def over (c v : Nat) := v - c
theorem size (x) : (loads x).length = 56 := by
  simp only [loads, L, W, List.length_append, List.length_map]; decide
theorem basic (x) : 12 * x.length ≤ S (loads x) id := by
  rw [Nat.mul_comm]; exact mass x rows (fun i j => i j) (by decide)
theorem oddBound (x : Grid) (h : x.length % 2 = 1) (c : Nat) :
    S (loads x) id + 12 ≤ 56*c + S (loads x) (over c)*2 := by
  let d := fun j => S x (fun i => I (i j))
  let sign := fun j => decide (2*d j > x.length)
  let r := fun p : Nat × Nat => S x (fun i => I (i p.1 && i p.2))
  let b := fun p : Nat × Nat => S x (fun i => I (!i p.1 && !i p.2))
  have point (p : Nat × Nat) : r p + b p + I (sign p.1 == sign p.2) ≤
      c*2 + (over c (r p) + over c (b p))*2 := by
    have eq : d p.1 + d p.2 + b p = r p + x.length := by
      have e : ∀ a b, I a + I b + I (!a && !b) = I (a && b) + 1 := by decide
      unfold d r b; simp only [← add, e]; rw [add, con, Nat.mul_one]
    simp only [I, sign, beq_iff_eq, decide_eq_decide, over]
    split <;> omega
  have u := mono (l := P rows) fun p _ => point p
  simp only [add, con, mul, show (P rows).length = 28 by decide] at u
  have v : 12 ≤ S (P rows) (fun p => I (sign p.1 == sign p.2)) :=
    balance rows (by decide) sign
  simp only [loads, L, W, app, smap, id_eq]
  unfold r b at u
  omega
def small (n : Nat) := 8 * splitMin n - 2 * B n 2
def copies (t : Nat) (x : Grid) := S (loads x) (B · (t+2))
theorem tiny (x : Grid) (h : x.length < 8) : small x.length ≤ copies 0 x := by
  let f := fun j (i : Nat → Bool) => i j
  have m : 8 * splitMin x.length ≤ S (L rows x f) id := mass rows x f (by omega)
  have line (a : Nat) : id a ≤ B a 2 + 1 := by
    induction a with
    | zero => decide
    | succ a ih => simp only [id_eq, B, one] at *; omega
  have u := mono (l := L rows x f) fun i _ => line i
  have len (l : Grid) : (P l).length = B l.length 2 := by
    induction l <;> simp [P, B, one, *] <;> omega
  rw [add, con, Nat.mul_one] at u
  simp only [L, app, W, List.length_append, List.length_map, len] at m u
  unfold copies loads L
  rw [app, dual, dual x rows (fun i j => !i j)]
  simp only [W, f, small] at *
  omega
theorem up {a b : Nat} (t) (h : a ≤ b) : B a t ≤ B b t := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => cases t <;> simp only [B] at * <;> omega
theorem tangent (a x t) : B a (t+1) + x * B a t ≤ B x (t+1) + a * B a t := by
  rcases Nat.le_total a x with h | h
  · induction h with
    | refl => exact Nat.le_refl _
    | @step b h ih => rw [Nat.succ_mul, B]; have := up t h; omega
  · induction h with
    | refl => exact Nat.le_refl _
    | @step b h ih =>
      rw [B, Nat.succ_mul]
      have w := up t (Nat.le_succ b)
      have u := Nat.mul_le_mul_left (b-x) w
      rw [Nat.sub_mul, Nat.sub_mul] at u
      have v := Nat.mul_le_mul_right (B b t) h
      have v' := Nat.mul_le_mul_right (B b.succ t) h
      omega
def floorCost (a t x : Nat) := B a (t+1+1) + x * B a (t+1) + over (a+1) x * B a t
theorem support (a t x) : floorCost a t x ≤ B x (t+1+1) + a * B a (t+1) := by
  unfold floorCost over
  rcases Nat.le_total x (a+1) with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.zero_mul, Nat.add_zero]; exact tangent a x (t+1)
  have z := tangent (a+1) x (t+1)
  rw [B, B, Nat.mul_add, Nat.mul_add, Nat.succ_mul] at z
  rw [Nat.sub_mul]
  have := Nat.mul_le_mul_right (B a t) h
  omega
theorem tight {a x : Nat} (t) (h : a ≤ x ∧ x ≤ a+2) :
    floorCost a t x = B x (t+1+1) + a * B a (t+1) := by
  rcases (show x = a ∨ x = a+1 ∨ x = a+2 by omega) with rfl|rfl|rfl <;>
    simp [floorCost, over, B, Nat.succ_mul] <;> omega
def base (n : Nat) := 3*n/14 - (if n%14 = 5 then 1 else 0)
def extra (n : Nat) := if n%14 = 5 then 8 else if n%14 = 9 then 4 else 0
def value (n t : Nat) :=
  let a := base n
  56*B a (t+1+1) + (12*n-56*a)*B a (t+1) + extra n*B a t
def score (n t : Nat) := if n < 8 then small n * B 0 t else value n t
def profile (x : Grid) (n : Nat) := x.length == n && S (loads x) id == 12*n &&
  S (loads x) (over (base n+1)) == extra n &&
  (loads x).all (fun i => decide (base n ≤ i ∧ i ≤ base n+2))
theorem large (x : Grid) (n t) (hn : x.length = n) :
    value n t ≤ copies t x ∧ (profile x n → copies t x = value n t) := by
  let a := base n
  have m := basic x
  rw [hn] at m
  have e : extra n ≤ S (loads x) (over (a+1)) := by
    by_cases h : n%14 = 5 ∨ n%14 = 9
    · have p := oddBound x (by omega) (a+1)
      have r : 2 * extra n + 56*(a+1) = 12*n+12 := by
        unfold extra a base; rcases h with h|h <;> simp [h] <;> omega
      omega
    unfold extra; split; · omega
    split <;> omega
  have q := mono (l := loads x) fun i _ => support a t i
  unfold floorCost at q
  simp only [add, con, mul, size, ← Nat.mul_assoc] at q
  unfold id at m
  have g := Nat.mul_le_mul_right (B a (t+1)) m
  have j := Nat.mul_le_mul_right (B a t) e
  have w : 56*a ≤ 12*n := by unfold a base; split <;> omega
  have v := Nat.mul_le_mul_right (B a (t+1)) w
  change _ ≤ S (loads x) (B · (t+1+1)) ∧ _
  unfold value
  simp only [Nat.sub_mul]
  constructor
  · unfold a at *; omega
  intro h
  simp only [profile, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  have u := mono (l := loads x) fun i hi => Nat.le_of_eq (tight t (h.2 i hi)).symm
  unfold floorCost at u
  simp only [add, con, mul, size, ← Nat.mul_assoc] at u
  change S (loads x) (B · (t+1+1)) = _
  unfold a at *
  have r := h.1.1.2
  unfold id at r
  rw [r, h.1.2] at u
  omega
def seed (n : Nat) : Grid :=
  let data : List (List Nat) := [[],[15],[90,165],[83,156,224],[47,83,156,224],[23,105,170,204,240],[199,43,53,90,156,224],
  [39,58,75,85,150,169,204],[27,46,86,101,156,163,201,240],
  [15,51,92,101,106,150,153,172,195],[27,46,53,86,105,156,163,197,202,240],
  [23,29,46,78,105,114,139,163,180,197,216],[27,46,53,83,92,102,156,163,169,197,202,240],
  [15,53,58,86,89,99,108,150,153,163,172,197,202],
  [27,46,53,83,92,102,105,135,156,169,178,197,202,240],
  [30,39,45,51,78,85,89,106,139,141,150,184,195,228,240],
  [27,30,46,53,83,92,102,105,135,156,163,169,197,202,240,240],
  [30,43,53,54,71,75,89,108,120,142,149,153,163,172,197,210,226],
  [27,46,53,78,83,89,102,105,116,135,156,156,163,169,178,197,202,240],
  [15,29,45,46,51,75,86,86,113,120,153,154,163,166,180,195,197,204,232],
  [27,46,53,53,58,71,83,92,102,105,141,147,156,166,169,197,202,202,240,240],
  [27,29,30,46,53,71,71,105,106,116,120,142,153,163,163,172,180,197,201,210,210]]
  data[n]!.map Nat.testBit
theorem shift {y : Grid} (x : Grid) (z : (loads y).all (fun i => i == 3)) :
    loads (y ++ x) = (loads x).map (3+·) := by
  simp only [loads, L, W, List.map_append, List.map_map, Function.comp_def, app]
  have cat {a b c d : List Nat} (h : a = c) (g : b = d) : a ++ b = c ++ d := by rw [h,g]
  apply cat
  all_goals
    apply List.map_congr_left
    intro p hp
    apply congrArg (· + _)
    apply eq_of_beq
    apply List.all_eq_true.mp z
    simp only [loads, L, W, List.mem_append, List.mem_map]
  · exact .inl ⟨p,hp,rfl⟩
  · exact .inr ⟨p,hp,rfl⟩
theorem starts : ∀ i : Fin 14, profile (seed (i.val+8)) (i.val+8) := by decide +kernel
theorem shorts : ∀ i : Fin 8, (seed i.val).length = i.val ∧ copies 0 (seed i.val) = small i.val ∧
    (loads (seed i.val)).all (fun x => decide (x ≤ 2)) := by decide +kernel
theorem extend {x n} (h : profile x n) : profile (seed 14 ++ x) (14+n) := by
  have a : base (14+n) = 3 + base n := by
    unfold base; rw [Nat.add_mod_left]; split <;> omega
  have b : extra (14+n) = extra n := by unfold extra; rw [Nat.add_mod_left]
  simp only [profile, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h ⊢
  rw [List.length_append, show (seed 14).length = 14 by decide, h.1.1.1, shift (y := seed 14) x (by decide +kernel), smap, smap, a, b]
  have d : ∀ i, over (3 + base n + 1) (3+i) = over (base n+1) i := by
    intro i; unfold over; omega
  simp only [id_eq, d, h.1.2]
  rw [add (loads x) (fun _ => 3) (fun i => i), con, size]
  have m := h.1.1.2
  unfold id at m
  refine ⟨⟨⟨trivial, by omega⟩, trivial⟩, ?_⟩
  intro i hi
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
  have := h.2 j hj; omega
def build (n : Nat) : Grid :=
  if n < 22 then seed n else seed 14 ++ build (n-14)
theorem good (n : Nat) (h : 8 ≤ n) : profile (build n) n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [build]; split
    · have z := starts ⟨n-8, by omega⟩
      simpa [Nat.sub_add_cancel h] using z
    · have z := extend (ih (n-14) (by omega) (by omega))
      rwa [Nat.add_sub_of_le (show 14 ≤ n by omega)] at z
theorem exactEight (n t : Nat) : (build n).length = n ∧ copies t (build n) = score n t ∧
    ∀ x : Grid, x.length = n → score n t ≤ copies t x := by
  unfold score; split
  · rename_i h
    rw [build, ite_eq_left (show n < 22 by omega)]
    obtain ⟨l, m, u⟩ := shorts ⟨n,h⟩
    refine ⟨l, ?_⟩
    cases t with
    | zero =>
      simp only [B, Nat.mul_one]
      exact ⟨m, fun x hx => hx ▸ tiny x (by omega)⟩
    | succ t =>
      simp only [B, Nat.mul_zero, Nat.zero_le, implies_true, and_true]
      apply Nat.eq_zero_of_le_zero
      rw [show 0 = S (loads (seed n)) (fun _ => 0) by rw [con, Nat.mul_zero]]
      apply mono
      intro i hi
      have : i ≤ 2 := of_decide_eq_true (List.all_eq_true.mp u i hi)
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;> simp [B]
  · have p := good n (by omega)
    have l := p
    simp only [profile, Bool.and_eq_true, beq_iff_eq] at l
    exact ⟨l.1.1.1, (large _ n t l.1.1.1).2 p, fun x hx => (large x n t hx).1⟩
#print axioms exactEight
