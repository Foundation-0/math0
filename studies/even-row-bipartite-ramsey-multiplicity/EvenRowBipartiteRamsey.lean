import Init

/-!
# Bipartite Ramsey multiplicity with an even number of rows

A grid is a list of columns, with red encoded by true. Rows are numbered
0 through 2k−1. Repeated columns are permitted. The parameter t in copies
denotes a target size of t+2. The binomial coefficient B is defined by Pascal
recursion. Every seed is checked by kernel reduction.

* EvenRows.formulaBound gives the unconditional lower bound for arbitrary k.
* EvenRows.iffProfile detects sharpness from the rectangle count when a > 0.
* EvenRows.residueBound proves the explicit correction for n ≡ 4j+1.
* EvenRows.boundaryObstruction proves strictness at width 2k−1 for k ≥ 4.
* EvenRows.extendLaw propagates sharpness by any uniform period block.
* Ten.exactTenAll handles every width, Twelve.exactTwelve handles n ≥ 12,
  and Fourteen.exactFourteen handles n ≥ 14 except n = 17.
* Each optimal_iff characterizes rectangle minimizers in the stated range.
-/

/- Shared basic lemmas adapted from the eight-row study (EightRowBipartiteRamsey.lean). -/
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
namespace EvenRows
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
def over (c v : Nat) := v - c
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

theorem sharp_tangent (k a : Nat) :
    B k 2 + a*k + (k-a) ≤ B a 2 + k*k := by
  by_cases h : k ≤ a
  · have t := tangent k a 1
    rw [one, show 1+1 = (2 : Nat) by rfl] at t
    omega
  cases k with
  | zero => omega
  | succ d =>
    have t := tangent d a 1
    rw [one, show 1+1 = (2 : Nat) by rfl] at t
    rw [B, one, Nat.mul_succ, Nat.succ_mul d (d+1), Nat.mul_succ]
    rw [show 1+1 = (2 : Nat) by rfl]
    omega

theorem split_even {a b k : Nat} (h : a+b = k+k) :
    B k 2 + B k 2 ≤ B a 2 + B b 2 ∧ (B k 2 + B k 2 = B a 2 + B b 2 → a = k) := by
  have t := sharp_tangent k a
  have u := sharp_tangent k b
  have e := congrArg (· * k) h
  simp only [Nat.add_mul] at e
  omega

def wt (l : List α) (f : α → Bool) := S l fun i => I (f i)
def same (f : α → Bool) (p : α × α) := I (f p.1 == f p.2)
def massK (k : Nat) := B k 2 + B k 2
def slots (k : Nat) := B (k+k) 2 + B (k+k) 2

theorem wt_sum (l : List α) (f : α → Bool) :
    wt l f + wt l (fun i => !f i) = l.length := by
  unfold wt
  rw [← add]; simp only [show ∀ a, I a + I (!a) = 1 by decide, con, Nat.mul_one]

theorem balance {l : List α} {k : Nat} (h : l.length = k+k) (f : α → Bool) :
    massK k ≤ S (P l) (same f) ∧
      (massK k = S (P l) (same f) → wt l f = k) := by
  have e : ∀ a b, I (a == b) = I (a && b) + I (!a && !b) := by decide
  unfold same
  simp only [massK, e, add, ← two l f, ← two l (fun i => !f i)]
  exact split_even ((wt_sum l f).trans h)

theorem rigid {l : List α} {f g : α → Nat} (h : ∀ i ∈ l, f i ≤ g i)
    (e : S l f = S l g) : ∀ i ∈ l, f i = g i := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have hl : ∀ i ∈ l, f i ≤ g i := fun i hi => h i (by simp [hi])
    have u := mono hl
    change f a + S l f = g a + S l g at e
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · omega
    · exact ih hl (by omega) i hi

theorem lenP (l : List α) : (P l).length = B l.length 2 := by
  induction l <;> simp [P, B, one, *] <;> omega

theorem mass (x : List α) (y : List β) (f : α → β → Bool)
    {k : Nat} (h : y.length = k+k) :
    x.length * massK k ≤ S (L x y f) id ∧
    (x.length * massK k = S (L x y f) id → ∀ i ∈ x, wt y (f i) = k) := by
  have e : ∀ a b, I (a == b) = I (a && b) + I (!a && !b) := by decide
  simp only [L, app, W, smap, id_eq]
  rw [← add, ← con]
  simp only [← add, ← e]
  rw [swap]
  have u : ∀ i ∈ x, massK k ≤ S (P y) (same (f i)) :=
    fun i _ => (balance h (f i)).1
  exact ⟨mono u, fun z i hi => (balance h (f i)).2 (rigid u z i hi)⟩

theorem bin_add (a b : Nat) : B (a+b) 2 = B a 2 + B b 2 + a*b := by
  induction b with
  | zero => simp [B]
  | succ b ih =>
    rw [Nat.add_succ, B, one, ih, B, one, Nat.mul_succ]
    rw [show 1+1 = (2 : Nat) by rfl]
    omega

def cross (f : α → Bool) (p : α × α) := I (!(f p.1 == f p.2))

theorem cross_count (l : List α) (f g : α → Bool) :
    S (P l) (fun p => I (f p.1 && f p.2) * cross g p) =
      wt l (fun i => f i && g i) * wt l (fun i => f i && !g i) := by
  let a := fun i => f i && g i
  let b := fun i => f i && !g i
  have e : wt l a + wt l b = wt l f := by
    unfold wt a b
    rw [← add]
    simp only [show ∀ u v, I (u && v) + I (u && !v) = I u by decide]
  have u := bin_add (wt l a) (wt l b)
  rw [e] at u
  have pt : ∀ w x y z, I (w && x) =
      I (w && y && (x && z)) + I (w && !y && (x && !z)) +
      I (w && x) * I (!(y == z)) := by decide
  unfold wt a b at u
  rw [two, two, two] at u
  have eq := congrArg (S (P l)) (funext fun p : α × α => pt (f p.1) (f p.2) (g p.1) (g p.2))
  simp only [add] at eq
  unfold cross wt
  dsimp only at u ⊢
  omega

theorem cut_even (l : List α) (f g : α → Bool) (h : wt l f % 2 = 1) :
    S (P l) (fun p => I (f p.1 && f p.2) * cross g p) % 2 = 0 := by
  rw [cross_count, Nat.mul_mod]
  have e : wt l (fun i => f i && g i) + wt l (fun i => f i && !g i) = wt l f := by
    unfold wt
    rw [← add]
    simp only [show ∀ u v, I (u && v) + I (u && !v) = I u by decide]
  rcases (show wt l (fun i => f i && g i) % 2 = 0 ∨
      wt l (fun i => f i && !g i) % 2 = 0 by omega) with w|w <;> simp [w]

theorem even_sum {l : List α} {f : α → Nat} (h : ∀ i ∈ l, f i % 2 = 0) :
    S l f % 2 = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have u := h a (by simp)
    have v := ih (fun i hi => h i (by simp [hi]))
    change (f a + S l f) % 2 = 0
    omega

theorem cut_odd {l : List α} {k : Nat} (g : α → Bool) (h : l.length = k+k)
    (hk : k % 2 = 1) (w : wt l g = k) :
    S (P l) (cross g) % 2 = 1 := by
  have e := cross_count l (fun _ => true) g
  simp only [Bool.true_and, show I true = 1 by decide, Nat.one_mul] at e
  have d := wt_sum l g
  have v : wt l (fun i => !g i) = k := by omega
  unfold cross
  unfold cross at e
  rw [e, v, show wt l (fun i => g i) = k from w, Nat.mul_mod, hk]

theorem incompatible {x : List α} {y : List β} (f : α → β → Bool) (g : β → Bool)
    {k m : Nat} (h : y.length = k+k) (hk : k%2 = 1) (hm : m%2 = 1)
    (c : ∀ i ∈ x, wt y (f i) = k) (w : wt y g = k)
    (e : ∀ p ∈ P y, g p.1 ≠ g p.2 → S x (fun i => I (f i p.1 && f i p.2)) = m) :
    False := by
  have d : S (P y) (fun p => S x (fun i => I (f i p.1 && f i p.2)) * cross g p) =
      S (P y) (cross g) * m := by
    rw [← mul]
    unfold S
    apply congrArg List.sum
    apply List.map_congr_left
    intro p hp
    by_cases u : g p.1 = g p.2
    · simp [cross, u, I]
    · rw [show (x.map (fun i => I (f i p.1 && f i p.2))).sum = m from e p hp u, Nat.mul_comm]
  simp only [← mul x] at d
  rw [swap] at d
  have z := even_sum (l := x) (fun i hi => cut_even y (f i) g (by rw [c i hi, hk]))
  rw [d, Nat.mul_mod, hm, cut_odd g h hk w] at z
  contradiction

def bump (k m : Nat) := if k % 2 = 1 ∧ m % 2 = 1 then 2 else 0

theorem oddBound (x : List α) (y : List β) (f : α → β → Bool)
    {k : Nat} (h : y.length = k+k) (hn : x.length % 2 = 1) (m : Nat) :
    x.length * massK k + massK k + bump k m ≤
      slots k * m + S (L x y f) (over m)*2 := by
  let d := fun j => S x (fun i => I (f i j))
  let g := fun j => decide (2*d j > x.length)
  let r := fun p : β × β => S x (fun i => I (f i p.1 && f i p.2))
  let b := fun p : β × β => S x (fun i => I (!f i p.1 && !f i p.2))
  let left := fun p => r p + b p + same g p
  let right := fun p => m*2 + (over m (r p) + over m (b p))*2
  have pt (p : β × β) (_ : p ∈ P y) : left p ≤ right p := by
    have eq : d p.1 + d p.2 + b p = r p + x.length := by
      have e : ∀ a b, I a + I b + I (!a && !b) = I (a && b) + 1 := by decide
      unfold d r b; simp only [← add, e]; rw [add, con, Nat.mul_one]
    simp only [left, right, same, I, g, beq_iff_eq, decide_eq_decide, over]
    split <;> omega
  have el : S (P y) left = S (L x y f) id + S (P y) (same g) := by
    unfold left r b
    simp only [add, L, app, W, smap, id_eq]
  have er : S (P y) right = slots k * m + S (L x y f) (over m)*2 := by
    unfold right r b
    simp only [add, con, mul, lenP, h, slots, L, app, W, smap, Nat.add_mul, ← Nat.mul_assoc]
    omega
  have u := mono pt
  obtain ⟨v,vc⟩ := balance h g
  obtain ⟨z,zc⟩ := mass x y f h
  unfold bump
  split
  · rename_i par
    have evenK : massK k % 2 = 0 := by unfold massK; omega
    have evenN : slots k % 2 = 0 := by unfold slots; omega
    have e1 : x.length * massK k % 2 = 0 := by rw [Nat.mul_mod, evenK]; simp
    have e2 : slots k * m % 2 = 0 := by rw [Nat.mul_mod, evenN]; simp
    by_cases he : x.length * massK k + massK k = S (P y) right
    · exfalso
      apply incompatible (x := x) f g h par.1 par.2 (zc (by omega)) (vc (by omega))
      intro p hp hg
      have q := rigid pt (by omega) p hp
      have s : same g p = 0 := by simp [same, hg, I]
      unfold left right over at q
      rw [s] at q
      change r p = m
      omega
    · omega
  · omega

abbrev Grid := List (Nat → Bool)
def rows (k : Nat) := List.range (k+k)
def loads (k : Nat) (x : Grid) := L x (rows k) (fun i j => i j)
def copies (k t : Nat) (x : Grid) := S (loads k x) (B · (t+1+1))

theorem size (k x) : (loads k x).length = slots k := by
  simp only [loads, rows, L, W, List.length_append, List.length_map, lenP, List.length_range, slots]

def value (k n a e t : Nat) :=
  slots k * B a (t+1+1) + (n * massK k - slots k * a)*B a (t+1) + e*B a t

def profile (k n a e : Nat) (x : Grid) := x.length == n &&
    S (loads k x) id == n * massK k && S (loads k x) (over (a+1)) == e &&
    (loads k x).all (fun i => decide (a ≤ i ∧ i ≤ a+2))

/-- At any anchor a with aN ≤ nK, choose e=0 or, for odd n,
    e=((n+1)K + bump(k,a+1) - (a+1)N)/2, with natural subtraction. -/
theorem universal (k n a e t : Nat) (ha : slots k * a ≤ n * massK k)
    (he : e = 0 ∨ (n%2 = 1 ∧ slots k * (a+1) + e*2 ≤ n * massK k + massK k + bump k (a+1)))
    (x : Grid) (hn : x.length = n) :
    value k n a e t ≤ copies k t x ∧ (profile k n a e x → copies k t x = value k n a e t) := by
  have m : x.length * massK k ≤ S (loads k x) id :=
    (mass x (rows k) (fun i j => i j) (List.length_range)).1
  rw [hn] at m
  have ex : e ≤ S (loads k x) (over (a+1)) := by
    rcases he with h|⟨ho,h⟩
    · omega
    have u := oddBound x (rows k) (fun i j => i j) (k := k) List.length_range
      (by omega) (a+1)
    rw [hn] at u
    unfold loads
    omega
  have q := mono (l := loads k x) fun i _ => support a t i
  unfold floorCost at q
  simp only [add, con, mul, size, ← Nat.mul_assoc] at q
  unfold id at m
  have g := Nat.mul_le_mul_right (B a (t+1)) m
  have j := Nat.mul_le_mul_right (B a t) ex
  have v := Nat.mul_le_mul_right (B a (t+1)) ha
  unfold value copies
  simp only [Nat.sub_mul]
  constructor
  · omega
  intro h
  simp only [profile, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  have u := mono (l := loads k x) fun i hi => Nat.le_of_eq (tight t (h.2 i hi)).symm
  unfold floorCost at u
  simp only [add, con, mul, size, ← Nat.mul_assoc] at u
  have r := h.1.1.2
  unfold id at r
  rw [r, h.1.2] at u
  omega

theorem shift {k d : Nat} {y : Grid} (x : Grid) (z : (loads k y).all (fun i => i == d)) :
    loads k (y ++ x) = (loads k x).map (d+·) := by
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

theorem extend {k n a e d r : Nat} {y x : Grid} (h : profile k n a e x)
    (l : y.length = r) (z : (loads k y).all (fun i => i == d))
    (u : slots k * d = r * massK k) :
    profile k (r+n) (d+a) e (y++x) := by
  simp only [profile, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h ⊢
  rw [List.length_append, l, h.1.1.1, shift x z, smap, smap]
  have t : ∀ i, over (d + a + 1) (d+i) = over (a+1) i := by
    intro i; unfold over; omega
  simp only [id_eq, t, h.1.2]
  rw [add (loads k x) (fun _ => d) (fun i => i), con, size, u, Nat.add_mul]
  have m := h.1.1.2
  unfold id at m
  refine ⟨⟨⟨trivial, by omega⟩, trivial⟩, ?_⟩
  intro i hi
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
  have := h.2 j hj; omega

end EvenRows

namespace EvenRows

def anchor (k n : Nat) :=
  let q := n * massK k / slots k
  if n%2 = 1 ∧ n * massK k % slots k < massK k then q-1 else q

def gain (k n a : Nat) :=
  if n%2 = 1 then (n * massK k + massK k + bump k (a+1) - slots k * (a+1))/2 else 0

def formula (k n t : Nat) :=
  value k n (anchor k n) (gain k n (anchor k n)) t

def lawProfile (k n : Nat) (x : Grid) :=
  profile k n (anchor k n) (gain k n (anchor k n)) x

theorem anchor_le (k n : Nat) : slots k * anchor k n ≤ n * massK k := by
  have w : anchor k n ≤ n * massK k / slots k := by unfold anchor; dsimp; split; exact Nat.sub_le _ _; exact Nat.le_refl _
  exact Nat.le_trans (Nat.mul_le_mul_left _ w) (Nat.mul_div_le _ _)

theorem gain_le (k n a : Nat) :
    gain k n a = 0 ∨ (n%2 = 1 ∧ slots k * (a+1) + gain k n a * 2 ≤
        n * massK k + massK k + bump k (a+1)) := by
  unfold gain
  split <;> omega

theorem formulaBound (k n t : Nat) (x : Grid) (hn : x.length = n) :
    formula k n t ≤ copies k t x ∧ (lawProfile k n x → copies k t x = formula k n t) :=
  universal _ _ _ _ _ (anchor_le k n) (gain_le k n _) x hn

theorem support_eq {x a : Nat}
    (h : floorCost a 0 x = B x (0+1+1) + a * B a (0+1)) :
    a ≤ x ∧ x ≤ a+2 := by
  simp only [floorCost, over, show 0+1+1 = (2 : Nat) by rfl, show 0+1 = (1 : Nat) by rfl,
    one, show ∀ n, B n 0 = 1 by intro n; simp [B], Nat.mul_one] at h
  have u := sharp_tangent a x
  have v := tangent (a+2) x 1
  rw [show 1+1 = (2 : Nat) by rfl, one, B, one, B, one] at v
  simp only [Nat.mul_add, Nat.add_mul, show 1+1 = (2 : Nat) by rfl] at v
  omega

/-- Exactness for rectangles forces the same colouring to work for all t+2. -/
theorem iffProfile (k n a e : Nat) (hp : 0 < a) (ha : slots k * a ≤ n * massK k)
    (he : e = 0 ∨ (n%2 = 1 ∧ slots k * (a+1) + e*2 ≤ n * massK k + massK k + bump k (a+1)))
    (x : Grid) (hn : x.length = n) :
    copies k 0 x = value k n a e 0 ↔ profile k n a e x := by
  refine ⟨?_, (universal _ _ _ _ _ ha he x hn).2⟩
  intro equality
  have m : x.length * massK k ≤ S (loads k x) id :=
    (mass x (rows k) (fun i j => i j) (List.length_range)).1
  rw [hn] at m
  have ex : e ≤ S (loads k x) (over (a+1)) := by
    rcases he with h|⟨ho,h⟩
    · omega
    have u := oddBound x (rows k) (fun i j => i j) (k := k) List.length_range
      (by omega) (a+1)
    rw [hn] at u
    unfold loads
    omega
  have pt := fun i (_ : i ∈ loads k x) => support a 0 i
  have q := mono pt
  have full : S (loads k x) (floorCost a 0) = S (loads k x) (fun i => B i (0+1+1) + a * B a (0+1)) ∧
      S (loads k x) id = n * massK k ∧ S (loads k x) (over (a+1)) = e := by
    have g := Nat.mul_le_mul_right a m
    have v := Nat.mul_le_mul_right a ha
    unfold copies value at equality
    change S (loads k x) (fun i => floorCost a 0 i) = _ ∧ _
    unfold floorCost at q ⊢
    simp only [add, con, mul, size, ← Nat.mul_assoc,
      Nat.sub_mul, show 0+1 = (1 : Nat) by rfl, one, show ∀ n, B n 0 = 1 by intro n; simp [B],
      Nat.mul_one] at q equality ⊢
    unfold id at m g ⊢
    have back : S (loads k x) (fun i => i) * a ≤ n * massK k * a := by omega
    have u := Nat.le_of_mul_le_mul_right back hp
    omega
  simp only [profile, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨hn,full.2.1⟩,full.2.2⟩, fun i hi => ?_⟩
  exact support_eq (rigid pt full.1 i hi)

theorem all_iff_rectangles (k n : Nat) (hp : 0 < anchor k n) (x : Grid) (hn : x.length = n) :
    (∀ t, copies k t x = formula k n t) ↔ copies k 0 x = formula k n 0 := by
  refine ⟨fun h => h 0, fun h t => ?_⟩
  apply (formulaBound k n t x hn).2
  exact (iffProfile k n _ _ hp (anchor_le k n) (gain_le k n _) x hn).1 h

end EvenRows

namespace EvenRows

theorem pairMass (d : Nat) : massK (d+1) = (d+1)*d := by
  induction d with
  | zero => decide
  | succ d ih =>
    unfold massK at *
    rw [B, one]
    grind

theorem pairSlots (d : Nat) : slots (d+1) = (d+1)*(4*d+2) := by
  change massK ((d+1)+(d+1)) = _
  rw [show d+1+(d+1) = (d+d+1)+1 by omega, pairMass]
  grind

/-- The ordinary convexity bound, valid also on uncorrected residues. -/
theorem plainBound (k t : Nat) (x : Grid) :
    let q := x.length * massK k / slots k
    slots k * B q (t+2) + (x.length * massK k - slots k * q) * B q (t+1) ≤
      copies k t x := by
  have h := (universal k x.length _ 0 t (Nat.mul_div_le _ _) (.inl rfl) x rfl).1
  simpa only [value, Nat.zero_mul, Nat.add_zero] using h

theorem residueMass (d u j : Nat) :
    ((4*d+2)*u+4*j+1)*massK (d+1) + 2*((d+1)*j) =
    slots (d+1)*(d*u+j) + massK (d+1) := by
  rw [pairMass, pairSlots]
  grind

/-- Explicit correction on the interior residues 4j+1. Here d = k−1 and
    the Lean target parameter t denotes the size t+2. -/
theorem residueBound (d u j t : Nat) (hj : 1 ≤ j) (hd : j < d)
    (x : Grid) (hn : x.length = (4*d+2)*u+4*j+1) :
    let k := d+1
    let m := d*u+j
    let q := x.length * massK k / slots k
    let c := k * min j (d-j) + (if k%2 = 1 ∧ j%2 = 1 then 1 else 0)
    slots k * B q (t+2) + (x.length * massK k - slots k * q) * B q (t+1) +
      c * B (m-1) t ≤ copies k t x := by
  let k := d+1
  let m := d*u+j
  let a := m-1
  let eps := if k%2 = 1 ∧ j%2 = 1 then 1 else 0
  let hi := k*(d-j)+eps
  let lo := k*j+eps
  have hm : m = a+1 := by unfold a m; omega
  have hb : bump k m = eps*2 := by
    unfold bump eps
    by_cases p : k%2 = 1
    · have w : d%2 = 0 := by unfold k at p; omega
      have h : m%2 = j%2 := by unfold m; rw [Nat.add_mod, Nat.mul_mod, w]; simp
      rw [h]; split <;> decide
    · simp [p]
  have aux : k*(d-j)+k*j = massK k := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hd)]
    exact (pairMass d).symm
  have hN : massK k < slots k := by
    rw [pairMass, pairSlots]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have diff : x.length*massK k + lo = slots k*m + hi := by
    have h := residueMass d u j
    rw [hn]
    unfold lo hi m
    unfold k at *
    omega
  have prev : slots k*m = slots k*a + slots k := by rw [hm, Nat.mul_succ]
  have ha : slots k*a ≤ x.length*massK k := by unfold lo hi at diff; omega
  have he : slots k*(a+1) + hi*2 ≤ x.length*massK k + massK k + bump k (a+1) := by
    rw [← hm, hb]
    unfold hi lo at *
    omega
  have odd : x.length%2 = 1 := by
    have z : (4*d+2)*u%2 = 0 := by rw [Nat.mul_mod, show (4*d+2)%2 = 0 by omega]; simp
    omega
  have lb := (universal k x.length a hi t ha (.inr ⟨odd,he⟩) x rfl).1
  change slots k * B (x.length*massK k/slots k) (t+2) +
    (x.length*massK k - slots k * (x.length*massK k/slots k)) *
    B (x.length*massK k/slots k) (t+1) + (k*min j (d-j)+eps)*B a t ≤ _
  have pos : 0 < slots k := by omega
  by_cases h : j ≤ d-j
  · have w := Nat.mul_le_mul_left k h
    have ge : slots k*m ≤ x.length*massK k := by unfold hi lo at diff; omega
    have lt : x.length*massK k < slots k*(m+1) := by
      rw [Nat.mul_succ]
      unfold hi lo at diff
      omega
    have q : x.length*massK k/slots k = m := by
      have v := (Nat.le_div_iff_mul_le pos).2 (by rwa [Nat.mul_comm m] : m * slots k ≤ x.length*massK k)
      have z := (Nat.div_lt_iff_lt_mul pos).2 (by rwa [Nat.mul_comm (m+1)] : x.length*massK k < (m+1)*slots k)
      omega
    rw [q, Nat.min_eq_left h]
    have back : x.length*massK k - slots k*a = slots k + (x.length*massK k - slots k*m) := by omega
    have inc : hi = (x.length*massK k - slots k*m) + lo := by omega
    apply Nat.le_trans _ lb
    unfold value
    rw [back, inc, hm, B, B]
    unfold lo
    grind
  · have w := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_not_ge h) (show 0 < k by unfold k; omega)
    have lt : x.length*massK k < slots k*(a+1) := by
      rw [← hm]
      unfold hi lo at diff
      omega
    have q : x.length*massK k/slots k = a := by
      have v := (Nat.le_div_iff_mul_le pos).2 (by rwa [Nat.mul_comm a] : a * slots k ≤ x.length*massK k)
      have z := (Nat.div_lt_iff_lt_mul pos).2 (by rwa [Nat.mul_comm (a+1)] : x.length*massK k < (a+1)*slots k)
      omega
    rw [q, Nat.min_eq_right (by omega : d-j ≤ j)]
    exact lb

end EvenRows

namespace EvenRows
set_option maxHeartbeats 4000000

theorem triangular (q : Nat) : B q 2 + B (q+1) 2 = q*q := by
  have h := pairMass q
  unfold massK at h
  rw [B, one, show 1+1 = (2 : Nat) by rfl] at h ⊢
  rw [Nat.succ_mul] at h
  omega

/-- A rectangle lower bound obtained by counting pairs of columns first. -/
theorem transposeBound (k n q : Nat) (x : Grid) (hn : x.length = n) :
    (k+k)*splitMin n*q ≤ copies k 0 x + (B n 2+B n 2)*B (q+1) 2 := by
  let f := fun j (i : Nat → Bool) => i j
  have bal (u : (Nat → Bool) → Bool) :
      splitMin n ≤ S (P x) (same u) := by
    have d := (wt_sum x u).trans hn
    have e : ∀ a b, I (a == b) = I (a && b) + I (!a && !b) := by decide
    unfold same
    simp only [e, add, ← two x u, ← two x (fun i => !u i)]
    have z (a b : Nat) (h : a+b = n) : splitMin n ≤ B a 2 + B b 2 := by
      have l := tangent (n/2) a 1
      have r := tangent (n/2) b 1
      rw [one, show 1+1 = (2 : Nat) by rfl] at l r
      have m := congrArg (· * (n/2)) h
      rw [Nat.add_mul] at m
      unfold splitMin
      rcases (show n = n/2+n/2 ∨ n = n/2+(n/2+1) by omega) with p|p
      · have w := congrArg (· * (n/2)) p
        rw [Nat.add_mul] at w
        rw [show n-n/2 = n/2 by omega]
        omega
      · have w := congrArg (· * (n/2)) p
        rw [Nat.add_mul, Nat.succ_mul] at w
        rw [show n-n/2 = n/2+1 by omega, B, one, show 1+1 = (2 : Nat) by rfl]
        omega
    exact z _ _ d
  have m : (k+k)*splitMin n ≤ S (L (rows k) x f) id := by
    have e : ∀ a b, I (a == b) = I (a && b) + I (!a && !b) := by decide
    simp only [L, app, W, smap, id_eq]
    rw [← add]
    simp only [← add, ← e]
    rw [swap, ← show (rows k).length = k+k by simp [rows], ← con]
    exact mono fun i _ => bal (f i)
  have line (a : Nat) : id a * q ≤ B a 2 + B (q+1) 2 := by
    have w := tangent q a 1
    rw [one, show 1+1 = (2 : Nat) by rfl] at w
    unfold id
    have := triangular q
    omega
  have u := mono (l := L (rows k) x f) fun i _ => line i
  rw [mul, add, con] at u
  have z := Nat.le_trans (Nat.mul_le_mul_right q m) u
  unfold copies loads L
  change _ ≤ S _ (B · 2) + _
  rw [app, dual, dual x (rows k) (fun i j => !i j)]
  simpa only [L, app, W, f, List.length_append, List.length_map, lenP, hn] using z

theorem boundaryLower (d q : Nat) (x : Grid) (h : x.length = 2*d+1) :
    slots (d+1) * B q 2 + (2*d+1) * massK (d+1) * q + (2*d+1)*q*(q+1) ≤
      copies (d+1) 0 x + slots (d+1)*q*q + massK (d+1)*q := by
  have z := transposeBound (d+1) (2*d+1) q x h
  have e : splitMin (2*d+1) = d*d := by
    unfold splitMin
    rw [show (2*d+1)/2 = d by omega, show 2*d+1-d = d+1 by omega, triangular]
  have m : B (2*d+1) 2 + B (2*d+1) 2 = (2*d+1)*(2*d) := pairMass _
  rw [e, m] at z
  rw [pairMass, pairSlots]
  have a := triangular q
  have b : B (q+1) 2 = B q 2 + q := by rw [B, one]
  have aux :
      (d+1)*(4*d+2)*B q 2 + (2*d+1)*((d+1)*d)*q + (2*d+1)*q*(q+1) +
        (2*d+1)*(2*d)*B (q+1) 2 =
      (d+1+(d+1))*(d*d)*q + (d+1)*(4*d+2)*q*q + (d+1)*d*q := by
    grind
  omega

theorem boundaryGap (d q : Nat) (hd : 2 ≤ d)
    (hq : 2*q = d ∨ 2*q+1 = d)
    (x : Grid) (h : x.length = 2*d+1) :
    formula (d+1) (2*d+1) 0 + q*(d-q) ≤ copies (d+1) 0 x + q%2*(1-d%2) := by
  have z := boundaryLower d q x h
  let k := d+1
  let n := 2*d+1
  have hK : massK k = k*d := pairMass _
  have hN : slots k = k*(4*d+2) := pairSlots _
  have pos : 0 < slots k := by rw [hN]; exact Nat.mul_pos (by unfold k; omega) (by omega)
  have hn : n%2 = 1 := by unfold n; omega
  have small : massK k ≤ k*n := by rw [hK]; exact Nat.mul_le_mul_left _ (by unfold n; omega)
  have twice : slots k = k*n+k*n := by rw [hN]; unfold n; grind
  have line : slots k * B q 2 + n*massK k*q + n*q*(q+1) ≤
      copies k 0 x + slots k*q*q + massK k*q := z
  change formula k n 0 + _ ≤ copies k 0 x + _
  rcases hq with eq|eq
  · have massEq : n*massK k = q*slots k := by rw [hK,hN]; unfold n; grind
    have div : n*massK k / slots k = q := by rw [massEq, Nat.mul_div_cancel _ pos]
    have md : n*massK k % slots k = 0 := by rw [massEq, Nat.mul_mod_left]
    have hk : 0 < massK k := by rw [hK]; exact Nat.mul_pos (by unfold k; omega) (by omega)
    have a : anchor k n = q-1 := by simp [anchor, div, md, hn, hk]
    have b : bump k (q-1+1) = q%2*2 := by
      unfold bump k
      split <;> omega
    have g : gain k n (q-1) = k*q+q%2 := by
      unfold gain
      rw [ite_eq_left hn, b, show q-1+1=q by omega, massEq, Nat.mul_comm (slots k) q,
        show massK k = k*q*2 by rw [hK]; grind]
      omega
    have ans : formula k n 0 = slots k * B q 2 + (k*q+q%2) := by
      unfold formula value
      rw [a,g,one, show 0+1+1 = (2 : Nat) by rfl, show B (q-1) 0 = 1 by simp [B], Nat.mul_one]
      have inc : B q 2 = B (q-1) 2 + (q-1) := by
        have z' : B (q-1+1) 2 = B (q-1) 2 + (q-1) := by rw [B,one]
        rwa [show q-1+1=q by omega] at z'
      have back : n*massK k - slots k*(q-1) = slots k := by
        have l : n*massK k = slots k*(q-1) + slots k := by
          rw [← Nat.mul_succ, show (q-1).succ=q by omega, massEq, Nat.mul_comm]
        omega
      rw [back,inc,Nat.mul_add]
    rw [ans, show d%2=0 by omega, show d-q=q by omega]
    have c : n*q*(q+1) = massK k*q + k*q + q*q := by rw [hK]; unfold k n; grind
    rw [massEq, c, show q*slots k*q = slots k*q*q by grind] at line
    omega
  · have massEq : n*massK k = k*n + slots k*q := by rw [hK,hN]; unfold n; grind
    have lt : k*n < slots k := by omega
    have div : n*massK k / slots k = q := by
      rw [massEq, Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt lt, Nat.zero_add]
    have md : n*massK k % slots k = k*n := by
      rw [massEq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt]
    have a : anchor k n = q := by simp [anchor, div, md, Nat.not_lt_of_ge small]
    have b : bump k (q+1) = 0 := by simp [bump, show k%2=0 by unfold k; omega]
    have g : gain k n q = 0 := by
      unfold gain
      rw [ite_eq_left hn, b, Nat.mul_succ, massEq]
      omega
    unfold formula value
    rw [a,g,one, show 0+1+1 = (2 : Nat) by rfl, Nat.zero_mul, Nat.add_zero,
      show n*massK k - slots k*q = k*n by omega, show d%2=1 by omega,
      show d-q=q+1 by omega]
    have c : n*q*(q+1) = massK k*q + q*(q+1) := by rw [hK]; unfold k n; grind
    rw [massEq, c, Nat.add_mul] at line
    omega

/-- At width one less than the number of rows the row formula is strictly
    below every rectangle count, starting with eight rows. -/
theorem boundaryObstruction (k : Nat) (hk : 4 ≤ k) (x : Grid) (h : x.length = 2*k-1) :
    formula k (2*k-1) 0 < copies k 0 x := by
  let d := k-1
  let q := d/2
  have z := boundaryGap d q (by omega) (by omega) x (by omega)
  rw [show d+1=k by omega, show 2*d+1=2*k-1 by omega] at z
  have lo : 2 ≤ q*(d-q) := Nat.mul_le_mul (show 1 ≤ q by omega) (show 2 ≤ d-q by omega)
  have hi : q%2*(1-d%2) ≤ 1 :=
    Nat.mul_le_mul (show q%2 ≤ 1 by omega) (show 1-d%2 ≤ 1 by omega)
  omega

end EvenRows

namespace EvenRows
set_option maxHeartbeats 4000000

/-- A period raises the anchor by k−1 and leaves the hinge excess unchanged. -/
theorem period (d n : Nat) :
    let k := d+1
    let p := 4*d+2
    anchor k (p+n) = d + anchor k n ∧
      gain k (p+n) (anchor k (p+n)) = gain k n (anchor k n) := by
  let k := d+1
  let p := 4*d+2
  have pos : 0 < slots k := by
    rw [pairSlots]
    exact Nat.mul_pos (by omega) (by omega)
  have massEq : (p+n)*massK k = n*massK k + slots k*d := by
    rw [pairMass, pairSlots]
    unfold p
    grind
  have par : (p+n)%2 = n%2 := by unfold p; omega
  have step : anchor k (p+n) = d + anchor k n := by
    unfold anchor
    rw [par,massEq,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ pos]
    dsimp only
    split
    · rename_i h
      have hpos : 0 < n*massK k / slots k := by
        apply Classical.byContradiction
        intro hz
        have hlt := (Nat.div_lt_iff_lt_mul pos).1 (show n*massK k / slots k < 1 by omega)
        rw [Nat.one_mul] at hlt
        have back : massK k ≤ n*massK k := by
          simpa using Nat.mul_le_mul_right (massK k) (show 1 ≤ n by omega)
        rw [Nat.mod_eq_of_lt hlt] at h
        omega
      omega
    · omega
  refine ⟨step, ?_⟩
  change gain k (p+n) (anchor k (p+n)) = gain k n (anchor k n)
  have b : bump k (d + anchor k n + 1) = bump k (anchor k n + 1) := by
    unfold bump k
    split <;> split <;> omega
  unfold gain
  rw [step, b, par, massEq, Nat.add_assoc d (anchor k n) 1, Nat.mul_add]
  split <;> omega

theorem extendLaw {d n : Nat} {x y : Grid} (h : lawProfile (d+1) n x)
    (l : y.length = 4*d+2) (z : (loads (d+1) y).all (fun i => i == d)) :
    lawProfile (d+1) (4*d+2+n) (y++x) := by
  have e : slots (d+1)*d = (4*d+2)*massK (d+1) := by rw [pairSlots, pairMass]; grind
  have t := extend h l z e
  unfold lawProfile
  rw [(period d n).2, (period d n).1]
  exact t

theorem optimal_of_sharp {k n : Nat} (hp : 0 < anchor k n)
    {w : Grid} (hw : w.length = n) (he : copies k 0 w = formula k n 0)
    (x : Grid) (hx : x.length = n) :
    (∀ y : Grid, y.length = n → copies k 0 x ≤ copies k 0 y) ↔
    (∀ t, ∀ y : Grid, y.length = n → copies k t x ≤ copies k t y) := by
  refine ⟨fun H => ?_, fun H => H 0⟩
  have p := H _ hw
  rw [he] at p
  have eq := (all_iff_rectangles k n hp x hx).2
    (Nat.le_antisymm p (formulaBound k n 0 x hx).1)
  intro t y hy
  rw [eq t]
  exact (formulaBound k n t y hy).1

end EvenRows

namespace EvenRows.Ten
set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def seed (n : Nat) : Grid :=
  let data : List (List Nat) := [
    [587, 395, 563, 173, 341, 662, 358, 796, 248, 992],
    [31, 775, 211, 357, 569, 713, 110, 426, 850, 412, 692],
    [787, 227, 93, 557, 397, 865, 598, 678, 314, 458, 436, 728],
    [527, 87, 391, 229, 313, 617, 913, 806, 186, 458, 626, 348, 668],
    [583, 283, 555, 179, 205, 421, 849, 118, 902, 458, 316, 668, 872, 752],
    [31, 583, 659, 451, 285, 805, 121, 681, 110, 182, 794, 426, 716, 468, 880],
    [583, 539, 451, 173, 341, 677, 185, 793, 398, 310, 218, 618, 818, 364, 724, 992],
    [551, 583, 91, 403, 301, 453, 793, 233, 689, 398, 182, 810, 714, 370, 124, 668, 852],
    [647, 59, 355, 835, 205, 565, 421, 601, 409, 286, 110, 214, 906, 690, 812, 852, 744, 496],
    [55, 551, 539, 395, 707, 93, 173, 453, 313, 849, 94, 782, 406, 362, 242, 668, 868, 744, 944],
    [47, 327, 179, 899, 565, 229, 357, 601, 409, 793, 62, 654, 790, 218, 362, 866, 716, 468, 936, 752],
    [527, 331, 115, 787, 899, 301, 565, 229, 709, 185, 409, 174, 310, 662, 454, 218, 618, 348, 604, 936, 880],
    [295, 59, 331, 659, 899, 557, 205, 597, 789, 425, 241, 158, 558, 342, 230, 602, 738, 412, 868, 376, 968, 944],
    [271, 527, 651, 307, 211, 61, 213, 341, 793, 425, 737, 865, 110, 566, 406, 838, 122, 458, 690, 668, 236, 932, 856],
    [271, 87, 587, 307, 675, 157, 661, 837, 313, 233, 617, 465, 206, 566, 358, 422, 186, 794, 722, 124, 908, 932, 856, 992],
    [87, 279, 107, 563, 451, 899, 173, 589, 309, 229, 313, 665, 905, 158, 206, 678, 806, 570, 602, 362, 412, 844, 852, 496, 752],
    [527, 327, 91, 179, 179, 611, 157, 109, 789, 421, 809, 457, 913, 302, 654, 342, 710, 570, 426, 962, 124, 820, 740, 472, 856, 752],
    [327, 391, 283, 171, 651, 179, 595, 541, 117, 805, 453, 409, 617, 617, 94, 302, 566, 678, 710, 362, 850, 188, 220, 796, 968, 496, 944]]
  data[n-10]!.map Nat.testBit

theorem starts : ∀ i : Fin 18, lawProfile 5 (i.val+10) (seed (i.val+10)) := by
  decide +kernel

def build (n : Nat) : Grid :=
  if n < 28 then seed n else seed 18 ++ build (n-18)

theorem good (n : Nat) (h : 10 ≤ n) : lawProfile 5 n (build n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [build]
    split
    · have z := starts ⟨n-10, by omega⟩
      simpa [Nat.sub_add_cancel h] using z
    · have z := extendLaw (d := 4) (y := seed 18)
        (ih (n-18) (by omega) (by omega)) (by decide) (by decide +kernel)
      change lawProfile 5 (18+(n-18)) (seed 18 ++ build (n-18)) at z
      rwa [Nat.add_sub_of_le (show 18 ≤ n by omega)] at z

/-- One colouring simultaneously minimizes every target size t+2 in this range. -/
theorem exactTen (n t : Nat) (h : 10 ≤ n) :
    (build n).length = n ∧ copies 5 t (build n) = formula 5 n t ∧
    ∀ x : Grid, x.length = n → formula 5 n t ≤ copies 5 t x := by
  have p := good n h
  have l := p
  simp only [lawProfile, profile, Bool.and_eq_true, beq_iff_eq] at l
  exact ⟨l.1.1.1, (formulaBound 5 n t _ l.1.1.1).2 p, fun x hx => (formulaBound 5 n t x hx).1⟩

theorem optimal_iff (n : Nat) (h : 10 ≤ n) (x : Grid) (hx : x.length = n) :
    (∀ y : Grid, y.length = n → copies 5 0 x ≤ copies 5 0 y) ↔
    (∀ t, ∀ y : Grid, y.length = n → copies 5 t x ≤ copies 5 t y) := by
  obtain ⟨l,e,_⟩ := exactTen n 0 h
  have hp : 0 < anchor 5 n := by
    unfold anchor
    rw [show slots 5 = 90 by decide, show massK 5 = 20 by decide]
    dsimp only
    split <;> omega
  exact optimal_of_sharp hp l e x hx

end EvenRows.Ten

namespace EvenRows
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

/-- Only a codegree of exactly two can contribute a positive difference. -/
theorem two_three (a : Nat) : B a 2 ≤ B a 3 * 3 + (if a = 2 then 1 else 0) := by
  have z (x : Nat) : B (x+3) 2 ≤ B (x+3) 3 * 3 := by
    induction x with
    | zero => decide
    | succ x ih =>
      have t := tangent 1 (x+3) 1
      rw [one, show B 1 (1+1) = 0 by decide, show 1+1 = (2 : Nat) by rfl] at t
      have w := up 2 (show 3 ≤ x+3 by omega)
      rw [show B 3 2 = 3 by decide] at w
      rw [show x.succ+3 = x+3+1 by omega,
        show B (x+3+1) 3 = B (x+3) 3 + B (x+3) 2 by rw [B],
        show B (x+3+1) 2 = B (x+3) 2 + (x+3) by rw [B,one]]
      omega
  match a with
  | 0 | 1 | 2 => decide
  | x+3 => exact Nat.le_trans (z x) (Nat.le_add_right _ _)

/-- On odd widths at least k(k−1) pairs have unequal red and blue codegrees. -/
theorem nextBound (k : Nat) (x : Grid) (h : x.length % 2 = 1) :
    copies k 0 x + massK k ≤ copies k 1 x * 3 + slots k := by
  let d := fun j => S x (fun i => I (i j))
  let g := fun j => decide (2*d j > x.length)
  let r := fun p : Nat × Nat => S x (fun i => I (i p.1 && i p.2))
  let b := fun p : Nat × Nat => S x (fun i => I (!i p.1 && !i p.2))
  have pt (p : Nat × Nat) : B (r p) 2 + B (b p) 2 + same g p ≤
      (B (r p) 3 + B (b p) 3)*3 + 2 := by
    have eq : d p.1 + d p.2 + b p = r p + x.length := by
      have e : ∀ a b, I a + I b + I (!a && !b) = I (a && b) + 1 := by decide
      unfold d r b; simp only [← add, e]; rw [add, con, Nat.mul_one]
    have t := two_three (r p)
    have u := two_three (b p)
    simp only [same, I, g, beq_iff_eq, decide_eq_decide]
    repeat' first | omega | split | split at t | split at u
  have z := mono (l := P (rows k)) fun p _ => pt p
  have v := (balance (l := rows k) (k := k) List.length_range g).1
  unfold r b at z
  simp only [add, mul, con, lenP, show (rows k).length = k+k by simp [rows]] at z
  simp only [copies, loads, L, app, W, smap, slots, show 0+1+1 = (2 : Nat) by rfl,
    show 1+1+1 = (3 : Nat) by rfl]
  omega

namespace Ten

def rectangles (n : Nat) :=
  max (10*splitMin n - 2*B n 2) (20*splitMin n - 6*B n 2)

theorem tiny (x : Grid) : rectangles x.length ≤ copies 5 0 x := by
  have u := transposeBound 5 x.length 1 x rfl
  have v := transposeBound 5 x.length 2 x rfl
  rw [show B (1+1) 2 = 1 by decide, show 5+5 = (10 : Nat) by rfl] at u
  rw [show B (2+1) 2 = 3 by decide, show 5+5 = (10 : Nat) by rfl] at v
  unfold rectangles
  omega

def short (n : Nat) : Grid :=
  let data : List (List Nat) := [[],[31],[31,992],[31,481,614],[31,481,614,920],
    [31,227,364,692,849],[31,227,364,692,849,906],[31,227,364,692,713,817,838],
    [31,227,364,436,569,709,850,906],[31,227,364,436,472,625,653,810,838]]
  data[n]!.map Nat.testBit

theorem smallSeeds : ∀ i : Fin 10, (short i.val).length = i.val ∧
    copies 5 0 (short i.val) = rectangles i.val ∧
    copies 5 1 (short i.val) = (if i.val = 9 then 12 else 0) ∧
    (loads 5 (short i.val)).all (fun x => decide (x ≤ 3)) := by decide +kernel

def answer (n t : Nat) :=
  if n < 10 then
    if t = 0 then rectangles n else if t = 1 ∧ n = 9 then 12 else 0
  else formula 5 n t
def best (n : Nat) := if n < 10 then short n else build n

/-- All widths including zero, simultaneously for all target sizes t+2. -/
theorem exactTenAll (n t : Nat) : (best n).length = n ∧
    copies 5 t (best n) = answer n t ∧
    ∀ x : Grid, x.length = n → answer n t ≤ copies 5 t x := by
  by_cases h : n < 10
  · simp only [best, answer, ite_eq_left h]
    obtain ⟨l,m,v,w⟩ := smallSeeds ⟨n,h⟩
    refine ⟨l,?_⟩
    match t with
    | 0 =>
      simp only [ite_true]
      exact ⟨m,fun x hx => hx ▸ tiny x⟩
    | 1 =>
      simp only [show (1:Nat) ≠ 0 by decide, ite_false, true_and]
      refine ⟨v, fun x hx => ?_⟩
      split
      · rename_i e
        subst n
        have p := tiny x
        have u := nextBound 5 x (by omega)
        rw [show x.length = 9 by omega, show rectangles 9 = 104 by decide] at p
        rw [show massK 5 = 20 by decide, show slots 5 = 90 by decide] at u
        omega
      · omega
    | t+2 =>
      simp only [show t+2 ≠ 0 by omega, show t+2 ≠ 1 by omega, ite_false, false_and,
        Nat.zero_le, implies_true, and_true]
      apply Nat.eq_zero_of_le_zero
      rw [show 0 = S (loads 5 (short n)) (fun _ => 0) by rw [con, Nat.mul_zero]]
      apply mono
      intro i hi
      have a : i ≤ 3 := of_decide_eq_true (List.all_eq_true.mp w i hi)
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl <;> simp [B]
  · simp only [best, answer, ite_eq_right h]
    exact exactTen n t (by omega)

end Ten
end EvenRows

namespace EvenRows.Twelve
set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def seed (n : Nat) : Grid :=
  let data : List (List Nat) := [
    [407, 814, 1565, 3130, 2165, 235, 3395, 2758, 1484, 2968, 1904, 3745],
    [63, 3335, 2638, 1244, 2488, 881, 1699, 2259, 486, 909, 1818, 3636, 3177],
    [3591, 619, 2443, 349, 1253, 3129, 945, 670, 1326, 2166, 1490, 2980, 3784, 3920],
    [1295, 2590, 1148, 2233, 371, 679, 1179, 2358, 621, 2501, 970, 1940, 3880, 3665, 3298],
    [1607, 1179, 2155, 243, 461, 1333, 2725, 2841, 574, 910, 2390, 3490, 3132, 1896, 3792, 4032],
    [3760, 1000, 3412, 828, 3130, 2278, 1806, 222, 1241, 437, 2637, 3117, 1379, 2835, 627, 2443, 1671],
    [335, 670, 1340, 2617, 1139, 2215, 1179, 2358, 621, 3845, 3658, 3284, 2536, 977, 1954, 3465, 2898, 1764],
    [63, 791, 1582, 3101, 2170, 245, 427, 1235, 2470, 845, 1690, 3380, 2665, 3395, 2758, 1484, 2968, 1904, 3745],
    [175, 3147, 907, 2611, 467, 317, 605, 1637, 3461, 3377, 2110, 1366, 1686, 2278, 1834, 2892, 1272, 3736, 3040, 4032],
    [3339, 3595, 435, 2259, 867, 717, 909, 2613, 1365, 3173, 1209, 1118, 366, 2222, 1686, 2838, 1762, 3492, 2680, 1848, 2520],
    [2127, 222, 444, 825, 1587, 3111, 1179, 2358, 621, 963, 1926, 3852, 3672, 3312, 2529, 1365, 2730, 2709, 1386, 3465, 2898, 1764],
    [399, 798, 1596, 3129, 2163, 231, 3087, 2142, 252, 441, 819, 1575, 1365, 2730, 2709, 1386, 1737, 3474, 2916, 2889, 1746, 3492, 4032],
    [2575, 1118, 2236, 377, 691, 1319, 603, 1206, 2349, 1179, 2358, 621, 2499, 966, 1932, 3864, 3696, 3297, 3269, 2506, 980, 1960, 3857, 3682],
    [1799, 3598, 3164, 2296, 497, 931, 603, 1206, 2349, 1179, 2358, 621, 2331, 630, 1197, 3267, 2502, 972, 1944, 3888, 3681, 1365, 2730, 2709, 1386],
    [63, 2247, 462, 924, 1848, 3633, 3171, 1799, 3598, 3164, 2296, 497, 931, 2331, 630, 1197, 1365, 2730, 2709, 1386, 1737, 3474, 2916, 2889, 1746, 3492],
    [63, 2247, 462, 924, 1848, 3633, 3171, 1799, 3598, 3164, 2296, 497, 931, 603, 1206, 2349, 1179, 2358, 621, 1365, 2730, 2709, 1386, 3465, 2898, 1764, 4032],
    [2247, 462, 924, 1848, 3633, 3171, 1415, 2830, 1628, 3256, 2417, 739, 1115, 2230, 365, 667, 1334, 2605, 2331, 630, 1197, 3845, 3658, 3284, 2536, 977, 1954, 4032],
    [207, 414, 828, 1593, 3123, 2151, 1799, 3598, 3164, 2296, 497, 931, 2331, 630, 1197, 723, 1446, 2829, 1626, 3252, 2409, 1365, 2730, 2709, 1386, 1737, 3474, 2916, 4032],
    [2583, 1134, 2205, 378, 693, 1323, 1415, 2830, 1628, 3256, 2417, 739, 219, 438, 813, 1563, 3126, 2157, 3267, 2502, 972, 1944, 3888, 3681, 1365, 2730, 3465, 2898, 1764, 4032],
    [1167, 2334, 636, 1209, 2355, 615, 2695, 1358, 2716, 1400, 2737, 1379, 603, 1206, 2349, 1179, 2358, 621, 469, 938, 1813, 3626, 3157, 2282, 2505, 978, 1956, 3849, 3666, 3300, 4032],
    [207, 414, 828, 1593, 3123, 2151, 2331, 630, 1197, 1235, 2470, 845, 1690, 3380, 2665, 915, 1830, 3597, 3162, 2292, 489, 2883, 1734, 3468, 2904, 1776, 3489, 1365, 2730, 2709, 1386, 4032],
    [2375, 718, 1436, 2872, 1649, 3235, 2823, 1614, 3228, 2424, 753, 1443, 2139, 246, 429, 795, 1590, 3117, 1179, 2358, 621, 467, 934, 1805, 3610, 3188, 2281, 1365, 2730, 2709, 1386, 4032, 4032]]
  data[n-12]!.map Nat.testBit

theorem starts : ∀ i : Fin 22, lawProfile 6 (i.val+12) (seed (i.val+12)) := by
  decide +kernel

def build (n : Nat) : Grid :=
  if n < 34 then seed n else seed 22 ++ build (n-22)

theorem good (n : Nat) (h : 12 ≤ n) : lawProfile 6 n (build n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [build]
    split
    · have z := starts ⟨n-12, by omega⟩
      simpa [Nat.sub_add_cancel h] using z
    · have z := extendLaw (d := 5) (y := seed 22)
        (ih (n-22) (by omega) (by omega)) (by decide) (by decide +kernel)
      change lawProfile 6 (22+(n-22)) (seed 22 ++ build (n-22)) at z
      rwa [Nat.add_sub_of_le (show 22 ≤ n by omega)] at z

/-- One colouring simultaneously minimizes every target size t+2 in this range. -/
theorem exactTwelve (n t : Nat) (h : 12 ≤ n) :
    (build n).length = n ∧ copies 6 t (build n) = formula 6 n t ∧
    ∀ x : Grid, x.length = n → formula 6 n t ≤ copies 6 t x := by
  have p := good n h
  have l := p
  simp only [lawProfile, profile, Bool.and_eq_true, beq_iff_eq] at l
  exact ⟨l.1.1.1, (formulaBound 6 n t _ l.1.1.1).2 p, fun x hx => (formulaBound 6 n t x hx).1⟩

theorem optimal_iff (n : Nat) (h : 12 ≤ n) (x : Grid) (hx : x.length = n) :
    (∀ y : Grid, y.length = n → copies 6 0 x ≤ copies 6 0 y) ↔
    (∀ t, ∀ y : Grid, y.length = n → copies 6 t x ≤ copies 6 t y) := by
  obtain ⟨l,e,_⟩ := exactTwelve n 0 h
  have hp : 0 < anchor 6 n := by
    unfold anchor
    rw [show slots 6 = 132 by decide, show massK 6 = 30 by decide]
    dsimp only
    split <;> omega
  exact optimal_of_sharp hp l e x hx

end EvenRows.Twelve

namespace EvenRows.Fourteen
set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

/-- The entry in position three starts at 43 instead of 17. -/
def width (i : Nat) := if i = 3 then 43 else i+14

def seed (n : Nat) : Grid :=
  let data : List (List Nat) := [
    [3367,6734,13341,10426,4596,9065,1747,12963,9670,2957,5914,11828,7400,14673],
    [11287,6318,12636,8889,1522,2917,5707,12583,8910,1437,2874,5748,11369,6355,16256],
    [127,10407,4558,8989,1722,3444,6761,13395,5923,11846,7309,14618,12980,9704,3025,16256],
    [127,10511,4766,9532,2808,5489,10851,5319,7207,14414,12445,8634,1012,1897,3667,1927,3854,7708,15416,14576,12769,9155,4507,9014,1772,3417,6707,13414,10445,12843,9430,2477,4954,9781,3306,6485,13961,11666,7076,14152,11921,7586,15172],
    [8647,859,3379,12963,7363,10397,5901,3685,12409,6206,1694,9326,15110,4596,3048,15752,10160,15952],
    [8903,4555,11787,883,6323,1261,2861,5685,10645,13401,8318,12590,3414,6022,3258,6748,10136,15072,15712],
    [14272,12192,8032,15000,3420,1274,2790,12630,4526,8766,505,1941,4725,10445,13357,7315,10547,6923,9803,15367],
    [3623,5453,8987,4551,8861,3243,9427,2485,4841,14449,16129,14478,4918,9836,3418,13366,10604,6746,9186,3796,5560],
    [127,11399,6542,13084,9912,3568,7009,13891,939,1878,3629,7258,14389,12522,8661,6803,13606,10956,5529,11058,5860,11593],
    [127,127,1703,3406,6685,13370,10484,4585,9043,3747,7494,14861,13466,10676,5096,10065,14627,12998,9613,2970,5940,11880,7377],
    [16256,16192,4064,7736,4600,9460,8666,12902,9014,5294,3358,2654,10361,11413,4821,1869,14381,941,2531,6803,5427,9867,13387,14599],
    [15968,15640,12536,1016,3044,1882,9670,5782,6710,12590,3246,10334,3257,10645,5333,9013,6733,9805,5421,3427,12515,6483,9779,10891,5003],
    [16256,15968,15640,12536,1016,3044,1882,9670,5782,6710,12590,3246,10334,3257,10645,5333,9013,6733,9805,5421,3427,12515,6483,9779,10891,5003],
    [16256,15968,15640,12536,1016,3044,1882,9670,5782,6710,12590,3246,10334,3257,10645,5333,9013,6733,9805,5421,3427,12515,6483,9779,10891,5003,127],
    [16256,16256,15968,4048,5496,2552,9068,8442,5350,998,3638,14366,13342,926,1721,4949,9429,10421,6349,6701,9517,12707,12883,6451,5771,10827,3403,11527],
    [127,2447,4894,9788,3320,6513,12899,9415,11307,6358,12589,8922,1461,2922,5717,3859,7718,15436,14489,12722,9188,1993,5795,11590,6797,13594,10932,5608,11089],
    [9487,2718,5436,10872,5361,10595,4807,8871,1486,2845,5690,11380,6377,12627,14363,12470,8684,985,1843,3686,7245,11413,6570,13140,9897,3538,6949,13898,16256,16256],
    [16256,16256,15968,14456,3448,1528,9116,4954,9062,12502,5302,6318,2670,3614,9502,4793,997,3669,6485,10421,9421,5677,12589,1507,4819,9779,10547,2955,13387,10443,7431],
    [16256,16256,15968,8016,10616,12536,1528,3308,4794,2918,8934,8662,5422,7198,9758,2846,2745,6357,1749,10805,12597,1933,4941,13357,1955,4579,9555,7219,10635,11339,12875,14471],
    [16256,15968,15640,12536,10488,1016,5092,1882,9670,3494,9814,12854,6446,9326,6686,6302,1465,10901,5461,2901,5301,12621,10445,9773,3629,2915,4835,3283,12595,10547,5771,9099,7243],
    [16256,16256,15968,15448,12664,1528,1016,3044,2970,10054,4966,6358,3382,12462,9390,7198,8798,1721,10901,5525,4821,9781,9549,10445,6701,6445,5347,3299,10579,12851,10547,5899,12683,3659],
    [16256,16256,15968,15448,12728,2552,1016,1908,2746,3430,9062,12502,6350,5294,12830,3614,9502,9337,1941,6485,4821,10421,9421,10797,6701,5421,5347,8931,3667,7219,12595,1931,10571,4939,10631],
    [16256,16256,16192,15968,6584,12536,3320,1016,2548,1882,1958,3430,1750,8878,12398,11294,6686,12574,9785,5781,9045,10453,5429,2893,5325,10797,5421,4835,8675,12627,11315,6707,9611,2955,7243,14471],
    [16256,16192,15776,12920,12920,10488,2552,5788,1498,2918,9446,8934,6806,5462,5422,2862,14366,11294,1465,1765,9109,9557,2901,6325,3661,12493,7213,12589,4579,6355,11315,9779,4915,3723,9099,5707,10571],
    [16256,16256,16192,8032,14520,9464,1528,1016,12956,2906,10854,9446,4582,10582,4822,5422,3246,5662,10526,889,1957,3733,9557,6357,12597,9805,6349,10797,6445,2787,3475,11315,12851,5683,12683,9099,13387,7243],
    [14411,4339,5717,10693,3907,11384,5096,1742,8566,1341,2745,8751,13705,6430,7334,16160,14996,10130,3623,5453,8987,4551,8861,3243,9427,2485,4841,14449,16129,14478,4918,9836,3418,13366,10604,6746,9186,3796,5560]]
  data[(n-14)%26]!.map Nat.testBit

theorem starts : ∀ i : Fin 26, lawProfile 7 (width i.val) (seed (width i.val)) := by
  decide +kernel

def build (n : Nat) : Grid :=
  if n < 40 ∨ n = 43 then seed n else seed 26 ++ build (n-26)

theorem good (n : Nat) (h : 14 ≤ n) (hne : n ≠ 17) : lawProfile 7 n (build n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [build]
    split
    · have z := starts ⟨(n-14)%26, Nat.mod_lt _ (by decide)⟩
      have e : width ((n-14)%26) = n := by unfold width; split <;> omega
      simpa only [e] using z
    · have z := extendLaw (d := 6) (y := seed 26)
        (ih (n-26) (by omega) (by omega) (by omega)) (by decide) (by decide +kernel)
      change lawProfile 7 (26+(n-26)) (seed 26 ++ build (n-26)) at z
      rwa [Nat.add_sub_of_le (show 26 ≤ n by omega)] at z

/-- One colouring simultaneously minimizes every target size t+2 in this range. -/
theorem exactFourteen (n t : Nat) (h : 14 ≤ n) (hne : n ≠ 17) :
    (build n).length = n ∧ copies 7 t (build n) = formula 7 n t ∧
    ∀ x : Grid, x.length = n → formula 7 n t ≤ copies 7 t x := by
  have p := good n h hne
  have l := p
  simp only [lawProfile, profile, Bool.and_eq_true, beq_iff_eq] at l
  exact ⟨l.1.1.1, (formulaBound 7 n t _ l.1.1.1).2 p, fun x hx => (formulaBound 7 n t x hx).1⟩

theorem optimal_iff (n : Nat) (h : 14 ≤ n) (hne : n ≠ 17) (x : Grid) (hx : x.length = n) :
    (∀ y : Grid, y.length = n → copies 7 0 x ≤ copies 7 0 y) ↔
    (∀ t, ∀ y : Grid, y.length = n → copies 7 t x ≤ copies 7 t y) := by
  obtain ⟨l,e,_⟩ := exactFourteen n 0 h hne
  have hp : 0 < anchor 7 n := by
    unfold anchor
    rw [show slots 7 = 182 by decide, show massK 7 = 42 by decide]
    dsimp only
    split <;> omega
  exact optimal_of_sharp hp l e x hx

end EvenRows.Fourteen

#print axioms EvenRows.formulaBound
#print axioms EvenRows.residueBound
#print axioms EvenRows.oddBound
#print axioms EvenRows.all_iff_rectangles
#print axioms EvenRows.boundaryObstruction
#print axioms EvenRows.extendLaw
#print axioms EvenRows.nextBound
#print axioms EvenRows.Ten.exactTenAll
#print axioms EvenRows.Twelve.exactTwelve
#print axioms EvenRows.Fourteen.exactFourteen
#print axioms EvenRows.Ten.optimal_iff
#print axioms EvenRows.Twelve.optimal_iff
#print axioms EvenRows.Fourteen.optimal_iff
