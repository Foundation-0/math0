/-
Union-closed families containing a system of 3-sets. Certified local-to-global abundance bounds for union-closed families, by proof trees.
No imports, no placeholder proofs, no axiom declarations. A generic checker `chk` is proved sound once; each
theorem below is the kernel evaluating it on a tree found by fibre_pricing.py.
A family on base points 0..n-1 plus exterior points is F : exterior trace -> base trace -> Bool,
both traces coded as Nat bitmasks, union = bitwise or.
-/
set_option maxRecDepth 100000
namespace UnionClosedTriples

def x (G : Nat → Bool) (a : Nat) : Int := if G a = true then 1 else 0
def sumN (f : Nat → Int) : Nat → Int
  | 0 => 0
  | k+1 => sumN f k + f k

theorem sumN_le {f g : Nat → Int} : ∀ {N : Nat}, (∀ a, a < N → f a ≤ g a) → sumN f N ≤ sumN g N
  | 0, _ => Int.le_refl _
  | N+1, h => by
    have h1 := sumN_le (N := N) (fun a ha => h a (by omega))
    have h2 := h N (by omega)
    simp only [sumN]; omega
theorem sumN_congr {f g : Nat → Int} {N : Nat} (h : ∀ a, a < N → f a = g a) : sumN f N = sumN g N :=
  Int.le_antisymm (sumN_le fun a ha => Int.le_of_eq (h a ha)) (sumN_le fun a ha => Int.le_of_eq (h a ha).symm)
theorem sumN_add (f g : Nat → Int) : ∀ N, sumN (fun a => f a + g a) N = sumN f N + sumN g N
  | 0 => rfl
  | N+1 => by simp only [sumN, sumN_add f g N]; omega
theorem sumN_mul (c : Int) (f : Nat → Int) : ∀ N, sumN (fun a => c * f a) N = c * sumN f N
  | 0 => by simp [sumN]
  | N+1 => by simp only [sumN, sumN_mul c f N, Int.mul_add]
theorem sumN_zero : ∀ N, sumN (fun _ => 0) N = 0
  | 0 => rfl
  | N+1 => by simp only [sumN, sumN_zero N]; rfl
theorem sumN_single (B : Nat) (c : Int) : ∀ N, B < N → sumN (fun a => if a = B then c else 0) N = c
  | 0, h => by omega
  | N+1, h => by
    by_cases e : B = N
    · have : sumN (fun a => if a = B then c else 0) N = sumN (fun _ => 0) N :=
        sumN_congr fun a ha => by rw [ite_eq_right (by omega)]
      simp only [sumN]; rw [this, sumN_zero, ite_eq_left e.symm]; omega
    · have := sumN_single B c N (by omega)
      simp only [sumN]; rw [this, ite_eq_right (fun h => e h.symm)]; omega

/-! ## Certificates -/
inductive T
  | leaf (fl : List (Nat × Nat × Nat))
  | split (a : Nat) (js : List Nat) (t1 t2 : T)

/-- Multiplier q on the implication P -> P|g. -/
def adj : List (Nat × Nat × Nat) → Nat → Int
  | [], _ => 0
  | (P, g, q) :: r, a => (if a = P then (q : Int) else 0) + (if a = P ||| g then -(q : Int) else 0) + adj r a
def bound (inc exc : List Nat) (c : Int) (a : Nat) : Int :=
  if inc.contains a then c else if exc.contains a then 0 else min c 0
def okf (N : Nat) (L inc : List Nat) (f : Nat × Nat × Nat) : Bool :=
  decide (f.1 < N) && decide (f.1 ||| f.2.1 < N) && (inc.contains f.2.1 || L.contains f.2.1)
def chk (val : Nat → Int) (N : Nat) (L : List Nat) : T → List Nat → List Nat → Bool
  | .leaf fl, inc, exc => fl.all (okf N L inc) &&
      decide (0 ≤ sumN (fun a => bound inc exc (val a + adj fl a) a) N)
  | .split a js t1 t2, inc, exc => js.all (fun g => inc.contains g || L.contains g) &&
      chk val N L t1 (a :: js.map (a ||| ·) ++ inc) exc && chk val N L t2 inc (a :: exc)

structure Fibre (L : List Nat) (G : Nat → Bool) : Prop where
  uc : ∀ a b, G a = true → G b = true → G (a ||| b) = true
  ul : ∀ a l, l ∈ L → G a = true → G (a ||| l) = true

theorem step {L inc : List Nat} {G : Nat → Bool} (hG : Fibre L G) (hi : ∀ a ∈ inc, G a = true)
    {g : Nat} (hg : (inc.contains g || L.contains g) = true) {a : Nat} (ha : G a = true) :
    G (a ||| g) = true := by
  rcases (Bool.or_eq_true _ _).mp hg with h | h
  · exact hG.uc a g ha (hi g (by simpa using h))
  · exact hG.ul a g (by simpa using h) ha

theorem flow_le {N : Nat} {L inc : List Nat} {G : Nat → Bool} (hG : Fibre L G)
    (hi : ∀ a ∈ inc, G a = true) : ∀ fl : List (Nat × Nat × Nat), fl.all (okf N L inc) = true →
    sumN (fun a => adj fl a * x G a) N ≤ 0
  | [], _ => by
    rw [sumN_congr (g := fun _ => 0) (fun a _ => by simp [adj]), sumN_zero]; exact Int.le_refl _
  | (P, g, q) :: r, h => by
    simp only [List.all_cons, Bool.and_eq_true, okf, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hP, hB⟩, hg⟩, hr⟩ := h
    have ih := flow_le hG hi r (by simpa [okf] using hr)
    have e : sumN (fun a => adj ((P, g, q) :: r) a * x G a) N =
        (q * x G P + -(q * x G (P ||| g))) + sumN (fun a => adj r a * x G a) N := by
      rw [← sumN_single P (q * x G P) N hP, ← sumN_single (P ||| g) (-(q * x G (P ||| g))) N hB,
        ← sumN_add, ← sumN_add]
      refine sumN_congr fun a _ => ?_
      simp only [adj, Int.add_mul]
      congr 1
      congr 1
      · split
        · next h => rw [h]
        · simp
      · split
        · next h => rw [h, Int.neg_mul]
        · simp
    have k : (q : Int) * x G P ≤ q * x G (P ||| g) := by
      apply Int.mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg q)
      unfold x
      by_cases hp : G P = true
      · rw [ite_eq_left hp, ite_eq_left (step hG hi hg hp)]; exact Int.le_refl _
      · rw [ite_eq_right hp]; split <;> decide
    omega

theorem sound {val : Nat → Int} {N : Nat} {L : List Nat} {G : Nat → Bool} (hG : Fibre L G) :
    ∀ (t : T) (inc exc : List Nat), chk val N L t inc exc = true → (∀ a ∈ inc, G a = true) →
      (∀ a ∈ exc, G a = false) → 0 ≤ sumN (fun a => val a * x G a) N
  | .leaf fl, inc, exc, h, hi, he => by
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h
    have h1 := flow_le hG hi fl h.1
    have h2 : sumN (fun a => bound inc exc (val a + adj fl a) a) N ≤
        sumN (fun a => val a * x G a + adj fl a * x G a) N := sumN_le fun a _ => by
      rw [← Int.add_mul]
      generalize val a + adj fl a = c
      unfold bound
      split
      · next hc => rw [x, ite_eq_left (hi a (by simpa using hc))]; omega
      · split
        · next hc => rw [x, ite_eq_right (by rw [he a (by simpa using hc)]; decide)]; omega
        · unfold x; split <;> omega
    rw [sumN_add] at h2
    have := h.2
    omega
  | .split a js t1 t2, inc, exc, h, hi, he => by
    simp only [chk, Bool.and_eq_true] at h
    obtain ⟨⟨hj, h1⟩, h2⟩ := h
    by_cases ha : G a = true
    · refine sound hG t1 _ exc h1 (fun b hb => ?_) he
      simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_map] at hb
      rcases hb with rfl | ⟨g, hg, rfl⟩ | hb
      · exact ha
      · exact step hG hi (List.all_eq_true.mp hj g hg) ha
      · exact hi b hb
    · refine sound hG t2 inc _ h2 hi (fun b hb => ?_)
      rcases List.mem_cons.mp hb with rfl | hb
      · simpa using ha
      · exact he b hb

/-! ## From fibres to families -/
def ws : List Nat → Nat → Nat → Int
  | [], _, _ => 0
  | w :: r, i, a => (if a.testBit i then (w : Int) else 0) + ws r (i+1) a
def tot : List Nat → Nat
  | [] => 0
  | w :: r => w + tot r
def fr (N i : Nat) (G : Nat → Bool) : Int := sumN (fun a => if a.testBit i then x G a else 0) N
/-- Number of members, and number of members containing base point i, over K exterior traces. -/
def size (N K : Nat) (F : Nat → Nat → Bool) : Int := sumN (fun s => sumN (x (F s)) N) K
def freq (N K i : Nat) (F : Nat → Nat → Bool) : Int := sumN (fun s => fr N i (F s)) K
def dot (N K : Nat) (F : Nat → Nat → Bool) : List Nat → Nat → Int
  | [], _ => 0
  | w :: r, i => w * freq N K i F + dot N K F r (i+1)

theorem dot_eq (N K : Nat) (F : Nat → Nat → Bool) : ∀ (w : List Nat) (i : Nat),
    sumN (fun s => sumN (fun a => ws w i a * x (F s) a) N) K = dot N K F w i
  | [], i => by
    simp only [dot, ws, Int.zero_mul, sumN_zero]
  | w :: r, i => by
    rw [dot, ← dot_eq N K F r (i+1), freq, ← sumN_mul, ← sumN_add]
    refine sumN_congr fun s _ => ?_
    rw [fr, ← sumN_mul, ← sumN_add]
    refine sumN_congr fun a _ => ?_
    simp only [ws, Int.add_mul]
    congr 1
    split <;> simp

theorem dot_small {N K : Nat} {F : Nat → Nat → Bool} {p q : Nat} : ∀ (w : List Nat) (i : Nat),
    (∀ j, i ≤ j → j < i + w.length → q * freq N K j F + 1 ≤ p * size N K F) →
    q * dot N K F w i + tot w ≤ tot w * (p * size N K F)
  | [], i, _ => by simp [dot, tot]
  | w :: r, i, h => by
    have h1 := dot_small r (i+1) (fun j hj hk => h j (by omega) (by simp only [List.length_cons]; omega))
    have h2 := Int.mul_le_mul_of_nonneg_left (h i (Nat.le_refl _) (by simp only [List.length_cons]; omega))
      (Int.natCast_nonneg w)
    simp only [dot, tot, Int.natCast_add, Int.add_mul, Int.mul_add] at *
    have e : (q : Int) * (w * freq N K i F) = w * (q * freq N K i F) := Int.mul_left_comm _ _ _
    rw [e]; omega

theorem fold_mem {L : List Nat} {G : Nat → Bool} (hG : Fibre L G) : ∀ (M : List Nat),
    (∀ l ∈ M, l ∈ L) → ∀ a, G a = true → G (M.foldl (· ||| ·) a) = true
  | [], _, _, h => h
  | l :: r, hM, a, h => fold_mem hG r (fun m hm => hM m (List.mem_cons_of_mem _ hm)) _
      (hG.ul a l (hM l List.mem_cons_self) h)

/-- F is union-closed and contains every (empty exterior, l) for l in L. -/
structure Family (L : List Nat) (N : Nat) (F : Nat → Nat → Bool) : Prop where
  supp : ∀ s a, F s a = true → a < N
  uc : ∀ s t a b, F s a = true → F t b = true → F (s ||| t) (a ||| b) = true
  mem : ∀ l ∈ L, F 0 l = true

def good (L w : List Nat) (c n p q : Nat) (t : T) : Bool :=
  chk (fun a => ws w 0 a - c) (2^n) L t [2^n - 1] [] &&
  (List.range (2^n)).all (fun a => L.foldl (· ||| ·) a == 2^n - 1) &&
  decide (w.length = n) && decide (0 < tot w) && decide (q * c = p * tot w)

/-- Some base point lies in at least p/q of the members. K is the number of exterior traces. -/
theorem main {L w : List Nat} {c n p q : Nat} (t : T) (h : good L w c n p q t = true)
    (F : Nat → Nat → Bool) (hF : Family L (2^n) F) (K : Nat) :
    ∃ i, i < n ∧ p * size (2^n) K F ≤ q * freq (2^n) K i F := by
  simp only [good, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have loc : ∀ s, 0 ≤ sumN (fun a => (ws w 0 a - c) * x (F s) a) (2^n) := fun s => by
    have hG : Fibre L (F s) := ⟨fun a b ha hb => by have := hF.uc s s a b ha hb; rwa [Nat.or_self] at this,
      fun a l hl ha => by have := hF.uc s 0 a l ha (hF.mem l hl); rwa [Nat.or_zero] at this⟩
    by_cases hne : ∃ a, F s a = true
    · obtain ⟨a, ha⟩ := hne
      have ht := fold_mem hG L (fun _ h => h) a ha
      have := List.all_eq_true.mp h2 a (List.mem_range.mpr (hF.supp s a ha))
      rw [eq_of_beq this] at ht
      exact sound hG t _ _ h1 (fun b hb => by rw [List.mem_singleton.mp hb]; exact ht)
        (fun b hb => by cases hb)
    · rw [sumN_congr (g := fun _ => 0) (fun a _ => by
        rw [x, ite_eq_right (fun h => hne ⟨a, h⟩), Int.mul_zero]), sumN_zero]; exact Int.le_refl _
  have glob : (c : Int) * size (2^n) K F ≤ dot (2^n) K F w 0 := by
    rw [← dot_eq, size, ← sumN_mul]
    refine sumN_le fun s _ => ?_
    have := loc s
    rw [sumN_congr (g := fun a => ws w 0 a * x (F s) a + -(c * x (F s) a))
      (fun a _ => by rw [Int.sub_mul]; rfl), sumN_add,
      sumN_congr (f := fun a => -(c * x (F s) a)) (g := fun a => (-c) * x (F s) a)
      (fun a _ => by rw [Int.neg_mul]), sumN_mul, Int.neg_mul] at this
    show (c : Int) * sumN (x (F s)) (2^n) ≤ sumN (fun a => ws w 0 a * x (F s) a) (2^n)
    omega
  false_or_by_contra
  rename_i hn
  have sm := dot_small (N := 2^n) (K := K) (F := F) (p := p) (q := q) w 0 (fun j _ hj => by
    have : ¬ p * size (2^n) K F ≤ q * freq (2^n) K j F := fun h => hn ⟨j, by omega, h⟩
    omega)
  have g2 := Int.mul_le_mul_of_nonneg_left glob (Int.natCast_nonneg q)
  have e1 : (q : Int) * (c * size (2^n) K F) = tot w * (p * size (2^n) K F) := by
    rw [← Int.mul_assoc, ← Int.mul_assoc, ← Int.natCast_mul, h5, Int.natCast_mul, Int.mul_comm (p : Int)]
  rw [e1] at g2
  omega

/-- Every listed set is a union of generators: L' lies in the span of L. -/
def spanned (L L' : List Nat) : Bool :=
  L'.all fun m => L.any fun l => L.any fun l' => L.any fun l'' => m == l ||| l' ||| l''
theorem span_family {L L' : List Nat} {N : Nat} {F : Nat → Nat → Bool} (h : Family L N F)
    (hs : spanned L L' = true) : Family L' N F := by
  refine ⟨h.supp, h.uc, fun m hm => ?_⟩
  have := List.all_eq_true.mp hs m hm
  simp only [List.any_eq_true, beq_iff_eq] at this
  obtain ⟨l, hl, l', hl', l'', hl'', rfl⟩ := this
  have := h.uc 0 0 _ _ (h.uc 0 0 _ _ (h.mem l hl) (h.mem l' hl')) (h.mem l'' hl'')
  simpa using this

def t_123_345_256 : T := .split 2 [7,28,31,50,55,62]
 (.split 17 [2,7,28,50]
 (.split 33 [2,7,17,28]
 (.split 6 [50]
 (.split 4 [17,28,33,49]
 (.leaf [(8,7,3),(12,7,1),(13,2,1),(8,50,5),(9,50,7),(11,49,1),(25,35,1),(32,28,5),(40,7,3),(41,6,1),(42,7,1),(8,39,1),(10,37,3),(12,2,1),(20,2,3),(24,2,1),(36,2,1),(41,2,2),(10,33,1),(44,2,1),(40,6,4),(10,17,1),(24,19,4),(56,17,1),(8,49,2),(12,33,3),(48,4,1)])
 (.leaf [(0,28,1),(8,7,3),(12,7,1),(13,2,1),(8,50,5),(9,50,7),(11,49,1),(25,35,1),(32,28,5),(40,7,3),(41,6,1),(42,7,1),(8,39,1),(10,39,3),(12,2,1),(20,2,3),(24,2,1),(36,2,1),(41,2,2),(10,33,1),(44,2,1),(40,6,4),(10,17,1),(24,19,4),(37,17,1),(36,17,4),(56,17,1),(8,49,2),(12,33,3),(5,17,1)]))
 (.leaf [(0,28,1),(8,7,3),(12,7,1),(13,2,1),(8,50,5),(9,50,7),(11,49,1),(25,35,1),(32,28,5),(40,7,7),(41,7,1),(42,7,1),(12,2,1),(20,2,3),(24,2,1),(36,2,1),(41,2,2),(10,33,1),(44,2,1),(8,19,1),(10,17,4),(37,17,1),(5,49,4),(56,17,1),(8,49,2),(12,33,3),(5,17,1),(36,50,4),(4,2,9)]))
 (.split 34 [7]
 (.leaf [(0,28,1),(4,50,7),(8,7,5),(8,50,5),(9,50,6),(11,50,1),(25,34,1),(24,51,1),(32,28,5),(49,28,1),(32,29,6),(48,29,2),(40,7,5),(41,7,1),(42,7,1),(10,39,1),(13,34,1),(12,2,1),(20,2,3),(24,2,1),(36,2,1),(41,2,2),(9,34,1),(44,2,1),(12,34,4),(4,17,1),(8,19,1),(10,17,4),(37,17,1),(36,17,4),(56,17,1),(40,17,2)])
 (.leaf [(0,28,1),(4,50,7),(8,7,5),(8,50,5),(9,50,7),(11,50,1),(25,50,1),(49,28,1),(48,29,2),(40,7,7),(41,7,1),(42,7,1),(12,2,1),(20,2,3),(24,2,1),(36,2,1),(41,2,2),(44,2,1),(4,17,1),(8,19,1),(10,17,4),(37,17,1),(36,17,4),(56,17,1),(35,7,1),(48,28,3),(32,2,11)])))
 (.split 36 [2,7,50,28]
 (.split 33 [2,36,50,28]
 (.split 18 [7]
 (.leaf [(0,28,1),(1,28,5),(8,7,1),(10,7,1),(12,7,3),(8,50,5),(9,50,3),(11,50,1),(8,51,3),(24,35,1),(56,35,1),(40,7,7),(42,7,1),(10,37,1),(12,2,1),(20,2,3),(24,2,1),(41,2,3),(44,2,1),(8,38,1),(10,36,3),(49,36,1),(16,37,4),(13,33,1),(8,37,1),(12,33,1),(16,36,1),(25,2,1),(9,18,4),(24,33,3),(1,18,1)])
 (.leaf [(0,28,1),(1,28,5),(8,7,3),(10,7,1),(12,7,1),(8,50,5),(9,50,7),(11,50,1),(8,51,1),(40,7,7),(42,7,1),(10,37,1),(12,2,1),(20,2,3),(24,2,1),(41,2,3),(44,2,1),(8,38,1),(10,36,3),(49,36,1),(48,37,4),(13,33,1),(8,37,1),(12,33,1),(25,2,1),(24,33,3),(48,36,1),(16,2,9)]))
 (.split 3 [50]
 (.leaf [(0,28,1),(1,28,5),(8,7,3),(12,3,2),(8,50,5),(9,50,5),(11,50,1),(10,51,1),(8,51,2),(16,7,7),(37,28,1),(1,60,6),(5,60,2),(40,7,7),(42,7,1),(10,39,1),(12,2,1),(20,2,3),(24,2,1),(41,2,3),(44,2,1),(8,38,1),(10,36,3),(49,36,1),(13,36,1),(9,36,2),(16,36,1),(25,2,1),(24,3,4),(16,3,1)])
 (.leaf [(0,28,1),(8,7,5),(8,50,5),(9,50,7),(11,50,1),(25,50,1),(16,7,7),(37,28,1),(5,60,2),(40,7,7),(42,7,1),(10,39,1),(12,2,1),(20,2,3),(24,2,1),(41,2,3),(44,2,1),(8,38,1),(10,36,3),(49,36,1),(13,36,1),(16,36,1),(5,28,3),(35,50,1),(1,2,11)])))
 (.split 13 [2,28]
 (.split 3 [50]
 (.split 6 [50]
 (.leaf [(0,28,1),(8,50,5),(9,50,7),(11,50,1),(8,51,1),(16,7,7),(32,7,3),(34,7,2),(32,28,3),(48,28,2),(33,28,7),(37,28,1),(49,13,1),(40,7,3),(42,7,1),(34,13,2),(35,13,1),(32,15,2),(12,2,1),(20,2,3),(24,2,1),(41,2,3),(44,2,1),(40,6,4),(32,13,3),(25,2,1),(24,3,4),(16,3,1),(34,6,1)])
 (.leaf [(0,28,1),(8,50,5),(9,50,7),(11,50,1),(8,51,1),(16,7,7),(32,7,3),(34,7,2),(32,28,5),(33,28,7),(37,28,1),(49,13,1),(40,7,7),(42,7,1),(34,13,1),(12,2,1),(20,2,3),(24,2,1),(41,2,3),(44,2,1),(32,13,3),(25,2,1),(24,3,4),(16,3,1),(4,2,9)]))
 (.leaf [(0,28,1),(4,50,7),(8,50,5),(9,50,7),(11,50,1),(25,50,1),(16,7,7),(32,7,1),(34,7,4),(32,28,5),(33,28,3),(37,28,1),(49,13,1),(32,29,2),(48,13,2),(40,7,7),(42,7,1),(34,13,1),(12,2,1),(20,2,3),(24,2,1),(41,2,3),(44,2,1),(32,13,3),(33,50,4),(35,50,1),(1,2,11)]))
 (.split 35 [7,50]
 (.split 40 [2,35,7,50,51,28]
 (.split 18 [7]
 (.leaf [(0,28,1),(1,28,5),(4,50,7),(8,7,5),(33,28,7),(1,60,2),(12,2,1),(20,2,3),(24,2,1),(44,2,1),(4,42,2),(6,40,2),(9,18,5),(37,40,1),(5,40,2),(49,40,1),(25,40,1),(1,18,1)])
 (.leaf [(0,28,1),(1,28,5),(4,50,7),(8,7,5),(33,28,7),(1,60,2),(12,2,1),(20,2,3),(24,2,1),(44,2,1),(4,42,2),(6,40,2),(25,2,1),(37,40,1),(5,40,2),(49,40,1),(16,2,9)]))
 (.split 4 [2,28,50]
 (.leaf [(1,28,5),(8,7,4),(12,7,1),(8,50,5),(11,50,1),(10,51,1),(8,51,1),(24,35,4),(56,35,1),(16,7,7),(33,28,7),(37,28,1),(49,28,1),(41,6,1),(42,7,1),(10,39,4),(12,35,3),(12,2,1),(20,2,3),(24,2,1),(41,2,2),(8,35,1),(44,2,1),(25,2,1),(34,4,1),(48,4,1),(48,28,4),(9,4,7),(32,4,11)])
 (.leaf [(0,28,1),(1,28,5),(8,7,5),(8,50,5),(9,50,7),(11,50,1),(10,51,1),(16,7,7),(32,28,5),(33,28,7),(37,28,1),(49,28,1),(41,7,1),(42,7,1),(10,39,4),(12,35,3),(12,2,1),(20,2,3),(24,2,1),(41,2,2),(8,35,1),(44,2,1),(25,2,1),(6,50,3)])))
 (.split 56 [2,28]
 (.split 34 [7]
 (.leaf [(0,28,1),(5,28,1),(4,50,7),(8,7,5),(9,50,7),(11,50,1),(16,7,7),(37,28,1),(49,28,1),(5,56,4),(40,7,7),(42,7,1),(8,39,1),(12,2,1),(20,2,3),(24,2,1),(41,2,3),(44,2,1),(12,34,4),(25,2,1),(4,34,1),(1,34,11),(3,34,5),(33,2,7)])
 (.leaf [(0,28,1),(1,28,4),(5,28,1),(3,50,5),(4,50,7),(8,7,5),(9,50,7),(11,50,1),(1,58,1),(16,7,7),(37,28,1),(49,28,1),(1,60,3),(5,56,4),(40,7,7),(41,7,1),(42,7,1),(12,2,1),(20,2,3),(24,2,1),(41,2,2),(44,2,1),(1,56,3),(25,2,1),(32,2,11),(33,2,7)]))
 (.split 10 [7,50]
 (.split 5 [28]
 (.leaf [(0,28,1),(1,50,5),(4,50,7),(11,50,1),(1,58,6),(3,58,2),(16,7,7),(34,5,5),(32,28,5),(37,28,1),(49,28,1),(32,29,5),(40,7,7),(42,5,1),(32,15,1),(20,2,3),(24,2,1),(41,2,3),(44,2,1),(25,2,1),(4,10,1),(16,5,1),(48,5,5),(8,5,11),(9,5,7),(12,5,5),(33,2,7)])
 (.split 9 [2,28,50]
 (.leaf [(0,28,1),(1,50,5),(16,7,7),(34,7,5),(32,28,5),(37,28,1),(49,28,1),(32,29,5),(48,29,2),(40,7,7),(42,7,1),(32,15,1),(20,2,3),(24,2,1),(41,2,3),(44,2,1),(25,2,1),(16,11,2),(18,9,2),(6,10,1),(6,50,2),(48,9,3),(4,9,9),(12,9,5),(33,2,7)])
 (.leaf [(0,28,1),(1,28,5),(1,50,5),(4,50,7),(11,50,1),(1,58,1),(3,58,5),(16,7,7),(32,7,5),(32,28,5),(37,28,1),(49,28,1),(40,7,7),(42,7,1),(32,15,1),(12,2,1),(20,2,3),(24,2,1),(41,2,3),(44,2,1),(25,2,1),(33,2,7)])))
 (.leaf [(0,28,1),(1,28,5),(1,50,5),(4,50,7),(9,50,7),(11,50,1),(25,50,1),(16,7,7),(32,7,5),(32,28,5),(37,28,1),(49,28,1),(40,7,7),(41,7,1),(42,7,1),(12,2,1),(20,2,3),(24,2,1),(41,2,2),(44,2,1),(12,7,4),(24,50,4),(8,2,11),(33,2,7)])))))))
 (.split 4 [7,28,31,50,55,62]
 (.split 17 [4,7,28,50]
 (.split 9 [4,7,17,50]
 (.leaf [(0,50,1),(8,50,5),(34,7,2),(36,7,3),(32,28,5),(33,28,7),(37,25,1),(32,29,1),(40,7,7),(41,7,1),(44,7,1),(10,28,4),(6,28,3),(10,4,1),(18,4,3),(34,4,1),(42,4,1),(41,4,1),(36,9,2),(48,4,1),(49,4,1),(32,21,4),(3,17,1),(11,17,1),(3,25,4),(56,9,1),(32,25,1),(41,17,1),(35,9,1),(34,9,2)])
 (.leaf [(0,50,1),(13,7,1),(12,7,4),(8,50,5),(25,50,1),(8,51,6),(24,51,2),(32,7,1),(34,7,4),(32,28,5),(33,28,7),(37,28,1),(32,29,1),(40,7,7),(41,7,1),(44,7,1),(10,28,4),(6,28,3),(10,4,1),(18,4,3),(34,4,1),(42,4,1),(41,4,2),(48,4,1),(49,4,1),(32,21,4),(3,17,1),(11,17,1),(56,17,1)]))
 (.split 13 [7,28]
 (.split 33 [4,7,13,15,50,28]
 (.leaf [(0,50,1),(8,50,5),(9,50,7),(8,51,2),(16,7,7),(32,28,5),(10,28,4),(6,28,3),(10,4,1),(18,4,3),(34,4,1),(42,4,1),(48,4,1),(49,4,1),(16,37,2),(20,33,2),(11,33,1),(25,33,1),(24,33,2)])
 (.split 16 [4,7,50]
 (.leaf [(8,50,5),(9,50,7),(11,50,1),(25,50,1),(34,7,4),(36,7,1),(32,28,4),(48,28,1),(32,29,4),(36,29,3),(48,13,2),(40,7,7),(44,7,1),(32,15,1),(10,20,4),(6,28,3),(10,4,1),(18,4,3),(34,4,1),(42,4,1),(32,13,2),(36,13,1),(48,4,1),(49,4,1),(37,16,1),(3,16,1),(3,50,4),(35,16,1),(5,16,1),(41,16,3),(1,16,11)])
 (.leaf [(0,50,1),(1,50,5),(8,50,5),(9,50,7),(11,50,1),(25,50,1),(34,7,4),(35,4,1),(32,28,5),(37,28,1),(41,28,1),(32,29,4),(36,29,3),(40,7,7),(41,7,1),(44,7,1),(10,28,4),(6,28,3),(10,4,1),(18,4,3),(34,4,1),(42,4,1),(41,4,1),(32,13,2),(48,4,1),(49,4,1),(20,7,3)])))
 (.split 35 [4,50]
 (.leaf [(0,50,1),(1,28,5),(12,7,5),(8,50,4),(24,50,1),(11,50,1),(25,35,1),(8,51,3),(24,35,4),(16,7,7),(32,28,5),(33,28,7),(37,28,1),(41,28,1),(40,7,7),(44,7,1),(8,39,1),(10,28,4),(6,28,3),(10,4,1),(18,4,3),(34,4,1),(42,4,1),(41,4,2),(48,4,1),(49,4,1),(8,35,3),(9,4,7)])
 (.split 56 [50,4]
 (.leaf [(0,50,1),(1,28,1),(5,28,4),(1,50,5),(8,7,5),(11,50,1),(25,50,1),(3,56,5),(1,58,2),(16,7,7),(32,7,5),(33,28,7),(37,28,1),(5,56,1),(40,7,7),(41,7,1),(44,7,1),(10,28,4),(6,28,3),(10,4,1),(18,4,3),(34,4,1),(42,4,1),(41,4,2),(48,4,1),(49,4,1),(1,56,3),(9,4,7)])
 (.split 36 [7,28]
 (.split 3 [50]
 (.leaf [(0,50,1),(1,28,5),(12,3,5),(8,50,5),(11,50,1),(25,50,1),(8,51,5),(16,7,7),(37,28,1),(1,60,6),(5,60,2),(40,7,7),(44,3,1),(8,39,1),(10,28,4),(6,28,3),(10,4,1),(18,4,3),(42,4,1),(41,4,3),(48,4,1),(49,4,1),(16,3,1),(24,3,5),(9,4,7),(32,3,11),(33,3,7),(34,3,5)])
 (.leaf [(0,50,1),(1,28,5),(1,50,5),(8,7,5),(8,50,5),(11,50,1),(25,50,1),(16,7,7),(33,28,7),(37,28,1),(1,60,1),(40,7,7),(44,7,1),(8,39,1),(10,28,4),(6,28,3),(10,4,1),(18,4,3),(34,4,1),(42,4,1),(41,4,3),(48,4,1),(49,4,1),(9,4,7)]))
 (.leaf [(0,50,1),(1,28,5),(1,50,5),(8,7,5),(8,50,5),(11,50,1),(25,50,1),(16,7,7),(33,28,7),(37,28,1),(41,28,1),(40,7,7),(41,7,1),(44,7,1),(10,28,4),(6,28,3),(10,4,1),(18,4,3),(34,4,1),(42,4,1),(41,4,1),(48,4,1),(49,4,1),(34,7,4),(48,28,4),(9,4,7),(32,4,11)]))))))
 (.split 16 [7,28,31,50,55,62]
 (.split 13 [7,16]
 (.split 42 [7,16]
 (.leaf [(0,7,1),(1,50,5),(9,50,7),(25,42,1),(1,58,1),(32,7,2),(34,7,3),(32,28,5),(33,28,7),(49,13,1),(32,29,1),(10,28,4),(18,28,3),(20,50,3),(36,50,4),(5,16,1),(3,16,1),(10,16,1),(36,16,1),(6,16,3),(41,16,3),(37,16,1),(32,13,3),(1,42,3),(11,16,1),(12,42,5)])
 (.leaf [(0,7,1),(1,50,5),(8,50,5),(9,50,7),(11,50,1),(25,50,1),(32,7,2),(34,7,3),(32,28,5),(33,28,7),(49,13,1),(32,29,1),(40,7,7),(44,7,1),(34,13,1),(10,28,4),(18,28,3),(20,50,3),(36,50,4),(5,16,1),(3,16,1),(10,16,1),(36,16,1),(6,16,3),(41,16,3),(37,16,1),(32,13,3)]))
 (.split 35 [7,16]
 (.leaf [(0,7,1),(1,28,5),(8,7,2),(12,7,3),(8,50,5),(9,50,7),(25,35,1),(8,51,1),(32,28,5),(33,28,7),(41,28,1),(49,28,1),(40,7,7),(42,7,1),(44,7,1),(10,28,4),(18,28,3),(20,50,3),(36,50,4),(5,16,1),(3,16,1),(10,16,1),(36,16,1),(6,16,3),(41,16,2),(37,16,1),(8,35,3),(11,16,1)])
 (.split 56 [50,28]
 (.split 9 [7,16,28,56,50,60]
 (.leaf [(0,7,1),(1,50,5),(32,7,5),(40,7,7),(32,15,2),(10,28,4),(18,28,3),(20,50,3),(36,50,4),(3,16,1),(10,16,1),(36,16,1),(6,16,3),(37,16,1),(11,16,1),(3,25,4),(42,9,1),(34,9,2),(44,9,1),(5,9,5),(12,9,5)])
 (.leaf [(0,7,1),(1,28,1),(5,28,4),(1,50,5),(8,7,5),(25,50,1),(3,56,4),(1,58,4),(32,7,5),(33,28,7),(41,28,1),(49,28,1),(40,7,7),(42,7,1),(44,7,1),(10,28,4),(18,28,3),(20,50,3),(36,50,4),(5,16,1),(3,16,1),(10,16,1),(36,16,1),(6,16,3),(41,16,2),(1,56,1),(37,16,1),(11,16,1)]))
 (.split 17 [28,50]
 (.leaf [(0,7,1),(8,7,5),(8,50,5),(9,50,7),(25,50,1),(8,51,1),(32,7,5),(32,28,5),(33,28,7),(49,28,1),(32,29,1),(42,7,1),(44,7,1),(41,7,1),(10,28,4),(18,28,3),(20,50,3),(36,50,4),(5,16,1),(3,16,1),(10,16,1),(36,16,1),(6,16,3),(41,16,2),(37,16,1),(11,16,1),(40,16,7)])
 (.leaf [(0,7,1),(8,7,5),(8,50,5),(9,50,7),(11,50,1),(25,50,1),(32,7,5),(32,28,5),(33,28,7),(41,28,1),(49,28,1),(42,7,1),(44,7,1),(10,28,4),(18,28,3),(20,50,3),(36,50,4),(5,16,1),(3,16,1),(10,16,1),(36,16,1),(6,16,3),(41,16,2),(37,16,1),(3,50,4),(5,28,4),(1,16,11),(40,16,7)])))))
 (.split 10 [7,28,31,50,62]
 (.leaf [(5,7,1),(0,28,1),(0,50,1),(0,55,6),(3,55,5),(1,28,5),(1,50,5),(9,50,7),(11,50,1),(1,58,1),(17,7,3),(18,7,3),(20,7,1),(32,7,5),(32,28,5),(33,28,7),(37,28,1),(41,28,1),(40,7,7),(32,15,1),(34,15,1),(6,50,3),(20,50,2),(36,50,2),(12,10,1),(25,10,1),(17,10,2),(24,10,1),(41,10,2),(35,10,1),(36,10,3),(44,10,1)])
 (.split 1 [7,28,31,50,55]
 (.leaf [(12,28,1),(0,50,1),(0,62,5),(8,62,2),(12,50,3),(24,62,1),(8,7,4),(13,7,1),(8,50,5),(9,50,7),(11,50,1),(25,50,1),(17,7,5),(18,7,1),(20,7,1),(32,7,5),(32,28,5),(33,28,7),(37,28,1),(41,28,1),(40,7,7),(41,7,2),(18,28,2),(6,28,3),(20,50,2),(36,50,5),(42,1,1),(44,1,1),(56,1,1)])
 (.leaf [(0,7,1),(12,28,1),(0,31,3),(5,31,2),(12,31,1),(24,7,4),(3,28,1),(34,50,1),(0,55,6),(32,55,1),(34,55,4),(0,62,5),(8,62,2),(12,50,3),(24,62,1),(8,7,4),(13,7,1),(8,50,5),(9,50,5),(11,50,1),(25,50,1),(41,50,2),(17,7,5),(18,7,1),(20,7,1),(32,7,5),(32,28,5),(33,28,7),(37,28,1),(41,28,1),(40,7,7),(42,7,1),(44,7,1),(18,28,2),(6,28,3),(20,50,2),(36,50,5),(5,28,3),(9,28,2),(3,50,4),(35,50,1)])))))
/-- {123,345,256}: some point of 1..6 lies in at least 1/2 of the members. -/
theorem bound_123_345_256 (F : Nat → Nat → Bool) (h : Family [7, 28, 50] (2^6) F) (K : Nat) :
    ∃ i, i < 6 ∧ 1 * size (2^6) K F ≤ 2 * freq (2^6) K i F :=
  main (L := [7, 28, 31, 50, 55, 62, 63]) (w := [4, 6, 6, 4, 6, 4]) (c := 15) (n := 6) (p := 1) (q := 2) t_123_345_256 (by decide +kernel) F
    (span_family h (by decide +kernel)) K

end UnionClosedTriples
#print axioms UnionClosedTriples.bound_123_345_256
