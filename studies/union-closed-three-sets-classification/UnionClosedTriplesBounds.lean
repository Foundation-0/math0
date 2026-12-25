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

def t_123_124 : T := .split 12 []
 (.leaf [(0,7,22),(4,7,10),(0,11,32),(1,12,23),(2,12,23)])
 (.split 1 [7,11]
 (.split 4 [1]
 (.leaf [(2,1,8),(2,4,1),(8,4,30)])
 (.split 2 [1]
 (.leaf [(8,1,1),(8,2,1)])
 (.leaf [(8,1,1)])))
 (.split 2 [7,11]
 (.split 4 [2]
 (.leaf [(8,4,30)])
 (.leaf [(8,2,1)]))
 (.leaf [(0,7,22),(4,7,10),(0,11,32)])))
/-- {123,124}: some point of 1..4 lies in at least 27/55 of the members. -/
theorem bound_123_124 (F : Nat → Nat → Bool) (h : Family [7, 11] (2^4) F) (K : Nat) :
    ∃ i, i < 4 ∧ 27 * size (2^4) K F ≤ 55 * freq (2^4) K i F :=
  main (L := [7, 11, 15]) (w := [31, 31, 24, 24]) (c := 54) (n := 4) (p := 27) (q := 55) t_123_124 (by decide +kernel) F
    (span_family h (by decide +kernel)) K

def t_123_145 : T := .split 1 [7,25]
 (.split 6 []
 (.leaf [(2,25,44),(3,25,3),(4,25,44),(5,25,3),(8,7,44),(9,6,3),(16,7,44),(17,6,3),(10,1,19),(12,1,19),(18,1,19),(20,1,19),(24,6,19)])
 (.leaf [(2,25,44),(3,25,3),(4,25,44),(5,25,3),(8,7,44),(9,7,3),(16,7,44),(17,7,3),(10,1,19),(12,1,19),(18,1,19),(20,1,19)]))
 (.split 10 [7,25]
 (.split 12 [10,25]
 (.split 17 [7,25]
 (.leaf [(0,7,22),(3,10,3),(9,10,3),(18,10,6),(20,10,19),(18,12,12),(5,12,3),(16,12,1),(24,12,5),(2,17,22),(4,17,22)])
 (.split 2 [7]
 (.leaf [(0,25,22),(16,7,43),(18,7,4),(3,10,3),(9,2,3),(18,10,3),(24,2,3),(20,10,13),(18,12,12),(24,14,6),(5,12,3),(16,12,1),(24,12,5),(20,2,6)])
 (.leaf [(0,7,22),(0,25,22),(16,7,43),(18,7,4),(3,10,3),(9,10,3),(18,10,3),(24,10,3),(20,10,19),(18,12,12),(5,12,3),(16,12,1),(24,12,5)])))
 (.split 18 [7,10]
 (.leaf [(0,7,22),(0,25,22),(4,25,44),(5,25,3),(3,10,3),(9,10,3),(6,10,6),(20,10,19),(6,26,7),(6,18,6),(17,18,3)])
 (.leaf [(0,7,22),(0,25,22),(4,25,44),(5,25,3),(16,7,44),(17,7,3),(3,10,3),(9,10,3),(6,10,6),(20,10,19),(24,10,6)])))
 (.split 12 [7,25]
 (.split 20 [7,12]
 (.leaf [(0,7,22),(0,25,22),(2,25,44),(3,25,3),(5,12,3),(9,12,3),(6,12,6),(18,12,19),(6,28,7),(6,20,6),(17,20,3)])
 (.leaf [(0,7,22),(0,25,22),(2,25,44),(3,25,3),(16,7,44),(17,7,3),(5,12,3),(9,12,3),(6,12,6),(18,12,19),(24,12,6)]))
 (.split 16 [7,25]
 (.split 17 []
 (.leaf [(0,7,22),(2,25,44),(18,25,3),(4,25,44),(20,25,3),(8,7,44),(9,7,3),(6,16,6),(3,16,3),(18,17,16),(5,16,3),(20,17,16)])
 (.split 24 []
 (.leaf [(0,7,22),(2,25,44),(18,25,3),(4,25,44),(20,25,3),(8,7,44),(9,7,3),(6,16,6),(3,16,3),(5,16,3),(6,24,13),(18,24,6),(20,24,6)])
 (.leaf [(0,7,22),(2,25,44),(18,25,3),(4,25,44),(20,25,3),(9,7,3),(6,16,6),(3,16,3),(5,16,3),(8,16,44)])))
 (.leaf [(0,7,22),(0,25,22),(2,25,44),(3,25,3),(4,25,44),(5,25,3),(8,7,44),(9,7,3),(17,7,3),(18,7,19),(20,7,19)]))))
/-- {123,145}: some point of 1..5 lies in at least 23/47 of the members. -/
theorem bound_123_145 (F : Nat → Nat → Bool) (h : Family [7, 25] (2^5) F) (K : Nat) :
    ∃ i, i < 5 ∧ 23 * size (2^5) K F ≤ 47 * freq (2^5) K i F :=
  main (L := [7, 25, 31]) (w := [41, 25, 25, 25, 25]) (c := 69) (n := 5) (p := 23) (q := 47) t_123_145 (by decide +kernel) F
    (span_family h (by decide +kernel)) K

def t_123_124_134 : T := .split 2 [7,11]
 (.split 4 [2,13]
 (.split 1 [2,4]
 (.leaf [(12,2,1),(8,6,2),(8,1,1)])
 (.leaf [(12,2,1),(8,6,2)]))
 (.leaf [(1,13,1),(0,13,4),(1,2,1),(12,2,1)]))
 (.split 4 [7,13]
 (.leaf [(0,11,5),(1,4,1),(10,4,1)])
 (.leaf [(0,7,4),(6,7,1),(0,11,2),(1,11,1),(8,11,2),(1,13,2),(0,13,3)]))
/-- {123,124,134}: some point of 1..4 lies in at least 1/2 of the members. -/
theorem bound_123_124_134 (F : Nat → Nat → Bool) (h : Family [7, 11, 13] (2^4) F) (K : Nat) :
    ∃ i, i < 4 ∧ 1 * size (2^4) K F ≤ 2 * freq (2^4) K i F :=
  main (L := [7, 11, 13, 15]) (w := [6, 4, 4, 4]) (c := 9) (n := 4) (p := 1) (q := 2) t_123_124_134 (by decide +kernel) F
    (span_family h (by decide +kernel)) K

def t_123_124_125 : T := .split 12 [7]
 (.split 16 [19,7,11,12]
 (.leaf [(4,7,2),(0,11,2),(1,12,1),(2,12,1),(17,12,1),(1,28,2),(18,12,1),(2,28,2),(5,16,1),(6,16,1),(9,16,1),(10,16,1)])
 (.split 20 [7,12]
 (.leaf [(4,7,2),(8,11,2),(0,19,2),(0,27,4),(1,12,1),(2,12,1),(17,12,1),(1,28,2),(18,12,1),(2,28,1),(6,28,1),(2,20,1),(5,20,1)])
 (.split 24 [11,12]
 (.leaf [(4,7,2),(0,11,2),(0,19,2),(4,19,2),(0,23,2),(1,12,1),(2,12,1),(17,12,1),(1,28,1),(5,24,1),(18,12,1),(2,28,1),(6,24,1),(1,24,1),(2,24,1)])
 (.leaf [(4,7,2),(0,11,2),(1,19,2),(2,23,2),(4,19,2),(0,27,4),(1,12,1),(2,12,1),(17,12,1),(18,12,1)]))))
 (.split 20 [7]
 (.split 24 [11,20]
 (.leaf [(4,7,2),(0,11,2),(0,15,2),(4,11,2),(0,19,2),(2,20,1),(1,20,1),(9,20,1),(5,24,1),(1,28,1),(10,20,1),(6,24,1),(2,28,1),(1,24,1),(2,24,1)])
 (.split 5 [7,11,20]
 (.split 6 [20]
 (.leaf [(0,11,2),(1,19,1),(2,19,1),(0,27,4),(9,20,1),(8,21,2),(10,20,1),(8,5,1),(8,6,1)])
 (.leaf [(0,11,2),(1,19,1),(2,19,1),(0,27,4),(2,20,1),(9,20,1),(8,21,2),(10,20,1),(8,5,1)]))
 (.split 6 [7,11,20]
 (.leaf [(0,11,2),(1,19,1),(2,19,1),(0,27,4),(1,20,1),(9,20,1),(10,20,1),(8,22,2),(8,6,1)])
 (.split 17 [19,20,11]
 (.leaf [(4,7,2),(0,11,2),(1,15,1),(2,15,1),(4,11,2),(2,20,1),(9,20,1),(8,21,2),(10,20,1),(8,17,1)])
 (.split 18 [19,20,11]
 (.leaf [(4,7,2),(0,11,2),(1,15,1),(2,15,1),(4,11,2),(1,20,1),(9,20,1),(10,20,1),(8,22,2),(8,18,1)])
 (.leaf [(4,7,2),(0,11,2),(1,15,1),(2,15,1),(4,11,2),(1,19,1),(2,19,1),(0,27,4),(2,20,1),(1,20,1),(9,20,1),(10,20,1)]))))))
 (.split 24 [11]
 (.split 4 [7,11,19,24]
 (.leaf [(0,11,2),(0,19,2),(1,24,1),(5,24,1),(1,28,2),(6,24,1),(2,28,2),(2,24,1),(9,4,1),(10,4,1),(17,4,1),(18,4,1),(8,4,4),(16,4,4)])
 (.leaf [(8,11,2),(0,15,2),(8,7,2),(1,19,1),(0,19,1),(2,23,2),(1,23,1),(0,23,1),(1,24,1),(5,24,1),(6,24,1),(2,24,1),(0,7,2)]))
 (.split 5 [7,11,19]
 (.split 9 [11,5,19]
 (.leaf [(1,19,1),(2,19,1),(16,5,1),(16,9,1),(16,13,2),(17,13,1)])
 (.split 17 [19,5,11]
 (.leaf [(0,11,2),(8,5,1),(8,17,1),(8,21,2)])
 (.split 6 []
 (.leaf [(0,11,2),(1,19,1),(2,19,1),(0,27,4),(8,5,1),(16,5,1),(8,6,1),(16,6,1)])
 (.split 10 [11,19]
 (.leaf [(1,19,1),(2,19,1),(8,5,1),(16,5,1),(4,10,1),(16,10,1)])
 (.leaf [(0,11,2),(1,19,1),(2,19,1),(0,27,4),(8,5,1),(16,5,1)])))))
 (.split 6 [7,11,19]
 (.split 10 [11,6,19]
 (.leaf [(1,19,1),(2,19,1),(16,6,1),(16,10,1),(16,14,2),(18,14,1)])
 (.split 18 [19,6,11]
 (.leaf [(0,11,2),(8,6,1),(8,18,1),(8,22,2)])
 (.split 9 [11,19]
 (.leaf [(1,19,1),(2,19,1),(8,6,1),(16,6,1),(4,9,1),(16,9,1)])
 (.leaf [(0,11,2),(1,19,1),(2,19,1),(0,27,4),(8,6,1),(16,6,1)]))))
 (.split 9 [11,7,19]
 (.split 17 [19,7,9]
 (.leaf [(0,7,2),(4,9,1),(4,17,1),(4,25,2)])
 (.split 10 []
 (.leaf [(0,7,2),(1,19,1),(2,19,1),(2,23,2),(4,19,2),(4,9,1),(16,9,1),(4,10,1),(16,10,1)])
 (.leaf [(4,7,1),(0,7,1),(1,19,1),(2,19,1),(2,23,2),(4,19,2),(4,9,1),(16,9,1)])))
 (.split 10 [11,7,19]
 (.split 18 [19,7,10]
 (.leaf [(0,7,2),(4,10,1),(4,18,1),(4,26,2)])
 (.leaf [(4,7,1),(0,7,1),(1,19,1),(2,19,1),(2,23,2),(4,19,2),(4,10,1),(16,10,1)]))
 (.split 17 [19,7,11]
 (.leaf [(4,7,1),(0,7,1),(0,11,2),(1,15,2),(8,7,1),(0,15,1),(4,17,1),(8,17,1)])
 (.split 18 [19,7,11]
 (.leaf [(4,7,1),(0,7,1),(0,11,2),(1,15,2),(8,7,1),(0,15,1),(4,18,1),(8,18,1)])
 (.leaf [(4,7,2),(0,11,2),(1,15,2),(8,7,2),(1,19,1),(2,19,1),(2,23,2),(4,19,2),(0,27,4)])))))))))
/-- {123,124,125}: some point of 1..5 lies in at least 1/2 of the members. -/
theorem bound_123_124_125 (F : Nat → Nat → Bool) (h : Family [7, 11, 19] (2^5) F) (K : Nat) :
    ∃ i, i < 5 ∧ 1 * size (2^5) K F ≤ 2 * freq (2^5) K i F :=
  main (L := [7, 11, 15, 19, 23, 27, 31]) (w := [3, 3, 2, 2, 2]) (c := 6) (n := 5) (p := 1) (q := 2) t_123_124_125 (by decide +kernel) F
    (span_family h (by decide +kernel)) K

def t_123_124_345 : T := .split 4 [7,11,28]
 (.split 8 [11,4]
 (.split 3 []
 (.leaf [(2,28,4),(18,12,3),(1,28,4),(17,12,3),(16,7,3),(20,3,4),(16,11,7),(9,4,1),(5,8,1),(1,12,3),(10,4,1),(6,8,1),(2,12,3),(17,4,1),(18,4,1),(17,8,1),(18,8,1),(16,3,1)])
 (.leaf [(2,28,4),(18,12,3),(1,28,4),(17,12,3),(16,7,4),(20,7,3),(16,11,7),(9,4,1),(5,8,1),(1,12,3),(10,4,1),(6,8,1),(2,12,3),(17,4,1),(18,4,1),(17,8,1),(18,8,1)]))
 (.split 12 []
 (.leaf [(0,11,5),(2,28,4),(18,12,3),(1,28,4),(17,12,3),(16,7,6),(20,7,1),(16,11,5),(17,11,1),(18,11,1),(9,4,1),(5,12,1),(1,12,3),(10,4,1),(6,12,1),(2,12,3),(17,4,1),(18,4,1)])
 (.split 1 [4,11,28]
 (.split 2 [1,4,28]
 (.leaf [(16,7,7),(16,11,4),(17,11,3),(9,4,1),(10,4,1),(17,4,1),(18,4,1),(18,1,1),(24,1,1),(24,2,1)])
 (.leaf [(16,7,7),(16,11,4),(17,11,3),(9,4,1),(10,4,1),(17,4,1),(18,4,1),(18,1,1),(24,1,1),(6,28,1),(18,28,3)]))
 (.leaf [(0,11,5),(2,28,7),(16,7,7),(16,11,4),(18,11,3),(9,4,1),(10,4,1),(17,4,1),(18,4,1),(5,28,1),(17,28,4)]))))
 (.split 8 [11,7,28]
 (.split 12 []
 (.leaf [(0,7,4),(3,7,1),(2,28,4),(18,12,3),(1,28,4),(17,12,3),(16,7,6),(20,7,1),(16,11,5),(17,11,1),(18,11,1),(5,8,1),(9,12,1),(1,12,3),(6,8,1),(10,12,1),(2,12,3),(17,8,1),(18,8,1)])
 (.split 1 [7,8,28]
 (.split 2 [1,8,28]
 (.leaf [(16,7,7),(16,11,4),(17,10,3),(5,8,1),(6,8,1),(17,8,1),(18,8,1),(18,1,1),(20,1,1),(20,2,1)])
 (.leaf [(16,7,7),(16,11,4),(17,11,3),(5,8,1),(6,8,1),(17,8,1),(18,8,1),(18,1,1),(20,1,1),(10,28,1),(18,28,3)]))
 (.leaf [(0,7,4),(3,7,1),(2,28,7),(16,7,7),(16,11,4),(18,11,3),(5,8,1),(6,8,1),(17,8,1),(18,8,1),(9,28,1),(17,28,4)])))
 (.split 12 [7,28]
 (.leaf [(0,7,4),(3,7,1),(0,11,5),(2,28,4),(18,12,3),(1,28,4),(17,12,3),(16,7,7),(16,11,4),(17,11,2),(18,11,1),(1,12,3),(5,12,1),(9,12,1),(2,12,3),(6,12,1),(10,12,1)])
 (.leaf [(0,7,4),(3,7,1),(0,11,5),(0,15,3),(5,11,1),(6,11,1),(9,7,1),(10,7,1),(1,15,2),(2,15,2),(2,28,5),(18,28,2),(0,28,1),(1,28,5),(17,28,2),(16,7,7),(16,11,4),(17,11,3)])))
/-- {123,124,345}: some point of 1..5 lies in at least 1/2 of the members. -/
theorem bound_123_124_345 (F : Nat → Nat → Bool) (h : Family [7, 11, 28] (2^5) F) (K : Nat) :
    ∃ i, i < 5 ∧ 1 * size (2^5) K F ≤ 2 * freq (2^5) K i F :=
  main (L := [7, 11, 15, 28, 31]) (w := [6, 6, 6, 6, 2]) (c := 13) (n := 5) (p := 1) (q := 2) t_123_124_345 (by decide +kernel) F
    (span_family h (by decide +kernel)) K

def t_123_124_235 : T := .split 1 [7,11,15,22]
 (.split 4 [1,22]
 (.split 12 [1,22]
 (.split 17 [4,11,12]
 (.leaf [(2,1,1),(18,1,2),(2,17,1),(2,4,1),(10,4,2),(2,12,1)])
 (.leaf [(2,1,1),(18,1,2),(20,1,2),(28,1,1),(24,5,2),(20,13,1),(2,4,1),(10,4,2),(2,12,1),(24,11,4),(25,11,1),(16,1,8)]))
 (.leaf [(16,11,5),(2,1,1),(18,1,2),(20,1,2),(24,5,3),(25,4,1),(2,4,1),(10,4,2),(9,4,2),(24,22,3),(28,22,1),(8,4,8)]))
 (.split 17 [11]
 (.split 9 [17]
 (.leaf [(0,22,3),(8,22,5),(2,1,1),(12,1,2),(18,1,2),(2,17,1),(20,1,2),(28,1,1),(12,17,1),(20,9,1)])
 (.leaf [(0,22,3),(2,1,1),(12,1,2),(18,1,2),(2,17,1),(20,1,2),(28,1,1),(12,17,1),(10,22,2),(24,22,3),(8,1,8)]))
 (.leaf [(2,22,1),(0,22,2),(8,22,5),(2,1,1),(12,1,2),(18,1,2),(20,1,2),(28,1,1),(24,11,5),(16,1,8)])))
 (.split 4 [7,11,22,23]
 (.split 12 [22]
 (.split 20 [12]
 (.leaf [(8,11,3),(16,11,5),(2,4,1),(9,4,2),(10,4,2),(2,12,1),(17,4,2),(25,4,1),(17,12,1),(9,20,1)])
 (.leaf [(8,11,3),(2,4,1),(9,4,2),(10,4,2),(2,12,1),(17,4,2),(25,4,1),(17,12,1),(18,11,2),(24,11,3),(16,4,8)]))
 (.leaf [(16,11,5),(2,4,1),(9,4,2),(10,4,2),(17,4,2),(25,4,1),(0,11,3),(24,22,5),(8,4,8)]))
 (.split 12 [7,22]
 (.leaf [(0,7,6),(8,11,3),(2,22,2),(18,22,1),(0,23,4),(2,23,1),(16,7,3),(16,11,5),(9,12,2),(10,12,2),(2,12,1),(17,12,3),(25,12,1)])
 (.split 17 [7,11]
 (.leaf [(0,7,6),(8,11,3),(9,7,3),(10,7,2),(0,15,3),(2,22,1),(0,22,1),(16,22,1),(8,22,5),(2,17,3),(20,17,2),(28,17,1)])
 (.leaf [(0,7,6),(8,11,3),(9,7,3),(10,7,2),(0,15,3),(2,22,3),(0,23,1),(2,23,1),(16,7,3),(18,7,2),(20,7,1),(8,22,5),(16,11,5)]))))
/-- {123,124,235}: some point of 1..5 lies in at least 1/2 of the members. -/
theorem bound_123_124_235 (F : Nat → Nat → Bool) (h : Family [7, 11, 22] (2^5) F) (K : Nat) :
    ∃ i, i < 5 ∧ 1 * size (2^5) K F ≤ 2 * freq (2^5) K i F :=
  main (L := [7, 11, 15, 22, 23, 31]) (w := [5, 6, 5, 2, 2]) (c := 10) (n := 5) (p := 1) (q := 2) t_123_124_235 (by decide +kernel) F
    (span_family h (by decide +kernel)) K

end UnionClosedTriples
#print axioms UnionClosedTriples.bound_123_124
#print axioms UnionClosedTriples.bound_123_145
#print axioms UnionClosedTriples.bound_123_124_134
#print axioms UnionClosedTriples.bound_123_124_125
#print axioms UnionClosedTriples.bound_123_124_345
#print axioms UnionClosedTriples.bound_123_124_235
