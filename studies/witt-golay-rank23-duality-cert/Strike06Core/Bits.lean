/-
  Strike06Core.Bits — F₂-vectors encoded as natural-number bitmasks.
  Inner product `dotb`, characters `chi`, the orthogonality relation,
  F₂-spans `spanList`, a bitmask duplicate checker, and the column-space
  lemma for symmetric sums Σ w wᵀ with Σ w = 0.
-/
import Strike06Core.Sums

namespace S06

/-! ## Inner product and characters -/

/-- F₂ inner product of the low `m` bits of `x` and `u`. -/
def dotb : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | m+1, x, u => dotb m x u ^^ (x.testBit m && u.testBit m)

/-- The character `(-1)^{x·u}`. -/
def chi (m x u : Nat) : Int := if dotb m x u then -1 else 1

/-- `lowZero m u` iff the low `m` bits of `u` vanish. -/
def lowZero : Nat → Nat → Bool
  | 0, _ => true
  | m+1, u => lowZero m u && !u.testBit m

theorem dotb_xor_right (m x u v : Nat) : dotb m x (u ^^^ v) = (dotb m x u ^^ dotb m x v) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [dotb, ih, Nat.testBit_xor]
    cases dotb m x u <;> cases dotb m x v <;> cases x.testBit m <;> cases u.testBit m <;>
      cases v.testBit m <;> rfl

theorem dotb_xor_left (m x y u : Nat) : dotb m (x ^^^ y) u = (dotb m x u ^^ dotb m y u) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [dotb, ih, Nat.testBit_xor]
    cases dotb m x u <;> cases dotb m y u <;> cases x.testBit m <;> cases y.testBit m <;>
      cases u.testBit m <;> rfl

theorem dotb_comm (m x u : Nat) : dotb m x u = dotb m u x := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [dotb, ih, Bool.and_comm]

theorem dotb_zero_right (m x : Nat) : dotb m x 0 = false := by
  induction m with
  | zero => rfl
  | succ m ih => simp [dotb, ih]

theorem dotb_zero_left (m u : Nat) : dotb m 0 u = false := by
  rw [dotb_comm]; exact dotb_zero_right m u

theorem dotb_congr_left {m x x' u : Nat} (h : ∀ i < m, x.testBit i = x'.testBit i) :
    dotb m x u = dotb m x' u := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [dotb]
    rw [ih (fun i hi => h i (by omega)), h m (by omega)]

theorem chi_mul (m x u v : Nat) : chi m x u * chi m x v = chi m x (u ^^^ v) := by
  unfold chi; rw [dotb_xor_right]
  cases dotb m x u <;> cases dotb m x v <;> decide

theorem chi_sq (m x u : Nat) : chi m x u * chi m x u = 1 := by
  unfold chi; cases dotb m x u <;> decide

/-- Orthogonality of characters on F₂^m. -/
theorem orth (m u : Nat) :
    tot (List.range (2^m)) (fun x => chi m x u) = if lowZero m u then (2^m : Int) else 0 := by
  induction m with
  | zero => simp [chi, dotb, lowZero, tot]
  | succ m ih =>
    have hsplit : List.range (2^(m+1)) = List.range (2^m) ++ (List.range (2^m)).map (fun x => 2^m + x) := by
      rw [Nat.pow_succ, Nat.mul_two]; exact List.range_add
    rw [hsplit, tot_append, tot_map]
    have h1 : tot (List.range (2^m)) (fun x => chi (m+1) x u) = tot (List.range (2^m)) (fun x => chi m x u) := by
      apply tot_congr; intro x hx
      have hx' : x < 2^m := List.mem_range.mp hx
      simp [chi, dotb, Nat.testBit_lt_two_pow hx']
    have h2 : tot (List.range (2^m)) (fun x => chi (m+1) (2^m + x) u)
        = tot (List.range (2^m)) (fun x => chi m x u * (if u.testBit m then -1 else 1)) := by
      apply tot_congr; intro x hx
      have hx' : x < 2^m := List.mem_range.mp hx
      have hd : dotb m (2^m + x) u = dotb m x u :=
        dotb_congr_left (fun i hi => Nat.testBit_two_pow_add_gt hi x)
      have hb : (2^m + x).testBit m = true := by
        rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hx']; rfl
      simp only [chi, dotb, hd, hb, Bool.true_and]
      cases dotb m x u <;> cases u.testBit m <;> decide
    rw [h1, h2, tot_mul_right, ih]
    simp only [lowZero]
    by_cases hl : lowZero m u = true <;> by_cases hb : u.testBit m = true <;>
      simp [hl, hb, Int.pow_succ] <;> omega

theorem lowZero_iff {m u : Nat} (hu : u < 2^m) : lowZero m u = true ↔ u = 0 := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.zero_testBit]
    by_cases hi : i < m
    · -- low bits vanish
      have key : ∀ m u, lowZero m u = true → ∀ i < m, u.testBit i = false := by
        intro m
        induction m with
        | zero => intro u _ i hi; omega
        | succ m ih =>
          intro u hu i hi
          simp only [lowZero, Bool.and_eq_true, Bool.not_eq_true'] at hu
          by_cases him : i = m
          · subst him; exact hu.2
          · exact ih u hu.1 i (by omega)
      exact key m u h i hi
    · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hu (Nat.pow_le_pow_right (by decide) (by omega)))
  · intro h; subst h
    have key : ∀ m, lowZero m 0 = true := by
      intro m; induction m with
      | zero => rfl
      | succ m ih => simp [lowZero, ih]
    exact key m

theorem xor_lt_two_pow' {m a b : Nat} (ha : a < 2^m) (hb : b < 2^m) : a ^^^ b < 2^m :=
  Nat.xor_lt_two_pow ha hb

theorem xor_eq_zero_iff (a b : Nat) : a ^^^ b = 0 ↔ a = b := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq; intro i
    have := congrArg (fun n => n.testBit i) h
    simp only [Nat.testBit_xor, Nat.zero_testBit] at this
    cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all
  · intro h; subst h; exact Nat.xor_self a

/-! ## xor-sums of lists -/

def xorAll (l : List Nat) : Nat := l.foldr (fun a acc => a ^^^ acc) 0

@[simp] theorem xorAll_nil : xorAll [] = 0 := rfl
@[simp] theorem xorAll_cons (a : Nat) (l : List Nat) : xorAll (a :: l) = a ^^^ xorAll l := rfl

theorem testBit_xorAll (l : List Nat) (c : Nat) :
    (xorAll l).testBit c = par l (fun w => w.testBit c) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [Nat.testBit_xor, ih]

theorem xorAll_lt {m : Nat} : ∀ {l : List Nat}, (∀ w ∈ l, w < 2^m) → xorAll l < 2^m
  | [], _ => Nat.two_pow_pos m
  | a :: l, h => by
    simp only [xorAll_cons]
    exact Nat.xor_lt_two_pow (h a (List.mem_cons_self ..))
      (xorAll_lt (fun w hw => h w (List.mem_cons_of_mem _ hw)))

/-- xor of the entries selected by `f`. -/
def xorF (l : List Nat) (f : Nat → Bool) : Nat := xorAll (l.filter f)

theorem testBit_xorF (l : List Nat) (f : Nat → Bool) (c : Nat) :
    (xorF l f).testBit c = par l (fun w => f w && w.testBit c) := by
  unfold xorF; rw [testBit_xorAll, par_filter]

/-! ## Spans -/

/-- All 2^|qs| subset-xors of `qs` (with repetition if dependent). -/
def spanList : List Nat → List Nat
  | [] => [0]
  | q :: qs => spanList qs ++ (spanList qs).map (fun s => s ^^^ q)

theorem length_spanList (qs : List Nat) : (spanList qs).length = 2 ^ qs.length := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp [spanList, ih, Nat.pow_succ, Nat.mul_two]

theorem zero_mem_spanList (qs : List Nat) : 0 ∈ spanList qs := by
  induction qs with
  | nil => simp [spanList]
  | cons q qs ih => simp [spanList, ih]

theorem xor_assoc4 (a b c : Nat) : a ^^^ c ^^^ (b ^^^ c) = a ^^^ b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> rfl

theorem xor_assoc3 (a b c : Nat) : a ^^^ c ^^^ b = a ^^^ b ^^^ c := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> rfl

theorem xor_mem_spanList {qs : List Nat} {a b : Nat} (ha : a ∈ spanList qs) (hb : b ∈ spanList qs) :
    a ^^^ b ∈ spanList qs := by
  induction qs generalizing a b with
  | nil =>
    simp [spanList] at ha hb; subst ha; subst hb; simp [spanList]
  | cons q qs ih =>
    simp only [spanList, List.mem_append, List.mem_map] at ha hb ⊢
    rcases ha with ha | ⟨a', ha', rfl⟩ <;> rcases hb with hb | ⟨b', hb', rfl⟩
    · exact Or.inl (ih ha hb)
    · exact Or.inr ⟨a ^^^ b', ih ha hb', by rw [Nat.xor_assoc]⟩
    · exact Or.inr ⟨a' ^^^ b, ih ha' hb, (xor_assoc3 a' b q).symm⟩
    · exact Or.inl (by rw [xor_assoc4]; exact ih ha' hb')

theorem mem_spanList_of_mem {qs : List Nat} {q : Nat} (h : q ∈ qs) : q ∈ spanList qs := by
  induction qs with
  | nil => cases h
  | cons p ps ih =>
    simp only [spanList, List.mem_append, List.mem_map]
    rcases List.mem_cons.mp h with h | h
    · subst h; exact Or.inr ⟨0, zero_mem_spanList ps, Nat.zero_xor q⟩
    · exact Or.inl (ih h)

/-- A span of vectors lying in a span lies in that span. -/
theorem spanList_subset {B Q : List Nat} (h : ∀ b ∈ B, b ∈ spanList Q) :
    ∀ y ∈ spanList B, y ∈ spanList Q := by
  induction B with
  | nil => intro y hy; simp [spanList] at hy; subst hy; exact zero_mem_spanList Q
  | cons b bs ih =>
    intro y hy
    simp only [spanList, List.mem_append, List.mem_map] at hy
    have ih' := ih (fun c hc => h c (List.mem_cons_of_mem _ hc))
    rcases hy with hy | ⟨s, hs, rfl⟩
    · exact ih' y hy
    · exact xor_mem_spanList (ih' s hs) (h b (List.mem_cons_self ..))

/-- Pigeonhole on spans: an injective span inside a span is no larger. -/
theorem span_card_le {B Q : List Nat} (hn : (spanList B).Nodup) (h : ∀ b ∈ B, b ∈ spanList Q) :
    B.length ≤ Q.length := by
  have := length_le_of_nodup_subset hn (spanList_subset h)
  rw [length_spanList, length_spanList] at this
  exact (Nat.pow_le_pow_iff_right (by decide)).mp this

/-! ## A bitmask duplicate checker -/

def nodupB : List Nat → Nat → Bool
  | [], _ => true
  | a :: l, seen => !(seen.testBit a) && nodupB l (seen ||| (1 <<< a))

theorem testBit_or_shift (seen a b : Nat) :
    (seen ||| (1 <<< a)).testBit b = (seen.testBit b || decide (b = a)) := by
  rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
  by_cases h : b = a
  · subst h; simp
  · have : ¬ a = b := fun h' => h h'.symm
    simp [h, this]

theorem nodupB_sound : ∀ (l : List Nat) (seen : Nat), nodupB l seen = true →
    l.Nodup ∧ ∀ a ∈ l, seen.testBit a = false
  | [], _, _ => ⟨List.nodup_nil, fun _ h => by cases h⟩
  | a :: l, seen, h => by
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hn, hrest⟩ := nodupB_sound l _ h.2
    refine ⟨List.nodup_cons.mpr ⟨?_, hn⟩, ?_⟩
    · intro ha
      have := hrest a ha
      rw [testBit_or_shift] at this
      simp at this
    · intro b hb
      rcases List.mem_cons.mp hb with hb | hb
      · subst hb; exact h.1
      · have := hrest b hb
        rw [testBit_or_shift] at this
        simp only [Bool.or_eq_false_iff] at this
        exact this.1

/-! ## Column-space lemma for Σ w wᵀ with Σ w = 0 -/

theorem xorAll_split (R : List Nat) (f : Nat → Bool) :
    xorAll R = xorF R f ^^^ xorF R (fun w => !f w) := by
  apply Nat.eq_of_testBit_eq; intro c
  rw [Nat.testBit_xor, testBit_xorAll, testBit_xorF, testBit_xorF, ← par_xor]
  apply par_congr; intro w _
  cases f w <;> cases w.testBit c <;> rfl

theorem par_not (R : List Nat) (f : Nat → Bool) :
    par R (fun w => !f w) = (par R (fun _ => true) ^^ par R f) := by
  rw [← par_xor]; apply par_congr; intro w _; cases f w <;> rfl

theorem xorF_cons (r : Nat) (R : List Nat) (f : Nat → Bool) :
    xorF (r :: R) f = cond (f r) (r ^^^ xorF R f) (xorF R f) := by
  unfold xorF; simp only [List.filter_cons]; cases h : f r <;> simp [h]

/-- S1: the selected xor, corrected by `a` when the selection is odd, lies in the span
of the `a`-translates. -/
theorem S1 (a : Nat) (f : Nat → Bool) : ∀ R : List Nat,
    xorF R f ^^^ cond (par R f) a 0 ∈ spanList (R.map (fun w => w ^^^ a))
  | [] => by simp [xorF, spanList]
  | r :: R => by
    have ih := S1 a f R
    simp only [List.map_cons, spanList, List.mem_append, List.mem_map]
    rw [xorF_cons, par_cons]
    cases hf : f r
    · simp only [Bool.cond_false, Bool.false_xor]; exact Or.inl ih
    · refine Or.inr ⟨_, ih, ?_⟩
      simp only [Bool.cond_true, Bool.true_xor]
      apply Nat.eq_of_testBit_eq; intro i
      cases hp : par R f
      · simp only [Bool.cond_false, Bool.cond_true, Bool.not_false, Nat.testBit_xor, Nat.zero_testBit]
        cases (xorF R f).testBit i <;> cases a.testBit i <;> cases r.testBit i <;> rfl
      · simp only [Bool.cond_false, Bool.cond_true, Bool.not_true, Nat.testBit_xor, Nat.zero_testBit]
        cases (xorF R f).testBit i <;> cases a.testBit i <;> cases r.testBit i <;> rfl

/-- Lemma G.  If `P = a :: c :: R` has xor-sum zero and `R` has even length, then
every even selection of `P` lies in a span of `|R| = |P| - 2` vectors. -/
theorem lemmaG {a c : Nat} {R : List Nat} (hsum : xorAll (a :: c :: R) = 0)
    (heven : par R (fun _ => true) = false) (f : Nat → Bool)
    (hf : par (a :: c :: R) f = false) :
    xorF (a :: c :: R) f ∈ spanList (R.map (fun w => w ^^^ a)) := by
  have hc : c = a ^^^ xorAll R := by
    simp only [xorAll_cons] at hsum
    apply Nat.eq_of_testBit_eq; intro i
    have h := congrArg (fun n => n.testBit i) hsum
    simp only [Nat.testBit_xor, Nat.zero_testBit] at h ⊢
    revert h
    cases a.testBit i <;> cases c.testBit i <;> cases (xorAll R).testBit i <;> decide
  have hsplit := xorAll_split R f
  have hnot := par_not R f
  rw [heven, Bool.false_xor] at hnot
  have S1f := S1 a f R
  have S1n := S1 a (fun w => !f w) R
  simp only [par_cons] at hf
  rw [xorF_cons, xorF_cons]
  cases hfa : f a <;> cases hfc : f c <;>
    simp only [hfa, hfc, Bool.false_xor, Bool.true_xor, Bool.cond_true, Bool.cond_false] at hf ⊢
  · -- neither selected
    rw [hf] at S1f; simpa using S1f
  · -- c only: c ^^^ xorF R f = xorF R (!f) ^^^ a
    have hp : par R f = true := by cases h : par R f <;> simp_all
    rw [hnot, hp] at S1n
    have : c ^^^ xorF R f = xorF R (fun w => !f w) ^^^ a := by
      rw [hc, hsplit]
      apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_xor]
      cases a.testBit i <;> cases (xorF R f).testBit i <;>
        cases (xorF R (fun w => !f w)).testBit i <;> rfl
    rw [this]; simpa using S1n
  · -- a only
    have hp : par R f = true := by cases h : par R f <;> simp_all
    rw [hp] at S1f
    rw [Nat.xor_comm]; simpa using S1f
  · -- both: a ^^^ (c ^^^ xorF R f) = xorF R (!f)
    have hp : par R f = false := by cases h : par R f <;> simp_all
    rw [hnot, hp] at S1n
    have : a ^^^ (c ^^^ xorF R f) = xorF R (fun w => !f w) := by
      rw [hc, hsplit]
      apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_xor]
      cases a.testBit i <;> cases (xorF R f).testBit i <;>
        cases (xorF R (fun w => !f w)).testBit i <;> rfl
    rw [this]; simpa using S1n

end S06
