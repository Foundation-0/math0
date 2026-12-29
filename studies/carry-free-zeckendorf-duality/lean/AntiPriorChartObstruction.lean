import Init

/-!
A word lists its occupied positions in decreasing order, with positions
numbered from zero. Position i uses sites i and i+1. Thus n+1 sites
represent n Zeckendorf digits. Every family below is an actual list of
distinct words. No interval assumption is imposed on either support.
-/
namespace Carry

abbrev Word := List Nat
abbrev Family := List Word
abbrev Mask := Nat → Bool

/-- Number of matchings of a path on s sites, i.e. F_(s+1). -/
def cap : Nat → Nat
  | 0 => 1
  | 1 => 1
  | s+2 => cap (s+1) + cap s

theorem cap_pos (s : Nat) : 0 < cap s := by
  induction s with
  | zero => decide
  | succ s ih =>
    cases s with
    | zero => decide
    | succ s => rw [cap]; omega

theorem cap_step (s : Nat) : cap s ≤ cap (s+1) := by
  cases s with
  | zero => decide
  | succ s => rw [cap.eq_3]; omega

theorem cap_mono {i j : Nat} (h : i ≤ j) : cap i ≤ cap j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (cap_step _)

def mass (p : Mask) : Nat → Nat
  | 0 => 0
  | n+1 => mass p n + (if p n then 1 else 0)

/-- The top site is left unmatched, or paired with its predecessor. -/
def pack (p : Mask) : Nat → Family
  | 0 => [[]]
  | 1 => [[]]
  | n+2 => pack p (n+1) ++
      if p n && p (n+1) then (pack p n).map (n :: ·) else []

def free : Mask := fun _ => true

theorem split {p : Mask} {n : Nat} {w : Word} :
    w ∈ pack p (n+2) ↔ w ∈ pack p (n+1) ∨
      (p n = true ∧ p (n+1) = true ∧ ∃ v ∈ pack p n, n :: v = w) := by
  rw [pack]
  cases p n <;> cases p (n+1) <;> simp

theorem step_mem {p : Mask} {n : Nat} {w : Word} (h : w ∈ pack p n) :
    w ∈ pack p (n+1) := by
  cases n with
  | zero => exact h
  | succ n => exact split.mpr (.inl h)

theorem twoStep {motive : Nat → Prop} (zero : motive 0) (one : motive 1)
    (more : ∀ n, motive n → motive (n+1) → motive (n+2)) (s : Nat) : motive s := by
  suffices motive s ∧ motive (s+1) from this.1
  induction s with
  | zero => exact ⟨zero,one⟩
  | succ n ih => exact ⟨ih.2,more n ih.1 ih.2⟩

theorem footprint {p : Mask} {s i : Nat} {w : Word} (h : w ∈ pack p s)
    (hi : i ∈ w) : i+1 < s ∧ p i = true ∧ p (i+1) = true := by
  induction s using twoStep generalizing w with
  | zero | one => simp [pack] at h; subst w; simp at hi
  | more n ih jh =>
    rcases split.mp h with h | ⟨a,b,v,hv,rfl⟩
    · obtain ⟨l,r⟩ := jh h hi
      exact ⟨by omega,r⟩
    · rcases List.mem_cons.mp hi with rfl | hi
      · exact ⟨by omega,a,b⟩
      · obtain ⟨l,r⟩ := ih hv hi
        exact ⟨by omega,r⟩

theorem pack_unique (p : Mask) (s : Nat) : (pack p s).Nodup := by
  induction s using twoStep with
  | zero | one => simp [pack]
  | more n ih jh =>
    rw [pack]
    split
    · refine List.nodup_append.mpr ⟨jh, ?_, ?_⟩
      · rw [List.Nodup, List.pairwise_map]
        simpa [List.Nodup] using ih
      · intro w hw v hv he
        obtain ⟨u,_,rfl⟩ := List.mem_map.mp hv
        subst w
        have := (footprint hw (List.mem_cons_self ..)).1
        omega
    · simpa using jh

theorem restrict {p q : Mask} {s : Nat} {w : Word}
    (h : w ∈ pack p s) (hq : ∀ i ∈ w, q i = true ∧ q (i+1) = true) :
    w ∈ pack q s := by
  induction s using twoStep generalizing w with
  | zero | one => simpa [pack] using h
  | more n ih jh =>
    apply split.mpr
    rcases split.mp h with h | ⟨_,_,v,hv,rfl⟩
    · exact .inl (jh h hq)
    · obtain ⟨a,b⟩ := hq n (List.mem_cons_self ..)
      exact .inr ⟨a,b,v,ih hv (fun i hi => hq i (List.mem_cons_of_mem _ hi)),rfl⟩

theorem pack_bound (p : Mask) (s : Nat) : (pack p s).length ≤ cap (mass p s) := by
  induction s using twoStep with
  | zero => simp [pack, mass, cap]
  | one => exact cap_pos (mass p 1)
  | more n ih jh =>
    rw [pack, List.length_append]
    by_cases h : (p n && p (n+1)) = true
    · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
      rw [ite_eq_left h, List.length_map, mass, ite_eq_left b, mass, ite_eq_left a, cap]
      rw [mass, ite_eq_left a] at jh
      exact Nat.add_le_add jh ih
    · rw [ite_eq_right h, List.length_nil, Nat.add_zero]
      exact Nat.le_trans jh (cap_mono (by rw [mass.eq_2 p (n+1)]; omega))

/-- Remove one specified element constructively, keeping every other value. -/
theorem extract {w : Word} {B : Family} (h : w ∈ B) :
    ∃ C : Family, C.length + 1 = B.length ∧ ∀ v ∈ B, v ≠ w → v ∈ C := by
  induction B with
  | nil => simp at h
  | cons u B ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨B,rfl,fun v hv e => (List.mem_cons.mp hv).resolve_left e⟩
    · obtain ⟨C,hc,m⟩ := ih h
      refine ⟨u::C,by simp [hc],?_⟩
      intro v hv e
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (m v hv e)

theorem size_le {A B : Family} (ha : A.Nodup) (sub : A ⊆ B) : A.length ≤ B.length := by
  induction A generalizing B with
  | nil => simp
  | cons w A ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp ha
    obtain ⟨C,hc,m⟩ := extract (sub (List.mem_cons_self ..))
    rw [←hc,List.length_cons]
    apply Nat.succ_le_succ
    apply ih hd
    intro v hv
    exact m v (sub (List.mem_cons_of_mem _ hv)) (fun e => hn (e ▸ hv))

theorem pack_step (p : Mask) (n : Nat) :
    (pack p n).length ≤ (pack p (n+1)).length :=
  size_le (pack_unique p n) (fun _ h => step_mem h)

theorem nonempty_pack (p : Mask) (s : Nat) : 1 ≤ (pack p s).length := by
  induction s with
  | zero => simp [pack]
  | succ n ih => exact Nat.le_trans ih (pack_step _ _)

theorem interval_lower {p : Mask} {t k s : Nat} (fits : t+k ≤ s)
    (h : ∀ i, t ≤ i → i < t+k → p i = true) : cap k ≤ (pack p s).length := by
  suffices cap k ≤ (pack p (t+k)).length by
    induction fits with
    | refl => exact this
    | step _ ih => exact Nat.le_trans ih (pack_step _ _)
  clear fits
  induction k using twoStep with
  | zero | one => exact nonempty_pack _ _
  | more n ih jh =>
    have a := h (t+n) (by omega) (by omega)
    have b := h (t+n+1) (by omega) (by omega)
    rw [Nat.add_assoc t n 2 |>.symm, pack, List.length_append, ite_eq_left (by simp [a,b]),
        List.length_map, cap]
    exact Nat.add_le_add (jh (fun i x y => h i x (by omega)))
      (ih (fun i x y => h i x (by omega)))

/-- A family occupies a site if any of its digits uses that endpoint. -/
def used (A : Family) (i : Nat) : Bool :=
  A.any fun w => w.any fun j => (i == j || i == j+1)

theorem used_iff {A : Family} {i : Nat} :
    used A i = true ↔ ∃ w ∈ A, ∃ j ∈ w, i = j ∨ i = j+1 := by
  simp [used]

def legal (s : Nat) (A : Family) : Prop :=
  A.Nodup ∧ A ⊆ pack free s

/-- Every pair of words has a digitwise sum with no 2 and no adjacent 1s. -/
def compatible (A B : Family) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, ∀ i ∈ x, ∀ j ∈ y, i+1 < j ∨ j+1 < i

theorem separate {A B : Family} :
    compatible A B ↔ ∀ k, used A k = true → used B k = false := by
  constructor
  · intro h k hk
    obtain ⟨x,hx,i,hi,e⟩ := used_iff.mp hk
    cases hb : used B k with
    | false => rfl
    | true =>
      obtain ⟨y,hy,j,hj,f⟩ := used_iff.mp hb
      have := h x hx y hy i hi j hj
      omega
  · intro h x hx y hy i hi j hj
    have no : ∀ k, (k = i ∨ k = i+1) → (k = j ∨ k = j+1) → False := by
      intro k a b
      have z := h k (used_iff.mpr ⟨x,hx,i,hi,a⟩)
      have t := (used_iff (A := B) (i := k)).mpr ⟨y,hy,j,hj,b⟩
      simp [z] at t
    have u : i ≠ j := fun e => no i (.inl rfl) (.inl e)
    have v : i ≠ j+1 := fun e => no i (.inl rfl) (.inr e)
    have w : j ≠ i+1 := fun e => no j (.inr e) (.inl rfl)
    omega

theorem cost {A : Family} {s : Nat} (h : legal s A) :
    A.length ≤ cap (mass (used A) s) := by
  refine Nat.le_trans (size_le h.1 ?_) (pack_bound _ _)
  intro w hw
  apply restrict (h.2 hw)
  intro i hi
  exact ⟨used_iff.mpr ⟨w,hw,i,hi,.inl rfl⟩, used_iff.mpr ⟨w,hw,i,hi,.inr rfl⟩⟩

theorem budget {A B : Family} (h : compatible A B) (s : Nat) :
    mass (used A) s + mass (used B) s ≤ s := by
  induction s with
  | zero => simp [mass]
  | succ n ih =>
    rw [mass, mass.eq_2 (used B)]
    cases a : used A n with
    | false => simp; split <;> omega
    | true => rw [separate.mp h n a]; simp; omega

theorem attain (a b : Nat) :
    ∃ A B, legal (a+b) A ∧ legal (a+b) B ∧ compatible A B ∧
      cap a ≤ A.length ∧ cap b ≤ B.length := by
  let p : Mask := fun i => decide (i < a)
  let q : Mask := fun i => decide (a ≤ i)
  have ok (r : Mask) : legal (a+b) (pack r (a+b)) :=
    ⟨pack_unique _ _,fun _ hw => restrict hw (fun _ _ => ⟨rfl,rfl⟩)⟩
  refine ⟨_,_,ok p,ok q,?_,interval_lower (t := 0) (by omega) ?_,
    interval_lower (t := a) (by omega) ?_⟩
  · intro x hx y hy i hi j hj
    have u := (footprint hx hi).2.2
    have v := (footprint hy hj).2.1
    simp [p] at u
    simp [q] at v
    omega
  · simp [p]
  · intro i hi _; exact decide_eq_true hi

def feasible (s r t : Nat) : Prop :=
  ∃ A B, legal s A ∧ legal s B ∧ compatible A B ∧ A.length = r ∧ B.length = t

theorem truncate {A B : Family} {s r t : Nat}
    (ha : legal s A) (hb : legal s B) (h : compatible A B)
    (hr : r ≤ A.length) (ht : t ≤ B.length) : feasible s r t := by
  have sub {X : Family} (u : Nat) : X.take u ⊆ X := (List.take_sublist ..).subset
  refine ⟨A.take r,B.take t,⟨ha.1.sublist (List.take_sublist ..),fun _ hw => ha.2 (sub r hw)⟩,
    ⟨hb.1.sublist (List.take_sublist ..),fun _ hw => hb.2 (sub t hw)⟩,
    fun x hx y hy => h x (sub r hx) y (sub t hy),?_,?_⟩
  · simp [Nat.min_eq_left hr]
  · simp [Nat.min_eq_left ht]

/-- Complete feasible region, with exact cardinalities including zero. -/
theorem frontier (s r t : Nat) :
    feasible s r t ↔ ∃ a b, a+b = s ∧ r ≤ cap a ∧ t ≤ cap b := by
  constructor
  · rintro ⟨A,B,ha,hb,h,rfl,rfl⟩
    have d := budget h s
    exact ⟨mass (used A) s,s - mass (used A) s,by omega,cost ha,
      Nat.le_trans (cost hb) (cap_mono (by omega))⟩
  · rintro ⟨a,b,rfl,hr,ht⟩
    obtain ⟨A,B,ha,hb,h,x,y⟩ := attain a b
    exact truncate ha hb h (Nat.le_trans hr x) (Nat.le_trans ht y)

/-- Losing a site from a boundary block gives an ordinary Fibonacci factor. -/
def gap : Nat → Nat
  | 0 => 0
  | k+1 => cap k

theorem gap_rec (k : Nat) : gap (k+2) = gap (k+1) + gap k := by
  cases k with
  | zero => decide
  | succ k => simp only [gap,cap.eq_3]

theorem gap_zero (k : Nat) : gap k = 0 ↔ k = 0 := by
  cases k with
  | zero => simp [gap]
  | succ k => simp [gap,Nat.ne_of_gt (cap_pos k)]

/-- Exact deficit on every Pareto corner. Variables count surplus sites
beyond the two per side required for a nontrivial rectangle. -/
theorem deficit (a b : Nat) :
    cap (a+2) * cap (b+2) + gap a * gap b = 2 * cap (a+b+2) := by
  induction a using twoStep with
  | zero => simp only [Nat.zero_add,gap,Nat.zero_mul,Nat.add_zero]; rfl
  | one =>
    rw [Nat.add_comm 1 b]
    change 3 * cap (b+2) + 1 * gap b = 2 * cap (b+3)
    cases b with
    | zero => decide
    | succ b =>
      rw [gap,cap.eq_3 (b+2),cap.eq_3 (b+1),cap.eq_3 b]
      omega
  | more n ih jh =>
    rw [cap.eq_3 (n+2), gap_rec, Nat.add_mul, Nat.add_mul]
    rw [show n+2+b+2 = n+b+2+2 by omega, cap.eq_3 (n+b+2)]
    rw [show n+1+b+2 = n+b+2+1 by omega] at jh
    rw [show n+2+1 = n+1+2 by omega]
    omega

theorem two_needed {k : Nat} (h : 2 ≤ cap k) : 2 ≤ k := by
  cases k with
  | zero => simp [cap] at h
  | succ k =>
    cases k with
    | zero => simp [cap] at h
    | succ k => omega

theorem area_bound {s r t : Nat} (h : feasible s r t) (hr : 2 ≤ r) (ht : 2 ≤ t) :
    4 ≤ s ∧ r*t ≤ 2 * cap (s-2) ∧
      (r*t = 2 * cap (s-2) → r = 2 ∨ t = 2) := by
  obtain ⟨a,b,rfl,x,y⟩ := (frontier ..).mp h
  have u := two_needed (Nat.le_trans hr x)
  have v := two_needed (Nat.le_trans ht y)
  obtain ⟨i,hi⟩ : ∃ i, a = i+2 := ⟨a-2,by omega⟩
  obtain ⟨j,hj⟩ : ∃ j, b = j+2 := ⟨b-2,by omega⟩
  subst a b
  rw [show i+2+(j+2)-2 = i+j+2 by omega]
  have z := deficit i j
  have m := Nat.mul_le_mul x y
  refine ⟨by omega,by omega,?_⟩
  intro e
  have d : gap i * gap j = 0 := by omega
  rcases Nat.mul_eq_zero.mp d with d | d
  · rw [(gap_zero _).mp d] at x
    change r ≤ 2 at x
    omega
  · rw [(gap_zero _).mp d] at y
    change t ≤ 2 at y
    omega

theorem sharp_area (n : Nat) : feasible (n+4) 2 (cap (n+2)) :=
  (frontier ..).mpr ⟨2,n+2,by omega,Nat.le_refl _,Nat.le_refl _⟩

theorem balanced (s t : Nat) : feasible s t t ↔ t ≤ cap (s/2) := by
  rw [frontier]
  constructor
  · rintro ⟨a,b,e,x,y⟩
    by_cases u : a ≤ s/2
    · exact Nat.le_trans x (cap_mono u)
    · exact Nat.le_trans y (cap_mono (by omega))
  · intro h
    exact ⟨s/2,s-s/2,by omega,h,Nat.le_trans h (cap_mono (by omega))⟩


/-- Place i has weight F_(i+2), starting with 1, 2, 3, 5. -/
def value : Word → Nat
  | [] => 0
  | i::w => cap (i+1) + value w

theorem full_size (s : Nat) : (pack free s).length = cap s := by
  induction s using twoStep with
  | zero | one => rfl
  | more n ih jh =>
    rw [pack, List.length_append, ite_eq_left (by rfl), List.length_map, ih, jh, cap.eq_3]

theorem bounded {s : Nat} {w : Word} (h : w ∈ pack free s) : value w < cap s := by
  induction s using twoStep generalizing w with
  | zero | one => simp [pack] at h; subst w; decide
  | more n ih jh =>
    rw [cap.eq_3]
    rcases split.mp h with h | ⟨_,_,u,hu,rfl⟩
    · have := jh h
      omega
    · rw [value]
      have := ih hu
      omega

theorem canonical {s : Nat} {x y : Word}
    (hx : x ∈ pack free s) (hy : y ∈ pack free s) (e : value x = value y) :
    x = y := by
  induction s using twoStep generalizing x y with
  | zero | one => simp [pack] at hx hy; exact hx.trans hy.symm
  | more n ih jh =>
    rcases split.mp hx with hx | ⟨_,_,u,hu,rfl⟩ <;>
      rcases split.mp hy with hy | ⟨_,_,v,hv,rfl⟩
    · exact jh hx hy e
    · rw [value] at e
      have := bounded hx
      omega
    · rw [value] at e
      have := bounded hy
      omega
    · rw [value,value] at e
      exact congrArg (n :: ·) (ih hu hv (by omega))

theorem represent {s k : Nat} (h : k < cap s) :
    ∃ w ∈ pack free s, value w = k := by
  induction s using twoStep generalizing k with
  | zero | one =>
    refine ⟨[],by simp [pack],?_⟩
    change k < 1 at h
    change 0 = k
    omega
  | more n ih jh =>
    rw [cap.eq_3] at h
    by_cases g : k < cap (n+1)
    · obtain ⟨w,hw,v⟩ := jh g
      exact ⟨w,step_mem hw,v⟩
    · obtain ⟨w,hw,v⟩ := ih (k := k-cap (n+1)) (by omega)
      exact ⟨n::w,split.mpr (.inr ⟨rfl,rfl,w,hw,rfl⟩),by rw [value]; omega⟩

def inside (s N : Nat) (A : Family) : Prop :=
  legal s A ∧ ∀ w ∈ A, value w < N

def prefixArea (s N z : Nat) : Prop :=
  ∃ A B, inside s N A ∧ inside s N B ∧ compatible A B ∧
    2 ≤ A.length ∧ 2 ≤ B.length ∧ A.length * B.length = z

theorem empty_mem (s : Nat) : [] ∈ pack free s := by
  induction s with
  | zero => simp [pack]
  | succ s ih => exact step_mem ih

/-- Even if all mixed words using the high digit are deleted, a largest
rectangle survives. The low family is a whole smaller window. -/
theorem cropped_peak {N n : Nat} (lo : cap (n+3) < N) :
    prefixArea (n+4) N (2*cap (n+2)) := by
  let A : Family := [[], [n+2]]
  let B := pack free (n+2)
  have ha : inside (n+4) N A := by
    refine ⟨⟨by simp [A],?_⟩,?_⟩
    · intro w hw
      simp [A] at hw
      rcases hw with rfl | rfl
      · exact empty_mem _
      · exact split.mpr (.inr ⟨rfl,rfl,[],empty_mem _,rfl⟩)
    · intro w hw
      simp [A] at hw
      rcases hw with rfl | rfl <;> simp [value] <;> omega
  have hb : inside (n+4) N B := by
    refine ⟨⟨pack_unique _ _,fun _ h => step_mem (step_mem h)⟩,?_⟩
    intro w hw
    have := bounded hw
    have : cap (n+2) ≤ cap (n+3) := cap_step (n+2)
    omega
  have hg : compatible A B := by
    intro x hx y hy i hi j hj
    simp [A] at hx
    rcases hx with rfl | rfl
    · simp at hi
    · simp at hi
      exact .inr (hi.symm ▸ (footprint hy hj).1)
  refine ⟨A,B,ha,hb,hg,Nat.le_refl _,?_,?_⟩
  · unfold B
    rw [full_size]
    exact cap_mono (i := 2) (by omega)
  · change 2 * (pack free (n+2)).length = _
    rw [full_size]

theorem prefix_optimum {N n : Nat} (lo : cap (n+3) < N) (hi : N ≤ cap (n+4)) :
    (∀ k < N, ∃ w ∈ pack free (n+4), value w = k) ∧
    prefixArea (n+4) N (2*cap (n+2)) ∧
    ∀ z, prefixArea (n+4) N z → z ≤ 2*cap (n+2) := by
  refine ⟨fun _ hk => represent (Nat.lt_of_lt_of_le hk hi),cropped_peak lo,?_⟩
  rintro z ⟨A,B,ha,hb,h,r,t,rfl⟩
  exact (area_bound ⟨A,B,ha.1,hb.1,h,rfl,rfl⟩ r t).2.1


/-! Maximal rectangles have a local description on digit positions.
A coloured position cannot touch the opposite colour. A blank has to
touch both colours or a singleton could still be inserted. Thus, starting
at an occupied position, a step either repeats its colour or jumps over
one blank and changes colour. -/
abbrev Pattern := List (Option Bool)

def saturated : Pattern → Prop
  | [] => False
  | none :: _ => False
  | some _ :: [] => True
  | some a :: some b :: t => a = b ∧ saturated (some b :: t)
  | some a :: none :: some b :: t => b = !a ∧ saturated (some b :: t)
  | some _ :: none :: _ => False

/-- Tails after a given colour, with n further digit positions. -/
def tails (a : Bool) : Nat → List Pattern
  | 0 => [[]]
  | 1 => [[some a]]
  | n+2 => (tails a (n+1)).map (some a :: ·) ++
      (tails (!a) n).map (fun t => none :: some (!a) :: t)

theorem tail_test {a : Bool} {t : Pattern} {n : Nat} :
    t ∈ tails a n ↔ t.length = n ∧ saturated (some a :: t) := by
  induction n using twoStep generalizing a t with
  | zero => cases t <;> simp [tails,saturated]
  | one =>
    cases t with
    | nil => simp [tails]
    | cons x xs =>
      cases x <;> cases xs <;> simp [tails,saturated,eq_comm,-Nat.add_eq_right,-Nat.right_eq_add] <;> omega
  | more n ih jh =>
    rw [tails, List.mem_append]
    cases t with
    | nil => simp [-Nat.add_eq_right,-Nat.right_eq_add] <;> omega
    | cons b t =>
      cases b with
      | some b =>
        cases a <;> cases b <;> simp [saturated,jh]
      | none =>
        cases t with
        | nil => simp [-Nat.add_eq_right,-Nat.right_eq_add] <;> omega
        | cons b t =>
          cases b with
          | none => simp [saturated]
          | some b => cases a <;> cases b <;> simp [saturated,ih]

theorem tails_unique (a : Bool) (n : Nat) : (tails a n).Nodup := by
  induction n using twoStep generalizing a with
  | zero | one => simp [tails]
  | more n ih jh =>
    rw [tails, List.nodup_append]
    refine ⟨?_,?_,?_⟩
    · rw [List.Nodup,List.pairwise_map]
      simpa [List.Nodup] using jh a
    · rw [List.Nodup,List.pairwise_map]
      simpa [List.Nodup] using ih (!a)
    · intro x hx y hy
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
      simp

theorem tails_size (a : Bool) (n : Nat) : (tails a n).length = cap n := by
  induction n using twoStep generalizing a with
  | zero | one => rfl
  | more n ih jh =>
    rw [tails,List.length_append,List.length_map,List.length_map,jh,ih,cap.eq_3]

def patterns (n : Nat) : List Pattern :=
  (tails false n).map (some false :: ·) ++ (tails true n).map (some true :: ·)

theorem pattern_test {n : Nat} {t : Pattern} :
    t ∈ patterns n ↔ t.length = n+1 ∧ saturated t := by
  cases t with
  | nil => simp [patterns,-Nat.right_eq_add,-Nat.add_eq_right] <;> omega
  | cons b t =>
    cases b with
    | none => simp [patterns,saturated,-Nat.right_eq_add,-Nat.add_eq_right]
    | some a => cases a <;> simp [patterns,tail_test,-Nat.right_eq_add,-Nat.add_eq_right]

theorem patterns_unique (n : Nat) : (patterns n).Nodup := by
  rw [patterns,List.nodup_append]
  refine ⟨?_,?_,?_⟩
  · rw [List.Nodup,List.pairwise_map]
    simpa [List.Nodup] using tails_unique false n
  · rw [List.Nodup,List.pairwise_map]
    simpa [List.Nodup] using tails_unique true n
  · intro x hx y hy
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    simp

theorem pattern_count (n : Nat) : (patterns n).length = 2 * cap n := by
  rw [patterns,List.length_append,List.length_map,List.length_map,tails_size,tails_size]
  omega

theorem coincidence {n N : Nat} (h : cap (n+3) < N) :
    prefixArea (n+4) N (patterns (n+2)).length ∧
    ∀ z, prefixArea (n+4) N z → z ≤ (patterns (n+2)).length := by
  rw [pattern_count]
  refine ⟨cropped_peak h,?_⟩
  rintro z ⟨A,B,ha,hb,hg,r,t,rfl⟩
  exact (area_bound ⟨A,B,ha.1,hb.1,hg,rfl,rfl⟩ r t).2.1


/-- Turn a low word into the tail of a pattern. An occupied high
position makes the next transition jump across a blank. -/
def tracePattern (a : Bool) (w : Word) : Nat → Pattern
  | 0 => []
  | 1 => [some a]
  | n+2 => if w.head? = some n then
      none :: some (!a) :: tracePattern (!a) w.tail n
    else some a :: tracePattern a w (n+1)

theorem trace_order (a : Bool) (n : Nat) :
    (pack free n).map (fun w => tracePattern a w n) = tails a n := by
  induction n using twoStep generalizing a with
  | zero | one => rfl
  | more n ih jh =>
    rw [pack,ite_eq_left (by rfl),List.map_append,tails,← ih,← jh,
        List.map_map,List.map_map,List.map_map]
    congr 1
    · apply List.map_inj_left.mpr
      intro w hw
      have no : w.head? ≠ some n := by
        cases w with
        | nil => simp
        | cons i w =>
          have h := (footprint hw (List.mem_cons_self ..)).1
          simp
          omega
      simp [tracePattern,no]
    · apply List.map_inj_left.mpr
      intro w _
      simp [tracePattern]

/-- Each side of the high-digit choice parametrizes one initial
colour. Pattern uniqueness and this list identity certify bijectivity. -/
theorem diagram (n : Nat) :
    (pack free n).map (fun w => some false :: tracePattern false w n) ++
    (pack free n).map (fun w => some true :: tracePattern true w n) = patterns n := by
  rw [patterns,← trace_order,← trace_order,List.map_map,List.map_map]
  rfl

/-! Cross-chart tests. We verify the small table on its entire carrier,
including the generator column, then test periods by cyclic shifts. -/
def star (p q : Nat) : Nat :=
  match p with
  | 0 => q
  | 1 => 0
  | 2 => q%2
  | 3 => 2*(q%2)
  | 4 => q%4
  | 5 => 4*(q%2)
  | 6 => 4*((q/2)%2) + q%2
  | _ => 2*(q%4)

set_option maxRecDepth 8192 in
theorem table_laws :
    (∀ p : Fin 8, star p 7 = (p.val+7)%8) ∧
    (∀ p q : Fin 8, star p q < 8) ∧
    (∀ p q r : Fin 8, star p (star q r) = star (star p q) (star p r)) := by
  decide +kernel

def period (w d : Nat) : Prop :=
  ∀ q : Fin 8, star ((w+1)%8) ((q.val+d)%8) = star ((w+1)%8) q

instance (w d : Nat) : Decidable (period w d) := by unfold period; infer_instance

def exactRank (w k : Nat) : Prop :=
  period w (2^k) ∧ ∀ i : Fin (2^k-1), ¬ period w (i.val+1)

instance (w k : Nat) : Decidable (exactRank w k) := by unfold exactRank; infer_instance

/-- Test the sign of the monic
quadratic on the nonnegative half-line, at consecutive integers. -/
def bracket (x y : Nat) : Prop :=
  y*y ≤ x*y+x*x ∧ x*(y+1)+x*x < (y+1)*(y+1)

theorem common_break :
    [0] ∈ pack free 4 ∧ [2] ∈ pack free 4 ∧
    compatible [[0]] [[2]] ∧ value [0] = 1 ∧ value [2] = 3 ∧
    bracket 1 1 ∧ bracket 3 4 ∧ bracket 4 6 ∧ 1+4 ≠ (6 : Nat) ∧
    exactRank 1 1 ∧ exactRank 3 2 ∧ exactRank 4 1 ∧ 1+2 ≠ (1 : Nat) := by
  have h : compatible [[0]] [[2]] := by
    simp [compatible]
  refine ⟨by decide,by decide,h,rfl,rfl,?_⟩
  unfold bracket
  decide +kernel

/-- No smaller positive pair even gets through the carry-free gate. -/
theorem first_pair {x y : Word} (hx : x ∈ pack free 4) (hy : y ∈ pack free 4)
    (a : 0 < value x) (b : 0 < value y) (h : compatible [x] [y])
    (s : value x + value y ≤ 4) :
    (value x = 1 ∧ value y = 3) ∨ (value x = 3 ∧ value y = 1) := by
  have small {w : Word} (hw : w ∈ pack free 4) (ha : 0 < value w) (hb : value w < 4) :
      w = [0] ∨ w = [1] ∨ w = [2] := by
    have hp : pack free 4 = [[],[0],[1],[2],[2,0]] := by decide
    rw [hp] at hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · contradiction
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
    · change 4 < 4 at hb
      contradiction
  rcases small hx a (by omega) with rfl | rfl | rfl <;>
    rcases small hy b (by omega) with rfl | rfl | rfl <;>
    simp [compatible] at h <;> decide

theorem no_lift (k : Nat) :
    3*3%5 = (3+1)%5 ∧ (5*k+3)*(5*k+3)%25 ≠ (5*k+3+1)%25 := by
  have e : (5*k+3)*(5*k+3) = 25*(k*k+k)+(5*k+3+1)+5 := by
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm, show 5*5 = (25 : Nat) by decide]
    omega
  have shift (r : Nat) (h : r < 25) : (r+5)%25 ≠ r := by
    by_cases g : r+5 < 25
    · rw [Nat.mod_eq_of_lt g]; omega
    · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt g),Nat.mod_eq_of_lt (by omega)]
      omega
  rw [e,Nat.add_assoc (25*(k*k+k)),Nat.mul_add_mod,← Nat.mod_add_mod (5*k+3+1) 25 5]
  exact ⟨by decide, shift _ (Nat.mod_lt _ (by decide))⟩

/-! Maximality in a possibly cropped language. Sets are predicates, so
these statements are pointwise and independent of any enumeration. -/
abbrev Words := Word → Prop
abbrev Sites := Nat → Prop

def available (s N : Nat) : Words := fun w => w ∈ pack free s ∧ value w < N

def hereditary (L : Words) : Prop := ∀ w, L w → ∀ i ∈ w, L [i]

theorem singleton_bound {s i : Nat} {w : Word} (hw : w ∈ pack free s) (hi : i ∈ w) :
    [i] ∈ pack free s ∧ value [i] ≤ value w := by
  induction s using twoStep generalizing w with
  | zero | one => simp [pack] at hw; subst w; simp at hi
  | more n ih jh =>
    rcases split.mp hw with hw | ⟨_,_,v,hv,rfl⟩
    · obtain ⟨h,e⟩ := jh hw hi
      exact ⟨step_mem h,e⟩
    · rcases List.mem_cons.mp hi with rfl | hi
      · refine ⟨split.mpr (.inr ⟨rfl,rfl,[],empty_mem _,rfl⟩),?_⟩
        simp only [value]; omega
      · obtain ⟨h,e⟩ := ih hv hi
        exact ⟨step_mem (step_mem h), Nat.le_trans e (Nat.le_add_left _ _)⟩

theorem window_hereditary (s N : Nat) : hereditary (available s N) := by
  intro w hw i hi
  obtain ⟨h,e⟩ := singleton_bound hw.1 hi
  exact ⟨h,Nat.lt_of_le_of_lt e hw.2⟩

def far (i j : Nat) : Prop := i+1 < j ∨ j+1 < i

def support (A : Words) : Sites := fun i => ∃ w, A w ∧ i ∈ w

def realize (L : Words) (X : Sites) : Words := fun w => L w ∧ ∀ i ∈ w, X i

/-- A is the whole common neighbourhood of B in L. -/
def polar (L A B : Words) : Prop :=
  ∀ w, A w ↔ L w ∧ ∀ v, B v → ∀ i ∈ w, ∀ j ∈ v, far i j

def maximal (L A B : Words) : Prop := polar L A B ∧ polar L B A

def digitPolar (L : Words) (X Y : Sites) : Prop :=
  ∀ i, X i ↔ L [i] ∧ ∀ j, Y j → far i j

theorem project_polar {L A B : Words} (h : hereditary L) (p : polar L A B) :
    digitPolar L (support A) (support B) := by
  intro i
  constructor
  · rintro ⟨w,hw,hi⟩
    obtain ⟨e,k⟩ := (p w).mp hw
    refine ⟨h w e i hi,?_⟩
    rintro j ⟨v,hv,hj⟩
    exact k v hv i hi j hj
  · rintro ⟨e,k⟩
    refine ⟨[i],(p [i]).mpr ⟨e,?_⟩,List.mem_cons_self ..⟩
    intro v hv r hr j hj
    simp at hr
    subst r
    exact k j ⟨v,hv,hj⟩

theorem recover_words {L A B : Words} (p : polar L A B) (w : Word) :
    A w ↔ realize L (support A) w := by
  constructor
  · intro hw
    exact ⟨((p w).mp hw).1,fun _ h => ⟨w,hw,h⟩⟩
  · rintro ⟨e,k⟩
    refine (p w).mpr ⟨e,?_⟩
    intro v hv i hi j hj
    obtain ⟨u,hu,hui⟩ := k i hi
    exact ((p u).mp hu).2 v hv i hui j hj

theorem recover_digits {L : Words} {X Y : Sites} (p : digitPolar L X Y) (i : Nat) :
    support (realize L X) i ↔ X i := by
  constructor
  · rintro ⟨w,hw,hi⟩
    exact hw.2 i hi
  · intro hi
    refine ⟨[i],⟨((p i).mp hi).1,?_⟩,List.mem_cons_self ..⟩
    simpa using hi

theorem lift_polar {L : Words} {X Y : Sites} (h : hereditary L)
    (p : digitPolar L X Y) (q : digitPolar L Y X) :
    polar L (realize L X) (realize L Y) := by
  intro w
  constructor
  · rintro ⟨e,k⟩
    exact ⟨e,fun _ hv i hi j hj => ((p i).mp (k i hi)).2 j (hv.2 j hj)⟩
  · rintro ⟨e,k⟩
    refine ⟨e,?_⟩
    intro i hi
    refine (p i).mpr ⟨h w e i hi,?_⟩
    intro j hj
    obtain ⟨v,hv,hvj⟩ := (recover_digits q j).mpr hj
    exact k v hv i hi j hvj

theorem maximal_duality {L : Words} (h : hereditary L) :
    (∀ A B, maximal L A B →
      digitPolar L (support A) (support B) ∧ digitPolar L (support B) (support A) ∧
      (∀ w, A w ↔ realize L (support A) w) ∧ (∀ w, B w ↔ realize L (support B) w)) ∧
    (∀ X Y, digitPolar L X Y → digitPolar L Y X →
      maximal L (realize L X) (realize L Y) ∧
      (∀ i, support (realize L X) i ↔ X i) ∧ (∀ i, support (realize L Y) i ↔ Y i)) :=
  ⟨fun _ _ p => ⟨project_polar h p.1,project_polar h p.2,recover_words p.1,recover_words p.2⟩,
   fun _ _ p q => ⟨⟨lift_polar h p q,lift_polar h q p⟩,recover_digits p,recover_digits q⟩⟩

end Carry
