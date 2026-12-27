import Init

namespace NewMathBedrock
set_option maxHeartbeats 1500000
open Lean.Grind

/- A universal new label duplicates the zero row. Intersections are
   transported by adjoining that label. None is the extra label. -/
def extend {X : Type} (E : X → X → Prop) : Option X → Option X → Prop
  | some x, some y => E x y
  | _, _ => True

def intent {X : Type} (E : X → X → Prop) (A : X → Prop) (y : X) :=
  ∀ x, A x → E x y

theorem universal_label {X : Type} (E : X → X → Prop) (A : Option X → Prop) :
    intent (extend E) A none ∧
    ∀ y, intent (extend E) A (some y) ↔ intent E (fun x => A (some x)) y := by
  constructor
  · intro x _
    cases x <;> trivial
  · intro y
    constructor
    · exact fun h x hx => h (some x) hx
    · intro h x hx
      cases x with
      | none => trivial
      | some z => exact h z hx

theorem universal_reflects {X : Type} (E : X → X → Prop) (A B : Option X → Prop) :
    intent (extend E) A = intent (extend E) B ↔
    intent E (fun x => A (some x)) = intent E (fun x => B (some x)) := by
  constructor
  · intro h
    funext y
    apply propext
    rw [← (universal_label E A).2, ← (universal_label E B).2, h]
  · intro h
    funext y
    apply propext
    cases y with
    | none => exact iff_of_true (universal_label E A).1 (universal_label E B).1
    | some z => rw [(universal_label E A).2,(universal_label E B).2,h]

-- At a first missing word of free binary, a cell can only encode
-- the disjoint union of its two words. This version needs no heredity.
theorem cell_injection {X : Type} (A B : X → Prop) (hit : X → Nat → Prop)
    (sep : ∀ x, A x → ∀ y, B y → ∀ i, hit x i → ¬ hit y i)
    (ext : ∀ x y, (∀ i, hit x i ↔ hit y i) → x = y)
    {a b c d : X} (ha : A a) (hb : B b) (hc : A c) (hd : B d)
    (e : ∀ i, hit a i ∨ hit b i ↔ hit c i ∨ hit d i) : a = c ∧ b = d := by
  constructor
  · apply ext
    intro i
    specialize e i
    have p := sep a ha d hd i
    have q := sep c hc b hb i
    grind
  · apply ext
    intro i
    specialize e i
    have p := sep a ha d hd i
    have q := sep c hc b hb i
    grind

-- A single k-fold exclusion at width k. Index the low words by
-- their values. Every mixed cell except the one terminal low word fits.
theorem k_step_gap (m : Nat) (h : 4 ≤ m) :
    2*(m-1) < 2*m ∧ 3*m ≤ 2*(2*(m-1)) := by omega

-- Two-state kernel. The rank-one deficit is a Gram determinant.
theorem rank_one_defect {R : Type} [CommRing R] (u v a b c d : R) :
    (u*u+v*v)*(a*c+b*d) - (u*a+v*b)*(u*c+v*d) = (u*b-v*a)*(u*d-v*c) := by
  grind

theorem gold_factor {R : Type} [CommRing R] (x : R) :
    x*x*x-2*x*x+1 = (x-1)*(x*x-x-1) := by grind

section Masks
-- These are the usual projection and strict descent laws for the
-- reflected table, with products on natural representatives.
structure Tower where
  op : Nat → Nat → Nat
  zero : ∀ y, op 0 y = y
  down : ∀ x y, 0 < x → op x y < x
  proj : ∀ k x y, op (x % 2^k) (y % 2^k) = op x y % 2^k

theorem power_row (t : Tower) (i y : Nat) : t.op (2^i) y = y % 2^i := by
  have p := t.proj i (2^i) y
  rw [Nat.mod_self, t.zero, Nat.mod_eq_of_lt (t.down _ _ (Nat.two_pow_pos _))] at p
  exact p.symm

def preserves (t : Tower) (m w : Nat) :=
  ∀ x < 2^m, ∀ y < 2^m, t.op (x &&& w) (y &&& w) = (t.op x y &&& w)

theorem prefix_pass (t : Tower) (m i : Nat) : preserves t m (2^i-1) := by
  intro x _ y _
  simp only [Nat.and_two_pow_sub_one_eq_mod,t.proj]

theorem bit_gate (w i : Nat) : (2^i &&& w) = 0 ↔ w.testBit i = false := by
  constructor
  · intro h
    have q := congrArg (fun n : Nat => n.testBit i) h
    simpa [Nat.testBit_and, Nat.testBit_two_pow] using q
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases e : i = j
    · subst j
      simp [Nat.testBit_and,h]
    · simp [Nat.testBit_and,e]

theorem no_holes (t : Tower) {m w i : Nat} (hw : w < 2^m)
    (h : preserves t m w) (hi : i < m) (hz : w.testBit i = false) : w < 2^i := by
  have q := h (2^i) (Nat.pow_lt_pow_right (by decide) hi) w hw
  rw [(bit_gate w i).mpr hz,Nat.and_self,t.zero] at q
  exact q ▸ Nat.lt_of_le_of_lt Nat.and_le_left (t.down _ w (Nat.two_pow_pos i))

theorem initial_segment {w m : Nat} (hw : w < 2^m)
    (h : ∀ i < m, w.testBit i = false → w < 2^i) : ∃ k ≤ m, w = 2^k-1 := by
  induction m with
  | zero => exact ⟨0,by decide,by simp at hw; omega⟩
  | succ m ih =>
    by_cases a : w < 2^m
    · obtain ⟨k,hk,e⟩ := ih a (fun i hi => h i (by omega))
      exact ⟨k,by omega,e⟩
    · refine ⟨m+1,Nat.le_refl _,Nat.eq_of_testBit_eq fun i => ?_⟩
      rw [Nat.testBit_two_pow_sub_one]
      by_cases b : i < m+1
      · rw [decide_eq_true b]
        cases e : w.testBit i with
        | true => rfl
        | false => exact False.elim (a (Nat.lt_of_lt_of_le (h i b e)
            (Nat.pow_le_pow_right (by decide) (by omega))))
      · rw [decide_eq_false b]
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hw
          (Nat.pow_le_pow_right (by decide) (by omega)))

theorem laver_mask_iff (t : Tower) {m w : Nat} (hw : w < 2^m) :
    preserves t m w ↔ ∃ i ≤ m, w = 2^i-1 := by
  constructor
  · intro h
    exact initial_segment hw (fun _ hi => no_holes t hw h hi)
  · rintro ⟨i,_,rfl⟩
    exact prefix_pass t m i

theorem distinct_prefixes {i j : Nat} (h : i < j) : 2^i-1 < 2^j-1 := by
  have : (2:Nat)^i < 2^j := Nat.pow_lt_pow_right (by decide) h
  have := Nat.two_pow_pos i
  omega

theorem not_linear : (1:Nat) ^^^ 3 = 2 ∧ ¬ ∃ k ≤ 2, 2 = 2^k-1 := by
  refine ⟨rfl,?_⟩
  rintro ⟨k,h,e⟩
  have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases this with rfl|rfl|rfl <;> contradiction
end Masks

section Geometry
variable {X : Type} [DecidableEq X]

theorem paired_even (s : List X) (j : X → X) (inv : ∀ x, j (j x) = x)
    (nd : s.Nodup) (closed : ∀ x ∈ s, j x ∈ s) (free : ∀ x ∈ s, j x ≠ x) :
    s.length % 2 = 0 := by
  induction n : s.length using Nat.strongRecOn generalizing s with
  | ind n ih =>
    cases s with
    | nil => simp at n; omega
    | cons a s =>
      obtain ⟨na,ns⟩ := List.nodup_cons.mp nd
      have ja := (List.mem_cons.mp (closed a (List.mem_cons_self ..))).resolve_left
        (free a (List.mem_cons_self ..))
      have ne : ∀ x ∈ s.erase (j a), x ≠ j a := by
        rintro x hx rfl
        exact ns.not_mem_erase hx
      have sub : ∀ x ∈ s.erase (j a), x ∈ a::s :=
        fun x hx => List.mem_cons_of_mem _ ((List.mem_erase_of_ne (ne x hx)).mp hx)
      have keep : ∀ x ∈ s.erase (j a), j x ∈ s.erase (j a) := by
        intro x hx
        have h1 : j x ≠ a := by
          intro e
          exact ne x hx ((inv x).symm.trans (congrArg j e))
        have h2 : j x ≠ j a := by
          intro e
          have t := congrArg j e
          rw [inv,inv] at t
          exact na (t ▸ ((List.mem_erase_of_ne (ne x hx)).mp hx))
        exact (List.mem_erase_of_ne h2).mpr
          ((List.mem_cons.mp (closed x (sub x hx))).resolve_left h1)
      have sz := List.length_erase_of_mem ja
      have nz : s.length ≠ 0 := fun e => by
        rw [List.length_eq_zero_iff.mp e] at ja
        contradiction
      simp only [List.length_cons] at n
      have p := ih (s.erase (j a)).length (by omega) _ (ns.erase _) keep
        (fun x hx => free x (sub x hx)) rfl
      omega

theorem orbit_parity (s : List X) (j : X → X) (inv : ∀ x, j (j x) = x)
    (nd : s.Nodup) (closed : ∀ x ∈ s, j x ∈ s) :
    s.length % 2 = (s.filter fun x => decide (j x = x)).length % 2 := by
  have ev := paired_even (s.filter fun x => decide (j x ≠ x)) j inv (nd.filter _) (by
    intro x hx
    simp only [List.mem_filter, decide_eq_true_eq] at *
    exact ⟨closed x hx.1, by rw [inv]; exact Ne.symm hx.2⟩)
    (by simp)
  have p (l : List X) : l.length = (l.filter fun x => decide (j x = x)).length +
      (l.filter fun x => decide (j x ≠ x)).length := by
    induction l with
    | nil => rfl
    | cons x t ih =>
      by_cases h : j x = x <;> simp only [List.filter_cons, List.length_cons] at * <;>
        simp [h] at * <;> omega
  have := p s
  omega

-- The type X can be the quotient of any real vector space by a
-- direction. In this quotient only the central coset is self-opposite.
theorem central_odd (s : List X) (j : X → X) (inv : ∀ x, j (j x) = x)
    (nd : s.Nodup) (closed : ∀ x ∈ s, j x ∈ s)
    (o : X) (unique : ∀ x, j x = x ↔ x = o) (hit : o ∈ s) :
    s.length % 2 = 1 := by
  rw [orbit_parity s j inv nd closed]
  have p : (s.filter fun x => decide (j x = x)).Perm [o] := by
    apply (List.perm_ext_iff_of_nodup (nd.filter _) (by simp)).mpr
    intro x
    simp [unique]
    intro e
    exact e.symm ▸ hit
  rw [p.length_eq]
  rfl

-- A sign change in a transverse sphere pairs all non-diametral
-- chords of any prescribed displacement, by (u,v) |-> (-v,-u).
theorem chord_pairs (neg : X → X) (inv : ∀ x, neg (neg x) = x)
    (s : List (X × X)) (nd : s.Nodup)
    (sym : ∀ p ∈ s, (neg p.2,neg p.1) ∈ s)
    (off : ∀ p ∈ s, neg p.2 ≠ p.1) : s.length % 2 = 0 := by
  apply paired_even s (fun p => (neg p.2,neg p.1)) _ nd sym
  · intro p hp h
    exact off p hp (congrArg Prod.fst h)
  · intro p
    simp [inv]

theorem line_or_witness :
    ((true || false) ^^ (false || true)) ≠ (true || true) := by decide
end Geometry

section Triangle
-- Products are in path order from right to left. The trace may
-- already include the real part. Only cyclicity is required.
structure Traced (X S : Type) where
  mul : X → X → X
  rev : X → X
  tr : X → S
  assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  anti : ∀ a b, rev (mul a b) = mul (rev b) (rev a)
  twice : ∀ a, rev (rev a) = a
  cyclic : ∀ a b, tr (mul a b) = tr (mul b a)

variable {X S : Type} (t : Traced X S)
def unitary (u : X) := ∀ z, t.mul (t.rev u) (t.mul u z) = z
def gauge (u v a : X) := t.mul u (t.mul a (t.rev v))
def loopVal (a b c : X) := t.tr (t.mul (t.rev c) (t.mul b (t.rev a)))

theorem gauge_reverse (u v a : X) : t.rev (gauge t u v a) = gauge t v u (t.rev a) := by
  simp only [gauge,t.anti,t.twice,t.assoc]

theorem gauge_compose (u v w a b : X) (hv : unitary t v) :
    t.mul (gauge t u v a) (gauge t v w b) = gauge t u w (t.mul a b) := by
  unfold unitary at hv
  simp only [gauge,t.assoc,hv]

theorem triangle_gauge (a b c u v w : X)
    (hu : unitary t u) (hv : unitary t v) (hw : unitary t w) :
    loopVal t (gauge t v u a) (gauge t w u b) (gauge t w v c) = loopVal t a b c := by
  unfold loopVal
  rw [gauge_reverse,gauge_reverse,gauge_compose t _ _ _ _ _ hu,
      gauge_compose t _ _ _ _ _ hw]
  unfold gauge
  rw [← t.assoc,t.cyclic,hv]

theorem sign_triangle (a b c u v w : Bool) :
    ((v ^^ a ^^ u) ^^ (w ^^ b ^^ u) ^^ (w ^^ c ^^ v)) = (a ^^ b ^^ c) := by
  cases a <;> cases b <;> cases c <;> cases u <;> cases v <;> cases w <;> decide

theorem independent_flip (a b c : Bool) : (a ^^ (!b) ^^ c) ≠ (a ^^ b ^^ c) := by
  cases a <;> cases b <;> cases c <;> decide

theorem sharp_interval {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
    [OrderedRing R] [Std.LawfulOrderLT R] (L p z : R)
    (h : 0 < L) (lo : -(2*p) < z) (hi : z < 2*p) :
    -(4*L*p) < -L*(2*p+z) ∧ -L*(2*p+z) < 0 := by
  have p1 := OrderedRing.mul_pos (b := 2*p+z) h (by grind)
  have p2 := OrderedRing.mul_pos (b := 2*p-z) h (by grind)
  grind
end Triangle

section Cube
abbrev V : Nat → Type
  | 0 => Unit
  | k+1 => V k × Bool

def origin : (k : Nat) → V k
  | 0 => ()
  | k+1 => (origin k, false)

def plus : (k : Nat) → V k → V k → V k
  | 0, _, _ => ()
  | k+1, (x,u), (y,v) => (plus k x y,u ^^ v)

theorem right_zero (k : Nat) (x : V k) : plus k x (origin k) = x := by
  induction k with
  | zero => cases x; rfl
  | succ k ih =>
    change V k × Bool at x
    rcases x with ⟨x,b⟩
    simp [origin,plus,ih]

def vertices : (k : Nat) → List (V k)
  | 0 => [()]
  | k+1 => (vertices k).map (·,false) ++ (vertices k).map (·,true)

theorem vertices_once (k : Nat) : (vertices k).Nodup ∧
    (∀ x : V k, x ∈ vertices k) ∧ (vertices k).length = 2^k := by
  induction k with
  | zero => exact ⟨by simp [vertices],fun x => by cases x; simp [vertices],rfl⟩
  | succ k ih =>
    obtain ⟨nd,all,sz⟩ := ih
    rw [vertices]
    refine ⟨List.nodup_append.mpr ⟨?_,?_,?_⟩,?_,?_⟩
    · rw [List.Nodup,List.pairwise_map]
      simpa [List.Nodup] using nd
    · rw [List.Nodup,List.pairwise_map]
      simpa [List.Nodup] using nd
    · intro x hx y hy
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
      simp
    · intro x
      change V k × Bool at x
      rcases x with ⟨x,b⟩
      cases b <;> simp [all]
    · simp [sz,Nat.pow_succ,Nat.mul_two]

abbrev Table (k : Nat) := V k → Bool
def sigma (k : Nat) (f : Table k) (x y : V k) :=
  f (origin k) ^^ f x ^^ f y ^^ f (plus k x y)

def affine (k : Nat) (f : Table k) := ∀ x y, sigma k f x y = false

def low (k : Nat) (f : Table (k+1)) : Table k := fun x => f (x,false)
def face (k : Nat) (f : Table (k+1)) (x : V k) :=
  sigma (k+1) f (x,false) (origin k,true)

theorem face_formula (k : Nat) (f : Table (k+1)) (x : V k) :
    face k f x = (f (origin k,false) ^^ f (x,false) ^^ f (origin k,true) ^^ f (x,true)) := by
  simp [face,sigma,origin,plus,right_zero]

theorem face_origin (k : Nat) (f : Table (k+1)) : face k f (origin k) = false := by
  rw [face_formula]
  simp

theorem split_affine (k : Nat) (f : Table (k+1)) :
    affine (k+1) f ↔ affine k (low k f) ∧ ∀ x, face k f x = false := by
  constructor
  · intro h
    exact ⟨fun x y => h (x,false) (y,false),fun x => h (x,false) (origin k,true)⟩
  · rintro ⟨h,p⟩
    have e (x : V k) : f (x,true) =
        (f (x,false) ^^ (f (origin k,false) ^^ f (origin k,true))) := by
      have q := p x
      rw [face_formula] at q
      revert q
      generalize f (origin k,false) = a
      generalize f (origin k,true) = b
      generalize f (x,false) = c
      generalize f (x,true) = d
      cases a <;> cases b <;> cases c <;> cases d <;> decide
    intro x y
    change V k × Bool at x y
    rcases x with ⟨x,u⟩
    rcases y with ⟨y,v⟩
    specialize h x y
    unfold sigma low at h
    let b := f (origin k,false) ^^ f (origin k,true)
    have aux (a c d g r : Bool) (hp : (a ^^ c ^^ d ^^ g) = false) :
        (a ^^ (c ^^ r) ^^ d ^^ (g ^^ r)) = false ∧
        (a ^^ c ^^ (d ^^ r) ^^ (g ^^ r)) = false ∧
        (a ^^ (c ^^ r) ^^ (d ^^ r) ^^ g) = false := by
      revert hp
      cases a <;> cases c <;> cases d <;> cases g <;> cases r <;> decide
    have z := aux _ _ _ _ b h
    have step (x : V k) : f (x,true) = (f (x,false) ^^ b) := e x
    cases u <;> cases v <;> simp only [sigma,origin,plus,Bool.false_xor,Bool.true_xor,
      Bool.not_true,Bool.not_false,step]
    · exact h
    · exact z.2.1
    · exact z.1
    · exact z.2.2

-- Each component of the syndrome is a selected row of the
-- normalized coboundary, indexed by a vertex of a smaller cube.
def checks : (k : Nat) → Table k → ((i : Nat) → Table i) → Prop
  | 0, _, _ => True
  | k+1, f, r => checks k (low k f) r ∧ ∀ x, face k f x = r k x

theorem kernel_affine (k : Nat) (f : Table k) :
    checks k f (fun _ _ => false) ↔ affine k f := by
  induction k with
  | zero =>
    have h : affine 0 f := by
      intro x y
      cases x; cases y
      simp [sigma,origin,plus]
    exact iff_of_true trivial h
  | succ k ih => rw [checks,ih,split_affine]

theorem checks_onto (k : Nat) (r : (i : Nat) → Table i)
    (zero : ∀ i, r i (origin i) = false) : ∃ f, checks k f r := by
  induction k with
  | zero => exact ⟨fun _ => false,trivial⟩
  | succ k ih =>
    obtain ⟨g,hg⟩ := ih
    let f : Table (k+1) := fun (x,b) => if b then g x ^^ r k x else g x
    refine ⟨f,hg,fun x => ?_⟩
    rw [face_formula]
    simp only [f,zero,Bool.xor_false,ite_true,Bool.false_eq_true,ite_false]
    cases g (origin k) <;> cases g x <;> cases r k x <;> rfl

theorem checks_unique (k : Nat) (f : Table k) (r s : (i : Nat) → Table i)
    (a : checks k f r) (b : checks k f s) : ∀ i < k, r i = s i := by
  induction k with
  | zero => intro i h; omega
  | succ k ih =>
    intro i hi
    by_cases e : i = k
    · subst i
      exact funext (fun x => (a.2 x).symm.trans (b.2 x))
    · exact ih _ a.1 b.1 _ (by omega)

def checkCount : Nat → Nat
  | 0 => 0
  | k+1 => checkCount k + ((vertices k).length - 1)

theorem quotient_rank (k : Nat) : checkCount k + k + 1 = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [checkCount,(vertices_once k).2.2,Nat.pow_succ]
    omega

theorem same_syndrome (k : Nat) (f g : Table k) :
    sigma k f = sigma k g ↔ affine k (fun x => f x ^^ g x) := by
  have bit (a b c d e h i j : Bool) :
      ((a ^^ e) ^^ (b ^^ h) ^^ (c ^^ i) ^^ (d ^^ j)) = false ↔
      (a ^^ b ^^ c ^^ d) = (e ^^ h ^^ i ^^ j) := by
    revert a b c d e h i j
    decide
  simp only [affine,sigma,bit,funext_iff]

-- A normalized square is also a signed triangle with third edge
-- f(x+y) + f(0). Its vertex signs disappear.
theorem triangle_square (k : Nat) (f : Table k) (x y : V k) (u v w : Bool) :
    ((v ^^ f x ^^ u) ^^ (w ^^ f y ^^ u) ^^ (w ^^ (f (plus k x y) ^^ f (origin k)) ^^ v))
      = sigma k f x y := by
  rw [sign_triangle]
  simp only [sigma,Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]

end Cube

section FirstExclusion
-- Low words are arbitrary subsets of a type of at least two sites.
-- A high singleton is the only high word at the first new cutoff.
-- The union of all sites with it is the one forbidden sum.
variable {I : Type}
abbrev Support (I : Type) := I → Prop
def below (p q : Support I) : Prop := ∀ i, p i → q i
def proper (p : Support I) : Prop := ∃ i, ¬p i
def disjoint (p q : Support I) : Prop := ∀ i, p i → ¬ q i
def joinOK : Option (Support I) → Option (Support I) → Prop
  | none, none => False
  | none, some q => proper q
  | some p, none => proper p
  | some p, some q => disjoint p q

def highSide (p : Support I) : Option (Support I) → Prop
  | none => True
  | some x => below x p
def lowSide (p : Support I) : Option (Support I) → Prop
  | none => False
  | some y => proper y ∧ disjoint p y

theorem high_intent (p : Support I) : intent joinOK (highSide p) = lowSide p := by
  funext y
  apply propext
  cases y with
  | none =>
    exact ⟨fun h => h none trivial,fun h => False.elim h⟩
  | some y =>
    constructor
    · intro h
      exact ⟨h none trivial,h (some p) (fun _ hp => hp)⟩
    · intro h x hx
      cases x with
      | none => exact h.1
      | some x => exact fun i hi => h.2 i (hx i hi)

theorem low_intent (other : ∀ i : I, ∃ j, j ≠ i) (p : Support I) :
    intent joinOK (lowSide p) = highSide p := by
  funext x
  apply propext
  cases x with
  | none =>
    refine iff_of_true ?_ trivial
    rintro (_|y) hy
    · contradiction
    · exact hy.1
  | some x =>
    constructor
    · intro h i hi
      apply Classical.byContradiction
      intro hn
      obtain ⟨j,hj⟩ := other i
      have d := h (some (fun k => k = i))
        ⟨⟨j,hj⟩,fun _ hk e => hn (e ▸ hk)⟩
      exact d i rfl hi
    · intro h y hy
      cases y with
      | none => contradiction
      | some y => exact fun i hi hx => hy.2 i (h i hx) hi

theorem high_classification (other : ∀ i : I, ∃ j, j ≠ i)
    (A B : Option (Support I) → Prop) (top : A none)
    (a : intent joinOK B = A) (b : intent joinOK A = B) :
    ∃ p, A = highSide p ∧ B = lowSide p := by
  let p : Support I := fun i => ∃ x, A (some x) ∧ x i
  have c : B = lowSide p := by
    rw [←b]
    funext y
    apply propext
    cases y with
    | none => exact ⟨fun h => h none top,fun h => False.elim h⟩
    | some y =>
      constructor
      · intro h
        refine ⟨h none top,?_⟩
        rintro i ⟨x,hx,hi⟩
        exact h (some x) hx i hi
      · intro h x hx
        cases x with
        | none => exact h.1
        | some x => exact fun i hi => h.2 i ⟨x,hx,hi⟩
  exact ⟨p,by rw [←a,c,low_intent other],c⟩

theorem high_forced (site : I) (A B : Option (Support I) → Prop)
    (a : intent joinOK B = A) (b : intent joinOK A = B) :
    A none ∨ B none := by
  by_cases h : A none
  · exact Or.inl h
  right
  rw [←b]
  intro x hx
  cases x with
  | none => contradiction
  | some x =>
    apply Classical.byContradiction
    intro full
    apply h
    rw [←a]
    intro y hy
    have d := (show intent joinOK B (some x) from a.symm ▸ hx) y hy
    cases y with
    | none => exact False.elim (full d)
    | some y =>
      have ex : ∃ i, x i := by
        by_cases e : ∃ i, x i
        · exact e
        · exact False.elim (full ⟨site, fun hi => e ⟨_,hi⟩⟩)
      obtain ⟨i,hi⟩ := ex
      exact ⟨i,fun yi => d i yi hi⟩

theorem unique_support {p q : Support I} (h : highSide p = highSide q) : p = q := by
  have a : highSide q (some p) := by rw [←h]; exact fun _ e => e
  have b : highSide p (some q) := by rw [h]; exact fun _ e => e
  exact funext (fun i => propext ⟨a i,b i⟩)
end FirstExclusion

-- This comparison applies to any two solutions of the same recurrence.
theorem pell_strict (C P : Nat → Int)
    (c : ∀ i, C (i+3)+C i = 2*C (i+2)+2*C (i+1))
    (p : ∀ i, P (i+3)+P i = 2*P (i+2)+2*P (i+1))
    (h0 : P 0-C 0 = 0) (h1 : P 1-C 1 = 2) (h2 : P 2-C 2 = 3) :
    ∀ i, C (i+1) < P (i+1) := by
  let E := fun i => P i-C i
  have growing (n : Nat) : 0 ≤ E n ∧ E n < E (n+1) ∧ E (n+1) < E (n+2) := by
    induction n with
    | zero => simp only [E,Nat.zero_add]; omega
    | succ n ih =>
      specialize c n
      specialize p n
      simp only [E,Nat.add_assoc,Nat.reduceAdd] at *
      omega
  intro i
  have h := growing i
  simp only [E] at h
  omega
end NewMathBedrock
#print axioms NewMathBedrock.universal_label
#print axioms NewMathBedrock.universal_reflects
#print axioms NewMathBedrock.cell_injection
#print axioms NewMathBedrock.k_step_gap
#print axioms NewMathBedrock.rank_one_defect
#print axioms NewMathBedrock.gold_factor
#print axioms NewMathBedrock.power_row
#print axioms NewMathBedrock.prefix_pass
#print axioms NewMathBedrock.bit_gate
#print axioms NewMathBedrock.no_holes
#print axioms NewMathBedrock.initial_segment
#print axioms NewMathBedrock.laver_mask_iff
#print axioms NewMathBedrock.distinct_prefixes
#print axioms NewMathBedrock.not_linear
#print axioms NewMathBedrock.paired_even
#print axioms NewMathBedrock.orbit_parity
#print axioms NewMathBedrock.central_odd
#print axioms NewMathBedrock.chord_pairs
#print axioms NewMathBedrock.line_or_witness
#print axioms NewMathBedrock.gauge_reverse
#print axioms NewMathBedrock.gauge_compose
#print axioms NewMathBedrock.triangle_gauge
#print axioms NewMathBedrock.sign_triangle
#print axioms NewMathBedrock.independent_flip
#print axioms NewMathBedrock.sharp_interval
#print axioms NewMathBedrock.right_zero
#print axioms NewMathBedrock.vertices_once
#print axioms NewMathBedrock.face_formula
#print axioms NewMathBedrock.face_origin
#print axioms NewMathBedrock.split_affine
#print axioms NewMathBedrock.kernel_affine
#print axioms NewMathBedrock.checks_onto
#print axioms NewMathBedrock.checks_unique
#print axioms NewMathBedrock.quotient_rank
#print axioms NewMathBedrock.same_syndrome
#print axioms NewMathBedrock.triangle_square
#print axioms NewMathBedrock.high_intent
#print axioms NewMathBedrock.low_intent
#print axioms NewMathBedrock.high_classification
#print axioms NewMathBedrock.high_forced
#print axioms NewMathBedrock.unique_support
#print axioms NewMathBedrock.pell_strict
