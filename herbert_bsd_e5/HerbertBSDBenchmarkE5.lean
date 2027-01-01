import Init

/-!
Herbert, Continuity and the BSD Problem, 31 December 2026.
Exact models and implications. Analytic and geometric identifications are inputs.
-/
namespace Herbert.Cover

-- §2. Normalized lifts in turns, restricted to rational arguments.
def chi (n : Int) (x : Rat) := (n : Rat) * x

theorem pointwise (m n : Int) (x : Rat) : chi m x + chi n x = chi (m+n) x := by
  simp only [chi, Rat.intCast_add, Rat.add_mul]

theorem compose (m n : Int) : chi m ∘ chi n = chi (m*n) := by
  funext x
  simp only [Function.comp_apply, chi, Rat.intCast_mul, Rat.mul_assoc]

theorem overlap (n : Int) (x y : Rat) : chi n (x+y) = chi n x + chi n y :=
  Rat.mul_add ..

theorem faithful {m n : Int} (e : chi m = chi n) : m = n := by
  simpa [chi] using congrFun e 1

structure CircleLift (Endo : Type) where
  turns : Endo → Rat → Rat
  uniqueLift : ∀ f g, turns f = turns g → f = g
  continuousAdditivePeriodic : ∀ f, ∃ n, turns f = chi n
  power : Int → Endo
  powerLift : ∀ n, turns (power n) = chi n

theorem classification {E} (L : CircleLift E) (f : E) :
    ∃ n, f = L.power n ∧ ∀ m, f = L.power m → m = n := by
  obtain ⟨n, hn⟩ := L.continuousAdditivePeriodic f
  refine ⟨n, L.uniqueLift _ _ (hn.trans (L.powerLift n).symm), ?_⟩
  intro m h
  apply faithful
  rw [← L.powerLift, ← h, hn]

abbrev Degree := {n : Nat // 0 < n}
def product (m n : Degree) : Degree := ⟨m.val*n.val, Nat.mul_pos m.property n.property⟩
def unit : Degree := ⟨1, by decide⟩

theorem monoid (a b c : Degree) :
    product (product a b) c = product a (product b c) ∧
    product a unit = a ∧ product unit a = a := by
  exact ⟨Subtype.ext (Nat.mul_assoc ..), Subtype.ext (Nat.mul_one _), Subtype.ext (Nat.one_mul _)⟩

theorem irreducible (p : Degree) :
    (p ≠ unit ∧ ∀ a b, product a b = p → a = unit ∨ b = unit) ↔
    1 < p.val ∧ ∀ d, d ∣ p.val → d = 1 ∨ d = p.val := by
  have hp := p.property
  constructor
  · rintro ⟨h,i⟩
    have hn : p.val ≠ 1 := fun e => h (Subtype.ext e)
    refine ⟨by omega, ?_⟩
    rintro d ⟨b,hb⟩
    have hd : 0 < d := Nat.pos_of_ne_zero (by intro e; simp [e] at hb; omega)
    have hpos : 0 < b := Nat.pos_of_ne_zero (by intro e; simp [e] at hb; omega)
    rcases i ⟨d,hd⟩ ⟨b,hpos⟩ (Subtype.ext hb.symm) with l|r
    · exact .inl (congrArg Subtype.val l)
    · have : b = 1 := congrArg Subtype.val r
      exact .inr (by rw [hb,this,Nat.mul_one])
  · rintro ⟨h,i⟩
    refine ⟨fun e => by rw [e] at h; exact Nat.lt_irrefl 1 h, ?_⟩
    intro a b e
    have he : p.val = a.val*b.val := congrArg Subtype.val e.symm
    rcases i a.val ⟨_,he⟩ with l|r
    · exact .inl (Subtype.ext l)
    · exact .inr (Subtype.ext (Nat.eq_of_mul_eq_mul_left a.property
        (he.symm.trans (by rw [r]; exact (Nat.mul_one _).symm))))

-- The angular index j of exp(2πij/k) lives in Fin k.
def includeRoot {m n : Nat} (hn : 0 < n) (j : Fin m) : Fin (m*n) :=
  ⟨j.val*n, Nat.mul_lt_mul_of_pos_right j.isLt hn⟩
def project {m n : Nat} (hn : 0 < n) (j : Fin (m*n)) : Fin n :=
  ⟨j.val%n, Nat.mod_lt _ hn⟩

theorem exactRoots {m n : Nat} (hm : 0 < m) (hn : 0 < n) :
    (∀ i j : Fin m, includeRoot hn i = includeRoot hn j → i = j) ∧
    (∀ j : Fin n, ∃ k : Fin (m*n), project hn k = j) ∧
    (∀ k : Fin (m*n), (project hn k).val = 0 ↔ ∃ i : Fin m, includeRoot hn i = k) := by
  refine ⟨fun _ _ h => Fin.ext (Nat.eq_of_mul_eq_mul_right hn (congrArg Fin.val h)), ?_, ?_⟩
  · intro j
    exact ⟨⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_mul_of_pos_left _ hm)⟩,
      Fin.ext (Nat.mod_eq_of_lt j.isLt)⟩
  · intro k
    constructor
    · intro h
      exact ⟨⟨k.val/n, (Nat.div_lt_iff_lt_mul hn).mpr k.isLt⟩,
        Fin.ext (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h))⟩
    · rintro ⟨i,rfl⟩
      exact Nat.mul_mod_left _ _

-- Multiplication μ_m × μ_n → μ_mn in integer representatives.
def join (m n : Nat) (a b : Int) := (a*n + b*m) % ((m:Int)*n)

theorem crt {m n : Nat} (h : Nat.gcd m n = 1) :
    (∀ k : Int, ∃ a b, join m n a b = k % ((m:Int)*n)) ∧
    (∀ a b c d, join m n a b = join m n c d →
      a % (m:Int) = c % (m:Int) ∧ b % (n:Int) = d % (n:Int)) := by
  obtain ⟨u,v,e⟩ : ∃ u v : Int, 1 = (m:Int)*u + (n:Int)*v := by
    have z := Nat.extendedGcd_bezout m n
    rw [h, Int.ofNat_one] at z
    exact ⟨_,_,z⟩
  constructor
  · intro k
    refine ⟨v*k,u*k,?_⟩
    unfold join
    rw [show v*k*n+u*k*m = k from calc
      _ = ((m:Int)*u+n*v)*k := by grind
      _ = k := by rw [← e, Int.one_mul]]
  · intro a b c d eq
    obtain ⟨w,hw⟩ := Int.dvd_of_emod_eq_zero
      (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp eq)
    simp only [Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero]
    constructor
    · refine ⟨u*(a-c)+v*((n:Int)*w-(b-d)), ?_⟩
      grind
    · refine ⟨v*(b-d)+u*((m:Int)*w-(a-c)), ?_⟩
      grind

-- none denotes the zero vector, distinct from the constant mode some 0.
def U (n : Int) : Option Int → Option Int := Option.map (n * ·)
def adj (n : Int) : Option Int → Option Int
  | none => none
  | some j => if n ∣ j then some (j/n) else none

theorem adjointMode (n j : Int) :
    adj n (some j) = if n ∣ j then some (j/n) else none := rfl

theorem liftCompose (m n : Int) : U m ∘ U n = U (m*n) := by
  funext x
  cases x <;> simp [U, Int.mul_assoc]

theorem recover {n : Int} (hn : 0 < n) : adj n ∘ U n = id := by
  funext x
  cases x with
  | none => rfl
  | some k =>
    simp [U, adj, Int.dvd_mul_right, Int.mul_ediv_cancel_left k (Int.ne_of_gt hn)]

theorem adjointPair {n : Int} (hn : 0 < n) (k : Int) (x : Option Int) :
    adj n x = some k ↔ x = U n (some k) := by
  constructor
  · cases x with
    | none => simp [adj]
    | some j =>
      simp only [adj,U,Option.map_some]
      split
      · rename_i h
        rintro e
        rw [← Option.some.inj e, Int.mul_ediv_cancel_of_dvd h]
      · simp
  · rintro rfl
    exact congrFun (recover hn) (some k)

theorem adjCompose {m n : Int} (hm : 0 < m) (hn : 0 < n) :
    adj n ∘ adj m = adj (m*n) := by
  funext x
  have eq (k : Int) : adj n (adj m x) = some k ↔ adj (m*n) x = some k := by
    rw [adjointPair hn, show U n (some k) = some (n*k) from rfl,
        adjointPair hm, adjointPair (Int.mul_pos hm hn)]
    simp [U, Int.mul_assoc]
  simp only [Function.comp_apply]
  cases h : adj n (adj m x) with
  | some k => exact ((eq k).mp h).symm
  | none =>
    cases g : adj (m*n) x with
    | none => rfl
    | some k => exact (by have := (eq k).mpr g; simp [h] at this)

theorem isometry {n : Int} (hn : 0 < n) (j k : Int) :
    U n (some j) = U n (some k) ↔ j = k := by
  constructor
  · intro e
    have h := congrArg (adj n) e
    change (adj n ∘ U n) _ = (adj n ∘ U n) _ at h
    rw [recover hn] at h
    exact Option.some.inj h
  · exact fun e => by rw [e]

end Herbert.Cover

namespace Herbert.Crossing

/- §3. Work in Q[[t]]. "shift k" is multiplication by t^k.
   All determinants below use actual cofactor expansion in ordered bases.
   The full block order calculation uses rows and columns, independently
   of Schur elimination, and needs no inverse in the series ring. -/
structure Series where
  c : Nat → Rat

theorem extS {a b : Series} (h : ∀ n, a.c n = b.c n) : a = b := by
  cases a; cases b; exact congrArg Series.mk (funext h)

def constant (x : Rat) : Series := ⟨fun n => if n = 0 then x else 0⟩
instance : OfNat Series 0 := ⟨⟨fun _ => 0⟩⟩
instance : OfNat Series 1 := ⟨constant 1⟩
instance : Add Series := ⟨fun a b => ⟨fun n => a.c n + b.c n⟩⟩
instance : Sub Series := ⟨fun a b => ⟨fun n => a.c n - b.c n⟩⟩

def conv (a b : Series) : Nat → Rat
  | 0 => a.c 0 * b.c 0
  | n+1 => a.c 0 * b.c (n+1) + conv ⟨fun j => a.c (j+1)⟩ b n
instance : Mul Series := ⟨fun a b => ⟨conv a b⟩⟩

def step (a : Series) : Series := ⟨fun n => match n with
  | 0 => 0
  | k+1 => a.c k⟩
def shift : Nat → Series → Series
  | 0, a => a
  | n+1, a => step (shift n a)

theorem shift_add (m n : Nat) (a : Series) :
    shift (m+n) a = shift n (shift m a) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ, shift, ih, shift]

theorem shift_zero (n : Nat) : shift n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [shift, ih]; apply extS; rintro (_|_) <;> rfl

theorem shift_sub (n : Nat) (a b : Series) :
    shift n (a - b) = shift n a - shift n b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [shift, ih]; apply extS; rintro (_|_); exact Rat.sub_self.symm; rfl

theorem shift_sum (n : Nat) (a b : Series) :
    shift n (a + b) = shift n a + shift n b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [shift, ih]; apply extS; rintro (_|_); exact (Rat.add_zero _).symm; rfl

theorem step_mul (a b : Series) : step a * b = step (a*b) := by
  apply extS
  intro k
  change conv _ _ k = _
  cases k with
  | zero => change 0 * b.c 0 = 0; simp
  | succ k => change 0 * b.c (k+1) + conv a b k = conv a b k; simp [Rat.zero_add]

theorem mul_step (a b : Series) : a * step b = step (a*b) := by
  apply extS
  intro k
  change conv _ _ k = _
  induction k generalizing a with
  | zero => change a.c 0 * 0 = 0; simp
  | succ k ih =>
    rw [conv, ih]
    cases k with
    | zero => change a.c 0 * b.c 0 + 0 = a.c 0 * b.c 0; exact Rat.add_zero _
    | succ k => rfl

theorem shift_mul (m n : Nat) (a b : Series) :
    shift m a * shift n b = shift (m+n) (a*b) := by
  induction n with
  | zero =>
    induction m with
    | zero => rfl
    | succ m ih =>
      change step (shift m a) * shift 0 b = step (shift m (a*b))
      rw [step_mul, ih, Nat.add_zero]
  | succ n ih =>
    change shift m a * step (shift n b) = step (shift (m+n) (a*b))
    rw [mul_step, ih]

def AtLeast (f : Series) (r : Nat) := ∀ n, n < r → f.c n = 0
def ExactOrder (f : Series) (r : Nat) := AtLeast f r ∧ f.c r ≠ 0

theorem order_shift (a : Series) (r : Nat) :
    AtLeast (shift r a) r ∧ (shift r a).c r = a.c 0 := by
  induction r with
  | zero => exact ⟨fun _ h => by omega, rfl⟩
  | succ r ih =>
    refine ⟨?_, ih.2⟩
    rintro (_|k) hk
    · rfl
    · exact ih.1 k (by omega)

variable {I R : Type}
def expand [OfNat R 0] [Sub R] : List I → (I → List I → R) → R
  | [], _ => 0
  | i::l, f => f i l - expand l (fun j u => f j (i::u))

def det [OfNat R 0] [OfNat R 1] [Mul R] [Sub R] (A : I → I → R) :
    List I → List I → R
  | rows, [] => if rows.isEmpty then 1 else 0
  | rows, j::cols => expand rows (fun i u => A i j * det A u cols)

theorem expand_map {T : Type} [OfNat R 0] [OfNat T 0] [Sub R] [Sub T] (φ : R → T)
    (hz : φ 0 = 0) (hs : ∀ a b, φ (a-b) = φ a - φ b)
    (l : List I) (f : I → List I → R) (g : I → List I → T)
    (h : ∀ u i v, l = u ++ i::v → φ (f i (u++v)) = g i (u++v)) :
    φ (expand l f) = expand l g := by
  induction l generalizing f g with
  | nil => exact hz
  | cons i l ih =>
    rw [expand, expand, hs, show φ (f i l) = g i l from h [] i l rfl]
    congr 1
    apply ih
    intro u j v e
    exact h (i::u) j v (by rw [e]; rfl)

theorem det_constant (A : I → I → Series) (rows cols : List I) :
    (det A rows cols).c 0 = det (fun i j => (A i j).c 0) rows cols := by
  induction cols generalizing rows with
  | nil => rw [det, det]; split <;> rfl
  | cons j cols ih =>
    rw [det, det]
    apply expand_map (fun x : Series => x.c 0) rfl (fun _ _ => rfl)
    intro u i v _
    exact congrArg ((A i j).c 0 * ·) (ih (u++v))

def weight (w : I → Nat) : List I → Nat
  | [] => 0
  | i::l => w i + weight w l

theorem weight_append (w : I → Nat) (u v : List I) :
    weight w (u++v) = weight w u + weight w v := by
  induction u with
  | nil => simp [weight]
  | cons i l ih => simp [weight, ih, Nat.add_assoc]

theorem det_shift (A : I → I → Series) (p q : I → Nat) (rows cols : List I) :
    shift (weight p rows + weight q cols) (det A rows cols) =
    det (fun i j => shift (p i + q j) (A i j)) rows cols := by
  induction cols generalizing rows with
  | nil =>
    cases rows with
    | nil => rfl
    | cons i l => exact shift_zero _
  | cons j cols ih =>
    rw [det, det]
    apply expand_map (shift _) (shift_zero _) (shift_sub _)
    intro u i v e
    rw [← ih, shift_mul, e, weight_append, weight_append, weight, weight]
    congr 1
    omega

theorem negative_linear_near_zero {b c d : Rat} (h : b < 0) (hd : 0 < d) :
    ∃ t : Rat, 0 < t ∧ t < d ∧ b+t*c < 0 := by
  by_cases hc : 0 < c
  · let x := -b / c
    have hx : 0 < x := (Rat.lt_div_iff hc).mpr (by grind)
    have aux : ∃ t : Rat, 0 < t ∧ t < d ∧ t < x := by
      by_cases hx' : x < d
      · exact ⟨x/2, by grind, by grind, by grind⟩
      · exact ⟨d/2, by grind, by grind, by grind⟩
    obtain ⟨t, ht, hdt, htt⟩ := aux
    have hx'' := (Rat.lt_div_iff hc).mp htt
    exact ⟨t, ht,hdt, by grind⟩
  · have hm := Rat.mul_le_mul_of_nonneg_left (Rat.not_lt.mp hc) (Rat.le_of_lt (show 0 < d / 2 by grind))
    exact ⟨d/2, by grind, by grind, by grind⟩

theorem right_derivative {b c d : Rat} (hd : 0 < d)
    (h : ∀ t : Rat, 0 < t → t < d → 0 ≤ t*b+t*t*c) : 0 ≤ b := by
  apply Rat.not_lt.mp
  intro hb
  obtain ⟨t, ht, hdt, hneg⟩ := negative_linear_near_zero (c := c) hb hd
  have q := (Rat.mul_neg_iff_of_pos_left ht).mpr hneg
  have q' := h t ht hdt
  grind

theorem expand_block (k q : List I) (f g : I → List I → Rat) (d : Rat)
    (h : ∀ u i v, k = u ++ i::v → f i ((u++v)++q) = g i (u++v)*d)
    (hz : ∀ i, i ∈ q → ∀ u, f i u = 0) :
    expand (k++q) f = expand k g * d := by
  induction k generalizing f g with
  | nil =>
    simp only [List.nil_append, expand, Rat.zero_mul]
    clear h
    induction q generalizing f with
    | nil => rfl
    | cons i q ih =>
      rw [expand, hz i (by simp), ih _ (by intro j hj; exact fun u => hz j (by simp [hj]) _)]
      exact Rat.sub_self
  | cons i k ih =>
    rw [List.cons_append, expand, expand, show f i (k++q) = g i k * d from h [] i k rfl]
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul]
    rw [ih _ (fun j u => g j (i::u))]
    · intro u j v e
      exact h (i::u) j v (by rw [e]; rfl)
    · intro j hj u
      exact hz j hj _

theorem det_triangular (A : I → I → Rat) (k q l : List I)
    (hlen : k.length = l.length)
    (h : ∀ i, i ∈ q → ∀ j, j ∈ l → A i j = 0) :
    det A (k++q) (l++q) = det A k l * det A q q := by
  induction l generalizing k with
  | nil =>
    have e : k = [] := List.eq_nil_of_length_eq_zero hlen
    subst k
    change det A q q = 1 * det A q q
    exact (Rat.one_mul _).symm
  | cons j l ih =>
    rw [List.cons_append, det, det]
    apply expand_block
    · intro u i v e
      rw [ih, Rat.mul_assoc]
      · subst k; simp at hlen ⊢; omega
      · intro a ha b hb; exact h a ha b (by simp [hb])
    · intro i hi u
      rw [h i hi j (by simp), Rat.zero_mul]

def degree (p : I → Bool) (i : I) := (p i).toNat

theorem weight_mask (p : I → Bool) (k q : List I)
    (hk : ∀ i, i ∈ k → p i = true) (hq : ∀ i, i ∈ q → p i = false) :
    weight (degree p) (k++q) = k.length := by
  rw [weight_append]
  have w : ∀ (l : List I) (b : Bool), (∀ i, i ∈ l → p i = b) →
      weight (degree p) l = l.length * b.toNat := by
    intro l b h
    induction l with
    | nil => simp [weight]
    | cons i l ih =>
      rw [weight, ih (by intro j hj; exact h j (by simp [hj]))]
      simp [degree, h i (by simp), Nat.add_mul, Nat.add_comm]
  rw [w k _ hk, w q _ hq]; simp

def block (p : I → Bool) (A : I → I → Series) (i j : I) :=
  shift (degree p i) (A i j)

def lead (A : I → I → Series) (i j : I) := (A i j).c 0

theorem row_shift (p : I → Bool) (A : I → I → Series) (l : List I) :
    det (block p A) l l = shift (weight (degree p) l) (det A l l) := by
  have h : weight (fun _ : I => 0) l = 0 := by
    induction l with
    | nil => rfl
    | cons i l ih => simp [weight, ih]
  have hs := det_shift A (degree p) (fun _ => 0) l l
  rw [h, Nat.add_zero] at hs
  exact hs.symm

/-- Kernel rows are t A. Complement rows are A. Off-diagonal bottom-left
    entries vanish at zero. Thus the K×K part of lead A is B, and
    the Q×Q part is D(0). No inverse or Fredholm rule is assumed here. -/
theorem crossing_coefficient (p : I → Bool) (A : I → I → Series) (k q : List I)
    (hk : ∀ i, i ∈ k → p i = true) (hq : ∀ i, i ∈ q → p i = false)
    (hoff : ∀ i, i ∈ q → ∀ j, j ∈ k → lead A i j = 0) :
    let f := det (block p A) (k++q) (k++q)
    AtLeast f k.length ∧ f.c k.length = det (lead A) k k * det (lead A) q q := by
  dsimp only
  rw [row_shift, weight_mask p k q hk hq]
  obtain ⟨h, he⟩ := order_shift (det A (k++q) (k++q)) k.length
  exact ⟨h, he.trans ((det_constant A _ _).trans (det_triangular (lead A) k q k rfl hoff))⟩

theorem crossing_iff (p : I → Bool) (A : I → I → Series) (k q : List I)
    (hk : ∀ i, i ∈ k → p i = true) (hq : ∀ i, i ∈ q → p i = false)
    (hoff : ∀ i, i ∈ q → ∀ j, j ∈ k → lead A i j = 0)
    (hD : det (lead A) q q ≠ 0) :
    ExactOrder (det (block p A) (k++q) (k++q)) k.length ↔ det (lead A) k k ≠ 0 := by
  obtain ⟨h, he⟩ := crossing_coefficient p A k q hk hq hoff
  simp only [ExactOrder, h, he, ne_eq, Rat.mul_eq_zero, hD, or_false, true_and]

theorem double_shift (p : I → Bool) (A : I → I → Series) (k q : List I)
    (hk : ∀ i, i ∈ k → p i = true) (hq : ∀ i, i ∈ q → p i = false)
    (hz : ∀ i j, p j = true → lead A i j = 0) :
    AtLeast (det (block p A) (k++q) (k++q)) (2*k.length) := by
  let M := fun i j => if p j then (⟨fun n => (A i j).c (n+1)⟩ : Series) else A i j
  have e : block p A = (fun i j => shift (degree p i + degree p j) (M i j)) := by
    funext i j
    rw [Nat.add_comm, shift_add]
    unfold block
    congr 1
    cases h : p j with
    | false => simp [degree, M, h, shift]
    | true =>
      simp only [degree, M, h, ↓reduceIte]
      apply extS
      rintro (_|_)
      · exact hz i j h
      · rfl
  rw [e, ← det_shift, weight_mask p k q hk hq, ← Nat.two_mul]
  exact (order_shift _ _).1

/- On rational lines a quadratic expansion is exact. Different vectors
   may use different radii. Polarisation needs only symmetry and additivity. -/
variable {V : Type}
def TwoSided (B : V → V → Rat) (C : V → Rat) : Prop :=
  ∀ x, ∃ d : Rat, 0 < d ∧ ∀ t : Rat, 0 < t → t < d →
     0 ≤ t * B x x + t*t * C x ∧ 0 ≤ (-t) * B x x + (-t)*(-t) * C x

theorem diagonal_zero (B : V → V → Rat) (C : V → Rat) (h : TwoSided B C) (x : V) :
    B x x = 0 := by
  obtain ⟨d, hd, hh⟩ := h x
  apply Rat.nonneg_antisymm
  · exact right_derivative hd (fun t ht hdt => (hh t ht hdt).1)
  · apply right_derivative (c := C x) hd
    intro t ht hdt
    have hn := (hh t ht hdt).2
    grind

theorem two_sided_zero (add : V → V → V) (B : V → V → Rat) (C : V → Rat)
    (sym : ∀ x y, B x y = B y x) (lin : ∀ x y z, B (add x y) z = B x z + B y z)
    (h : TwoSided B C) : B = (fun _ _ => 0) := by
  funext x y
  have hz := diagonal_zero B C h (add x y)
  rw [lin, sym x, sym y, lin, lin, diagonal_zero B C h x, diagonal_zero B C h y, sym y x] at hz
  grind

/-- A is normalised by removing one t from every kernel row. Its
    kernel restriction at zero represents B in the supplied basis. -/
theorem directed_order (add : V → V → V) (B : V → V → Rat) (C : V → Rat)
    (sym : ∀ x y, B x y = B y x) (lin : ∀ x y z, B (add x y) z = B x z + B y z)
    (h : TwoSided B C) (p : I → Bool) (A : I → I → Series) (k q : List I)
    (hk : ∀ i, i ∈ k → p i = true) (hq : ∀ i, i ∈ q → p i = false)
    (e : I → V)
    (hB : ∀ i j, p i = true → p j = true → lead A i j = B (e i) (e j))
    (hoff : ∀ i j, p i = false → p j = true → lead A i j = 0) :
    AtLeast (det (block p A) (k++q) (k++q)) (2*k.length) ∧
    (0 < k.length → ¬ExactOrder (det (block p A) (k++q) (k++q)) k.length) := by
  have hz := two_sided_zero add B C sym lin h
  have h2 := double_shift p A k q hk hq (by
    intro i j hj
    cases hi : p i with
    | false => exact hoff i j hi hj
    | true => rw [hB i j hi hj, hz])
  exact ⟨h2, fun hn ho => ho.2 (h2 _ (by omega))⟩

/- Formal Schur expansion. The quadratic correction identity holds
   with M arbitrary, hence in particular when M is the inverse of D. -/
def mm {J L : Type} (q : List J) (X : I → J → Series) (Y : J → L → Series)
    (i : I) (j : L) : Series :=
  q.foldr (fun u t => X i u * Y u j + t) 0

def scale {J : Type} (n : Nat) (X : I → J → Series) := fun i j => shift n (X i j)

theorem mm_shift {J L : Type} (q : List J) (X : I → J → Series) (Y : J → L → Series)
    (m n : Nat) : mm q (scale m X) (scale n Y) = scale (m+n) (mm q X Y) := by
  funext i j
  induction q with
  | nil => exact (shift_zero _).symm
  | cons u l ih =>
    change shift m (X i u) * shift n (Y u j) + mm l (scale m X) (scale n Y) i j =
      shift (m+n) (X i u * Y u j + mm l X Y i j)
    rw [shift_mul, ih, shift_sum]
    rfl

theorem schur_expansion {J : Type} (q : List J) (B : I → I → Rat) (C : I → I → Series)
    (X : I → J → Series) (M : J → J → Series) (Y : J → I → Series) (i j : I) :
    (shift 1 (constant (B i j)) + shift 2 (C i j)) -
      mm q (mm q (scale 1 X) M) (scale 1 Y) i j =
    shift 1 (constant (B i j)) + shift 2 (C i j - mm q (mm q X M) Y i j) := by
  have hm : M = scale 0 M := rfl
  conv => lhs; rhs; arg 2; arg 3; rw [hm]
  rw [mm_shift, mm_shift, shift_sub]
  apply extS
  intro n
  exact (show ∀ x y z : Rat, x+y-z = x+(y-z) from fun _ _ _ => by grind)
    ((shift 1 (constant (B i j))).c n) ((shift 2 (C i j)).c n)
    ((shift 2 (mm q (mm q X M) Y i j)).c n)

theorem schur_two_by_two (b c x y d t : Rat) (hd : d ≠ 0) :
    (t*b + t*t*c) * d - (t*x)*(t*y) =
      d * ((t*b + t*t*c) - (t*x)*d⁻¹*(t*y)) ∧
    (t*b + t*t*c) * d - (t*x)*(t*y) = t*(d*b) + t*t*(d*c-x*y) := by
  have h := Rat.mul_inv_cancel d hd
  constructor
  · have h1 : d * ((t*x)*d⁻¹*(t*y)) = (t*x)*(t*y) := by
      calc
        _ = (d*d⁻¹) * ((t*x)*(t*y)) := by grind
        _ = _ := by rw [h, Rat.one_mul]
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, h1, Rat.mul_comm d]
  · grind

theorem scalar_double : ExactOrder (shift 2 1) 2 := by
  obtain ⟨h, he⟩ := order_shift 1 2
  exact ⟨h, by rw [he]; exact (show (1:Rat) ≠ 0 by decide)⟩

/- One-sided witness t I on K, I on its complement. The quadratic
   forms are written as sums of squares indexed by each ordered basis. -/

def eye [DecidableEq I] (i j : I) : Rat := if i = j then 1 else 0

theorem det_eye [DecidableEq I] (l : List I) (hl : l.Nodup) : det eye l l = 1 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    have hz : ∀ a, a ∈ l → ∀ b, b ∈ [i] → eye a b = 0 := by
      intro a ha b hb
      have hbi := List.mem_singleton.mp hb
      have hne : a ≠ i := by intro h; exact hi (h ▸ ha)
      simp [eye, hbi, hne]
    have h1 : det eye [i] [i] = 1 := by
      change eye i i * 1 - 0 = 1
      simp [eye, Rat.sub_eq_add_neg, Rat.add_zero]
    exact (det_triangular eye [i] l [i] rfl hz).trans (by rw [h1, ih hl, Rat.one_mul])

def squares (v : I → Rat) : List I → Rat
  | [] => 0
  | i::l => v i * v i + squares v l

theorem squares_nonneg (v : I → Rat) (l : List I) : 0 ≤ squares v l := by
  induction l with
  | nil => exact Rat.le_refl
  | cons i l ih =>
    apply Rat.add_nonneg _ ih
    rcases Rat.nonneg_total (v i) with h|h
    · exact Rat.mul_nonneg h h
    · have hh := Rat.mul_nonneg h h
      rwa [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at hh

theorem squares_pos (v : I → Rat) (l : List I) (h : ∃ i, i ∈ l ∧ v i ≠ 0) :
    0 < squares v l := by
  obtain ⟨i, hi, hn⟩ := h
  have hs : 0 ≤ v i * v i := by
    have hh := squares_nonneg v [i]
    rwa [squares, squares, Rat.add_zero] at hh
  have hp : 0 < v i * v i := Rat.lt_of_le_of_ne hs
    (fun e => (Rat.mul_eq_zero.mp e.symm).elim hn hn)
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    rw [squares]
    rcases List.mem_cons.mp hi with h|h
    · subst j
      have hz := squares_nonneg v l
      grind
    · have hz := squares_nonneg v [j]
      rw [squares, squares, Rat.add_zero] at hz
      have ht := ih h
      grind

theorem positive_contraction (v : I → Rat) (k q : List I)
    (t : Rat) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ t*squares v k + squares v q ∧
    t*squares v k + squares v q ≤ squares v k + squares v q := by
  have hk := squares_nonneg v k
  have hm := Rat.mul_le_mul_of_nonneg_right ht' hk
  exact ⟨Rat.add_nonneg (Rat.mul_nonneg ht hk) (squares_nonneg v q),
    Rat.add_le_add_right.mpr (by rwa [Rat.one_mul] at hm)⟩

theorem one_sided_witness [DecidableEq I] (p : I → Bool) (k q : List I) (nk : k.Nodup) (nq : q.Nodup)
    (hk : ∀ i, i ∈ k → p i = true) (hq : ∀ i, i ∈ q → p i = false) :
    ExactOrder (det (block p (fun i j => constant (eye i j))) (k++q) (k++q)) k.length := by
  apply (crossing_iff p _ k q hk hq _ _).mpr
  · change det eye k k ≠ 0
    rw [det_eye k nk]; decide
  · intro i hi j hj
    change eye i j = 0
    have hne : i ≠ j := by
      intro h; subst j
      have := hk i hj
      rw [hq i hi] at this
      contradiction
    simp [eye, hne]
  · change det eye q q ≠ 0
    rw [det_eye q nq]; decide

/-- Supplement for arbitrary polynomial scalar germs, e.g. when
    two-sided nonnegativity of the determinant itself is available. -/
def horner (t : Rat) : List Rat → Rat
  | [] => 0
  | a :: l => a + t * horner t l

theorem horner_bound (l : List Rat) :
    ∃ K : Rat, ∀ t : Rat, -1 ≤ t → t ≤ 1 → -K ≤ horner t l ∧ horner t l ≤ K := by
  induction l with
  | nil => exact ⟨0, fun _ _ _ => by rw [horner]; decide⟩
  | cons a l ih =>
    obtain ⟨K, h⟩ := ih
    refine ⟨a.abs + K, ?_⟩
    intro t ht ht'
    obtain ⟨hl, hu⟩ := h t ht ht'
    have ha : -a.abs ≤ a ∧ a ≤ a.abs := by
      rcases (show 0 ≤ a ∨ a ≤ 0 from Rat.le_total) with h1|h1
      · rw [Rat.abs_of_nonneg h1]; grind
      · rw [Rat.abs_of_nonpos h1]; grind
    rw [horner]
    rcases Rat.nonneg_total (horner t l) with hv|hv
    · have h1 := Rat.mul_le_mul_of_nonneg_right ht hv
      have h2 := Rat.mul_le_mul_of_nonneg_right ht' hv
      grind
    · have h1 := Rat.mul_le_mul_of_nonneg_right ht hv
      have h2 := Rat.mul_le_mul_of_nonneg_right ht' hv
      grind

theorem no_odd_order (l : List Rat) (m : Nat) (b d : Rat) (hd : 0 < d)
    (h : ∀ t : Rat, -d < t → t < d →
      0 ≤ t^(2*m+1) * (b + t * horner t l)) : b = 0 := by
  obtain ⟨K, hK⟩ := horner_bound l
  have h1 : ∀ t : Rat, -d < t → t < d → -1 ≤ t → t ≤ 1 → t ≠ 0 →
      0 ≤ t*b + t*t*K := by
    intro t ht ht' ht1 ht2 hn
    have hp : 0 < t*t := Rat.lt_of_le_of_ne
      (by rcases Rat.nonneg_total t with hc|hc
          · exact Rat.mul_nonneg hc hc
          · have := Rat.mul_nonneg hc hc; grind)
      (fun e => (Rat.mul_eq_zero.mp e.symm).elim hn hn)
    have hs : 0 < t^(2*m) := by
      clear h
      induction m with
      | zero => simp [Rat.pow_zero]; decide
      | succ n ih =>
        rw [Nat.mul_succ, Rat.pow_succ, Rat.pow_succ, Rat.mul_assoc]
        exact Rat.mul_pos ih hp
    have hs' := h t ht ht'
    rw [Rat.pow_succ, Rat.mul_assoc] at hs'
    have hz : 0 ≤ t*(b + t*horner t l) := by
      apply Rat.le_of_mul_le_mul_left _ hs
      rwa [Rat.mul_zero]
    have he := Rat.mul_le_mul_of_nonneg_left (hK t ht1 ht2).2 (Rat.le_of_lt hp)
    grind
  apply diagonal_zero (fun _ _ : Unit => b) (fun _ => K) _ ()
  intro _
  by_cases hsmall : d < 1
  · exact ⟨d, hd, fun t ht ht' => ⟨h1 t (by grind) ht' (by grind) (by grind) (by grind),
      h1 (-t) (by grind) (by grind) (by grind) (by grind) (by grind)⟩⟩
  · exact ⟨1, by decide, fun t ht ht' => ⟨h1 t (by grind) (by grind) (by grind) (by grind) (by grind),
      h1 (-t) (by grind) (by grind) (by grind) (by grind) (by grind)⟩⟩

end Herbert.Crossing

namespace Herbert.Cover

theorem join_congr {m n : Nat} {a b c d : Int}
    (h : a % (m:Int) = c % (m:Int)) (g : b % (n:Int) = d % (n:Int)) :
    join m n a b = join m n c d := by
  obtain ⟨i,hi⟩ := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h)
  obtain ⟨j,hj⟩ := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp g)
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  exact Int.emod_eq_zero_of_dvd ⟨i+j, by grind⟩

theorem cyclicBijection {m n : Nat} (h : Nat.gcd m n = 1) (k : Int) :
    ∃ a b, join m n a b = k % ((m:Int)*n) ∧
      ∀ c d, join m n c d = k % ((m:Int)*n) ↔
        c % (m:Int) = a % (m:Int) ∧ d % (n:Int) = b % (n:Int) := by
  obtain ⟨a,b,e⟩ := (crt h).1 k
  exact ⟨a,b,e,fun c d => ⟨fun z => (crt h).2 c d a b (z.trans e.symm),
    fun z => (join_congr z.1 z.2).trans e⟩⟩

theorem projection {n : Int} (hn : 0 < n) (x : Option Int) :
    U n (adj n (U n (adj n x))) = U n (adj n x) := by
  exact congrArg (U n) (congrFun (recover hn) (adj n x))

-- A fibre over j has indices j+n*i for 0 ≤ i < m.
def sheets (n j : Nat) (g : Nat → Rat) : Nat → Rat
  | 0 => 0
  | m+1 => sheets n j g m + g (j+n*m)

theorem sheet_sum (n j m : Nat) (hj : j < n) (f : Nat → Rat) :
    sheets n j (fun x => f (x%n)) m = (m:Rat)*f j := by
  induction m with
  | zero => simp [sheets]
  | succ m ih =>
    rw [sheets, ih, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
    simp [Rat.add_mul]

theorem average (n j m : Nat) (hj : j < n) (hm : 0 < m) (f : Nat → Rat) :
    sheets n j (fun x => f (x%n)) m / m = f j := by
  rw [sheet_sum n j m hj, Rat.mul_comm, Rat.mul_div_cancel (by simp; omega)]

-- Transfer of the sheet calculation to a Hilbert realization is separate.
-- Equality from all pairings and invariance under pullback are the parents.
structure Haar (H Z : Type) where
  pair : H → H → Z
  separate : ∀ x y, (∀ w, pair w x = pair w y) → x = y
  pull : Degree → H → H
  avg : Degree → H → H
  invariant : ∀ n f g, pair (pull n f) (pull n g) = pair f g
  splitIntegral : ∀ n f g, pair f (avg n g) = pair (pull n f) g
  composition : ∀ m n f, pull m (pull n f) = pull (product m n) f

theorem haarRecovery {H Z} (h : Haar H Z) (n : Degree) (f : H) :
    h.avg n (h.pull n f) = f :=
  h.separate _ _ fun w => (h.splitIntegral n w _).trans (h.invariant n w f)

theorem haarComposition {H Z} (h : Haar H Z) (m n : Degree) (f : H) :
    h.avg n (h.avg m f) = h.avg (product m n) f := by
  apply h.separate
  intro w
  rw [h.splitIntegral, h.splitIntegral, h.composition, h.splitIntegral]

end Herbert.Cover

namespace Herbert.Crossing

-- §3. Optional analytic transfer. The Taylor coefficients are in any field.
-- The finite determinant calculation above does not use this record.
open Lean.Grind
def convolution {F : Type} [Field F] (a b : Nat → F) : Nat → F
  | 0 => a 0 * b 0
  | n+1 => a 0 * b (n+1) + convolution (fun i => a (i+1)) b n

theorem conv_start {F : Type} [Field F] (a b : Nat → F) (n : Nat)
    (hz : ∀ i, i < n → b i = 0) : convolution a b n = a 0 * b n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [convolution, ih _ (fun i hi => hz i (by omega)), hz n (by omega),
        Semiring.mul_zero, Semiring.add_zero]

structure Fredholm (F : Type) [Field F] where
  r : Nat
  detA : Nat → F
  detB : F
  detD : Nat → F
  normalizedSchur : Nat → F
  invertibleB : Prop
  complement : detD 0 ≠ 0
  finiteInverseTest : invertibleB ↔ detB ≠ 0
  compressedDerivative : normalizedSchur 0 = detB
  -- normalizedSchur is the determinant of the analytic extension of S(t)/t.
  traceClassElimination : detA = convolution detD
    (fun n => if n < r then 0 else normalizedSchur (n-r))

theorem fredholmCriterion {F} [Field F] (h : Fredholm F) :
    (∀ n, n < h.r → h.detA n = 0) ∧ h.detA h.r = h.detD 0*h.detB ∧
    (h.detA h.r ≠ 0 ↔ h.invertibleB) := by
  have step (n : Nat) (hn : n ≤ h.r) :
      h.detA n = h.detD 0 * (if n < h.r then 0 else h.normalizedSchur (n-h.r)) := by
    rw [h.traceClassElimination]
    exact conv_start _ _ _ (fun i hi => ite_eq_left (by omega))
  have e := step h.r (Nat.le_refl _)
  simp only [Nat.lt_irrefl, ite_false, Nat.sub_self, h.compressedDerivative] at e
  refine ⟨fun n hn => ?_,e,?_⟩
  · rw [step n (Nat.le_of_lt hn), ite_eq_left hn, Semiring.mul_zero]
  · rw [e,h.finiteInverseTest]
    exact ⟨fun g z => g (by rw [z,Semiring.mul_zero]),
      fun g z => (Field.of_mul_eq_zero z).elim h.complement g⟩

end Herbert.Crossing

namespace Herbert.Curve

-- §4. Affine formulas, with the exceptional divisors removed explicitly.
def onE (a b x y : Rat) := y^2 = x^3 + a*x^2 + b*x
def disc (a b : Rat) := a^2 - 4*b
def X (a b x : Rat) := x+a+b/x
def Y (b x y : Rat) := y*(1-b/x^2)
def dualX (a b u : Rat) := X (-2*a) (disc a b) u / 4
def dualY (a b u v : Rat) := Y (disc a b) u v / 8
def tangentX (a b x y : Rat) := ((3*x^2+2*a*x+b)/(2*y))^2 - a - 2*x

variable {a b x y u v : Rat}

theorem phi (h : onE a b x y) (hx : x ≠ 0) :
    onE (-2*a) (disc a b) (X a b x) (Y b x y) ∧ X a b x = y^2/x^2 := by
  unfold onE at *
  unfold X Y disc
  have ix := Rat.mul_inv_cancel x hx
  rw [Rat.div_def, Rat.div_def, Rat.div_def, Lean.Grind.Field.inv_pow]
  constructor <;> grind

theorem psi (h : onE (-2*a) (disc a b) u v) (hu : u ≠ 0) :
    onE a b (dualX a b u) (dualY a b u v) ∧ dualX a b u = (v/(2*u))^2 := by
  obtain ⟨h₁,h₂⟩ := phi h hu
  unfold dualX dualY
  unfold onE at *
  rw [show disc (-2*a) (disc a b) = 16*b by unfold disc; grind] at h₁
  constructor
  · grind
  · rw [h₂]
    grind

private theorem frac (h : v ≠ 0) (e : x*v = u) : x = u/v := by
  rw [← e, Rat.mul_div_cancel h]

private theorem slope (a b x y : Rat) (hy : y ≠ 0) :
    tangentX a b x y * (4*y^2) =
    (3*x^2+2*a*x+b)^2 - (a+2*x)*(4*y^2) := by
  let s := (3*x^2+2*a*x+b)/(2*y)
  have e : s*(2*y) = 3*x^2+2*a*x+b := Rat.div_mul_cancel (by grind)
  change (s^2-a-2*x)*_ = _
  generalize s = t at *
  grind

theorem doubleX (h : onE a b x y) (hx : x ≠ 0) (hy : y ≠ 0) :
    X a b x ≠ 0 ∧ dualX a b (X a b x) = tangentX a b x y ∧
      tangentX a b x y = (x^2-b)^2/(4*y^2) := by
  have e := (phi h hx).2
  have hX : X a b x ≠ 0 := by rw [e]; grind
  have t : tangentX a b x y = (x^2-b)^2/(4*y^2) := by
    apply frac (by grind)
    rw [slope a b x y hy]
    unfold onE at h
    rw [h]
    grind
  refine ⟨hX, ?_, t⟩
  rw [(psi (phi h hx).1 hX).2, t]
  have ey : Y b x y * x^2 = y*(x^2-b) := by
    unfold Y
    grind
  have ex : X a b x * x^2 = y^2 := by rw [e, Rat.div_mul_cancel (by grind)]
  have a₁ : Y b x y / (2 * X a b x) = (x^2-b)/(2*y) := by
    apply frac (by grind)
    have ez : Y b x y * (2*y) = (x^2-b)*(2*X a b x) := by
      have eq : Y b x y * (2*y)*x^2 = (x^2-b)*(2*X a b x)*x^2 := by grind
      exact (frac (by grind : x^2 ≠ 0) eq).trans (Rat.mul_div_cancel (by grind))
    rw [Lean.Grind.Field.div_mul, ez, Rat.mul_div_cancel (by grind)]
  rw [a₁]
  apply frac (by grind)
  rw [show 4*y^2 = (2*y)^2 by grind, show ∀ q r : Rat, q^2*r^2 = (q*r)^2 by intros; grind,
    Rat.div_mul_cancel (by grind)]

theorem homogeneous (h : onE 0 (-25) (u/v) y) (hu : u ≠ 0) (hv : v ≠ 0) (hy : y ≠ 0) :
    tangentX 0 (-25) (u/v) y = (u^2 + 25*v^2)^2 / (4*u*v*(u^2-25*v^2)) := by
  rw [(doubleX h (by grind) hy).2.2]
  unfold onE at h
  have e : u/v*v = u := Rat.div_mul_cancel hv
  generalize u/v = t at *
  have hg : 4*u*v*(u^2-25*v^2) = 4*y^2*v^4 := by rw [h,← e]; grind
  rw [hg]
  apply frac (by grind)
  rw [← Rat.mul_assoc, Rat.div_mul_cancel (by grind), ← e]
  grind

end Herbert.Curve

namespace Herbert.Curve
def tangentY (a b x y : Rat) :=
  (3*x^2+2*a*x+b)/(2*y)*(x-tangentX a b x y)-y

private theorem clearY (b x y : Rat) (h : x ≠ 0) :
    Y b x y * x^2 = y*(x^2-b) := by unfold Y; grind

private theorem cancel {a b c : Rat} (h : c ≠ 0) (e : a*c = b*c) : a = b := by
  rw [← Rat.mul_div_cancel (a := a) h,e,Rat.mul_div_cancel h]

theorem doubleY {a b x y : Rat} (h : onE a b x y) (hx : x ≠ 0) (hy : y ≠ 0) :
    dualY a b (X a b x) (Y b x y) = tangentY a b x y := by
  obtain ⟨hn,_,et⟩ := doubleX h hx hy
  have eq : X a b x * x^2 = y^2 := by rw [(phi h hx).2, Rat.div_mul_cancel (by grind)]
  have eh : X a b x * x = x^2+a*x+b := by unfold X; grind
  have ey := clearY b x y hx
  have ez := clearY (disc a b) _ (Y b x y) hn
  let p := (x^2-b)*((x^2+a*x+b)^2-disc a b*x^2)
  have lhs : dualY a b (X a b x) (Y b x y) * (8*y^3) = p := by
    apply cancel hy
    calc
      _ = (Y (disc a b) (X a b x) (Y b x y) * (X a b x)^2) * (x^2)^2 := by
        unfold dualY
        conv => rhs; rw [Rat.mul_assoc]
        rw [show (X a b x)^2*(x^2)^2 = y^4 by rw [← show y^2*y^2 = y^4 by grind, ← eq]; grind] <;> grind
      _ = (Y b x y*x^2) * ((X a b x*x)^2-disc a b*x^2) := by rw [ez]; grind
      _ = p*y := by rw [ey, eh]; unfold p; grind
  apply cancel (by grind : 8*y^3 ≠ 0)
  rw [lhs]
  have h₁ : tangentX a b x y * (4*y^2) = (x^2-b)^2 := by
    rw [et,Rat.div_mul_cancel (by grind)]
  have h₂ : (3*x^2+2*a*x+b)/(2*y)*(2*y) = 3*x^2+2*a*x+b :=
    Rat.div_mul_cancel (by grind)
  unfold tangentY
  rw [show ∀ q r : Rat, (q*(x-r)-y)*(8*y^3) =
      q*(2*y)*(4*x*y^2-r*(4*y^2))-8*(y^2)^2 by intros; grind, h₂,h₁]
  unfold onE at h
  rw [h]
  unfold p disc
  grind

theorem reverse {a b u v : Rat} (h : onE (-2*a) (disc a b) u v)
    (hu : u ≠ 0) (hv : v ≠ 0) :
    X a b (dualX a b u) = tangentX (-2*a) (disc a b) u v ∧
    Y b (dualX a b u) (dualY a b u v) = tangentY (-2*a) (disc a b) u v := by
  rw [← (doubleX h hu hv).2.1, ← doubleY h hu hv]
  have e : disc (-2*a) (disc a b) = 16*b := by unfold disc; grind
  unfold dualX dualY
  rw [e]
  generalize X (-2*a) (disc a b) u = x
  generalize Y (disc a b) u v = y
  unfold X Y
  simp only [Rat.div_def, Lean.Grind.Field.inv_mul, Lean.Grind.Field.inv_inv, Lean.Grind.Field.inv_pow]
  grind

end Herbert.Curve

namespace Herbert.Curve

-- §4. Vieta including multiplicities, applied to the chord polynomial.
theorem chord (a b m c i j k : Rat)
    (roots : ∀ x : Rat, x^3+a*x^2+b*x-(m*x+c)^2 = (x-i)*(x-j)*(x-k)) :
    i*j*k = c^2 := by
  have := roots 0
  grind

theorem exceptionalChord (a b m i j : Rat)
    (roots : ∀ x : Rat, x^2+(a-m^2)*x+b = (x-i)*(x-j)) :
    b*i*j = b^2 := by
  have := roots 0
  grind

-- z=y/s. The plus sign gives y, and the two possible abscissae
-- have nonzero product, including when the two roots coincide.
theorem liftDual (a b s z : Rat) (h : z^2 = s^4+a*s^2+b)
    (hd : disc a b ≠ 0) :
    let u := a+2*s^2+2*z
    let v := 2*s*u
    u*(a+2*s^2-2*z) = disc a b ∧ u ≠ 0 ∧ onE (-2*a) (disc a b) u v ∧
      dualX a b u = s^2 ∧ dualY a b u v = s*z := by
  let u := a+2*s^2+2*z
  have e : u*(a+2*s^2-2*z) = disc a b := by unfold u disc; grind
  have hn : u ≠ 0 := fun t => hd (by rw [← e,t,Rat.zero_mul])
  have h₁ : u^2-2*a*u+disc a b = 4*s^2*u := by unfold u disc; grind
  have h₂ : u^2-disc a b = 4*z*u := by unfold u disc; grind
  refine ⟨e,hn,?_,?_,?_⟩
  · change (2*s*u)^2 = u^3 + -2*a*u^2+disc a b*u
    grind
  · change (u + -2*a+disc a b/u)/4 = _
    rw [← e, Rat.mul_comm u, Rat.mul_div_cancel hn]
    unfold u
    grind
  · change (2*s*u*(1-disc a b/u^2))/8 = _
    have ie := Rat.mul_inv_cancel u hn
    rw [Rat.div_def (disc a b), Lean.Grind.Field.inv_pow, ← e]
    grind

theorem exceptionalLift (a b : Rat) (hd : disc a b ≠ 0) :
    (∃ u, u ≠ 0 ∧ u^2-2*a*u+disc a b = 0) ↔ ∃ t, b = t^2 := by
  unfold disc at *
  constructor
  · rintro ⟨u,_,h⟩
    exact ⟨(u-a)/2, by grind⟩
  · rintro ⟨t,h⟩
    exact ⟨a+2*t, by grind, by grind⟩

theorem quartic (a d q u v n : Rat) (hd : d ≠ 0) (hu : u ≠ 0) :
    (d*u*n)^2 = (d*u^2)^3+a*(d*u^2)^2*v^2+d*q*(d*u^2)*v^4 ↔
    n^2 = d*u^4+a*u^2*v^2+q*v^4 := by
  rw [show (d*u*n)^2 = (d*u)^2*n^2 by grind,
      show (d*u^2)^3+a*(d*u^2)^2*v^2+d*q*(d*u^2)*v^4 =
        (d*u)^2*(d*u^4+a*u^2*v^2+q*v^4) by grind]
  generalize n^2 = x
  generalize d*u^4+a*u^2*v^2+q*v^4 = y
  have e := Rat.inv_mul_cancel ((d*u)^2) (by grind)
  grind

-- Valuation arithmetic after the unit/dominant term tests.
theorem support (vx vy : Int)
    (pos : 0 < vx → 2*vy = vx) (neg : vx < 0 → 2*vy = 3*vx) : 2 ∣ vx := by omega

end Herbert.Curve

namespace Herbert.Local

/- §4. The obstructions are already visible modulo p³ and p². We work on
   arbitrary integer representatives. Primality is the usual divisor test.
   No supplementary law or Fermat hypothesis is needed. -/
structure Prime35 (p : Nat) : Prop where
  residue : p % 8 = 3 ∨ p % 8 = 5
  prime : ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

variable {p : Nat} {a b x y : Int}

private theorem Prime35.large (hp : Prime35 p) : 3 ≤ p := by
  have := hp.residue
  omega

private theorem Prime35.euclid (hp : Prime35 p)
    (ha : ¬ (p : Int) ∣ a) (hab : (p : Int) ∣ a*b) : (p : Int) ∣ b := by
  rw [Int.ofNat_dvd_left, Int.natAbs_mul] at hab
  rw [Int.ofNat_dvd_left] at ha ⊢
  have hc : Nat.Coprime p a.natAbs := by
    rcases hp.prime _ (Nat.gcd_dvd_left p a.natAbs) with h | h
    · exact h
    · exact False.elim (ha (h ▸ Nat.gcd_dvd_right p a.natAbs))
  exact hc.dvd_of_dvd_mul_left hab

private theorem subCriterion {m : Int} :
    x % m = y % m ↔ m ∣ x-y := by
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, Int.dvd_iff_emod_eq_zero]

private theorem Prime35.cancel (hp : Prime35 p)
    (ha : ¬ (p : Int) ∣ a) (hab : (a*x) % (p : Int) = (a*y) % (p : Int)) :
    x % (p : Int) = y % (p : Int) := by
  rw [subCriterion, ← Int.mul_sub] at hab
  exact subCriterion.mpr (hp.euclid ha hab)

private theorem mm {m : Int} (h : a % m = b % m) (k : x % m = y % m) :
    (a*x) % m = (b*y) % m := by
  rw [Int.mul_emod, h, k, ← Int.mul_emod]

private theorem mpow {m : Int} (n : Nat) (h : a % m = b % m) :
    a ^ n % m = b ^ n % m := by
  induction n with
  | zero => simp
  | succ n ih => rw [Int.pow_succ, Int.pow_succ]; exact mm ih h

private theorem notDvd {n : Nat} (hn : 0 < n) (hlt : n < p) :
    ¬ (p : Int) ∣ (n : Int) :=
  fun h => Nat.not_le_of_lt hlt (Nat.le_of_dvd hn (Int.ofNat_dvd.mp h))

private theorem Prime35.two (hp : Prime35 p) : ¬ (p : Int) ∣ 2 :=
  notDvd (n := 2) (by decide) hp.large

private def prod : List Nat → Int
  | [] => 1
  | t :: ts => t * prod ts

private theorem prod_append (s t : List Nat) : prod (s++t) = prod s * prod t := by
  induction s with
  | nil => simp [prod]
  | cons i s ih => simp [prod, ih, Int.mul_assoc]

private theorem prod_perm {s t : List Nat} (h : s.Perm t) : prod s = prod t := by
  induction h with
  | nil => rfl
  | cons i _ ih => simp only [prod, ih]
  | swap i j t => simp only [prod, Int.mul_left_comm]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

private theorem intervalPerm (n : Nat) (f : Nat → Nat)
    (bound : ∀ i, 1 ≤ i → i ≤ n → 1 ≤ f i ∧ f i ≤ n)
    (inj : ∀ i j, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → f i = f j → i = j) :
    ((List.range' 1 n).map f).Perm (List.range' 1 n) := by
  let l := List.range' 1 n
  have sub : l.map f ⊆ l := by
    intro i hi
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hi
    simp only [l, List.mem_range'_1] at hk ⊢
    have := bound k hk.1 (by omega)
    omega
  have nd : (l.map f).Nodup := by
    apply List.nodup_iff_eq_of_getElem_eq.mpr
    intro i j hi hj heq
    simp only [l, List.length_map, List.length_range'] at hi hj
    simp only [l, List.getElem_map, List.getElem_range', Nat.one_mul] at heq
    have := inj (1+i) (1+j) (by omega) (by omega) (by omega) (by omega) heq
    omega
  have nl : l.Nodup := List.nodup_range'
  apply (List.perm_ext_iff_of_nodup nd nl).mpr
  intro i
  refine ⟨fun hi => sub hi, fun hi => ?_⟩
  apply Classical.byContradiction
  intro hn
  have longer := (List.nodup_cons.mpr ⟨hn, nd⟩).length_le_of_subset
    (show i :: l.map f ⊆ l from by
      intro j hj
      rcases List.mem_cons.mp hj with rfl | h
      · exact hi
      · exact sub h)
  simp at longer
  omega

private theorem prodUnit (hp : Prime35 p) (s : List Nat)
    (hs : ∀ i ∈ s, 0 < i ∧ i < p) : ¬ (p : Int) ∣ prod s := by
  induction s with
  | nil => exact notDvd (n := 1) (by decide) (by have := hp.large; omega)
  | cons i s ih =>
    have h := hs i (by simp)
    exact fun he => ih (fun j hj => hs j (by simp [hj])) (hp.euclid (notDvd h.1 h.2) he)

private theorem prodScale (s : List Nat) (f : Nat → Nat) (a : Int)
    (hs : ∀ i ∈ s, (f i : Int) % p = (i*a) % (p : Int)) :
    prod (s.map f) % (p : Int) = (prod s * a ^ s.length) % (p : Int) := by
  induction s with
  | nil => simp [prod]
  | cons i s ih =>
    simp only [List.map_cons, prod, List.length_cons, Int.pow_succ]
    rw [show (i : Int) * prod s * (a ^ s.length * a) = i*a * (prod s * a ^ s.length) by ac_rfl]
    exact mm (hs i (by simp)) (ih (fun j hj => hs j (by simp [hj])))

/-- Multiplication by a unit permutes 1,...,p−1. -/
theorem fermat (hp : Prime35 p) (ha : ¬ (p : Int) ∣ a) :
    a ^ (p-1) % (p : Int) = 1 % (p : Int) := by
  have big := hp.large
  let f (i : Nat) := (a*i % (p : Int)).toNat
  have hf (i : Nat) : (f i : Int) = a*i % (p : Int) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have perm : ((List.range' 1 (p-1)).map f).Perm (List.range' 1 (p-1)) := by
    apply intervalPerm
    · intro i hi hj
      have unit : ¬ (p : Int) ∣ a*i := fun h => notDvd hi (by omega) (hp.euclid ha h)
      have hn := Int.emod_pos_of_not_dvd unit
      have hl := Int.emod_lt_of_pos (a*i) (show (0:Int) < p by omega)
      have := hf i
      omega
    · intro i j hi hi' hj hj' hx
      have eq := hp.cancel ha ((hf i).symm.trans ((congrArg Int.ofNat hx).trans (hf j)))
      rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at eq
      omega
  have eq := prodScale (p := p) (List.range' 1 (p-1)) f a (by
    intro i _
    rw [hf, Int.emod_emod, Int.mul_comm])
  rw [prod_perm perm, List.length_range'] at eq
  exact hp.cancel (prodUnit hp (List.range' 1 (p-1)) (by
    intro i hi
    simp only [List.mem_range'_1] at hi
    omega)) (by rw [Int.mul_one]; exact eq.symm)

private theorem negOneOdd {k : Nat} (hk : k % 2 = 1) : (-1:Int) ^ k = -1 := by
  rw [show k = 2 * (k / 2) + 1 by omega, Int.pow_add, Int.pow_mul]
  simp [Int.one_pow]

/-- Gauss' signed permutation for 2 on 1,...,⌊p/2⌋. The upper segment
    contributes ⌊p/2⌋−⌊p/4⌋ minus signs, odd in both residue classes. -/
theorem supplementaryTwo (hp : Prime35 p) :
    (2:Int) ^ (p/2) % (p : Int) = (-1:Int) % (p : Int) := by
  have big := hp.large
  have res := hp.residue
  let m := p / 2
  let d := p / 4
  have hmd : m = d + (m-d) := by unfold d m; omega
  have odd : (m-d) % 2 = 1 := by unfold d m; omega
  let f (i : Nat) := if i ≤ d then 2*i else p - 2*i
  have perm : ((List.range' 1 m).map f).Perm (List.range' 1 m) := by
    apply intervalPerm
    · intro i hi hj
      unfold f
      unfold d m at *
      split <;> omega
    · intro i j hi hi' hj hj' hx
      unfold f at hx
      unfold d m at *
      split at hx <;> split at hx <;> omega
  let s := List.range' 1 d
  let t := List.range' (1+d) (m-d)
  have st : List.range' 1 m = s ++ t := by
    unfold s t
    rw [List.range'_append_1, ← hmd]
  have lower := prodScale (p := p) s f 2 (by
    intro i hi
    simp only [s, List.mem_range'_1] at hi
    rw [show f i = 2*i from ite_eq_left (by omega)]
    simp [Int.mul_comm])
  have upper := prodScale (p := p) t f (-2) (by
    intro i hi
    simp only [t, List.mem_range'_1] at hi
    have le : 2*i ≤ p := by unfold d m at *; omega
    rw [show f i = p-2*i from ite_eq_right (by omega), Int.ofNat_sub le,
        Int.sub_emod_left, show -(↑(2*i) : Int) = (i:Int)*(-2) by omega])
  have scaled := mm lower upper
  rw [← prod_append, ← List.map_append, ← st, prod_perm perm] at scaled
  have sign : (-2:Int) ^ t.length = -1 * 2 ^ t.length := by
    rw [show (-2:Int) = (-1)*2 by decide, Int.mul_pow, negOneOdd (by simpa [t])]
  rw [sign,
      show prod s * 2 ^ s.length * (prod t * (-1 * 2 ^ t.length)) =
       prod (List.range' 1 m) * ((-1) * 2 ^ m) by
        rw [st, prod_append, show (2:Int)^m = 2 ^ s.length * 2 ^ t.length by
          rw [← Int.pow_add]; simp only [s, t, List.length_range']; rw [← hmd]]
        ac_rfl] at scaled
  have hneg := hp.cancel (x := 1) (y := -1 * 2 ^ m) (prodUnit hp (List.range' 1 m) (by
    intro i hi
    simp only [List.mem_range'_1, m] at hi
    omega)) (by rw [Int.mul_one]; exact scaled)
  have h := mm (show (-1:Int) % p = (-1:Int) % (p : Int) from rfl) hneg.symm
  rw [← Int.mul_assoc, show (-1:Int)*(-1) = 1 by decide, Int.one_mul, Int.mul_one] at h
  exact h

private theorem Prime35.sign_ne (hp : Prime35 p) :
    (1:Int) % p ≠ (-1:Int) % (p : Int) := by
  intro h
  exact hp.two (subCriterion.mp h)

private theorem Prime35.unitPow (hp : Prime35 p) (ha : ¬ (p : Int) ∣ a) (k : Nat) :
    ¬ (p : Int) ∣ a^k := by
  induction k with
  | zero =>
    rw [Int.pow_zero]
    exact notDvd (n := 1) (by decide) (by have := hp.large; omega)
  | succ k ih =>
    rw [Int.pow_succ']
    exact fun h => ih (hp.euclid ha h)

private theorem Prime35.unitCong (h : x % (p : Int) = y % (p : Int))
    (hy : ¬ (p : Int) ∣ y) : ¬ (p : Int) ∣ x := by
  rw [Int.dvd_iff_emod_eq_zero, h, ← Int.dvd_iff_emod_eq_zero]
  exact hy

private theorem fourthFLT (hp : Prime35 p) (ha : ¬ (p : Int) ∣ a) (k j : Nat)
    (hk : 4*k = (p-1)*j) : (a^4)^k % (p : Int) = 1 % (p : Int) := by
  rw [← Int.pow_mul, hk, Int.pow_mul]
  simpa only [Int.one_pow] using mpow j (fermat hp ha)

/-- This includes the nonsquareness of 2 (put u=1), without division. -/
theorem twoNonSquare (hp : Prime35 p) (n u : Int)
    (h : n^2 % (p : Int) = (2*u^4) % (p : Int)) : (p : Int) ∣ u := by
  apply Classical.byContradiction
  intro hu
  have hn : ¬ (p : Int) ∣ n := by
    have hs := Prime35.unitCong h (fun h' => hp.unitPow hu 4 (hp.euclid hp.two h'))
    intro hd
    rw [show n^2 = n*n by grind] at hs
    exact hs (Int.dvd_mul_of_dvd_left hd)
  have res := hp.residue
  have eq := mpow (p/2) h
  rw [← Int.pow_mul, show 2*(p/2) = p-1 by omega, Int.mul_pow, fermat hp hn] at eq
  have he := mm (supplementaryTwo hp) (fourthFLT hp hu (p/2) 2 (by omega))
  rw [Int.mul_one] at he
  exact hp.sign_ne (eq.trans he)

private theorem fourthNeg (hp : Prime35 p) (u v : Int)
    (h : u^4 % (p : Int) = (-1*v^4) % (p : Int)) : (p : Int) ∣ v := by
  apply Classical.byContradiction
  intro hv
  have hu : ¬ (p : Int) ∣ u := by
    have hs := Prime35.unitCong h (by
      rw [Int.neg_one_mul, Int.dvd_neg]
      exact hp.unitPow hv 4)
    intro hd
    rw [show u^4 = u*u^3 by grind] at hs
    exact hs (Int.dvd_mul_of_dvd_left hd)
  have res := hp.residue
  let k := if p % 8 = 3 then p / 2 else p / 4
  let j := if p % 8 = 3 then 2 else 1
  have odd : k % 2 = 1 := by unfold k; split <;> omega
  have hk : 4*k = (p-1)*j := by unfold j k; split <;> omega
  have eq := mpow k h
  rw [fourthFLT hp hu k j hk, Int.mul_pow, negOneOdd odd] at eq
  have he := mm (show (-1:Int) % p = (-1:Int) % (p : Int) from rfl) (fourthFLT hp hv k j hk)
  rw [Int.mul_one] at he
  exact hp.sign_ne (eq.trans he)

/-- For p=3 mod 8 the exponent is (p−1)/2, for p=5 it is (p−1)/4. -/
theorem minusOneNonFourth (hp : Prime35 p) (u v : Int) (h : (p : Int) ∣ u^4+v^4) :
    (p : Int) ∣ u ∧ (p : Int) ∣ v := by
  constructor
  · apply fourthNeg hp v u
    rw [subCriterion, show v^4 - -1*u^4 = u^4+v^4 by grind]
    exact h
  · apply fourthNeg hp u v
    rw [subCriterion, show u^4 - -1*v^4 = u^4+v^4 by grind]
    exact h

private theorem Prime35.square (hp : Prime35 p)
    (h : (p : Int) ∣ a^2) : (p : Int) ∣ a := by
  apply Classical.byContradiction
  intro ha
  exact hp.unitPow ha 2 h

private theorem firstStep (hp : Prime35 p) (n u : Int)
    (h : (p : Int) ∣ n^2 - 2*u^4) : (p : Int) ∣ u ∧ (p : Int) ∣ n := by
  have hu := twoNonSquare hp n u (subCriterion.mpr h)
  refine ⟨hu, hp.square ?_⟩
  have hd : (p : Int) ∣ 2*u^4 := by
    rw [show 2*u^4 = u*(2*u^3) by grind]
    exact Int.dvd_mul_of_dvd_left hu
  simpa only [Int.sub_add_cancel] using Int.dvd_add h hd

/-- Dividing by p² costs two digits. The first class fails modulo p³. -/
theorem quarticTwo (hp : Prime35 p) (n u v : Int)
    (h : (p : Int)^3 ∣ n^2 - (2*u^4 + 2*(p:Int)^2*v^4)) :
    (p : Int) ∣ u ∧ (p : Int) ∣ v := by
  obtain ⟨k,hk⟩ := h
  have step : (p : Int) ∣ n^2 - 2*u^4 := by
    exact ⟨2*(p:Int)*v^4 + (p:Int)^2*k, by grind⟩
  obtain ⟨hu, hn⟩ := firstStep hp n u step
  refine ⟨hu, ?_⟩
  obtain ⟨w,rfl⟩ := hu
  obtain ⟨m,rfl⟩ := hn
  have big := hp.large
  apply (firstStep hp m v _).1
  refine ⟨2*(p:Int)*w^4+k, ?_⟩
  apply Int.eq_of_mul_eq_mul_left (Int.pow_ne_zero (m := 2) (show (p:Int) ≠ 0 by omega))
  grind

private theorem oddValuation (hp : Prime35 p) (n z : Int)
    (h : (p:Int)^2 ∣ n^2 - (p:Int)*z) : (p:Int) ∣ z := by
  obtain ⟨k,hk⟩ := h
  have hn : (p:Int) ∣ n^2 := ⟨z + (p:Int)*k, by grind⟩
  obtain ⟨m,rfl⟩ := hp.square hn
  have big := hp.large
  refine ⟨m^2 - k, ?_⟩
  apply Int.eq_of_mul_eq_mul_left (show (p:Int) ≠ 0 by omega)
  grind

/-- The second class already fails modulo p². -/
theorem quarticTwicePrime (hp : Prime35 p) (n u v : Int)
    (h : (p : Int)^2 ∣ n^2 - 2*(p:Int)*(u^4+v^4)) :
    (p : Int) ∣ u ∧ (p : Int) ∣ v := by
  rw [show 2*(p:Int)*(u^4+v^4) = (p:Int)*(2*(u^4+v^4)) by ac_rfl] at h
  exact minusOneNonFourth hp u v (hp.euclid hp.two (oddValuation hp n _ h))

/-- The additional obstruction in the 3 mod 8 subfamily, using −1 nonsquare. -/
theorem minusOneNonSquare (hp : Prime35 p) (h3 : p % 8 = 3) (u v : Int)
    (h : (p:Int) ∣ u^2+v^2) : (p : Int) ∣ v := by
  apply Classical.byContradiction
  intro hv
  have hs : u^2 % (p:Int) = (-1*v^2) % (p:Int) := by
    rw [subCriterion, show u^2 - -1*v^2 = u^2 + v^2 by grind]
    exact h
  have hu : ¬ (p : Int) ∣ u := by
    have hn := Prime35.unitCong hs (by
      rw [Int.neg_one_mul, Int.dvd_neg]
      exact hp.unitPow hv 2)
    intro hd
    rw [show u^2 = u*u by grind] at hn
    exact hn (Int.dvd_mul_of_dvd_left hd)
  have he : 2*(p/2) = p-1 := by omega
  have eq := mpow (p/2) hs
  rw [← Int.pow_mul, he, fermat hp hu, Int.mul_pow, negOneOdd (by omega), ← Int.pow_mul, he] at eq
  have hneg := mm (show (-1:Int) % p = (-1:Int) % (p : Int) from rfl) (fermat hp hv)
  rw [Int.mul_one] at hneg
  exact hp.sign_ne (eq.trans hneg)

/-- In particular class p cannot be claimed soluble over every completion. -/
theorem quarticPrimeThree (hp : Prime35 p) (h3 : p % 8 = 3) (n u v : Int)
    (h : (p:Int)^2 ∣ n^2 - (p:Int)*(u^4+4*v^4)) :
    (p : Int) ∣ u ∧ (p : Int) ∣ v := by
  have hz := oddValuation hp n _ h
  rw [show u^4+4*v^4 = (u^2)^2+(2*v^2)^2 by grind] at hz
  have hv := minusOneNonSquare hp h3 _ _ hz
  rw [Int.add_comm] at hz
  exact ⟨hp.square (minusOneNonSquare hp h3 _ _ hz), hp.square (hp.euclid hp.two hv)⟩

/-- The inverse limit represented by least nonnegative residues, indexed by
    precision k (modulo p^k). Polynomial equations are tested coordinatewise. -/
structure Padic (p : Nat) where
  r : Nat → Int
  canonical : ∀ k, 0 ≤ r k ∧ r k < (p:Int)^k
  compatible : ∀ i j : Nat, i ≤ j → (p:Int)^i ∣ r j - r i

def primitive (u v : Padic p) : Prop :=
  ¬ (p:Int) ∣ u.r 1 ∨ ¬ (p:Int) ∣ v.r 1

private theorem Padic.reduce {k : Nat} (hk : 1 ≤ k) (u : Padic p)
    (h : (p:Int) ∣ u.r k) : (p:Int) ∣ u.r 1 := by
  have hc := u.compatible 1 k hk
  rw [Int.pow_one] at hc
  simpa only [show u.r k - (u.r k - u.r 1) = u.r 1 by omega] using Int.dvd_sub h hc

private theorem noPrimitive {k : Nat} (hk : 1 ≤ k) {u v : Padic p} (h : primitive u v)
    (hd : (p:Int) ∣ u.r k ∧ (p:Int) ∣ v.r k) : False :=
  h.elim (fun h' => h' (u.reduce hk hd.1)) (fun h' => h' (v.reduce hk hd.2))

theorem noPadicTwo (hp : Prime35 p) (n u v : Padic p) (h : primitive u v) :
    ¬ ∀ k, (p:Int)^k ∣ n.r k ^ 2 - (2*u.r k ^ 4 + 2*(p:Int)^2*v.r k ^ 4) :=
  fun he => noPrimitive (k := 3) (by decide) h (quarticTwo hp _ _ _ (he 3))

theorem noPadicTwicePrime (hp : Prime35 p) (n u v : Padic p) (h : primitive u v) :
    ¬ ∀ k, (p:Int)^k ∣ n.r k ^ 2 - 2*(p:Int)*(u.r k ^ 4 + v.r k ^ 4) :=
  fun he => noPrimitive (k := 2) (by decide) h (quarticTwicePrime hp _ _ _ (he 2))

theorem noPadicPrimeThree (hp : Prime35 p) (h3 : p % 8 = 3)
    (n u v : Padic p) (h : primitive u v) :
    ¬ ∀ k, (p:Int)^k ∣ n.r k ^ 2 - (p:Int)*(u.r k ^ 4 + 4*v.r k ^ 4) :=
  fun he => noPrimitive (k := 2) (by decide) h (quarticPrimeThree hp h3 _ _ _ (he 2))

theorem five : Prime35 5 := by
  refine ⟨by decide, ?_⟩
  intro d hd
  have := Nat.le_of_dvd (by decide : 0 < 5) hd
  have h : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> revert hd <;> decide

theorem three : Prime35 3 := by
  refine ⟨by decide, ?_⟩
  intro d hd
  have := Nat.le_of_dvd (by decide : 0 < 3) hd
  have h : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl <;> revert hd <;> decide

end Herbert.Local

namespace Herbert.Descent
open Herbert.Local Herbert.Curve

-- §5. Bits are (sign,5) and (sign,2,5). The two coordinates selected
-- by the rows are the real sign and the obstructed 2-factor.
abbrev V := Bool × Bool × Bool × Bool × Bool
abbrev W := Bool × Bool × Bool
def D (x : V) := (x.2.2.1, x.2.2.2.1)
def insert (x : W) : V := (x.1,x.2.1,false,false,x.2.2)
def forget (x : V) : W := (x.1,x.2.1,x.2.2.2.2)
def add (x y : V) : V :=
  (x.1 ^^ y.1, x.2.1 ^^ y.2.1, x.2.2.1 ^^ y.2.2.1,
   x.2.2.2.1 ^^ y.2.2.2.1, x.2.2.2.2 ^^ y.2.2.2.2)

theorem linear (x y : V) : D (add x y) = ((D x).1 ^^ (D y).1, (D x).2 ^^ (D y).2) := rfl

theorem coordinates : (∀ x, forget (insert x) = x) ∧
    (∀ x, D x = (false,false) ↔ insert (forget x) = x) ∧
    (∀ x y, insert (x.1 ^^ y.1, x.2.1 ^^ y.2.1, x.2.2 ^^ y.2.2) =
      add (insert x) (insert y)) := by
  refine ⟨fun _ => rfl, ?_, fun _ _ => rfl⟩
  rintro ⟨a,b,c,d,e⟩
  cases c <;> cases d <;> simp [D,insert,forget]

def bits (n : Nat) : V := (n.testBit 0,n.testBit 1,n.testBit 2,n.testBit 3,n.testBit 4)
def kerSize := ((List.range 32).filter fun n => D (bits n) == (false,false)).length

theorem dimension : ((List.range 32).map bits).Nodup ∧ kerSize = 2^3 ∧
    ∀ d : Nat, kerSize = 2^d → d = 3 := by
  have e : kerSize = 2^3 := by decide
  refine ⟨by decide,e,?_⟩
  intro d h
  exact (Nat.pow_right_inj (by decide : 1 < 2)).mp (h.symm.trans e)

theorem witnesses : onE 0 (-25) (-4) 6 ∧ onE 0 100 5 25 ∧
    onE 0 (-25) 0 0 ∧ onE 0 (-25) 5 0 ∧ onE 0 (-25) (-5) 0 ∧
    X 0 (-25) 5 = 0 ∧ Y (-25) 5 0 = 0 := by
  unfold onE X Y
  grind

def excluded (p : Nat) (d : Bool) : Prop :=
  ∃ n u v : Int, (¬ (p:Int) ∣ u ∨ ¬ (p:Int) ∣ v) ∧
    if d then (p:Int)^2 ∣ n^2-2*(p:Int)*(u^4+v^4)
    else (p:Int)^3 ∣ n^2-(2*u^4+2*(p:Int)^2*v^4)

theorem impossible {p} (hp : Prime35 p) (d : Bool) : ¬ excluded p d := by
  rintro ⟨n,u,v,h,e⟩
  have z : (p:Int) ∣ u ∧ (p:Int) ∣ v := by
    cases d
    · exact quarticTwo hp n u v e
    · exact quarticTwicePrime hp n u v e
  exact h.elim (· z.1) (· z.2)

-- This finite-domain lemma applies to *any* family of place tests.
theorem finitePlaces {α β : Type} (test : α → β → Prop) (xs : List α) :
    ∃ vs : List β, ∀ x ∈ xs, (∀ v ∈ vs, test x v) ↔ ∀ v, test x v := by
  classical
  induction xs with
  | nil => exact ⟨[],by simp⟩
  | cons a l ih =>
    obtain ⟨vs,h⟩ := ih
    by_cases z : ∀ v, test a v
    · refine ⟨vs,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|h'
      · exact ⟨fun _ => z,fun f v _ => f v⟩
      · exact h x h'
    · obtain ⟨w,hw⟩ := Classical.not_forall.mp z
      refine ⟨w::vs,?_⟩
      intro x hx
      refine ⟨?_,fun f v _ => f v⟩
      intro H
      rcases List.mem_cons.mp hx with rfl|h'
      · exact False.elim (hw (H w (by simp)))
      · exact (h x h').mp fun v hv => H v (List.mem_cons_of_mem _ hv)

-- Classical Kummer identification and localization, on the *product*
-- of the two squareclass spaces. E' class p is allowed to be absent.
structure Kummer (p : Nat) where
  rational : V → Bool
  selmer : V → Prop
  localization : ∀ x, rational x → selmer x
  realSign : ∀ x, selmer x → x.2.2.1 = false
  quartic : ∀ x, selmer x → x.2.2.2.1 → excluded p x.2.2.2.2
  classP : ∀ x, selmer x → x.2.2.2.1 = false → x.2.2.2.2 →
    ∃ n u v : Int, (¬ (p:Int) ∣ u ∨ ¬ (p:Int) ∣ v) ∧
      (p:Int)^2 ∣ n^2-(p:Int)*(u^4+4*v^4)

variable {p : Nat}

theorem allowed (hp : Prime35 p) (k : Kummer p) (x : V) (h : k.selmer x) :
    D x = (false,false) := by
  have n := impossible hp x.2.2.2.2
  exact Prod.ext (k.realSign x h) (Bool.eq_false_iff.mpr fun e => n (k.quartic x h e))

def size (k : Kummer p) := ((List.range 32).filter fun i => k.rational (bits i)).length

-- The index formula uses the Kummer image sizes and ker ψ ⊆ φA.
def RootTest (x : Rat) := onE 0 (-x^2) x 0 ∧ onE 0 (-x^2) (-x) 0 ∧
  onE 0 (-x^2) 0 0 ∧ X 0 (-x^2) x = 0 ∧ Y (-x^2) x 0 = 0

theorem primeWitness (x : Rat) (hx : x ≠ 0) : RootTest x := by
  unfold RootTest onE X Y
  grind

structure MordellWeilIndex (k : Kummer p) (index rank : Nat) : Prop where
  isogeny : RootTest (p:Rat) → index = size k
  fullTwoTorsion : RootTest (p:Rat) → index = 2^(rank+2)

theorem indexFormula (hp : Prime35 p) (k : Kummer p) {i r} (h : MordellWeilIndex k i r) :
    i = size k ∧ i = 2^(r+2) := by
  have hp0 : p ≠ 0 := by have := hp.residue; omega
  have e := primeWitness p (fun e => hp0 (Rat.natCast_eq_zero_iff.mp e))
  exact ⟨h.isogeny e,h.fullTwoTorsion e⟩

theorem rankBound (hp : Prime35 p) (k : Kummer p) {i r} (h : MordellWeilIndex k i r) :
    r ≤ 1 ∧ (p%8 = 3 → r = 0) := by
  obtain ⟨ix,mw⟩ := indexFormula hp k h
  have count {f : V → Bool} (hf : ∀ x, k.rational x → f x) :
      2^(r+2) ≤ ((List.range 32).filter fun j => f (bits j)).length := by
    rw [← mw,ix]
    unfold size
    generalize List.range 32 = l
    induction l with
    | nil => exact Nat.le_refl _
    | cons a l ih =>
      have := hf (bits a)
      simp only [List.filter_cons]
      split <;> split <;> simp <;> grind
  have ok (x) (hx : k.rational x) := allowed hp k x (k.localization x hx)
  constructor
  · have le : 2^(r+2) ≤ 2^3 := Nat.le_trans (count (f := fun x => D x == (false,false))
        (fun x hx => by simp [ok x hx])) (Nat.le_of_eq dimension.2.1)
    have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp le
    omega
  · intro h3
    have le : 2^(r+2) ≤ 2^2 := by
      refine Nat.le_trans (count (f := fun x => D x == (false,false) && !x.2.2.2.2) ?_) (by decide)
      intro x hx
      have a := ok x hx
      have b : x.2.2.2.2 = false := by
        apply Bool.eq_false_iff.mpr
        intro e
        obtain ⟨n,u,v,hv,he⟩ := k.classP x (k.localization x hx) (congrArg Prod.snd a) e
        have z := quarticPrimeThree hp h3 n u v he
        exact hv.elim (· z.1) (· z.2)
      simp [a,b]
    have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp le
    omega

-- E classes 1,−1,5,−5 represented by O,(0,0),(5,0),(−5,0).
-- E' classes 1,5 represented by O,(5,25).
def rep (a b : Bool) : Prop :=
  match a,b with
  | false,false => True
  | true,false => onE 0 (-25) 0 0
  | false,true => onE 0 (-25) 5 0
  | true,true => onE 0 (-25) (-5) 0

structure KummerFive extends Kummer 5 where
  squareclasses : ∀ a b c, rep a b → (c = true → onE 0 100 5 25) →
    rational (insert (a,b,c))

theorem images (k : KummerFive) (x : V) :
    (k.selmer x ↔ D x = (false,false)) ∧ (k.rational x ↔ D x = (false,false)) := by
  have h : D x = (false,false) → k.rational x := by
    intro e
    rw [← (coordinates.2.1 x).mp e]
    obtain ⟨_,E',a,b,c,_⟩ := witnesses
    generalize forget x = w
    obtain ⟨i,j,l⟩ := w
    exact k.squareclasses i j l (by cases i <;> cases j <;> simp [rep,a,b,c]) (fun _ => E')
  have s := allowed five k.toKummer x
  exact ⟨⟨s, fun e => k.localization x (h e)⟩,⟨fun e => s (k.localization x e),h⟩⟩

theorem rankOne (k : KummerFive) {i r} (h : MordellWeilIndex k.toKummer i r) :
    i = 4*2 ∧ i = 8 ∧ r = 1 := by
  have eq : k.rational = fun x => D x == (false,false) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simpa using (images k x).2
  obtain ⟨e,mw⟩ := indexFormula five k.toKummer h
  unfold size at e
  rw [eq] at e
  have hi : i = 2^3 := e.trans dimension.2.1
  have := (Nat.pow_right_inj (by decide : 1 < 2)).mp (mw.symm.trans hi)
  exact ⟨hi,hi,by omega⟩

-- In the product of the two isogeny Selmer sequences, vanishing of
-- both quotients kills both isogeny kernels on Sha.
structure SelmerExact (k : KummerFive) (A B : Type) [Zero A] [Zero B] where
  phiStar : A → B
  psiStar : B → A
  twice : A → A
  twice' : B → B
  composition : ∀ x, psiStar (phiStar x) = twice x
  composition' : ∀ x, phiStar (psiStar x) = twice' x
  exactness : (∀ x, k.selmer x → k.rational x) →
    (∀ a, phiStar a = 0 → a = 0) ∧ (∀ b, psiStar b = 0 → b = 0)

def powTwo {A : Type} (d : A → A) : Nat → A → A
  | 0,x => x
  | n+1,x => d (powTwo d n x)

def TwoFree {A : Type} [Zero A] (d : A → A) := ∀ n x, powTwo d n x = 0 → x = 0

theorem primary {A : Type} [Zero A] {d : A → A} (h : ∀ x, d x = 0 → x = 0) :
    TwoFree d := by
  intro n x
  induction n with
  | zero => exact fun e => e
  | succ n ih => exact fun e => ih (h _ e)

theorem shaTwo {k : KummerFive} {A B : Type} [Zero A] [Zero B] (s : SelmerExact k A B) :
    TwoFree s.twice ∧ TwoFree s.twice' := by
  obtain ⟨f,g⟩ := s.exactness (fun x e => (images k x).2.mpr ((images k x).1.mp e))
  exact ⟨primary fun x e => f x (g _ ((s.composition x).trans e)),
    primary fun x e => g x (f _ ((s.composition' x).trans e))⟩

end Herbert.Descent

namespace Herbert.Height

/- §§7-8. Homogeneous duplication, with signed coordinates. -/
def F (u v : Int) : Int := (u^2 + 25*v^2)^2
def G (u v : Int) : Int := 4*u*v*(u^2 - 25*v^2)
def M (u v : Int) : Nat := max u.natAbs v.natAbs

theorem tangent_identity (u v : Int) :
    (3*u^2 - 25*v^2)^2 - 8*u^2*(u^2 - 25*v^2) = F u v ∧
    4*v*(u^3 - 25*u*v^2) = G u v := by
  unfold F G
  constructor <;> grind

theorem duplication (u v : Int) (x y : Rat) (hv : v ≠ 0) (hy : y ≠ 0)
    (hx : x*v = u) (he : y^2 = x^3 - 25*x) :
    (G u v : Rat) ≠ 0 ∧ ((3*x^2 - 25)/(2*y))^2 - 2*x = (F u v : Rat) / G u v := by
  have hg : (G u v : Rat) = 4*y^2*(v:Rat)^4 := by
    simp [G, ← hx, he]
    grind
  have hf : (F u v : Rat) = (x^2+25)^2*(v:Rat)^4 := by
    simp [F, ← hx]
    grind
  have hgn : (G u v : Rat) ≠ 0 := by
    have hv' : (v:Rat) ≠ 0 := by simpa using hv
    rw [hg]
    grind
  have hid : (((3*x^2 - 25)/(2*y))^2 - 2*x) * (4*y^2) = (x^2+25)^2 := by
    have h2 : (2*y : Rat) ≠ 0 := by grind
    have hi := Rat.mul_inv_cancel _ h2
    rw [Rat.div_def]
    grind
  refine ⟨hgn, ?_⟩
  have eq : (((3*x^2 - 25)/(2*y))^2 - 2*x) * (G u v : Rat) = (F u v : Rat) := by
    rw [hf, hg, ← Rat.mul_assoc, hid]
  conv => rhs; rw [Rat.div_def, ← eq, Rat.mul_assoc, Rat.mul_inv_cancel _ hgn, Rat.mul_one]

private theorem eliminate (u v c : Int) (h : u.gcd v = 1) (hc : c.gcd u = 1) :
    Int.gcd ((u^2 + c*v^2)^2) (4*u*v*(u^2 - c*v^2)) ∣ 16 * c.natAbs^2 := by
  let f := (u^2 + c*v^2)^2
  let d := u^2 - c*v^2
  have h₁ : f.gcd u = 1 := by
    apply Int.gcd_pow_left_of_gcd_eq_one
    rw [Int.gcd_add_left_left_of_dvd _ (show u ∣ u^2 from ⟨u, by grind⟩),
        Int.gcd_mul_right_left_of_gcd_eq_one hc]
    exact Int.gcd_pow_left_of_gcd_eq_one ((Int.gcd_comm v u).trans h)
  have h₂ : f.gcd v = 1 := by
    apply Int.gcd_pow_left_of_gcd_eq_one
    rw [Int.gcd_add_right_left_of_dvd _ (show v ∣ c*v^2 from ⟨c*v, by grind⟩)]
    exact Int.gcd_pow_left_of_gcd_eq_one h
  rw [show 4*u*v*(u^2 - c*v^2) = u*(v*(4*d)) from by unfold d; grind,
      Int.gcd_mul_right_right_of_gcd_eq_one h₁, Int.gcd_mul_right_right_of_gcd_eq_one h₂]
  have hd : f.gcd d ∣ 4 * c.natAbs^2 := by
    have ht : f.gcd d ∣ f.gcd (v^4*(4*c^2)) := by
      apply Int.dvd_gcd
      · exact Int.gcd_dvd_left f d
      · rw [show v^4*(4*c^2) = f - d*(u^2+3*c*v^2) from by unfold d f; grind]
        exact Int.dvd_sub (Int.gcd_dvd_left f d)
          (Int.dvd_mul_of_dvd_left (Int.gcd_dvd_right f d))
    rw [Int.gcd_mul_right_right_of_gcd_eq_one (Int.gcd_pow_right_of_gcd_eq_one h₂)] at ht
    have := Nat.dvd_trans ht (Int.gcd_dvd_natAbs_right f (4*c^2))
    rw [Int.natAbs_mul, Int.natAbs_pow] at this
    exact this
  rw [show 16 * c.natAbs^2 = 4 * (4 * c.natAbs^2) from by omega]
  exact Nat.dvd_trans (Int.gcd_mul_right_dvd_mul_gcd f 4 d)
    (Nat.mul_dvd_mul (Int.gcd_dvd_natAbs_right f 4) hd)

private theorem parity (u v : Int) (h : u.gcd v = 1) : ¬8 ∣ F u v := by
  have hf : ∀ a b : Fin 8, (8 : Int) ∣ F a.val b.val →
      a.val % 2 = 0 ∧ b.val % 2 = 0 := by decide
  let a : Fin 8 := ⟨(u%8).toNat, by omega⟩
  let b : Fin 8 := ⟨(v%8).toNat, by omega⟩
  intro he
  have hp : (8 : Int) ∣ F a.val b.val := by
    apply Int.dvd_of_emod_eq_zero
    rw [show (a.val : Int) = u%8 from by unfold a; simp; omega,
        show (b.val : Int) = v%8 from by unfold b; simp; omega]
    have step (x : Int) : x^2 = x*x := by grind
    have mod : F (u%8) (v%8) % 8 = F u v % 8 := by
      unfold F
      simp only [step]
      rw [Int.mul_emod, Int.add_emod, Int.mul_emod (u%8), Int.mul_emod 25,
          Int.mul_emod (v%8)]
      simp only [Int.emod_emod]
      rw [Int.mul_emod (u*u+25*(v*v)), Int.add_emod (u*u), Int.mul_emod u,
          Int.mul_emod 25 (v*v), Int.mul_emod v]
    exact mod.trans (Int.emod_eq_zero_of_dvd he)
  have hz := hf a b hp
  unfold a b at hz
  simp only at hz
  have ht : 2 ∣ u.gcd v := Int.dvd_gcd (by omega) (by omega)
  omega

theorem cancellation (u v : Int) (h : u.gcd v = 1) :
    Int.gcd (F u v) (G u v) ∣ 2500 := by
  have hbig : Int.gcd (F u v) (G u v) ∣ 10000 := by
    by_cases hu : 5 ∣ u
    · obtain ⟨w, rfl⟩ := hu
      have hw : w.gcd v = 1 := by
        apply Nat.dvd_one.mp
        rw [← h]
        exact Int.gcd_dvd_gcd_of_dvd_left v (Int.dvd_mul_left 5 w)
      apply Nat.dvd_trans (Int.gcd_dvd_gcd_mul_left_right (F (5*w) v) (G (5*w) v) 5)
      rw [show F (5*w) v = 625 * (w^2 + 1*v^2)^2 from by unfold F; grind,
          show 5 * G (5*w) v = 625 * (4*w*v*(w^2 - 1*v^2)) from by unfold G; grind,
          Int.gcd_mul_left]
      exact Nat.mul_dvd_mul_left _ (eliminate w v 1 hw (Int.gcd_one_left w))
    · have h5 : Int.gcd 5 u = 1 := by
        have he := Int.gcd_dvd_natAbs_left 5 u
        have hf : ∀ n : Fin 6, n.val ∣ 5 → n.val = 1 ∨ n.val = 5 := by decide
        have hk := Nat.le_of_dvd (by decide) he
        change Int.gcd 5 u ≤ 5 at hk
        rcases hf ⟨Int.gcd 5 u, by omega⟩ he with he' | he'
        · exact he'
        · change Int.gcd 5 u = 5 at he'
          have hd := Int.gcd_dvd_right 5 u
          rw [he'] at hd
          exact False.elim (hu hd)
      exact eliminate u v 25 h (Int.gcd_pow_left_of_gcd_eq_one (k := 2) h5)
  let d := Int.gcd (F u v) (G u v)
  have hp : ¬8 ∣ d := fun hh => parity u v h (Int.dvd_gcd_iff.mp hh).1
  have hs : d.gcd 16 ∣ 4 := by
    have hf : ∀ n : Fin 17, n.val ∣ 16 → ¬8 ∣ n.val → n.val ∣ 4 := by decide
    have ht := Nat.gcd_dvd_right d 16
    have hk := Nat.le_of_dvd (by decide) ht
    exact hf ⟨d.gcd 16, by omega⟩ ht (fun hh => hp (Nat.dvd_trans hh (Nat.gcd_dvd_left d 16)))
  have ht : d ∣ d.gcd 16 * 625 := Nat.dvd_gcd_mul_iff_dvd_mul.mpr hbig
  exact Nat.dvd_trans ht (Nat.mul_dvd_mul hs (Nat.dvd_refl 625))

theorem height_bounds (u v : Int) :
    (M u v : Int)^4 ≤ F u v ∧ F u v ≤ 676*(M u v : Int)^4 ∧
    (G u v).natAbs ≤ 104*(M u v)^4 := by
  let a := u.natAbs
  let b := v.natAbs
  let m := M u v
  have ha : a ≤ m := Nat.le_max_left _ _
  have hb : b ≤ m := Nat.le_max_right _ _
  have h₁ := Nat.pow_le_pow_left ha 2
  have h₂ := Nat.pow_le_pow_left hb 2
  have hup : a^2 + 25*b^2 ≤ 26*m^2 := by omega
  have hlo : m^2 ≤ a^2 + 25*b^2 := by
    have he : m = a ∨ m = b := by unfold a b m M; omega
    rcases he with h | h <;> rw [h] <;> omega
  have hF : F u v = (↑((a^2 + 25*b^2)^2 : Nat) : Int) := by
    have aux (z : Int) : z^2 = (↑(z.natAbs^2) : Int) := by
      rw [Nat.pow_two, Int.natAbs_mul_self]
      grind
    unfold F
    rw [aux u, aux v]
    unfold a b
    simp
  constructor
  · rw [hF, show (M u v : Int)^4 = ↑((m^2)^2 : Nat) from by unfold m; simp; grind]
    exact Int.ofNat_le.mpr (Nat.pow_le_pow_left hlo 2)
  constructor
  · rw [hF, show 676*(M u v : Int)^4 = ↑((26*m^2)^2 : Nat) from by unfold m; simp; grind]
    exact Int.ofNat_le.mpr (Nat.pow_le_pow_left hup 2)
  · have hg := Int.natAbs_sub_le (u^2) (25*v^2)
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow] at hg
    have hl : (u^2 - 25*v^2).natAbs ≤ 26*m^2 := Nat.le_trans hg hup
    unfold G
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul,
        show (4:Int).natAbs = 4 from rfl,
        show 104*M u v^4 = 4*m*m*(26*m^2) from by unfold m; grind]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 ha) hb) hl

def doubleX (u v : Int) : Int × Int :=
  let d : Int := Int.gcd (F u v) (G u v)
  (F u v / d, G u v / d)

theorem reduced_step (u v : Int) (h : u.gcd v = 1) :
    let z := doubleX u v
    z.1.gcd z.2 = 1 ∧ (M u v)^4 ≤ 2500*M z.1 z.2 ∧ M z.1 z.2 ≤ 676*(M u v)^4 := by
  obtain ⟨hf, hf', hg⟩ := height_bounds u v
  have hm : 0 < M u v := by
    unfold M
    by_cases hu : u = 0
    · rw [hu, Int.gcd_zero_left] at h
      omega
    · have := Int.natAbs_pos.mpr hu
      omega
  have hfpos : 0 < F u v := Int.lt_of_lt_of_le (by
    rw [show (M u v : Int)^4 = ↑((M u v)^4) from by simp]
    exact Int.ofNat_lt.mpr (Nat.pow_pos hm)) hf
  let d := (F u v).gcd (G u v)
  have hd : d ≤ 2500 := Nat.le_of_dvd (by decide) (cancellation u v h)
  have hpos : 0 < d := Int.gcd_pos_of_ne_zero_left _ (by omega)
  dsimp [doubleX]
  refine ⟨Int.gcd_ediv_gcd_ediv_gcd hpos, ?_⟩
  unfold M
  rw [Int.natAbs_ediv_of_dvd (Int.gcd_dvd_left ..),
      Int.natAbs_ediv_of_dvd (Int.gcd_dvd_right ..), Int.natAbs_natCast]
  constructor
  · have hf₁ : M u v ^ 4 ≤ (F u v).natAbs := by
      apply Int.ofNat_le.mp
      rw [Int.natAbs_of_nonneg (Int.le_of_lt hfpos)]
      simpa using hf
    have ht := Nat.mul_le_mul hd (Nat.le_max_left ((F u v).natAbs / d) ((G u v).natAbs / d))
    rw [Nat.mul_div_cancel' (Int.gcd_dvd_natAbs_left (F u v) (G u v))] at ht
    exact Nat.le_trans hf₁ ht
  · have hf₂ : (F u v).natAbs ≤ 676 * M u v ^ 4 := by
      apply Int.ofNat_le.mp
      rw [Int.natAbs_of_nonneg (Int.le_of_lt hfpos)]
      simpa using hf'
    exact Nat.max_le.mpr ⟨Nat.le_trans (Nat.div_le_self ..) hf₂,
      Nat.le_trans (Nat.div_le_self ..) (Nat.le_trans hg (Nat.mul_le_mul_right _ (by decide)))⟩

def stage : Nat → Int → Int → Nat
  | 0, u, v => M u v
  | n+1, u, v =>
      let z := doubleX u v
      stage n z.1 z.2

def M₃ : Nat := 62425319345774489875576913540908007654663493663770881

theorem third_stage :
    stage 3 (-4) 1 = M₃ ∧ stage 3 25 4 = M₃ ∧ stage 3 (-5) 9 = M₃ := by decide +kernel

theorem certificate :
    M₃^9 > 2500^4 * 676 ∧ M₃^12 > 2500^4 * 676 * M₃^3 ∧
    10^52 < M₃ ∧ M₃ < 10^53 := by decide +kernel

theorem window : 4^3 * 676 * 2500^4 < (40:Nat)^12 := by decide

def num (u v : Int) := u * (u^2 - 25*v^2)

/-- Conditions on the numerator and denominator before the finite search. -/
structure Candidate (u v : Int) : Prop where
  primitive : u.gcd v = 1
  denominator : 0 < v
  positive : 0 < num u v
  sqV : ∃ b : Nat, v.natAbs = b^2
  sqN : ∃ a : Nat, (num u v).natAbs = a^2

private theorem square_factor {a b t : Nat} (hab : a.gcd b = 1) (ht : a*b = t^2) :
    ∃ k : Nat, a = k^2 := by
  refine ⟨Nat.gcd a t, ?_⟩
  rw [← Nat.pow_gcd_pow, ← ht, Nat.pow_two, Nat.gcd_mul_left, hab, Nat.mul_one]

theorem square_conditions (u v r s : Int) (h : u.gcd v = 1)
    (hv : 0 < v) (hr : r ≠ 0) (hs : s ≠ 0) (he : r^2 * v^3 = s^2 * num u v) :
    Candidate u v := by
  have hp : 0 < num u v := by
    have hr₂ : 0 < r^2 := by
      rw [show r^2 = r*r from by grind, ← Int.natAbs_mul_self]
      exact Int.ofNat_lt.mpr (Nat.mul_pos (Int.natAbs_pos.mpr hr) (Int.natAbs_pos.mpr hr))
    have hs₂ : 0 < s^2 := by
      rw [show s^2 = s*s from by grind, ← Int.natAbs_mul_self]
      exact Int.ofNat_lt.mpr (Nat.mul_pos (Int.natAbs_pos.mpr hs) (Int.natAbs_pos.mpr hs))
    have ht : 0 < s^2 * num u v := he ▸ Int.mul_pos hr₂ (Int.pow_pos hv)
    exact Int.pos_of_mul_pos_right ht hs₂
  have hprod : (r*v^2)^2 = s^2*(num u v*v) := by grind
  have hsdiv : s ∣ r*v^2 := (Int.pow_dvd_pow_iff (n := 2) (by decide)).mp ⟨_, hprod⟩
  obtain ⟨q,hq⟩ := hsdiv
  rw [hq, Int.mul_pow] at hprod
  have hs₂ : s^2 ≠ 0 := Int.pow_ne_zero hs
  have ht := congrArg Int.natAbs (Int.eq_of_mul_eq_mul_left hs₂ hprod).symm
  rw [Int.natAbs_mul, Int.natAbs_pow] at ht
  have hc : (num u v).gcd v = 1 := by
    unfold num
    rw [Int.gcd_mul_right_left_of_gcd_eq_one h, Int.sub_eq_add_neg,
        Int.gcd_add_right_left_of_dvd _ (show v ∣ -(25*v^2) from ⟨-25*v, by grind⟩)]
    exact Int.gcd_pow_left_of_gcd_eq_one h
  exact ⟨h, hv, hp, square_factor ((Nat.gcd_comm ..).trans hc) ((Nat.mul_comm ..).trans ht),
    square_factor hc ht⟩

private theorem sqrt_test {n : Nat} (h : ∃ a : Nat, n = a^2) : n.sqrt^2 = n := by
  obtain ⟨a, rfl⟩ := h
  have hl := Nat.sqrt_le (a^2)
  have hr := Nat.lt_succ_sqrt (a^2)
  have he : (a^2).sqrt = a := by
    rcases Nat.lt_trichotomy (a^2).sqrt a with h' | h' | h'
    · have := Nat.mul_self_le_mul_self (show (a^2).sqrt.succ ≤ a from h')
      rw [← Nat.pow_two a] at this
      omega
    · exact h'
    · have := Nat.mul_self_lt_mul_self h'
      rw [← Nat.pow_two a] at this
      omega
  rw [he]

def survivors (u v : Int) : Prop :=
  (u = -4 ∧ v = 1) ∨ (u = 25 ∧ v = 4) ∨ (u = -5 ∧ v = 9)

instance (u v : Int) : Decidable (survivors u v) := by unfold survivors; infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem finite_search :
    ∀ i : Fin 79, ∀ j : Fin 7,
      let u : Int := i.val - 39
      let v : Int := ↑(j.val^2)
      0 < v → u.gcd v = 1 → 0 < num u v →
      (num u v).natAbs.sqrt^2 = (num u v).natAbs → survivors u v := by decide +kernel

theorem exhaustive {u v : Int} (hc : Candidate u v) (hm : M u v ≤ 39) : survivors u v := by
  obtain ⟨h, hv, hn, ⟨b,hb⟩, hs⟩ := hc
  unfold M at hm
  have hb' : b < 7 := by
    by_cases h' : b < 7
    · exact h'
    have := Nat.pow_le_pow_left (show 7 ≤ b from by omega) 2
    omega
  let i : Fin 79 := ⟨(u+39).toNat, by omega⟩
  have ht := finite_search i ⟨b, hb'⟩
  dsimp only at ht
  rw [show (i.val:Int) - 39 = u from by unfold i; simp; omega,
    ← hb, Int.natAbs_of_nonneg (Int.le_of_lt hv)] at ht
  exact ht hv h hn (sqrt_test hs)

theorem search_iff {u v : Int} : Candidate u v ∧ M u v ≤ 39 ↔ survivors u v := by
  refine ⟨fun h => exhaustive h.1 h.2, ?_⟩
  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact ⟨square_conditions _ _ 6 1 (by decide) (by decide) (by decide) (by decide)
      (by decide), by decide⟩
  · exact ⟨square_conditions _ _ 75 8 (by decide) (by decide) (by decide) (by decide)
      (by decide), by decide⟩
  · exact ⟨square_conditions _ _ 100 27 (by decide) (by decide) (by decide) (by decide)
      (by decide), by decide⟩

theorem all_steps (u v : Int) (h : u.gcd v = 1) (n : Nat) :
    stage n u v ^ 4 ≤ 2500 * stage (n+1) u v ∧
    stage (n+1) u v ≤ 676 * stage n u v ^ 4 := by
  induction n generalizing u v with
  | zero => exact (reduced_step u v h).2
  | succ n ih => exact ih _ _ (reduced_step u v h).1

/-- Finite telescoping in exponentiated form, before passage to a limit. -/
theorem telescope (u v : Int) (h : u.gcd v = 1) (n k : Nat) :
    (stage n u v ^ 3)^(4^k) ≤ 2500^(4^k) * stage (n+k) u v ^ 3 ∧
    stage (n+k) u v ^ 3 ≤ (676 * stage n u v ^ 3)^(4^k) := by
  induction k generalizing n with
  | zero =>
    simp only [Nat.pow_zero, Nat.pow_one, Nat.add_zero]
    exact ⟨Nat.le_mul_of_pos_left _ (by decide), Nat.le_mul_of_pos_left _ (by decide)⟩
  | succ k ih =>
    obtain ⟨hl,hu⟩ := all_steps u v h n
    obtain ⟨il,iu⟩ := ih (n+1)
    rw [show n + k.succ = n+1+k from by omega, Nat.pow_succ 4 k, Nat.mul_comm (4^k) 4]
    constructor
    · calc
        _ = ((stage n u v ^ 4)^3)^(4^k) := by rw [Nat.pow_mul]; congr 1; grind
        _ ≤ ((2500 * stage (n+1) u v)^3)^(4^k) :=
          Nat.pow_le_pow_left (Nat.pow_le_pow_left hl 3) _
        _ = (2500^3)^(4^k) * (stage (n+1) u v ^ 3)^(4^k) := by
          rw [Nat.mul_pow, Nat.mul_pow]
        _ ≤ (2500^3)^(4^k) * (2500^(4^k) * stage (n+1+k) u v ^ 3) := Nat.mul_le_mul_left _ il
        _ = _ := by rw [← Nat.mul_assoc, ← Nat.mul_pow, Nat.pow_mul]
    · apply Nat.le_trans iu
      rw [Nat.pow_mul]
      apply Nat.pow_le_pow_left
      calc
        _ ≤ 676 * (676 * stage n u v ^ 4)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu 3)
        _ = _ := by grind

/--
The predicate below means a/b ≤ exp(3 · 4^n · H(Q)) for x(Q)=u/v.
The two limit rules are the real-analysis inputs for passing to the
limit of M_(n+k)^(3/4^k). Only rational comparisons occur here.
-/
structure HeightLimit where
  below : Int → Int → Nat → Nat → Nat → Prop
  lower : ∀ u v n a b, u.gcd v = 1 → 0 < b →
    (∀ k, a^(4^k) ≤ b^(4^k)*stage (n+k) u v^3) → below u v n a b
  upper : ∀ u v n a b c, u.gcd v = 1 → 0 < b → below u v n a b →
    (∀ k, stage (n+k) u v ^ 3 ≤ c^(4^k)) → a ≤ c*b

theorem height_interval (L : HeightLimit) (u v : Int) (h : u.gcd v = 1) (n : Nat) :
    L.below u v n (stage n u v ^ 3) 2500 ∧
    ∀ a b, 0 < b → L.below u v n a b → a ≤ (676 * stage n u v ^ 3)*b := by
  constructor
  · exact L.lower _ _ _ _ _ h (by decide) (fun k => (telescope u v h n k).1)
  · exact fun _ _ hb ht => L.upper _ _ _ _ _ _ h hb ht (fun k => (telescope u v h n k).2)

/--
Interpret `divides m Q T` as P = mQ + T with T torsion.
The affine-coordinate input uses that P has infinite order. The power
rule is exponential monotonicity applied to H(P)=m²H(Q) and H(Q)≥0.
-/
structure CanonicalParent (E : Type) (divides : Int → E → E → Prop) (L : HeightLimit) where
  x : E → Int × Int
  affine : ∀ m Q T, divides m Q T →
    let (u,v) := x Q
    u.gcd v = 1 ∧ 0 < v ∧ ∃ r s : Int, r ≠ 0 ∧ s ≠ 0 ∧ r^2 * v^3 = s^2 * num u v
  quadratic_mod_torsion : ∀ m Q T, divides m Q T → 2 ≤ m.natAbs →
    ∀ n a b, 0 < b → L.below (x Q).1 (x Q).2 n a b → L.below (-4) 1 n (a^4) (b^4)

theorem comparison (L : HeightLimit) (u v : Int) (h : u.gcd v = 1)
    (hq : ∀ n a b, 0 < b → L.below u v n a b → L.below (-4) 1 n (a^4) (b^4))
    (n : Nat) : stage n u v ^ 12 ≤ 2500^4 * 676 * stage n (-4) 1 ^ 3 := by
  have hl := hq n _ _ (by decide) (height_interval L u v h n).1
  have hu := (height_interval L (-4) 1 (by decide) n).2 _ _ (by decide) hl
  rw [Nat.mul_assoc, Nat.mul_comm (2500^4), show 12 = 3*4 from rfl, Nat.pow_mul]
  exact hu

theorem bounded (u v : Int) (h : stage 0 u v ^ 12 ≤ 2500^4 * 676 * stage 0 (-4) 1 ^ 3) :
    M u v ≤ 39 := by
  change M u v ^ 12 ≤ 4^3 * 676 * 2500^4 at h
  have ht := Nat.lt_of_le_of_lt h window
  by_cases hm : M u v ≤ 39
  · exact hm
  have := Nat.pow_le_pow_left (show 40 ≤ M u v by omega) 12
  omega

theorem exclusion (u v : Int) (hc : Candidate u v)
    (h : ∀ n, stage n u v ^ 12 ≤ 2500^4 * 676 * stage n (-4) 1 ^ 3) : False := by
  have he := exhaustive hc (bounded u v (h 0))
  have h₃ : stage 3 u v = M₃ := by
    rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact third_stage.1
    · exact third_stage.2.1
    · exact third_stage.2.2
  have ht := h 3
  rw [h₃, third_stage.1] at ht
  exact Nat.not_lt_of_ge ht certificate.2.1

theorem indivisible {E : Type} {divides : Int → E → E → Prop} {L : HeightLimit}
    (A : CanonicalParent E divides L) (m : Int) (Q T : E)
    (hm : 2 ≤ m.natAbs) : ¬ divides m Q T := by
  intro h
  obtain ⟨hp, hv, r, s, hr, hs, he⟩ := A.affine m Q T h
  exact exclusion _ _ (square_conditions _ _ r s hp hv hr hs he)
    (comparison L _ _ hp (A.quadratic_mod_torsion m Q T h hm))

/-- Representatives 0,…,p−1 of both affine coordinates, plus infinity. -/
def count (p : Nat) : Nat :=
  1 + ((List.range p).map fun x =>
    ((List.range p).filter fun y => (y^2 + 25*x) % p == x^3 % p).length).sum

theorem good_counts : count 3 = 4 ∧ count 7 = 8 ∧ Nat.gcd (count 3) (count 7) = 4 := by decide

theorem three_roots (x : Rat) : x^3 - 25*x = 0 ↔ x = 0 ∨ x = 5 ∨ x = -5 := by
  rw [show x^3 - 25*x = x * ((x - 5) * (x + 5)) from by grind,
      Rat.mul_eq_zero, Rat.mul_eq_zero]
  grind

theorem benchmark_not_root : ((-4:Rat)^3 - 25*(-4)) = 6^2 ∧ (6:Rat) ≠ 0 := by grind

/-- Prime-to-p injectivity implies that only a p-power can be lost at p.
The final premise interprets the three roots together with infinity. -/
structure TorsionParent (t : Nat) : Prop where
  good3 : ∃ a : Nat, t ∣ (3^a * count 3)
  good7 : ∃ b : Nat, t ∣ (7^b * count 7)
  full_two : (∀ x : Rat, x^3 - 25*x = 0 ↔ x = 0 ∨ x = 5 ∨ x = -5) → 4 ≤ t

theorem torsion_divides {t : Nat} (A : TorsionParent t) : t ∣ Nat.gcd (count 3) (count 7) := by
  obtain ⟨a,ha⟩ := A.good3
  obtain ⟨b,hb⟩ := A.good7
  have hc : Nat.gcd (3^a) (7^b * 2) = 1 := by
    apply Nat.gcd_pow_left_of_gcd_eq_one
    rw [Nat.gcd_mul_right_right_of_gcd_eq_one
      (Nat.gcd_pow_right_of_gcd_eq_one (show Nat.gcd 3 7 = 1 by decide))]
    decide
  rw [good_counts.1, Nat.mul_comm] at ha
  rw [good_counts.2.1, show 7^b * 8 = 4*(7^b*2) from by grind] at hb
  have ht := Nat.dvd_gcd ha hb
  rw [Nat.gcd_mul_left, hc, Nat.mul_one] at ht
  rw [good_counts.2.2]
  exact ht

theorem torsion_order {t : Nat} (A : TorsionParent t) : t = 4 := by
  have ht := torsion_divides A
  rw [good_counts.2.2] at ht
  exact Nat.le_antisymm (Nat.le_of_dvd (by decide) ht) (A.full_two three_roots)

/- Minimality and Tate's algorithm. -/
def delta : Nat := 16*4*25^3
def b8 : Int := 4*3*(-24) - (-22)^2

theorem discriminant :
    delta = 10^6 ∧ delta = 2^6*5^6 ∧ 2^6 ∣ delta ∧ ¬2^7 ∣ delta ∧
    5^6 ∣ delta ∧ ¬5^7 ∣ delta ∧ 6 < (12:Nat) := by decide

theorem small_discriminant (n : Nat) (hn : 2 ≤ n) : ¬ n^12 ∣ delta := by
  intro hd
  have hl := Nat.le_of_dvd (show 0 < delta by decide) hd
  have hu : n < 4 := by
    by_cases h : n < 4
    · exact h
    have := Nat.pow_le_pow_left (show 4 ≤ n by omega) 12
    have : delta < 4^12 := by decide
    omega
  rcases (show n = 2 ∨ n = 3 by omega) with rfl | rfl <;> revert hd <;> decide

theorem translate_two (x : Int) :
    (x+1)^3 - 25*(x+1) = x^3 + 3*x^2 - 22*x - 24 := by grind

def TestTwo : Prop :=
  (∀ x : Int, (x+1)^3 - 25*(x+1) = x^3 + 3*x^2 - 22*x - 24) ∧
  (2:Int) ∣ -22 ∧ (4:Int) ∣ -24 ∧ b8 = -772 ∧ 4 ∣ b8 ∧ ¬8 ∣ b8

def TestFive : Prop :=
  (-25 : Int) / 25 = -1 ∧ ∀ t : Fin 5,
    (t.val^3 % 5 = t.val ↔ t.val = 0 ∨ t.val = 1 ∨ t.val = 4) ∧
    (t.val^3 % 5 = t.val → (3*t.val^2) % 5 ≠ 1)

theorem local_tests : TestTwo ∧ TestFive := ⟨⟨translate_two, by decide⟩, by unfold TestFive; decide⟩

inductive Kodaira where
  | III | I0star

structure TateParent where
  minimal : Prop
  type2 : Kodaira
  type5 : Kodaira
  c2 : Nat
  c5 : Nat
  f2 : Nat
  f5 : Nat
  N : Nat
  prodC : Nat
  minimality : (∀ n : Nat, 2 ≤ n → ¬ n^12 ∣ delta) → minimal
  tate2 : minimal → TestTwo → type2 = .III ∧ c2 = 2 ∧ f2 = 5
  tate5 : minimal → TestFive → type5 = .I0star ∧ c5 = 4 ∧ f5 = 2
  good_elsewhere : delta = 2^6*5^6 → N = 2^f2 * 5^f5 ∧ prodC = c2*c5

theorem local_factors (A : TateParent) :
    A.minimal ∧ A.type2 = .III ∧ A.type5 = .I0star ∧ A.N = 800 ∧ A.prodC = 8 := by
  have hm := A.minimality small_discriminant
  obtain ⟨h2,hc2,hf2⟩ := A.tate2 hm local_tests.1
  obtain ⟨h5,hc5,hf5⟩ := A.tate5 hm local_tests.2
  obtain ⟨hn,hc⟩ := A.good_elsewhere discriminant.2.1
  rw [hf2,hf5] at hn
  rw [hc2,hc5] at hc
  exact ⟨hm,h2,h5,hn,hc⟩

section Period
open Lean.Grind
variable {R : Type} [Field R] [IsCharP R 0]

/-- x=5/t², y=5√5√(1−t⁴)/t³, dx/dt=−10/t³.
    The second equality clears denominators in 2(−dx/dt)/y = 4/(√5√(1−t⁴)). -/
theorem period_substitution (x y t s w dx : R) (ht : t ≠ 0)
    (hs : s^2 = 5) (hw : w^2 = 1-t^4)
    (hx : x*t^2 = 5) (hy : y*t^3 = 5*s*w) (hd : dx*t^3 = -10) :
    y^2 = x^3 - 25*x ∧ 2*(-dx)*(s*w) = 4*y := by
  have hi := Field.mul_inv_cancel ht
  have h₁ : y^2*t^6 = 125*(1-t^4) := by
    rw [show y^2*t^6 = (y*t^3)^2 by grind, hy]
    grind
  have h₂ : (x^3 - 25*x)*t^6 = 125*(1-t^4) := by
    rw [show (x^3 - 25*x)*t^6 = (x*t^2)^3 - 25*(x*t^2)*t^4 by grind, hx]
    grind
  have h₃ : (2*(-dx)*(s*w))*t^3 = 4*y*t^3 := by grind
  constructor <;> grind

/-- Analytic inputs for the real period. J is the identity-component
    integral on [5,∞), I the integral of (1−t⁴)^(-1/2) on [0,1].
    The change of variables includes differentiability, positive branches,
    endpoint limits and validity for improper integrals. -/
structure PeriodParent (Ω J I s : R) : Prop where
  components : Ω = 2 * J
  root : s^2 = 5
  substitution :
    (∀ x y t w dx : R, t ≠ 0 → w^2 = 1-t^4 →
      x*t^2 = 5 → y*t^3 = 5*s*w → dx*t^3 = -10 →
      y^2 = x^3 - 25*x ∧ 2*(-dx)*(s*w) = 4*y) → J = (2/s)*I

theorem period {Ω J I s : R} (A : PeriodParent Ω J I s) : Ω = (4/s)*I := by
  have hj := A.substitution (fun x y t w dx ht =>
    period_substitution x y t s w dx ht A.root)
  rw [A.components, hj, Field.div_eq_mul_inv, Field.div_eq_mul_inv]
  grind

theorem factor_normalization (Ω H : R) :
    Ω*H*8 / 4^2 = Ω*H/2 := by grind

end Period
end Herbert.Height

namespace Herbert.Analytic

-- §6 and §12. Ordered-field statements can be instantiated without
-- equating real transcendental quantities to rationals.
open Lean.Grind Std
variable {R : Type} [Field R] [LT R] [LE R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [IsCharP R 0]

def log3 (z : R) := 2*(z + z^3/3 + z^5/5)
def log5 (z : R) := log3 z + 2*(z^7/7 + z^9/9)
def exp4 (x : R) := 1+x+x^2/2+x^3/6+x^4/24
def exp6 (x : R) := exp4 x+x^5/120+x^6/720
def first (l : R) := l-77/100+(1-(23/100)^2)/4-(1-(23/100)^3)/18

theorem atanh3 : (29/20 : Rat) < log3 (77/123) := by decide +kernel
theorem taylor :
    (50/7 : Rat) < exp6 (99/50) ∧
    (19/100 : Rat) < 1-1/(1+22/100+(22/100)^2/2) ∧
    (17/20 : Rat) < first (29/20) ∧
    (50/11 : Rat) < exp4 (8/5) ∧ (8/3 : Rat) < exp4 1 ∧
    (9/4 : Rat) < log5 (9/11) ∧ (36/5 : Rat) < exp6 2 ∧
    (2500 : Rat) < (36/5)^4 := by decide +kernel

theorem constants :
    4*(7/50)/(9*(22/100)*(19/100)) = (2800/1881 : Rat) ∧
    (2800/1881 : Rat) < 3/2 ∧
    2*(17/20)-3/2 = (1/5 : Rat) ∧ (0 : Rat) < 1/5 ∧
    2*(8/5+3/8)+3/2 = (109/20 : Rat) := by decide +kernel

-- Only the first eight local coefficients enter the finite truncation.
def initial (a₃ a₇ : Int) := [1,0,a₃,0,0,0*a₃,a₇,0]
theorem vanishing {n₃ n₇ : Nat} (e₃ : n₃ = 4) (e₇ : n₇ = 8) :
    initial (4-n₃) (8-n₇) = [1,0,0,0,0,0,0,0] := by rw [e₃,e₇]; decide

theorem rationalBrackets :
    ((22/100 : Rat)^2 < (314/100)^2/200) ∧
    ((22/7 : Rat)^2/200 < (23/100)^2) ∧
    (1+77/123 : Rat)/(1-77/123) = 100/23 ∧
    (1+9/11 : Rat)/(1-9/11) = 10 ∧
    (52*(9/4 : Rat)-8/3)/64 > 7/4 ∧
    5*(16/9 : Rat)^2 < 16 := by decide +kernel

omit [IsCharP R 0] in
private theorem squareStrict {x y : R} (hx : 0 < x) (h : x < y) : x^2 < y^2 := by
  have a := OrderedRing.mul_lt_mul_of_pos_right h hx
  have b := OrderedRing.mul_lt_mul_of_pos_left h (by grind : 0 < y)
  grind

theorem kBounds {k pi : R} (pos : 0 < k) (e : k^2 = pi^2/200)
    (p : 314/100 < pi) (q : pi < 22/7) : 22/100 < k ∧ k < 23/100 := by
  have a := squareStrict (by grind) p
  have b := squareStrict (by grind) q
  have weak {x y : R} (hx : 0 < x) (h : x ≤ y) : x^2 ≤ y^2 := by
    have c := OrderedRing.mul_le_mul_of_nonneg_right h (le_of_lt hx)
    have d := OrderedRing.mul_le_mul_of_nonneg_left h (by grind : 0 ≤ y)
    grind
  constructor
  · by_cases h : 22/100 < k
    · exact h
    · have := weak pos (by grind : k ≤ 22/100)
      grind
  · by_cases h : k < 23/100
    · exact h
    · have := weak (by grind) (by grind : 23/100 ≤ k)
      grind

-- The signed tail T starts at n=9, w=e^(9k), z=1-e^(-k).
-- Splitting the Mellin integral and estimating the absolute tail are inputs.
structure Mellin (L L' : R) (rank : Nat) where
  k : R
  w : R
  z : R
  ell : R
  E : R
  T : R
  pi : R
  log50_11 : R
  expNegOne : R
  archimedes : 314/100 < pi ∧ pi < 22/7
  conductor800 : 0 < k ∧ k^2 = pi^2/200
  modularitySignMinus : L = 0
  order : L = 0 → L' ≠ 0 → rank = 1
  -- Weight two with additive factors at 2 and 5, split at n=9.
  split : initial (4-Height.count 3) (8-Height.count 7) = [1,0,0,0,0,0,0,0] →
    L' = 2*E + T
  hasseGeometric : -(4/(9*k*z*w)) ≤ T ∧ T ≤ 4/(9*k*z*w)
  exponential : exp6 (99/50) < w ∧ 1-1/(1+22/100+(22/100)^2/2) < z
  atanh : log3 (77/123) < ell
  integral : first ell < E
  logUpper : (50/11 : R) < exp4 (8/5) → log50_11 < 8/5
  inverseTaylor : exp4 1 * expNegOne ≤ 1
  upperIntegral : E ≤ log50_11 + expNegOne

variable {L L' : R} {rank : Nat}

theorem E1 (m : Mellin L L' rank) : 17/20 < m.E ∧ m.E < 8/5+3/8 := by
  constructor
  · have h := m.atanh
    have e := m.integral
    unfold log3 at h
    unfold first at e
    grind
  · have e := m.upperIntegral
    have f := m.inverseTaylor
    have g := m.logUpper (by unfold exp4; grind)
    unfold exp4 at f
    grind

theorem tail (m : Mellin L L' rank) : -(2800/1881) < m.T ∧ m.T < 2800/1881 := by
  obtain ⟨h,g⟩ := m.exponential
  unfold exp6 exp4 at h
  have kw := (kBounds m.conductor800.1 m.conductor800.2 m.archimedes.1 m.archimedes.2).1
  have w : 50/7 < m.w := by grind
  have z : 19/100 < m.z := by grind
  have a := OrderedRing.mul_lt_mul_of_pos_right kw (by grind : 0 < m.z)
  have b := OrderedRing.mul_lt_mul_of_pos_right
    (show 9*(22/100)*(19/100) < 9*m.k*m.z by grind) (by grind : 0 < m.w)
  have d : 9*(22/100)*(19/100)*(50/7) < 9*m.k*m.z*m.w := by grind
  have f : 4/(9*m.k*m.z*m.w) < 2800/1881 := by
    rw [Field.div_eq_mul_inv, Field.IsOrdered.mul_inv_lt_iff_lt_mul _ _ (by grind)]
    grind
  obtain ⟨lo,hi⟩ := m.hasseGeometric
  grind

theorem derivative (m : Mellin L L' rank) :
    1/5 < L' ∧ L' < 109/20 ∧ rank = 1 := by
  obtain ⟨lo,hi⟩ := E1 m
  obtain ⟨a,b⟩ := tail m
  have e := m.split (vanishing Height.good_counts.1 Height.good_counts.2.1)
  exact ⟨by grind,by grind,m.order m.modularitySignMinus (by grind)⟩

end Herbert.Analytic

namespace Herbert.Spectral
open Lean.Grind

/- §9. The exponent comparison is valid over an arbitrary ordered field. -/
section Threshold
variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F]

theorem schatten_threshold (m s : F) (hm : 0 < m) :
    1 < m * (s - 1/2) ↔ 1/2 + 1/m < s := by
  have hinv : m * (1/m) = 1 := by
    rw [Field.div_eq_mul_inv, Semiring.one_mul, Field.mul_inv_cancel (by grind)]
  constructor
  · intro h
    by_cases hh : 1/2 + 1/m < s
    · exact hh
    · have h1 : s - 1/2 ≤ 1/m := by grind
      have := OrderedRing.mul_le_mul_of_nonneg_left h1 (Std.le_of_lt hm)
      grind
  · intro h
    have h1 : 1/m < s - 1/2 := by grind
    have := OrderedRing.mul_lt_mul_of_pos_left h1 hm
    rw [hinv] at this
    exact this

theorem central_exponents (m : Nat) (hm : 3 ≤ m) :
    (1 : Rat) * (1-1/2) ≤ 1 ∧ (2 : Rat) * (1-1/2) = 1 ∧
    1 < (m : Rat) * (1-1/2) := by
  refine ⟨by grind, by grind, ?_⟩
  have h : (3 : Rat) ≤ m := Rat.natCast_le_natCast.mpr hm
  grind

/-- Analytic parents on the good-prime block operator. Summability
    refers to the good-prime series at a given real exponent. -/
structure PrimeBlocks (F : Type) [Field F] [LE F] [LT F] (V Z : Type) [OfNat V 0] [OfNat Z 0] where
  schatten : F → F → Prop
  summable : F → Prop
  weilSingularValues : ∀ m s, 0 < m → (schatten m s ↔ summable (m*(s - 1/2)))
  reciprocalPrimeTest : ∀ u, summable u ↔ 1 < u
  T : F → V → V
  norm : V → F
  definite : ∀ v, v ≠ 0 → 0 < norm v
  weilContraction : ∀ s, 1/2 < s → ∃ c : F, c < 1 ∧ ∀ v, norm (T s v) ≤ c * norm v
  detThree : F → Z
  exp : Z → Z
  expNonzero : ∀ z, exp z ≠ 0
  convergentThirdTail : ∀ s, 5/6 < s → ∃ z, detThree s = exp z

variable {V Z : Type} [OfNat V 0] [OfNat Z 0]
theorem schatten_iff (H : PrimeBlocks F V Z) (m s : F) (hm : 0 < m) :
    H.schatten m s ↔ 1/2 + 1/m < s :=
  (H.weilSingularValues m s hm).trans ((H.reciprocalPrimeTest _).trans (schatten_threshold m s hm))

theorem no_fixed_vector (H : PrimeBlocks F V Z) (s : F) (hs : 1/2 < s)
    (v : V) (hv : H.T s v = v) : v = 0 := by
  by_cases h : v = 0
  · exact h
  obtain ⟨c, hc, hnorm⟩ := H.weilContraction s hs
  have hb := hnorm v
  rw [hv] at hb
  have hl := OrderedRing.mul_lt_mul_of_pos_right hc (H.definite v h)
  rw [Semiring.one_mul] at hl
  exact False.elim (Std.not_le_of_gt hl hb)

omit [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem det_three_nonzero (H : PrimeBlocks F V Z) (s : F) (hs : 5/6 < s) :
    H.detThree s ≠ 0 := by
  obtain ⟨z, hz⟩ := H.convergentThirdTail s hs
  rw [hz]
  exact H.expNonzero z

end Threshold

/- §10. Formal local algebra over any commutative ring. No evaluation
   or convergence of an infinite series is used. -/
section Modes
variable {R : Type} [CommRing R]

theorem even_factor (a p z : R) :
    (1-a*z+p*z^2)*(1+a*z+p*z^2) = 1-(a^2-2*p)*z^2+p^2*z^4 := by grind

theorem odd_numerator (a p z : R) :
    z*((a+2*p*z)*(1-a*z+p*z^2)-(-a+2*p*z)*(1+a*z+p*z^2)) =
    2*a*z*(1-p*z^2) := by grind

def tr (a p : R) : Nat → R
  | 0 => 2
  | 1 => a
  | n+2 => a * tr a p (n+1) - p * tr a p n

theorem tr_step (a p : R) (k : Nat) : tr a p (k+2) = a*tr a p (k+1) - p*tr a p k := by rw [tr]

theorem pairInd {P : Nat → Prop} (k : Nat) (zero : P 0) (one : P 1)
    (more : ∀ n, P n → P (n+1) → P (n+2)) : P k := by
  suffices P k ∧ P (k+1) from this.1
  induction k with
  | zero => exact ⟨zero, one⟩
  | succ n ih => exact ⟨ih.2, more n ih.1 ih.2⟩

theorem trace_roots (x y : R) (k : Nat) :
    tr (x+y) (x*y) k = x^k + y^k := by
  induction k using pairInd with
  | zero => rw [tr, Semiring.pow_zero, Semiring.pow_zero]; grind
  | one => rw [tr, Semiring.pow_one, Semiring.pow_one]
  | more n ih jh =>
    rw [tr, ih, jh, Semiring.pow_succ x (n+1), Semiring.pow_succ y (n+1),
        Semiring.pow_succ x n, Semiring.pow_succ y n]
    grind

theorem trace_parity (a p : R) (k : Nat) :
    tr (-a) p (2*k) = tr a p (2*k) ∧ tr (-a) p (2*k+1) = -tr a p (2*k+1) := by
  induction k with
  | zero => constructor <;> rfl
  | succ k ih =>
    rw [Nat.mul_succ]
    have h : tr (-a) p (2*k+2) = tr a p (2*k+2) := by
      rw [tr_step (-a) p (2*k), tr_step a p (2*k), ih.1, ih.2]
      grind
    refine ⟨h, ?_⟩
    change tr (-a) p (2*k+1+2) = -tr a p (2*k+1+2)
    rw [tr_step (-a) p (2*k+1), tr_step a p (2*k+1), h, ih.2]
    grind

theorem stride_two (a p : R) (k : Nat) :
    tr a p (k+4) = (a^2-2*p)*tr a p (k+2) - p^2 * tr a p k := by
  have rec2 : tr a p (k+2) = a*tr a p (k+1) - p*tr a p k := by rw [tr]
  have rec3 : tr a p (k+3) = a*tr a p (k+2) - p*tr a p (k+1) := by rw [tr]
  have rec4 : tr a p (k+4) = a*tr a p (k+3) - p*tr a p (k+2) := by rw [tr]
  rw [rec4, rec3, rec2]
  grind

theorem even_modes (a p : R) (k : Nat) :
    tr a p (2*k) = tr (a^2-2*p) (p^2) k := by
  induction k using pairInd with
  | zero => rfl
  | one =>
    change tr a p 2 = a^2-2*p
    rw [tr, tr, tr]
    grind
  | more k ih jh =>
    rw [Nat.mul_add, stride_two, tr_step (a^2-2*p) (p^2) k]
    rw [Nat.mul_succ] at jh
    rw [ih, jh]

def odd (a p : R) (n : Nat) := tr a p n - tr (-a) p n

theorem odd_coefficients (a p : R) (k : Nat) :
    odd a p (2*k) = 0 ∧ odd a p (2*k+1) = 2 * tr a p (2*k+1) := by
  unfold odd
  rw [(trace_parity a p k).1, (trace_parity a p k).2]
  grind

/-- The coefficient equations after multiplication by
    1 + (2p-a²)z² + p²z⁴, with numerator 2az - 2apz³. -/
structure OddQuotient (a p : R) (f : Nat → R) : Prop where
  c0 : f 0 = 0
  c1 : f 1 = 2*a
  c2 : f 2 + (2*p-a^2)*f 0 = 0
  c3 : f 3 + (2*p-a^2)*f 1 = -(2*a*p)
  higher : ∀ k, f (k+4) + (2*p-a^2)*f (k+2) + p^2*f k = 0

theorem odd_quotient (a p : R) : OddQuotient a p (odd a p) := by
  constructor
  · exact (odd_coefficients a p 0).1
  · exact (odd_coefficients a p 0).2
  · have h0 : odd a p 0 = 0 := (odd_coefficients a p 0).1
    have h2 : odd a p 2 = 0 := (odd_coefficients a p 1).1
    rw [h0, h2]
    grind
  · have h1 : odd a p 1 = 2*a := (odd_coefficients a p 0).2
    have h3 : odd a p 3 = 2*tr a p 3 := (odd_coefficients a p 1).2
    rw [h1, h3, tr_step a p 1, tr_step a p 0, tr, tr]
    grind
  · intro k
    unfold odd
    rw [stride_two a p k, stride_two (-a) p k]
    grind

theorem odd_unique (a p : R) (f : Nat → R) (h : OddQuotient a p f) :
    f = odd a p := by
  have ho := odd_quotient a p
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => exact h.c0.trans ho.c0.symm
    | 1 => exact h.c1.trans ho.c1.symm
    | 2 =>
      have x := h.c2
      have y := ho.c2
      rw [h.c0] at x
      rw [ho.c0] at y
      grind
    | 3 =>
      have x := h.c3
      have y := ho.c3
      rw [h.c1] at x
      rw [ho.c1] at y
      grind
    | k+4 =>
      have x := h.higher k
      have y := ho.higher k
      rw [ih k (by omega), ih (k+2) (by omega)] at x
      grind

end Modes

/- Passage from the absolute Euler logarithms to the squared quotient.
   The input E is any exponential homomorphism. -/
section Exponentiation
variable {F : Type} [Field F]
theorem exponentiate_odd (E : F → F) (hm : ∀ x y, E (x+y) = E x * E y)
    (hn : ∀ x, E x ≠ 0) (L B A M D : F)
    (h : 2*L = 2*B + 2*A + M + 2*D) :
    E (2*A) = E L ^ 2 / (E B ^ 2 * E M * E (2*D)) := by
  have dbl (x : F) : E (2*x) = E x ^ 2 := by
    rw [show 2*x = x+x by grind, hm]; grind
  have h' := congrArg E h
  rw [dbl L, hm, hm, hm, dbl B] at h'
  let d := E B ^ 2 * E M * E (2*D)
  have nd : d ≠ 0 := by
    intro hz
    rcases Field.of_mul_eq_zero hz with h1|h1
    · rcases Field.of_mul_eq_zero h1 with h2|h2
      · exact hn _ (Field.of_pow_eq_zero _ _ h2)
      · exact hn _ h2
    · exact hn _ h1
  change E (2*A) = E L ^ 2 / d
  rw [Field.div_eq_mul_inv, show E L ^ 2 = E (2*A) * d by unfold d; grind,
    Semiring.mul_assoc, Field.mul_inv_cancel nd, Semiring.mul_one]
end Exponentiation

/- §11. Formal leading terms of nonzero meromorphic germs. The field
   can be a field of complex coefficients. Negative orders are retained. -/
section Germs
variable {F : Type} [Field F]

structure Leading (F : Type) [Field F] where
  order : Int
  coeff : F
  nonzero : coeff ≠ 0

def product (a b : Leading F) : Leading F :=
  ⟨a.order+b.order, a.coeff*b.coeff, fun h =>
    (Field.of_mul_eq_zero h).elim a.nonzero b.nonzero⟩

def quotient (a b : Leading F) : Leading F :=
  ⟨a.order-b.order, a.coeff/b.coeff, by
    rw [Field.div_eq_mul_inv]
    exact fun h => (Field.of_mul_eq_zero h).elim a.nonzero
      (fun he => b.nonzero (Field.inv_eq_zero_iff.mp he))⟩

def sq (a : Leading F) := product a a

/-- All germs are centered at s=1. The arguments of zeta and S are
    2s-1 and 2s respectively. oddExp denotes exp(2D). The identities
    transferring the Euler products and their continuations to leading
    terms are inputs, including the usual product and quotient rules. -/
structure AnalyticContinuation (F : Type) [Field F] where
  rank : Nat
  b : F
  L : Leading F
  bad : Leading F
  symSq : Leading F
  zeta : Leading F
  moment : Leading F
  oddExp : Leading F
  first : Leading F
  modularity : L.order = rank
  badEulerUnits : bad.order = 0
  symmetricSquareNonvanishing : symSq.order = 0
  zetaSimplePole : zeta.order = -1
  zetaResidue : zeta.coeff = b/2
  oddNormalConvergence : oddExp.order = 0
  secondMomentEuler : moment = quotient symSq zeta
  continuedProjection : first = quotient (sq L) (product (product (sq bad) moment) oddExp)

theorem second_moment (H : AnalyticContinuation F) :
    H.moment.order = 1 ∧ H.moment.coeff = 2*H.symSq.coeff / H.b := by
  rw [H.secondMomentEuler]
  change H.symSq.order - H.zeta.order = 1 ∧ H.symSq.coeff / H.zeta.coeff = _
  rw [H.symmetricSquareNonvanishing, H.zetaSimplePole, H.zetaResidue]
  refine ⟨rfl, ?_⟩
  simp only [Field.div_eq_mul_inv, Field.inv_mul, Field.inv_inv]
  grind

theorem first_order (H : AnalyticContinuation F) :
    H.first.order = 2*(H.rank : Int) - 1 := by
  rw [H.continuedProjection]
  change H.L.order + H.L.order -
    (H.bad.order + H.bad.order + H.moment.order + H.oddExp.order) = _
  rw [H.modularity, H.badEulerUnits, (second_moment H).1, H.oddNormalConvergence]
  omega

theorem first_coefficient (H : AnalyticContinuation F) :
    H.first.coeff = H.L.coeff^2 * H.b /
      (2 * H.bad.coeff^2 * H.symSq.coeff * H.oddExp.coeff) := by
  rw [H.continuedProjection, H.secondMomentEuler]
  change H.L.coeff * H.L.coeff /
    (H.bad.coeff * H.bad.coeff * (H.symSq.coeff / H.zeta.coeff) * H.oddExp.coeff) = _
  rw [H.zetaResidue]
  simp only [Field.div_eq_mul_inv, Field.inv_mul, Field.inv_inv, Field.inv_pow]
  grind

theorem half_residue (H : AnalyticContinuation F) (res : Rat)
    (logDerivativeRule : res = (H.first.order : Rat)/2) :
    res = ((H.rank : Int) : Rat) - 1/2 := by
  rw [logDerivativeRule, first_order, Rat.intCast_sub, Rat.intCast_mul,
    Rat.intCast_one, show ((2 : Int) : Rat) = 2 from rfl]
  grind

theorem benchmark_projection (H : AnalyticContinuation F)
    (hr : H.rank = 1) (hB : H.bad.coeff = 1) (hb : H.b = 2/5) :
    H.first.order = 1 ∧ H.first.coeff =
      H.L.coeff^2 / (5*H.symSq.coeff*H.oddExp.coeff) := by
  rw [first_order, hr, first_coefficient, hB, hb]
  refine ⟨rfl, ?_⟩
  have h2 : (2 : F) ≠ 0 := by
    intro he
    have hz := H.zetaResidue
    simp only [hb, he, Field.div_eq_mul_inv, Semiring.zero_mul] at hz
    exact H.zeta.nonzero hz
  have hcancel := Field.mul_inv_cancel h2
  simp only [Field.div_eq_mul_inv, Field.inv_mul, Field.inv_one, Field.inv_pow]
  grind

theorem reciprocal_good_product (L B detF : F) (hL : L ≠ 0)
    (eulerAndFredholm : detF * L = B) : detF = B / L := by
  rw [← eulerAndFredholm, Field.div_eq_mul_inv, Semiring.mul_assoc,
    Field.mul_inv_cancel hL, Semiring.mul_one]

variable [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]

theorem bad_factors : (1 - (1:F)/2)*(1 - 1/5) = 2/5 ∧
    (1 - (0:F)/2)⁻¹ * (1-0/5)⁻¹ = 1 := by
  have h2 := Field.mul_inv_cancel (show (2 : F) ≠ 0 by grind)
  have h5 := Field.mul_inv_cancel (show (5 : F) ≠ 0 by grind)
  simp only [Field.div_eq_mul_inv, Semiring.zero_mul]
  grind

theorem benchmark_positive (H : AnalyticContinuation F)
    (hr : H.rank = 1) (hB : H.bad.coeff = 1)
    (hb : H.b = (1-1/2)*(1-1/5))
    (hs : 0 < H.symSq.coeff) (he : 0 < H.oddExp.coeff) :
    0 < H.first.coeff := by
  rw [(benchmark_projection H hr hB (hb.trans bad_factors.1)).2, Field.div_eq_mul_inv]
  exact OrderedRing.mul_pos (OrderedRing.sq_pos H.L.nonzero)
    (Field.IsOrdered.inv_pos_iff.mpr (OrderedRing.mul_pos
      (OrderedRing.mul_pos (by grind) hs) he))

/-- The integral test and absolute convergence are kept separate
    from the arithmetic in the odd tail estimate. Here r = sqrt P. -/
theorem odd_tail (P r tail series : F) (hp : 1 < P)
    (absoluteOddBound : tail ≤ 2/(3*(1-1/P))*series)
    (integralTest : series ≤ 2/r) :
    tail ≤ 4/(3*(1-1/P)*r) := by
  have hP : 0 < P := by grind
  have hi : 1/P < 1 := by
    rw [Field.div_eq_mul_inv, Field.IsOrdered.mul_inv_lt_iff_lt_mul _ _ hP, Semiring.one_mul]
    exact hp
  have hc : 0 < 2/(3*(1-1/P)) := by
    rw [Field.div_eq_mul_inv]
    exact OrderedRing.mul_pos (by grind) (Field.IsOrdered.inv_pos_iff.mpr (by grind))
  have h := OrderedRing.mul_le_mul_of_nonneg_left integralTest (Std.le_of_lt hc)
  have h' : 2/(3*(1-1/P))*(2/r) = 4/(3*(1-1/P)*r) := by
    simp only [Field.div_eq_mul_inv, Field.inv_mul]
    grind
  rw [h'] at h
  exact Std.le_trans absoluteOddBound h

end Germs
end Herbert.Spectral

namespace Herbert.Comparison
open Lean.Grind Std Herbert.Descent Herbert.Analytic Herbert.Height

-- §6. 'finite' and n = #Sha are interpreted in the ambient theory.
structure ClassicalSha {A : Type} [Zero A] (d : A → A)
    (rank n : Nat) (finite : Prop) : Prop where
  grossZagierKolyvagin : rank = 1 → finite
  casselsTate : finite → ∃ j : Nat, n = j^2
  cauchy : finite → 2 ∣ n → ∃ a, a ≠ 0 ∧ d a = 0

def OddSquare (n : Nat) := ∃ k : Nat, n = (2*k+1)^2

theorem oddSquare {A : Type} [Zero A] {d : A → A} {r n : Nat} {fin : Prop}
    (c : ClassicalSha d r n fin) (h : r = 1) (s : TwoFree d) : fin ∧ OddSquare n := by
  have f := c.grossZagierKolyvagin h
  obtain ⟨j,e⟩ := c.casselsTate f
  have odd : ¬ 2 ∣ j := by
    intro he
    obtain ⟨a,ha,z⟩ := c.cauchy f (by rw [e,Nat.pow_two]; exact Nat.dvd_mul_right_of_dvd he _)
    exact ha (s 1 a z)
  exact ⟨f,j/2, e.trans (congrArg (· ^ 2) (by omega))⟩

theorem smallSquare {n : Nat} (sq : OddSquare n) (h : n < 4) : n = 1 := by
  obtain ⟨k,rfl⟩ := sq
  cases k with
  | zero => rfl
  | succ k =>
    have := Nat.pow_le_pow_left (show 2 ≤ 2*(k+1)+1 by omega) 2
    omega

variable {R : Type} [Field R] [LT R] [LE R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [IsCharP R 0]
variable {l L Ω J I s H C : R}

theorem rankEquality (k : KummerFive) {i a r} (idx : MordellWeilIndex k.toKummer i a)
    (m : Mellin l L r) : a = r ∧ r = 1 := by
  have ha := (rankOne k idx).2.2
  have hr := (derivative m).2.2
  exact ⟨ha.trans hr.symm,hr⟩

-- §12. Monotonicity of exp and log and the real interpretation of
-- the rational cut used for the canonical height are explicit inputs.
structure LogHeight (A : HeightLimit) (H : R) where
  ten : R
  loss : R
  logTen : log5 (9/11) < ten
  logLoss : (36/5 : R) < exp6 2 → (2500 : R) < (36/5)^4 → loss < 8
  interpretation : ∀ m : Nat, 10^52 < m → A.below (-4) 1 3 (m^3) 2500 →
    (52*ten-loss/3)/64 ≤ H

theorem heightLower {A : HeightLimit} (a : LogHeight A H) : 7/4 < H := by
  have ht := a.logTen
  unfold log5 log3 at ht
  have he := a.logLoss (by unfold exp6 exp4; grind) (by grind)
  have b := (height_interval A (-4) 1 (by decide) 3).1
  rw [third_stage.1] at b
  have := a.interpretation _ certificate.2.2.1 b
  grind

theorem periodLower (p : PeriodParent Ω J I s) (hs : 0 < s) (hi : 1 < I) :
    16/9 < Ω := by
  have root := p.root
  have h : s < 9/4 := by
    by_cases e : s < 9/4
    · exact e
    have := OrderedRing.mul_le_mul_of_nonneg_right (show 9/4 ≤ s by grind) (le_of_lt hs)
    grind
  have g : 16/9 < 4/s := by
    rw [Field.div_eq_mul_inv (4:R), Field.IsOrdered.lt_mul_inv_iff_mul_lt _ _ hs]
    grind
  have := OrderedRing.mul_lt_mul_of_pos_left hi (by grind : 0 < 4/s)
  rw [period p]
  grind

theorem arithmetic (h : 7/4 < H) (w : 16/9 < Ω) : 14/9 < Ω*H/2 := by
  have := OrderedRing.mul_lt_mul_of_pos_left h (by grind : 0 < Ω)
  grind

theorem ratio (c : 14/9 < C) (h : 0 < L) (g : L < 109/20) :
    0 < L/C ∧ L/C < 981/280 ∧ (981/280 : R) < 4 := by
  have cp : 0 < C := by grind
  rw [Field.div_eq_mul_inv L, Field.IsOrdered.lt_mul_inv_iff_mul_lt _ _ cp,
    Field.IsOrdered.mul_inv_lt_iff_lt_mul _ _ cp]
  grind

theorem rationalCap : (109/20 : Rat)/(14/9) = 981/280 ∧ (981/280 : Rat) < 4 := by
  decide +kernel

attribute [local instance] Semiring.natCast

structure StrongBSD (L C : R) (n : Nat) : Prop where
  coefficient : L / C = (n : R)

theorem conditionalOrder {n : Nat} (sq : OddSquare n) (c : 14/9 < C)
    (h : 0 < L) (g : L < 109/20) (bsd : StrongBSD L C n) : n = 1 := by
  obtain ⟨_,a,b⟩ := ratio c h g
  rw [bsd.coefficient] at a
  apply smallSquare sq
  apply OrderedRing.lt_of_natCast_lt_natCast (R := R)
  grind

end Herbert.Comparison

namespace Herbert.Comparison
open Lean.Grind Std Herbert.Descent Herbert.Analytic Herbert.Height
variable {R : Type} [Field R] [LT R] [LE R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [IsCharP R 0]
variable {l L Ω J I s H C S E : R}

-- The common factors S and E = exp(2D) must be nonzero.
omit [LT R] [LE R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem kappaRatio (hs : S ≠ 0) (he : E ≠ 0) (x : R) :
    (x^2/(5*S*E))/(Ω^2*H^2/(20*S*E)) = (x/(Ω*H/2))^2 := by
  have hi := Field.mul_inv_cancel hs
  have hj := Field.mul_inv_cancel he
  simp only [Field.div_eq_mul_inv, Field.inv_mul, Field.inv_inv, Field.inv_pow]
  grind

theorem squared (c : 14/9 < C) (h : 0 < L) (g : L < 109/20) :
    0 < (L/C)^2 ∧ (L/C)^2 < 16 := by
  obtain ⟨u,v,w⟩ := ratio c h g
  have := OrderedRing.mul_lt_mul_of_pos_right (show L/C < 4 by grind) u
  exact ⟨OrderedRing.sq_pos (by grind), by grind⟩

theorem comparison {A : HeightLimit} (m : Mellin l L 1)
    (a : LogHeight A H) (p : PeriodParent Ω J I s) (hs : 0 < s) (hi : 1 < I)
    (hS : 0 < S) (hE : 0 < E) :
    let q := (L^2/(5*S*E))/(Ω^2*H^2/(20*S*E))
    14/9 < Ω*H/2 ∧ 0 < L/(Ω*H/2) ∧ L/(Ω*H/2) < 981/280 ∧
    q = (L/(Ω*H/2))^2 ∧ 0 < q ∧ q < 16 := by
  have c := arithmetic (heightLower a) (periodLower p hs hi)
  obtain ⟨u,v,_⟩ := derivative m
  have z : 0 < L := by grind
  obtain ⟨f,g,_⟩ := ratio c z v
  dsimp only
  rw [kappaRatio (by grind) (by grind)]
  exact ⟨c,f,g,rfl,squared c z v⟩

-- No coefficient identity enters the finiteness or rank conclusions.
theorem benchmark {A B : Type} [Zero A] [Zero B] {k : KummerFive}
    {i a r n : Nat} {fin : Prop} (idx : MordellWeilIndex k.toKummer i a)
    (seq : SelmerExact k A B) (m : Mellin l L r)
    (classicalSha : ClassicalSha seq.twice r n fin) :
    a = 1 ∧ r = 1 ∧ fin ∧ OddSquare n ∧
      (∀ C : R, 14/9 < C → StrongBSD L C n → n = 1) := by
  obtain ⟨u,v,e⟩ := derivative m
  obtain ⟨f,g⟩ := oddSquare classicalSha e (shaTwo seq).1
  exact ⟨(rankOne k idx).2.2,e,f,g,fun _ c => conditionalOrder g c (by grind) v⟩

-- In a rank-one decomposition, m is the signed coefficient on a
-- chosen free basis. The torsion test ensures m is nonzero.
theorem primitive {A : Type} {rel : Int → A → A → Prop} {cut : HeightLimit}
    (a : CanonicalParent A rel cut) {m : Int} {Q T : A}
    (expression : rel m Q T) (infiniteOrder : m ≠ 0) : m = 1 ∨ m = -1 := by
  have h : ¬ 2 ≤ m.natAbs := fun z => indivisible a m Q T z expression
  omega

end Herbert.Comparison

-- Dependency inventory, including the private proof lemmas.
#print axioms Herbert.Cover.pointwise
#print axioms Herbert.Cover.compose
#print axioms Herbert.Cover.overlap
#print axioms Herbert.Cover.faithful
#print axioms Herbert.Cover.classification
#print axioms Herbert.Cover.monoid
#print axioms Herbert.Cover.irreducible
#print axioms Herbert.Cover.exactRoots
#print axioms Herbert.Cover.crt
#print axioms Herbert.Cover.adjointMode
#print axioms Herbert.Cover.liftCompose
#print axioms Herbert.Cover.recover
#print axioms Herbert.Cover.adjointPair
#print axioms Herbert.Cover.adjCompose
#print axioms Herbert.Cover.isometry
#print axioms Herbert.Crossing.extS
#print axioms Herbert.Crossing.shift_add
#print axioms Herbert.Crossing.shift_zero
#print axioms Herbert.Crossing.shift_sub
#print axioms Herbert.Crossing.shift_sum
#print axioms Herbert.Crossing.step_mul
#print axioms Herbert.Crossing.mul_step
#print axioms Herbert.Crossing.shift_mul
#print axioms Herbert.Crossing.order_shift
#print axioms Herbert.Crossing.expand_map
#print axioms Herbert.Crossing.det_constant
#print axioms Herbert.Crossing.weight_append
#print axioms Herbert.Crossing.det_shift
#print axioms Herbert.Crossing.negative_linear_near_zero
#print axioms Herbert.Crossing.right_derivative
#print axioms Herbert.Crossing.expand_block
#print axioms Herbert.Crossing.det_triangular
#print axioms Herbert.Crossing.weight_mask
#print axioms Herbert.Crossing.row_shift
#print axioms Herbert.Crossing.crossing_coefficient
#print axioms Herbert.Crossing.crossing_iff
#print axioms Herbert.Crossing.double_shift
#print axioms Herbert.Crossing.diagonal_zero
#print axioms Herbert.Crossing.two_sided_zero
#print axioms Herbert.Crossing.directed_order
#print axioms Herbert.Crossing.mm_shift
#print axioms Herbert.Crossing.schur_expansion
#print axioms Herbert.Crossing.schur_two_by_two
#print axioms Herbert.Crossing.scalar_double
#print axioms Herbert.Crossing.det_eye
#print axioms Herbert.Crossing.squares_nonneg
#print axioms Herbert.Crossing.squares_pos
#print axioms Herbert.Crossing.positive_contraction
#print axioms Herbert.Crossing.one_sided_witness
#print axioms Herbert.Crossing.horner_bound
#print axioms Herbert.Crossing.no_odd_order
#print axioms Herbert.Cover.join_congr
#print axioms Herbert.Cover.cyclicBijection
#print axioms Herbert.Cover.projection
#print axioms Herbert.Cover.sheet_sum
#print axioms Herbert.Cover.average
#print axioms Herbert.Cover.haarRecovery
#print axioms Herbert.Cover.haarComposition
#print axioms Herbert.Crossing.conv_start
#print axioms Herbert.Crossing.fredholmCriterion
#print axioms Herbert.Curve.phi
#print axioms Herbert.Curve.psi
#print axioms Herbert.Curve.frac
#print axioms Herbert.Curve.slope
#print axioms Herbert.Curve.doubleX
#print axioms Herbert.Curve.homogeneous
#print axioms Herbert.Curve.clearY
#print axioms Herbert.Curve.cancel
#print axioms Herbert.Curve.doubleY
#print axioms Herbert.Curve.reverse
#print axioms Herbert.Curve.chord
#print axioms Herbert.Curve.exceptionalChord
#print axioms Herbert.Curve.liftDual
#print axioms Herbert.Curve.exceptionalLift
#print axioms Herbert.Curve.quartic
#print axioms Herbert.Curve.support
#print axioms Herbert.Local.Prime35.large
#print axioms Herbert.Local.Prime35.euclid
#print axioms Herbert.Local.subCriterion
#print axioms Herbert.Local.Prime35.cancel
#print axioms Herbert.Local.mm
#print axioms Herbert.Local.mpow
#print axioms Herbert.Local.notDvd
#print axioms Herbert.Local.Prime35.two
#print axioms Herbert.Local.prod_append
#print axioms Herbert.Local.prod_perm
#print axioms Herbert.Local.intervalPerm
#print axioms Herbert.Local.prodUnit
#print axioms Herbert.Local.prodScale
#print axioms Herbert.Local.fermat
#print axioms Herbert.Local.negOneOdd
#print axioms Herbert.Local.supplementaryTwo
#print axioms Herbert.Local.Prime35.sign_ne
#print axioms Herbert.Local.Prime35.unitPow
#print axioms Herbert.Local.Prime35.unitCong
#print axioms Herbert.Local.fourthFLT
#print axioms Herbert.Local.twoNonSquare
#print axioms Herbert.Local.fourthNeg
#print axioms Herbert.Local.minusOneNonFourth
#print axioms Herbert.Local.Prime35.square
#print axioms Herbert.Local.firstStep
#print axioms Herbert.Local.quarticTwo
#print axioms Herbert.Local.oddValuation
#print axioms Herbert.Local.quarticTwicePrime
#print axioms Herbert.Local.minusOneNonSquare
#print axioms Herbert.Local.quarticPrimeThree
#print axioms Herbert.Local.Padic.reduce
#print axioms Herbert.Local.noPrimitive
#print axioms Herbert.Local.noPadicTwo
#print axioms Herbert.Local.noPadicTwicePrime
#print axioms Herbert.Local.noPadicPrimeThree
#print axioms Herbert.Local.five
#print axioms Herbert.Local.three
#print axioms Herbert.Descent.linear
#print axioms Herbert.Descent.coordinates
#print axioms Herbert.Descent.dimension
#print axioms Herbert.Descent.witnesses
#print axioms Herbert.Descent.impossible
#print axioms Herbert.Descent.finitePlaces
#print axioms Herbert.Descent.allowed
#print axioms Herbert.Descent.primeWitness
#print axioms Herbert.Descent.indexFormula
#print axioms Herbert.Descent.rankBound
#print axioms Herbert.Descent.images
#print axioms Herbert.Descent.rankOne
#print axioms Herbert.Descent.primary
#print axioms Herbert.Descent.shaTwo
#print axioms Herbert.Height.tangent_identity
#print axioms Herbert.Height.duplication
#print axioms Herbert.Height.eliminate
#print axioms Herbert.Height.parity
#print axioms Herbert.Height.cancellation
#print axioms Herbert.Height.height_bounds
#print axioms Herbert.Height.reduced_step
#print axioms Herbert.Height.third_stage
#print axioms Herbert.Height.certificate
#print axioms Herbert.Height.window
#print axioms Herbert.Height.square_factor
#print axioms Herbert.Height.square_conditions
#print axioms Herbert.Height.sqrt_test
#print axioms Herbert.Height.finite_search
#print axioms Herbert.Height.exhaustive
#print axioms Herbert.Height.search_iff
#print axioms Herbert.Height.all_steps
#print axioms Herbert.Height.telescope
#print axioms Herbert.Height.height_interval
#print axioms Herbert.Height.comparison
#print axioms Herbert.Height.bounded
#print axioms Herbert.Height.exclusion
#print axioms Herbert.Height.indivisible
#print axioms Herbert.Height.good_counts
#print axioms Herbert.Height.three_roots
#print axioms Herbert.Height.benchmark_not_root
#print axioms Herbert.Height.torsion_divides
#print axioms Herbert.Height.torsion_order
#print axioms Herbert.Height.discriminant
#print axioms Herbert.Height.small_discriminant
#print axioms Herbert.Height.translate_two
#print axioms Herbert.Height.local_tests
#print axioms Herbert.Height.local_factors
#print axioms Herbert.Height.period_substitution
#print axioms Herbert.Height.period
#print axioms Herbert.Height.factor_normalization
#print axioms Herbert.Analytic.atanh3
#print axioms Herbert.Analytic.taylor
#print axioms Herbert.Analytic.constants
#print axioms Herbert.Analytic.vanishing
#print axioms Herbert.Analytic.rationalBrackets
#print axioms Herbert.Analytic.squareStrict
#print axioms Herbert.Analytic.kBounds
#print axioms Herbert.Analytic.E1
#print axioms Herbert.Analytic.tail
#print axioms Herbert.Analytic.derivative
#print axioms Herbert.Spectral.schatten_threshold
#print axioms Herbert.Spectral.central_exponents
#print axioms Herbert.Spectral.schatten_iff
#print axioms Herbert.Spectral.no_fixed_vector
#print axioms Herbert.Spectral.det_three_nonzero
#print axioms Herbert.Spectral.even_factor
#print axioms Herbert.Spectral.odd_numerator
#print axioms Herbert.Spectral.tr_step
#print axioms Herbert.Spectral.pairInd
#print axioms Herbert.Spectral.trace_roots
#print axioms Herbert.Spectral.trace_parity
#print axioms Herbert.Spectral.stride_two
#print axioms Herbert.Spectral.even_modes
#print axioms Herbert.Spectral.odd_coefficients
#print axioms Herbert.Spectral.odd_quotient
#print axioms Herbert.Spectral.odd_unique
#print axioms Herbert.Spectral.exponentiate_odd
#print axioms Herbert.Spectral.second_moment
#print axioms Herbert.Spectral.first_order
#print axioms Herbert.Spectral.first_coefficient
#print axioms Herbert.Spectral.half_residue
#print axioms Herbert.Spectral.benchmark_projection
#print axioms Herbert.Spectral.reciprocal_good_product
#print axioms Herbert.Spectral.bad_factors
#print axioms Herbert.Spectral.benchmark_positive
#print axioms Herbert.Spectral.odd_tail
#print axioms Herbert.Comparison.oddSquare
#print axioms Herbert.Comparison.smallSquare
#print axioms Herbert.Comparison.rankEquality
#print axioms Herbert.Comparison.heightLower
#print axioms Herbert.Comparison.periodLower
#print axioms Herbert.Comparison.arithmetic
#print axioms Herbert.Comparison.ratio
#print axioms Herbert.Comparison.rationalCap
#print axioms Herbert.Comparison.conditionalOrder
#print axioms Herbert.Comparison.kappaRatio
#print axioms Herbert.Comparison.squared
#print axioms Herbert.Comparison.comparison
#print axioms Herbert.Comparison.benchmark
#print axioms Herbert.Comparison.primitive
