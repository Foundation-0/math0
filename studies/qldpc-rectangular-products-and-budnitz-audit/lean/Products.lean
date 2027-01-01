import Init
namespace Products
set_option maxHeartbeats 80000000
set_option maxRecDepth 18000
abbrev Q := Bool × Nat × Nat
abbrev Word := List Q
def swap (q : Q) : Q := (q.1, q.2.2, q.2.1)
def dot (f : Q → Bool) (u : Word) := u.foldr (fun q b => f q ^^ b) false

structure Factor where
  p : Nat
  shifts : List Nat
  middle : Bool

def Factor.size (h : Factor) := h.p * h.shifts.length
-- Same-layer entries are symmetric. The inter-layer edge goes
-- forward for H and backward for the transpose.
def Factor.neighbours (h : Factor) (rev : Bool) (i : Nat) : List Nat :=
  let p := h.p
  let l := i/p
  let a := h.shifts[l]?.getD 0
  let r := i%p
  let jump := if rev then h.shifts.length-1 else 1
  [((l+jump)%h.shifts.length)*p+r,l*p+(r+a)%p,l*p+(r+p-a)%p] ++
    (if h.middle then [i] else [])
def Factor.check (h : Factor) (i j : Nat) : Word :=
  ((h.neighbours false i).map fun u => (false,u,j)) ++
  ((h.neighbours true j).map fun v => (true,i,v))

structure Stripe where
  rev : Bool
  v : Nat
  anchor : Nat

def Stripe.q (s : Stripe) (i : Nat) : Q :=
  if s.rev then (true,s.anchor,i) else (false,i,s.anchor)
def Stripe.val (s : Stripe) (q : Q) : Bool :=
  if s.rev then q.1 && q.2.1 == s.anchor && s.v.testBit q.2.2
  else (!q.1) && q.2.2 == s.anchor && s.v.testBit q.2.1
def Stripe.support (s : Stripe) (m : Nat) :=
  ((List.range m).filter fun j => s.v.testBit j).map s.q
def kernel (h : Factor) (s : Stripe) (i : Nat) :=
  (h.neighbours s.rev i).foldr (fun u b => s.v.testBit u ^^ b) false
def certified (h : Factor) (s : Stripe) (d : Nat) :=
  let m := h.size
  let z := s.support m
  decide (s.v < 2^m) && decide (s.anchor < m) && (z.length == d) &&
    z.all s.val && decide z.Nodup && dot (s.val ∘ swap) z && dot s.val (z.map swap) &&
    (List.range m).all (fun i => !(kernel h s i))

private theorem append (f : Q → Bool) (a b : Word) :
    dot f (a ++ b) = (dot f a ^^ dot f b) := by
  induction a with
  | nil => exact (Bool.false_xor _).symm
  | cons q l ih =>
    change (f q ^^ dot f (l ++ b)) = ((f q ^^ dot f l) ^^ dot f b)
    rw [ih, Bool.xor_assoc]

private theorem empty {f : Q → Bool} (g : Nat → Q)
    (hf : ∀ x, f (g x) = false) (l : List Nat) :
    dot f (l.map g) = false := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    change (f (g x) ^^ dot f (xs.map g)) = false
    rw [hf,ih]; rfl

private theorem rewriteFold (f : Q → Bool) (g : Nat → Q) (l : List Nat) :
    dot f (l.map g) = l.foldr (fun x b => f (g x) ^^ b) false := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    change (f (g x) ^^ dot f (xs.map g)) = _
    rw [ih]; rfl

theorem productCycle {h : Factor} {s : Stripe} {d : Nat}
    (hc : certified h s d = true) (i j : Nat) (hi : i < h.size) (hj : j < h.size) :
    dot s.val (h.check i j) = false := by
  have hh := (Bool.and_eq_true _ _).mp hc |>.2
  have kl (u : Nat) (hu : u < h.size) : kernel h s u = false := by
    have e := List.all_eq_true.mp hh u (List.mem_range.mpr hu)
    exact Bool.not_eq_true' _ |>.mp e
  unfold Factor.check
  rw [append]
  cases hr : s.rev
  · rw [empty (f := s.val) (fun v => (true,i,v)) (by intro x; simp [Stripe.val, hr]), Bool.xor_false]
    by_cases ha : j = s.anchor
    · rw [rewriteFold]
      simpa [Stripe.val, hr, ha, kernel] using kl i hi
    · exact empty _ (by intro x; simp [Stripe.val, hr, ha]) _
  · rw [empty (f := s.val) (fun u => (false,u,j)) (by intro x; simp [Stripe.val, hr]), Bool.false_xor]
    by_cases ha : i = s.anchor
    · rw [rewriteFold]
      simpa [Stripe.val, hr, ha, kernel] using kl j hj
    · exact empty _ (by intro x; simp [Stripe.val, hr, ha]) _

-- A test functional vanishing on every check vanishes on all binary
-- sums of checks. Testing against the other word gives odd parity.
def separates (f : Q → Bool) (rows : Nat → Nat → Word) (m : Nat) (z : Word) :=
    (∀ i j, i < m → j < m → dot f (rows i j) = false) ∧ dot f z = true

theorem excludesSums {f : Q → Bool} {rows : Nat → Nat → Word} {m : Nat} {z : Word}
    (sep : separates f rows m z) (l : List (Nat × Nat))
    (ok : ∀ t ∈ l, t.1 < m ∧ t.2 < m) :
    dot f (l.flatMap fun t => rows t.1 t.2) ≠ dot f z := by
  rw [sep.2]
  suffices dot f (l.flatMap fun t => rows t.1 t.2) = false by rw [this]; decide
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨h₁,h₂⟩ := ok a (.head _)
    rw [List.flatMap_cons, append, sep.1 _ _ h₁ h₂, Bool.false_xor]
    exact ih (fun t ht => ok t (.tail a ht))

def productWitnesses (h : Factor) (s : Stripe) (d : Nat) : Prop :=
  let z := s.support h.size
  let x := z.map swap
  z.Nodup ∧ z.length = d ∧ x.Nodup ∧ x.length = d ∧
    separates s.val h.check h.size x ∧
    separates (s.val ∘ swap) (fun i j => (h.check i j).map swap) h.size z

theorem sound {h : Factor} {s : Stripe} {d : Nat}
    (hc : certified h s d = true) : productWitnesses h s d := by
  have e := hc
  simp only [certified, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at e
  obtain ⟨⟨⟨⟨⟨⟨⟨_,_⟩,len⟩,_⟩,nodup⟩,oz⟩,ox⟩,_⟩ := e
  have inj : Function.Injective swap := by
    intro x y he
    exact congrArg swap he
  refine ⟨nodup, len, nodup.map swap (fun _ _ h₁ h₂ => h₁ (inj h₂)), (List.length_map swap).trans len, ⟨productCycle hc, ox⟩, ?_, oz⟩
  intro i j hi hj
  have hs : ∀ l : Word, dot (s.val ∘ swap) (l.map swap) = dot s.val l := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      change (s.val a ^^ dot (s.val ∘ swap) (l.map swap)) = (s.val a ^^ dot s.val l)
      rw [ih]
  rw [hs,productCycle hc i j hi hj]

-- Concrete layer certificates

def p31d84H : Factor := ⟨31, [8, 12, 2, 14, 15, 6, 4, 7, 1, 3], false⟩
def p31d84S : Stripe := ⟨false, 1293356098601338376374073351442539994035453483442256637436409810524442755923592670334681088, 21⟩

theorem p31d84_pair : productWitnesses p31d84H p31d84S 84 := by
  apply sound
  decide +kernel

theorem p31d84_score : 1800 * 84^2 ≥ 65 * 192200 := by
  decide +kernel
#print axioms p31d84_pair

def p29d132H : Factor := ⟨29, [7, 4, 10, 11, 13, 6, 2, 1, 9, 8, 12, 14, 3, 5], false⟩
def p29d132S : Stripe := ⟨false, 2662945225274733210463710553112443344008434663641528820742338091494429249683251373338638195465889503565448757867784183808, 13⟩

theorem p29d132_pair : productWitnesses p29d132H p29d132S 132 := by
  apply sound
  decide +kernel

theorem p29d132_score : 1568 * 132^2 ≥ 65 * 329672 := by
  decide +kernel
#print axioms p29d132_pair

def p37d224H : Factor := ⟨37, [15, 13, 10, 5, 6, 8, 2, 17, 11, 9, 18, 14, 16, 3, 4, 7, 1, 12], true⟩
def p37d224S : Stripe := ⟨true, 162697946407305356794779795124315042242888598438798474582922451873906309140154278720142333914668743008319123648391150058526165007351673813744487543413440244259875542834739997677201497961058766447321156, 2⟩

theorem p37d224_pair : productWitnesses p37d224H p37d224S 224 := by
  apply sound
  decide +kernel

theorem p37d224_score : 2738 * 224^2 ≥ 150 * 887112 := by
  decide +kernel
#print axioms p37d224_pair

def p37d236H : Factor := ⟨37, [7, 2, 12, 5, 3, 15, 11, 9, 18, 8, 6, 16, 17, 1, 13, 14, 10, 4], true⟩
def p37d236S : Stripe := ⟨true, 183169220811419431193246595696740706483039188492419618507723379494102140430355493032671499334673076706562516224932177746503846035984304211854183787932069736879575678912872238691063223173471171592323073, 0⟩

theorem p37d236_pair : productWitnesses p37d236H p37d236S 236 := by
  apply sound
  decide +kernel

theorem p37d236_score : 2738 * 236^2 ≥ 150 * 887112 := by
  decide +kernel
#print axioms p37d236_pair

end Products
