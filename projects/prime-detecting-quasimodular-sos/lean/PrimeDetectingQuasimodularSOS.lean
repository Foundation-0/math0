/-!
# Prime-detecting quasimodular coefficients and rational SOS partitions of unity

Pure `Init` development. Every theorem is expected to depend on no axioms (see the
replay in the project README; no axiom-audit log or CI build ships with this project).
Core lemmas whose proofs rely on `propext` are avoided; the elementary facts
used here are reproved below, and polynomial identities over `Nat` are
discharged by a small reflective normaliser (`RExpr.nf`).
-/

namespace PDQ

/-! ## Elementary `Nat` algebra (axiom-free) -/

theorem add_mul' (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.left_distrib, Nat.mul_comm c a, Nat.mul_comm c b]

theorem mul_assoc' (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ, Nat.left_distrib, ih]

theorem mul_left_comm' (a b c : Nat) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc', Nat.mul_comm a b, mul_assoc']

theorem add_right_cancel' {a b c : Nat} (h : a + c = b + c) : a = b := by
  induction c with
  | zero => exact h
  | succ c ih => exact ih (Nat.succ.inj h)

theorem add_left_cancel' {a b c : Nat} (h : c + a = c + b) : a = b := by
  rw [Nat.add_comm c a, Nat.add_comm c b] at h
  exact add_right_cancel' h

theorem add_sub_cancel' (a b : Nat) : a + b - b = a := by
  induction b with
  | zero => rfl
  | succ b ih => rw [← Nat.add_assoc, Nat.succ_sub_succ]; exact ih

theorem add_sub_cancel_left' (a b : Nat) : a + b - a = b := by
  rw [Nat.add_comm]; exact add_sub_cancel' b a

theorem exists_add_of_le {a b : Nat} (h : a ≤ b) : ∃ c, b = a + c := by
  match Nat.le.dest h with
  | ⟨c, hc⟩ => exact ⟨c, hc.symm⟩

theorem sub_add_cancel' {a b : Nat} (h : a ≤ b) : b - a + a = b := by
  match exists_add_of_le h with
  | ⟨c, hc⟩ => rw [hc, add_sub_cancel_left', Nat.add_comm]

theorem eq_sub_of_add_eq {a b c : Nat} (h : a + b = c) : a = c - b := by
  rw [← h, add_sub_cancel']

theorem pow_succ' (a n : Nat) : a ^ (n + 1) = a ^ n * a := rfl

theorem mul_pow' (a b n : Nat) : (a * b) ^ n = a ^ n * b ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ', pow_succ', ih, mul_assoc', mul_assoc',
      mul_left_comm' (b ^ n) a b]

/-! ## A reflective normaliser for commutative-semiring identities over `Nat` -/

inductive RExpr where
  | num : Nat → RExpr
  | var : Nat → RExpr
  | add : RExpr → RExpr → RExpr
  | mul : RExpr → RExpr → RExpr

instance : Add RExpr := ⟨RExpr.add⟩
instance : Mul RExpr := ⟨RExpr.mul⟩
instance (n : Nat) : OfNat RExpr n := ⟨RExpr.num n⟩

def nth : List Nat → Nat → Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, i + 1 => nth l i

def RExpr.denote (ctx : List Nat) : RExpr → Nat
  | .num n => n
  | .var i => nth ctx i
  | .add a b => a.denote ctx + b.denote ctx
  | .mul a b => a.denote ctx * b.denote ctx

def monD (ctx : List Nat) : List Nat → Nat
  | [] => 1
  | v :: m => nth ctx v * monD ctx m

def monIns (v : Nat) : List Nat → List Nat
  | [] => [v]
  | w :: m => cond (Nat.ble v w) (v :: w :: m) (w :: monIns v m)

def monMul : List Nat → List Nat → List Nat
  | [], m => m
  | v :: m₁, m₂ => monIns v (monMul m₁ m₂)

noncomputable def monBEq (m : List Nat) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool)
    (fun l => match l with | [] => true | _ :: _ => false)
    (fun v _ recFn l => match l with
      | [] => false
      | w :: t => cond (Nat.beq v w) (recFn t) false) m

noncomputable section

def monLt : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | v :: m, w :: m' => Nat.blt v w || (Nat.beq v w && monLt m m')

def polyD (ctx : List Nat) : List (Nat × List Nat) → Nat
  | [] => 0
  | t :: p => t.1 * monD ctx t.2 + polyD ctx p

def polyIns (k : Nat) (m : List Nat) : List (Nat × List Nat) → List (Nat × List Nat)
  | [] => [(k, m)]
  | t :: p =>
    cond (monBEq m t.2) ((k + t.1, t.2) :: p)
      (cond (monLt m t.2) ((k, m) :: t :: p) (t :: polyIns k m p))

def polyAdd : List (Nat × List Nat) → List (Nat × List Nat) → List (Nat × List Nat)
  | [], q => q
  | t :: p, q => polyIns t.1 t.2 (polyAdd p q)

def polyMulMon (k : Nat) (m : List Nat) : List (Nat × List Nat) → List (Nat × List Nat)
  | [] => []
  | t :: p => polyIns (k * t.1) (monMul m t.2) (polyMulMon k m p)

def polyMul : List (Nat × List Nat) → List (Nat × List Nat) → List (Nat × List Nat)
  | [], _ => []
  | t :: p, q => polyAdd (polyMulMon t.1 t.2 q) (polyMul p q)

def RExpr.toPoly : RExpr → List (Nat × List Nat)
  | .num n => cond (Nat.beq n 0) [] [(n, [])]
  | .var i => [(1, [i])]
  | .add a b => polyAdd a.toPoly b.toPoly
  | .mul a b => polyMul a.toPoly b.toPoly

theorem monD_ins (ctx : List Nat) (v : Nat) (m : List Nat) :
    monD ctx (monIns v m) = nth ctx v * monD ctx m := by
  induction m with
  | nil => rfl
  | cons w m ih =>
    show monD ctx (cond (Nat.ble v w) (v :: w :: m) (w :: monIns v m)) = _
    cases Nat.ble v w with
    | true => rfl
    | false =>
      show nth ctx w * monD ctx (monIns v m) = _
      rw [ih]; exact mul_left_comm' _ _ _

theorem monD_mul (ctx : List Nat) (m₁ m₂ : List Nat) :
    monD ctx (monMul m₁ m₂) = monD ctx m₁ * monD ctx m₂ := by
  induction m₁ with
  | nil => exact (Nat.one_mul _).symm
  | cons v m ih =>
    show monD ctx (monIns v (monMul m m₂)) = _
    rw [monD_ins, ih]; exact (mul_assoc' _ _ _).symm

theorem monBEq_eq (m m' : List Nat) : monBEq m m' = true → m = m' := by
  induction m generalizing m' with
  | nil =>
    cases m' with
    | nil => intro _; rfl
    | cons => intro h; exact Bool.noConfusion h
  | cons v m ih =>
    cases m' with
    | nil => intro h; exact Bool.noConfusion h
    | cons w l =>
      change cond (Nat.beq v w) (monBEq m l) false = true → _
      cases hv : Nat.beq v w with
      | false => intro h; exact Bool.noConfusion h
      | true =>
        intro h
        rw [Nat.eq_of_beq_eq_true hv, ih l h]

theorem polyD_ins (ctx : List Nat) (k : Nat) (m : List Nat) (p : List (Nat × List Nat)) :
    polyD ctx (polyIns k m p) = k * monD ctx m + polyD ctx p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    show polyD ctx (cond (monBEq m t.2) ((k + t.1, t.2) :: p)
      (cond (monLt m t.2) ((k, m) :: t :: p) (t :: polyIns k m p))) = _
    cases hb : monBEq m t.2 with
    | true =>
      show (k + t.1) * monD ctx t.2 + polyD ctx p = k * monD ctx m + (t.1 * monD ctx t.2 + polyD ctx p)
      rw [monBEq_eq _ _ hb, add_mul', Nat.add_assoc]
    | false =>
      cases monLt m t.2 with
      | true => rfl
      | false =>
        show t.1 * monD ctx t.2 + polyD ctx (polyIns k m p) = _
        rw [ih]; exact Nat.add_left_comm _ _ _

theorem polyD_add (ctx : List Nat) (p q : List (Nat × List Nat)) :
    polyD ctx (polyAdd p q) = polyD ctx p + polyD ctx q := by
  induction p with
  | nil => exact (Nat.zero_add _).symm
  | cons t p ih =>
    show polyD ctx (polyIns t.1 t.2 (polyAdd p q)) = _
    rw [polyD_ins, ih]; exact (Nat.add_assoc _ _ _).symm

theorem polyD_mulMon (ctx : List Nat) (k : Nat) (m : List Nat) (p : List (Nat × List Nat)) :
    polyD ctx (polyMulMon k m p) = k * monD ctx m * polyD ctx p := by
  induction p with
  | nil => exact (Nat.mul_zero _).symm
  | cons t p ih =>
    show polyD ctx (polyIns (k * t.1) (monMul m t.2) (polyMulMon k m p)) =
      k * monD ctx m * (t.1 * monD ctx t.2 + polyD ctx p)
    rw [polyD_ins, ih, monD_mul, Nat.left_distrib]
    congr 1
    rw [mul_assoc', mul_assoc', mul_left_comm' (monD ctx m) t.1]

theorem polyD_mul (ctx : List Nat) (p q : List (Nat × List Nat)) :
    polyD ctx (polyMul p q) = polyD ctx p * polyD ctx q := by
  induction p with
  | nil => exact (Nat.zero_mul _).symm
  | cons t p ih =>
    show polyD ctx (polyAdd (polyMulMon t.1 t.2 q) (polyMul p q)) = _
    rw [polyD_add, polyD_mulMon, ih]; exact (add_mul' _ _ _).symm

theorem RExpr.toPoly_denote (ctx : List Nat) : ∀ e : RExpr, polyD ctx e.toPoly = e.denote ctx
  | .num n => by
    show polyD ctx (cond (Nat.beq n 0) [] [(n, [])]) = n
    cases h : Nat.beq n 0 with
    | true => rw [Nat.eq_of_beq_eq_true h]; rfl
    | false => show n * 1 + 0 = n; rw [Nat.mul_one]; rfl
  | .var i => by show 1 * (nth ctx i * 1) + 0 = nth ctx i; rw [Nat.one_mul, Nat.mul_one]; rfl
  | .add a b => by
    show polyD ctx (polyAdd a.toPoly b.toPoly) = a.denote ctx + b.denote ctx
    rw [polyD_add, toPoly_denote ctx a, toPoly_denote ctx b]
  | .mul a b => by
    show polyD ctx (polyMul a.toPoly b.toPoly) = a.denote ctx * b.denote ctx
    rw [polyD_mul, toPoly_denote ctx a, toPoly_denote ctx b]

/-- Soundness of the normaliser: equal normal forms give equal values. -/
theorem RExpr.nf (ctx : List Nat) (a b : RExpr) (h : a.toPoly = b.toPoly) :
    a.denote ctx = b.denote ctx := by
  rw [← toPoly_denote ctx a, ← toPoly_denote ctx b, h]

/-- Shorthand for the `i`-th atom. -/
abbrev X (i : Nat) : RExpr := RExpr.var i

example (a b : Nat) : (a + b) * (a + b) = b * b + 2 * (a * b) + a * a :=
  RExpr.nf [a, b] ((X 0 + X 1) * (X 0 + X 1)) (X 1 * X 1 + 2 * (X 0 * X 1) + X 0 * X 0) rfl

end

/-! ## Finite sums and divisibility -/

set_option maxHeartbeats 2000000 -- the reflective normaliser unfolds large polynomial identities; this is the only raised limit

theorem cancel {a b c : Nat} (ha : 0 < a) (h : a*b = a*c) : b = c := by
  cases Nat.le_total b c with
  | inl l =>
    cases Nat.lt_or_eq_of_le l with
    | inr e => exact e
    | inl t => have u := Nat.mul_lt_mul_of_pos_left t ha; rw [h] at u; exact False.elim (Nat.lt_irrefl _ u)
  | inr l =>
    cases Nat.lt_or_eq_of_le l with
    | inr e => exact e.symm
    | inl t => have u := Nat.mul_lt_mul_of_pos_left t ha; rw [h] at u; exact False.elim (Nat.lt_irrefl _ u)

theorem bound {d n : Nat} (hn : 0 < n) (h : d ∣ n) : d ≤ n := by
  obtain ⟨k, e⟩ := h
  cases k with
  | zero => rw [e] at hn; exact False.elim (Nat.lt_irrefl _ hn)
  | succ k => rw [e, Nat.mul_succ]; exact Nat.le_add_left _ _

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => total f i + f (i+1)

theorem total_eq {f g : Nat → Nat} {n : Nat}
    (h : ∀ i, 0 < i → i ≤ n → f i = g i) : total f n = total g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change total f n + f (n+1) = total g n + g (n+1)
    rw [ih (fun i a b => h i a (Nat.le.step b)), h _ (Nat.succ_pos _) (Nat.le_refl _)]

theorem total_add (f g : Nat → Nat) (n : Nat) :
    total (fun i => f i + g i) n = total f n + total g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change total _ n + (f (n+1) + g (n+1)) = total f n + f (n+1) + (total g n + g (n+1))
    rw [ih, Nat.add_assoc, Nat.add_left_comm (total g n), Nat.add_assoc]

theorem total_mul (a : Nat) (f : Nat → Nat) (n : Nat) :
    total (fun i => a * f i) n = a * total f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change total _ n + a * f (n+1) = a * (total f n + f (n+1))
    rw [ih, Nat.left_distrib]

theorem total_zero {f : Nat → Nat} {n : Nat} :
    total f n = 0 ↔ ∀ i, 0 < i → i ≤ n → f i = 0 := by
  induction n with
  | zero => exact ⟨fun _ i a b => False.elim (Nat.not_lt_of_le b a), fun _ => rfl⟩
  | succ n ih =>
    change total f n + f (n+1) = 0 ↔ _
    constructor
    · intro e i a b
      cases Nat.lt_or_eq_of_le b with
      | inl l => exact ih.mp (Nat.le_antisymm (e ▸ Nat.le_add_right _ _) (Nat.zero_le _)) i a (Nat.le_of_lt_succ l)
      | inr l => rw [l]; exact Nat.le_antisymm (e ▸ Nat.le_add_left _ _) (Nat.zero_le _)
    · intro h
      rw [ih.mpr (fun i a b => h i a (Nat.le.step b)), h _ (Nat.succ_pos _) (Nat.le_refl _)]

def hit (d n k : Nat) := if d*k = n then 1 else 0

theorem spike (k n : Nat) (hk : 0 < k) (l : k ≤ n) :
    total (fun i => if i = k then 1 else 0) n = 1 := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_of_le l hk)
  | succ n ih =>
    change total _ n + (if n+1 = k then 1 else 0) = 1
    cases Nat.lt_or_eq_of_le l with
    | inl h => rw [ite_eq_right (fun (e : n+1=k) => Nat.lt_irrefl _ (e ▸ h : k < k)), ih (Nat.le_of_lt_succ h)]
    | inr h =>
      rw [ite_eq_left h.symm, total_zero.mpr (fun i _ b => ite_eq_right (fun (e : i=k) =>
        Nat.not_lt_of_le b (show n < i from (e.trans h).symm ▸ Nat.lt_succ_self n)))]

def indicator (n d : Nat) := total (hit d n) n

theorem yes {n d : Nat} (hn : 0 < n) (hd : 0 < d) (h : d ∣ n) :
    indicator n d = 1 := by
  obtain ⟨k, e⟩ := h
  have hk : 0 < k := by
    cases k with
    | zero => rw [e] at hn; exact hn
    | succ k => exact Nat.succ_pos _
  unfold indicator
  refine Eq.trans (total_eq ?_) (spike k n hk (bound hn ⟨d, e.trans (Nat.mul_comm _ _)⟩))
  intro i _ _
  unfold hit
  rw [e]
  cases Nat.decEq i k with
  | isTrue t => rw [t, ite_eq_left rfl, ite_eq_left rfl]
  | isFalse t => rw [ite_eq_right (fun (u : d*i=d*k) => t (cancel hd u)), ite_eq_right t]

theorem no {n d : Nat} (h : ¬ d ∣ n) : indicator n d = 0 :=
  total_zero.mpr (fun i _ _ => ite_eq_right (fun e => h ⟨i, e.symm⟩))

def sigma (r n : Nat) := total (fun d => indicator n d * d^r) n
theorem splitDvd {n : Nat} (hn : 0 < n) (d : Nat) : d ∣ n ∨ ¬ d ∣ n := by
  suffices ∀ k, (∃ i, d*i = n) ∨ (∀ i, i ≤ k → d*i ≠ n) by
    cases this n with
    | inl h => obtain ⟨i,e⟩ := h; exact .inl ⟨i,e.symm⟩
    | inr h =>
      right
      intro u
      obtain ⟨i,e⟩ := u
      exact h i (bound hn ⟨d,e.trans (Nat.mul_comm _ _)⟩) e.symm
  intro k
  induction k with
  | zero =>
    right
    intro i l e
    rw [Nat.le_antisymm l (Nat.zero_le _)] at e
    rw [← e] at hn; exact Nat.lt_irrefl _ hn
  | succ k ih =>
    cases ih with
    | inl h => exact .inl h
    | inr h =>
      cases Nat.decEq (d*(k+1)) n with
      | isTrue e => exact .inl ⟨_,e⟩
      | isFalse e =>
        right
        intro i l
        cases Nat.lt_or_eq_of_le l with
        | inl t => exact h i (Nat.le_of_lt_succ t)
        | inr t => rw [t]; exact e

theorem shift (f : Nat → Nat) (n : Nat) :
    total f (n+1) = f 1 + total (fun i => f (i+1)) n := by
  induction n with
  | zero => exact Nat.zero_add _
  | succ n ih =>
    change total f (n+1) + f (n+2) = f 1 + (total _ n + f (n+2))
    rw [ih, Nat.add_assoc]

def inner (n : Nat) (f : Nat → Nat) :=
  total (fun i => indicator n (i+1) * f (i+1)) (n-2)

theorem endpoints (r n : Nat) (hn : 2 ≤ n) :
    sigma r n = 1 + inner n (fun d => d^r) + n^r := by
  obtain ⟨a,e⟩ := exists_add_of_le hn
  rw [Nat.add_comm] at e
  rw [e]
  have one : (1:Nat)^r = 1 := by
    induction r with
    | zero => rfl
    | succ r ih => rw [pow_succ', ih]
  let f := fun d => indicator (a+2) d * d^r
  change total f (a+1) + f (a+2) = _
  rw [shift]
  unfold f inner
  rw [yes (Nat.succ_pos _) (Nat.succ_pos _) (Nat.one_dvd _),
    yes (Nat.succ_pos _) (Nat.succ_pos _) ⟨1,(Nat.mul_one _).symm⟩, one, Nat.one_mul,
    Nat.one_mul, add_sub_cancel']

theorem inner_linear (n a b : Nat) (f g : Nat → Nat) :
    inner n (fun d => a*f d + b*g d) = a*inner n f + b*inner n g := by
  unfold inner
  rw [← total_mul, ← total_mul, ← total_add]
  apply total_eq
  intro i _ _
  rw [Nat.left_distrib, mul_left_comm', mul_left_comm' _ b]

def IsPrimeNat (n : Nat) := 2 ≤ n ∧ ∀ d, 1 < d → d < n → ¬ d ∣ n

theorem detects (n : Nat) (hn : 2 ≤ n) (f : Nat → Nat)
    (pos : ∀ d, 1 < d → d < n → 0 < f d) :
    inner n f = 0 ↔ IsPrimeNat n := by
  obtain ⟨a,e⟩ := exists_add_of_le hn
  rw [Nat.add_comm] at e
  have hp : 0 < n := Nat.le_trans (Nat.succ_pos 1) hn
  unfold inner
  constructor
  · intro h
    refine ⟨hn, ?_⟩
    intro d l u v
    cases d with
    | zero => exact False.elim (Nat.not_lt_of_le (Nat.zero_le _) l)
    | succ i =>
      have t : i ≤ n-2 := by rw [e, add_sub_cancel']; rw [e] at u; exact Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ u)
      have z := total_zero.mp h i (Nat.le_of_succ_le_succ l) t
      rw [yes hp (Nat.succ_pos _) v, Nat.one_mul] at z
      exact Nat.not_lt_of_le (Nat.le_of_eq z) (pos _ l u)
  · intro h
    apply total_zero.mpr
    intro i l u
    rw [e, add_sub_cancel'] at u
    have t : i+1 < n := by rw [e]; exact Nat.succ_le_succ (Nat.succ_le_succ u)
    rw [no (h.2 _ (Nat.succ_le_succ l) t), Nat.zero_mul]


/-! ## Scaled coefficients and their positive summands -/

def factor (n : Nat) := n*n - n + 1
def w6 (n d : Nat) := d * (factor n - d*d)
def wk (r n d : Nat) := d^r * (d*d - 1) * (n*n - d*d)
def b6Scaled (n : Nat) := factor n * sigma 1 n - sigma 3 n
def higher (r n : Nat) := (n*n+1)*sigma (r+2) n - (n*n*sigma r n + sigma (r+4) n)
def bkScaled (m n : Nat) := higher (2*m+1) n

theorem square_le {d n : Nat} (h : d ≤ n) : d*d ≤ n*n := Nat.mul_le_mul h h

theorem gap {d n : Nat} (h : d < n) : d*d < factor n := by
  obtain ⟨a,e⟩ := exists_add_of_le h
  have t : d*d + n ≤ n*n := by
    rw [e]
    apply Nat.le.intro (k := d + 2*d*a + a + a*a)
    exact RExpr.nf [d, a] (X 0*X 0+(X 0+1+X 1)+(X 0+2*X 0*X 1+X 1+X 1*X 1)) ((X 0+1+X 1)*(X 0+1+X 1)) rfl
  obtain ⟨b,u⟩ := exists_add_of_le t
  unfold factor
  rw [u, Nat.add_right_comm (d*d), add_sub_cancel']
  exact Nat.succ_le_succ (Nat.le_add_right _ _)

theorem diff_pos {a b : Nat} (h : a < b) : 0 < b-a := by
  obtain ⟨k,e⟩ := exists_add_of_le h
  rw [e, Nat.succ_eq_add_one, Nat.add_assoc, add_sub_cancel_left']
  rw [Nat.add_comm]; exact Nat.succ_pos _

theorem w6_pos {d n : Nat} (l : 1 < d) (u : d < n) : 0 < w6 n d :=
  Nat.mul_pos (Nat.lt_trans (Nat.succ_pos _) l) (diff_pos (gap u))

theorem wk_pos (r : Nat) {d n : Nat} (l : 1 < d) (u : d < n) : 0 < wk r n d := by
  have p := Nat.lt_trans (Nat.succ_pos _) l
  have t : d ≤ d*d := by
    have h := Nat.mul_le_mul_left d p
    rw [Nat.mul_one] at h
    exact h
  exact Nat.mul_pos (Nat.mul_pos (Nat.pow_pos p) (diff_pos (Nat.lt_of_lt_of_le l t)))
    (diff_pos (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left u p)
      (by rw [Nat.mul_comm d n]; exact Nat.mul_le_mul_left n (Nat.le_of_lt u))))


theorem balance (n a b : Nat) (r s t : Nat) (w : Nat → Nat) (hn : 2 ≤ n)
    (edge : b*(1+n^s) + (1+n^t) = a*(1+n^r))
    (term : ∀ d, 1 < d → d < n → w d + (b*d^s + d^t) = a*d^r) :
    a*sigma r n - (b*sigma s n + sigma t n) = inner n w := by
  have mid : inner n w + (b*inner n (fun d => d^s) + inner n (fun d => d^t)) =
      a*inner n (fun d => d^r) := by
    unfold inner
    rw [← total_mul, ← total_mul, ← total_add, ← total_add]
    apply total_eq
    intro i l u
    have v : i+1 < n := by
      obtain ⟨j,e⟩ := exists_add_of_le hn
      rw [Nat.add_comm] at e
      rw [e, add_sub_cancel'] at u
      rw [e]; exact Nat.succ_le_succ (Nat.succ_le_succ u)
    rw [mul_left_comm' b, ← Nat.left_distrib, ← Nat.left_distrib,
      term _ (Nat.succ_le_succ l) v, mul_left_comm']
  apply Eq.symm
  apply eq_sub_of_add_eq
  rw [endpoints r n hn, endpoints s n hn, endpoints t n hn,
    Nat.add_right_comm 1 _ (n^r), Nat.add_right_comm 1 _ (n^s), Nat.add_right_comm 1 _ (n^t),
    Nat.left_distrib b, Nat.left_distrib a, ← edge, ← mid]
  generalize b*(1+n^s) = x
  generalize b*inner n (fun d => d^s) = y
  generalize 1+n^t = z
  generalize inner n (fun d => d^t) = v
  generalize inner n w = u
  exact RExpr.nf [u, x, y, z, v] (X 0+(X 1+X 2+(X 3+X 4))) (X 1+X 3+(X 0+(X 2+X 4))) rfl

theorem six_identity (n : Nat) (hn : 2 ≤ n) : b6Scaled n = inner n (w6 n) := by
  have h := balance n (factor n) 0 1 1 3 (w6 n) hn
  rw [Nat.zero_mul, Nat.zero_add, Nat.zero_mul, Nat.zero_add] at h
  apply h
  · have t : n ≤ n*n := by
      have l := Nat.mul_le_mul_left n (Nat.le_trans (Nat.succ_pos 1) hn)
      rw [Nat.mul_one] at l; exact l
    have e := sub_add_cancel' t
    change 1 + 1*n*n*n = (n*n-n+1)*(1+1*n)
    apply add_right_cancel' (c := n*(1+1*n))
    rw [← add_mul', Nat.add_right_comm (n*n-n), e]
    exact RExpr.nf [n] (1+1*X 0*X 0*X 0+X 0*(1+1*X 0)) ((X 0*X 0+1)*(1+1*X 0)) rfl
  · intro d _ l
    rw [Nat.zero_mul, Nat.zero_add]
    unfold w6
    change _ + 1*d*d*d = _ * (1*d)
    rw [Nat.one_mul, mul_assoc', ← Nat.left_distrib, sub_add_cancel' (Nat.le_of_lt (gap l)), Nat.mul_comm]

theorem high_identity (r n : Nat) (hn : 2 ≤ n) : higher r n = inner n (wk r n) := by
  apply balance n (n*n+1) (n*n) (r+2) r (r+4) _ hn
  · exact RExpr.nf [n,n^r] (X 0*X 0*(1+X 1)+(1+X 1*X 0*X 0*X 0*X 0))
      ((X 0*X 0+1)*(1+X 1*X 0*X 0)) rfl
  · intro d l u
    have t : 1 ≤ d*d := Nat.mul_pos (Nat.le_of_lt l) (Nat.le_of_lt l)
    have a := sub_add_cancel' t
    have b := sub_add_cancel' (square_le (Nat.le_of_lt u))
    unfold wk
    change d^r * _ * _ + (n*n*d^r + d^r*d*d*d*d) = (n*n+1)*(d^r*d*d)
    rw [mul_assoc' (d^r) d d, mul_assoc' (d^r*(d*d)) d d]
    generalize d^r = x
    generalize d*d = y at *
    generalize n*n = z at *
    generalize y-1 = v at *
    generalize z-y = w at *
    rw [← b, ← a]
    exact RExpr.nf [x, v, w] (X 0*X 1*X 2+((X 2+(X 1+1))*X 0+X 0*(X 1+1)*(X 1+1))) ((X 2+(X 1+1)+1)*(X 0*(X 1+1))) rfl

theorem six_detects (n : Nat) (hn : 2 ≤ n) : b6Scaled n = 0 ↔ IsPrimeNat n := by
  rw [six_identity n hn]; exact detects n hn _ (fun _ => w6_pos)

theorem higher_detects (m n : Nat) (hn : 2 ≤ n) : bkScaled m n = 0 ↔ IsPrimeNat n := by
  unfold bkScaled
  rw [high_identity _ n hn]; exact detects n hn _ (fun _ => wk_pos _)


/-! ## Splitting off powers of two -/

theorem parity (n : Nat) : ∃ k, n = 2*k ∨ n = 2*k+1 := by
  induction n with
  | zero => exact ⟨0,.inl rfl⟩
  | succ n ih =>
    obtain ⟨k,h⟩ := ih
    cases h with
    | inl e => exact ⟨k,.inr (congrArg Nat.succ e)⟩
    | inr e => exact ⟨k+1,.inl (congrArg Nat.succ e)⟩

theorem even_ne (a b : Nat) : 2*a ≠ 2*b+1 := by
  intro h
  cases Nat.le_total a b with
  | inl l => exact Nat.not_lt_of_le (Nat.mul_le_mul_left 2 l) (by rw [h]; exact Nat.lt_succ_self _)
  | inr l =>
    cases Nat.lt_or_eq_of_le l with
    | inl t => exact Nat.not_lt_of_le (Nat.mul_le_mul_left 2 t) (by rw [h]; exact Nat.lt_succ_self _)
    | inr e => rw [e] at h; exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) h.symm)

theorem same_indicator {n m d c : Nat} (hn : 0 < n) (hm : 0 < m)
    (hd : 0 < d) (hc : 0 < c) (eq : d ∣ n ↔ c ∣ m) :
    indicator n d = indicator m c := by
  cases splitDvd hn d with
  | inl h => rw [yes hn hd h, yes hm hc (eq.mp h)]
  | inr h => rw [no h, no (fun t => h (eq.mpr t))]

theorem odd_indicator {n : Nat} (hn : 0 < n) (a : Nat) :
    indicator (2*n) (2*a+1) = indicator n (2*a+1) := by
  apply same_indicator (Nat.mul_pos (Nat.succ_pos _) hn) hn (Nat.succ_pos _) (Nat.succ_pos _)
  constructor
  · intro h
    obtain ⟨k,e⟩ := h
    obtain ⟨b,t⟩ := parity k
    cases t with
    | inl j =>
      rw [j, mul_left_comm'] at e
      exact ⟨b,cancel (Nat.succ_pos _) e⟩
    | inr j =>
      have z : (2*a+1)*(2*b+1) = 2*(2*a*b+a+b)+1 :=
        RExpr.nf [a, b] ((2*X 0+1)*(2*X 1+1)) (2*(2*X 0*X 1+X 0+X 1)+1) rfl
      rw [j,z] at e
      exact False.elim (even_ne _ _ e)
  · intro h
    obtain ⟨k,e⟩ := h
    exact ⟨2*k, by rw [e,mul_left_comm']⟩

def evenIndicator (d : Nat) := indicator d 2
def oddSum (r n : Nat) := total (fun d => (1-evenIndicator d)*(indicator n d*d^r)) n

theorem pad {f : Nat → Nat} {n k : Nat} (l : n ≤ k)
    (h : ∀ i, n < i → f i = 0) : total f k = total f n := by
  induction k with
  | zero => rw [Nat.le_antisymm l (Nat.zero_le _)]
  | succ k ih =>
    cases Nat.lt_or_eq_of_le l with
    | inr e => rw [e]
    | inl t =>
      change total f k + f (k+1) = _
      rw [h _ t, ih (Nat.le_of_lt_succ t), Nat.add_zero]

theorem double_ge (n : Nat) : n ≤ 2*n := by rw [Nat.two_mul]; exact Nat.le_add_right _ _

theorem odd_double {n : Nat} (hn : 0 < n) (r : Nat) : oddSum r (2*n) = oddSum r n := by
  unfold oddSum
  refine Eq.trans (total_eq (g := fun d => (1-evenIndicator d)*(indicator n d*d^r)) ?_)
    (pad (double_ge n) ?_)
  · intro i l _
    obtain ⟨a,h⟩ := parity i
    cases h with
    | inl e =>
      unfold evenIndicator
      rw [yes l (Nat.succ_pos _) ⟨a,e⟩]
      exact (Nat.zero_mul _).trans (Nat.zero_mul _).symm
    | inr e => rw [e,odd_indicator hn]
  · intro i t
    rw [no (fun (h : i ∣ n) => Nat.not_lt_of_le (bound hn h) t), Nat.zero_mul, Nat.mul_zero]

theorem odd_base (r a : Nat) : oddSum r (2*a+1) = sigma r (2*a+1) := by
  apply total_eq
  intro i _ _
  have h : ¬ 2 ∣ i ∨ ¬ i ∣ 2*a+1 := by
    cases splitDvd (Nat.succ_pos (2*a)) i with
    | inr v => exact .inr v
    | inl v =>
      left
      intro u
      obtain ⟨k,e⟩ := v
      obtain ⟨b,t⟩ := u
      rw [t,mul_assoc'] at e
      exact even_ne _ _ e.symm
  cases h with
  | inl u => unfold evenIndicator; rw [no u]; exact Nat.one_mul _
  | inr u => rw [no u, Nat.zero_mul, Nat.mul_zero]

theorem pair_total (f : Nat → Nat) (n : Nat) :
    total f (2*n) = total (fun i => f (2*i-1)+f (2*i)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change total f (2*n)+f (2*n+1)+f (2*n+2) = total _ n + (f (2*n+1)+f (2*n+2))
    rw [ih,Nat.add_assoc]

theorem sigma_double {n : Nat} (hn : 0 < n) (r : Nat) :
    sigma r (2*n) = oddSum r (2*n) + 2^r*sigma r n := by
  unfold sigma oddSum
  rw [pair_total, pair_total, ← total_mul, ← total_add]
  apply total_eq
  intro i hi _
  cases i with
  | zero => exact False.elim (Nat.lt_irrefl _ hi)
  | succ j =>
    have h : indicator (2*n) (2*(j+1)) = indicator n (j+1) := by
      apply same_indicator (d := 2*(j+1)) (n := 2*n) (Nat.mul_pos (Nat.succ_pos _) hn) hn (Nat.succ_pos _) hi
      constructor
      · intro v
        obtain ⟨k,e⟩ := v
        rw [mul_assoc'] at e
        exact ⟨k,cancel (Nat.succ_pos _) e⟩
      · intro v
        obtain ⟨k,e⟩ := v
        exact ⟨k,by rw [e,mul_assoc']⟩
    have t : ¬ 2 ∣ 2*j+1 := by intro v; obtain ⟨k,e⟩ := v; exact even_ne _ _ e.symm
    have e : 2*(j+1)-1 = 2*j+1 := rfl
    unfold evenIndicator
    rw [e, no t, yes (n := 2*(j+1)) (d := 2) (Nat.succ_pos _) (Nat.succ_pos _) (Nat.dvd_mul_right 2 (j+1)), h, mul_pow']
    change _ + _ = 1 * _ + 0 * _ + _
    rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero, mul_left_comm' (indicator n _)]
    rfl

def geom (x : Nat) : Nat → Nat
  | 0 => 1
  | e+1 => 1 + x*geom x e

theorem sigma_geom (r e n : Nat) :
    sigma r (2^e*(2*n+1)) = geom (2^r) e * sigma r (2*n+1) := by
  have o : ∀ j : Nat, oddSum r (2^j*(2*n+1)) = sigma r (2*n+1) := by
    intro j
    induction j with
    | zero => rw [show (2:Nat)^0 = 1 from rfl, Nat.one_mul, odd_base]
    | succ j ih =>
      rw [pow_succ',Nat.mul_comm _ 2, mul_assoc',odd_double (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.succ_pos _)), ih]
  induction e with
  | zero => rw [show (2:Nat)^0 = 1 from rfl, Nat.one_mul]; exact (Nat.one_mul _).symm
  | succ e ih =>
    have t := o (e+1)
    rw [pow_succ' 2 e, Nat.mul_comm _ 2, mul_assoc'] at t ⊢
    rw [sigma_double (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.succ_pos _)), t, ih]
    change _ = (1+2^r*geom (2^r) e)*_
    rw [add_mul',Nat.one_mul,mul_assoc']

theorem two_sigma (r e : Nat) : sigma r (2^e) = geom (2^r) e := by
  have h := sigma_geom r e 0
  have t : sigma r 1 = 1 := by
    change 0 + indicator 1 1 * 1^r = 1
    rw [yes (Nat.succ_pos _) (Nat.succ_pos _) (Nat.one_dvd _), Nat.one_mul, Nat.zero_add]
    clear h
    induction r with
    | zero => rfl
    | succ r ih => rw [pow_succ',ih]
  change sigma r (2^e*1) = _ * sigma r 1 at h
  rw [Nat.mul_one,t,Nat.mul_one] at h
  exact h

theorem multiplicativity (r e n : Nat) :
    sigma r (2^e*(2*n+1)) = sigma r (2^e)*sigma r (2*n+1) := by
  rw [two_sigma, sigma_geom]


/-! ## Congruence without a division algorithm -/

def Cong (p a b : Nat) := ∃ u v, a+p*u = b+p*v

variable {p a b c d : Nat}

theorem reflC (p a : Nat) : Cong p a a := ⟨0,0,rfl⟩

theorem Cong.symm (h : Cong p a b) : Cong p b a := by
  obtain ⟨u,v,e⟩ := h
  exact ⟨v,u,e.symm⟩

theorem Cong.trans (h : Cong p a b) (g : Cong p b c) : Cong p a c := by
  obtain ⟨u,v,e⟩ := h
  obtain ⟨x,y,t⟩ := g
  exact ⟨u+x,y+v,by rw [Nat.left_distrib,Nat.left_distrib,← Nat.add_assoc,
    e,Nat.add_right_comm b,t,Nat.add_assoc]⟩

theorem Cong.add (h : Cong p a b) (g : Cong p c d) : Cong p (a+c) (b+d) := by
  obtain ⟨u,v,e⟩ := h
  obtain ⟨x,y,t⟩ := g
  exact ⟨u+x,v+y,by rw [Nat.left_distrib,Nat.left_distrib,Nat.add_assoc,
    Nat.add_left_comm c, ← Nat.add_assoc, e,t,Nat.add_assoc, Nat.add_left_comm (p*v), Nat.add_assoc]⟩

theorem Cong.left (h : Cong p a b) (c : Nat) : Cong p (c*a) (c*b) := by
  obtain ⟨u,v,e⟩ := h
  exact ⟨c*u,c*v,by rw [mul_left_comm' p,mul_left_comm' p,← Nat.left_distrib,← Nat.left_distrib,e]⟩

theorem Cong.right (h : Cong p a b) (c : Nat) : Cong p (a*c) (b*c) := by
  rw [Nat.mul_comm a,Nat.mul_comm b]; exact h.left c

theorem Cong.mul (h : Cong p a b) (g : Cong p c d) : Cong p (a*c) (b*d) :=
  (h.right c).trans (g.left b)

theorem Cong.pow (h : Cong p a b) (r : Nat) : Cong p (a^r) (b^r) := by
  induction r with
  | zero => exact reflC _ _
  | succ r ih => exact ih.mul h

theorem Cong.drop (h : Cong p (a+c) (b+c)) : Cong p a b := by
  obtain ⟨u,v,e⟩ := h
  rw [Nat.add_right_comm, Nat.add_right_comm b] at e
  exact ⟨u,v,add_right_cancel' e⟩

theorem Cong.dvd (h : Cong p a 0) : p ∣ a := by
  obtain ⟨u,v,e⟩ := h
  rw [Nat.zero_add] at e
  cases Nat.le_total u v with
  | inl l =>
    obtain ⟨k,t⟩ := exists_add_of_le l
    rw [t,Nat.left_distrib,Nat.add_comm] at e
    exact ⟨k,add_left_cancel' e⟩
  | inr l =>
    have z := Nat.mul_le_mul_left p l
    rw [← e] at z
    have t := Nat.le_antisymm z (Nat.le_add_left _ _)
    exact ⟨0, add_right_cancel' (t.trans (Nat.zero_add _).symm)⟩

theorem multiple (h : p ∣ a) : Cong p a 0 := by
  obtain ⟨u,e⟩ := h
  exact ⟨0,u,by rw [e,Nat.zero_add]; rfl⟩

theorem Cong.scale (h : Cong p a b) (k : Nat) : Cong (k*p) (k*a) (k*b) := by
  obtain ⟨u,v,e⟩ := h
  exact ⟨u,v,by rw [mul_assoc',mul_assoc',← Nat.left_distrib,← Nat.left_distrib,e]⟩

theorem Cong.sum {f g : Nat → Nat} (n : Nat) (h : ∀ i, Cong p (f i) (g i)) :
    Cong p (total f n) (total g n) := by
  induction n with
  | zero => exact reflC _ _
  | succ n ih => exact ih.add (h _)

theorem power_add (x i j : Nat) : x^(i+j) = x^i*x^j := by
  induction j with
  | zero => exact (Nat.mul_one _).symm
  | succ j ih => rw [← Nat.add_assoc, pow_succ',ih,pow_succ',mul_assoc']

theorem power_mul (x i j : Nat) : x^(i*j) = (x^i)^j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.mul_succ,power_add,ih]; rfl

theorem one_power (r : Nat) : (1:Nat)^r = 1 := by
  induction r with
  | zero => rfl
  | succ r ih => rw [pow_succ',ih]

def series (x : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => 1+x*series x j

theorem series_geom (x e : Nat) : series x (e+1) = geom x e := by
  induction e with
  | zero => rfl
  | succ e ih =>
    change 1+x*series x (e+1) = 1+x*geom x e
    rw [ih]

theorem series_append (x i j : Nat) :
    series x (i+j) = series x i + x^i*series x j := by
  induction i with
  | zero =>
    rw [Nat.zero_add,show x^0 = 1 from rfl,Nat.one_mul]; exact (Nat.zero_add _).symm
  | succ i ih =>
    rw [Nat.succ_add]
    change 1+x*series x (i+j) = 1+x*series x i+x^(i+1)*series x j
    rw [ih,Nat.left_distrib, pow_succ',Nat.mul_comm _ x,mul_assoc',Nat.add_assoc]

theorem blocks (x i j : Nat) : series x (i*j) = series x i * series (x^i) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.mul_succ,Nat.add_comm,series_append,ih,mul_left_comm']
    change _ = series x i*(1+x^i*series (x^i) j)
    rw [Nat.left_distrib,Nat.mul_one]

theorem series_one (h : Cong p a 1) (j : Nat) : Cong p (series a j) j := by
  induction j with
  | zero => exact reflC _ _
  | succ j ih =>
    have t := (reflC p 1).add (h.mul ih)
    rw [Nat.one_mul,Nat.add_comm 1 j] at t
    exact t

theorem mersenne_series (hp : 2^d = p+1) (r : Nat) : p ∣ series (2^r) (d*p) := by
  have t : Cong p ((2^r)^d) 1 := by
    rw [← power_mul, Nat.mul_comm, power_mul, hp]
    have h : Cong p (p+1) 1 := ⟨0,1,by rw [Nat.mul_one,Nat.add_comm 1]; rfl⟩
    have g := h.pow r
    rw [one_power] at g
    exact g
  rw [blocks]
  have z := ((series_one t p).trans (multiple (show p ∣ p from ⟨1,(Nat.mul_one _).symm⟩))).left (series (2^r) d)
  exact z.dvd

theorem nine_series (m : Nat) : 9 ∣ series (2^(2*m+1)) 6 := by
  let x := (2:Nat)^(2*m+1)
  have t : Cong 3 x 2 := by
    unfold x
    rw [pow_succ',power_mul]
    have h : Cong 3 (2^2) 1 := ⟨0,1,rfl⟩
    have g := h.pow m
    rw [one_power] at g
    exact g.right 2
  have u : 3 ∣ series x 2 := by
    have j := (reflC 3 1).add (t.right 1)
    exact (j.trans (multiple (show 3 ∣ 1+2*1 from ⟨1,rfl⟩))).dvd
  have v : 3 ∣ series (x^2) 3 :=
    ((series_one ((t.pow 2).trans (show Cong 3 (2^2) 1 from ⟨0,1,rfl⟩)) 3).trans
      (multiple ⟨1,rfl⟩)).dvd
  obtain ⟨i,e⟩ := u
  obtain ⟨j,f⟩ := v
  change 9 ∣ series x (2*3)
  rw [blocks,e,f]
  exact ⟨i*j,by exact RExpr.nf [i, j] (3*X 0*(3*X 1)) (9*(X 0*X 1)) rfl⟩


/-! Finite differences certify the two local divisibilities needed to clear
the coefficient denominators. The last differences are 6 and 120. -/

theorem step6_3 (_x : Nat) : Cong 6 (6) (0) := by
  exact ⟨0,1,rfl⟩

theorem step6_2 (x : Nat) : Cong 6 (6+6*x) (0) := by
  induction x with
  | zero => exact ⟨0,1,rfl⟩
  | succ x ih =>
    have h := ih.add (step6_3 x)
    have e : (6+6*(x+1)) + ((0)+(0)) = (0) + ((6+6*x)+(6)) :=
      RExpr.nf [x] ((6+6*(X 0+1))+((0)+(0))) ((0)+((6+6*X 0)+(6))) rfl
    have t := (reflC 6 (0)).add h
    rw [← e] at t
    exact t.drop

theorem step6_1 (x : Nat) : Cong 6 (3*x+3*x*x) (0) := by
  induction x with
  | zero => exact ⟨0,0,rfl⟩
  | succ x ih =>
    have h := ih.add (step6_2 x)
    have e : (3*(x+1)+3*(x+1)*(x+1)) + ((0)+(0)) = (0) + ((3*x+3*x*x)+(6+6*x)) :=
      RExpr.nf [x] ((3*(X 0+1)+3*(X 0+1)*(X 0+1))+((0)+(0))) ((0)+((3*X 0+3*X 0*X 0)+(6+6*X 0))) rfl
    have t := (reflC 6 (0)).add h
    rw [← e] at t
    exact t.drop

theorem step6_0 (x : Nat) : Cong 6 (x*x*x) (x) := by
  induction x with
  | zero => exact ⟨0,0,rfl⟩
  | succ x ih =>
    have h := ih.add (step6_1 x)
    have e : ((x+1)*(x+1)*(x+1)) + ((x)+(0)) = ((x+1)) + ((x*x*x)+(3*x+3*x*x)) :=
      RExpr.nf [x] (((X 0+1)*(X 0+1)*(X 0+1))+((X 0)+(0))) (((X 0+1))+((X 0*X 0*X 0)+(3*X 0+3*X 0*X 0))) rfl
    have t := (reflC 6 ((x+1))).add h
    rw [← e] at t
    exact t.drop

theorem step24_5 (_x : Nat) : Cong 24 (120) (0) := by
  exact ⟨0,5,rfl⟩

theorem step24_4 (x : Nat) : Cong 24 (240+120*x) (0) := by
  induction x with
  | zero => exact ⟨0,10,rfl⟩
  | succ x ih =>
    have h := ih.add (step24_5 x)
    have e : (240+120*(x+1)) + ((0)+(0)) = (0) + ((240+120*x)+(120)) :=
      RExpr.nf [x] ((240+120*(X 0+1))+((0)+(0))) ((0)+((240+120*X 0)+(120))) rfl
    have t := (reflC 24 (0)).add h
    rw [← e] at t
    exact t.drop

theorem step24_3 (x : Nat) : Cong 24 (144+180*x+60*x*x) (0) := by
  induction x with
  | zero => exact ⟨0,6,rfl⟩
  | succ x ih =>
    have h := ih.add (step24_4 x)
    have e : (144+180*(x+1)+60*(x+1)*(x+1)) + ((0)+(0)) = (0) + ((144+180*x+60*x*x)+(240+120*x)) :=
      RExpr.nf [x] ((144+180*(X 0+1)+60*(X 0+1)*(X 0+1))+((0)+(0))) ((0)+((144+180*X 0+60*X 0*X 0)+(240+120*X 0))) rfl
    have t := (reflC 24 (0)).add h
    rw [← e] at t
    exact t.drop

theorem step24_2 (x : Nat) : Cong 24 (24+64*x+60*x*x+20*x*x*x) (0) := by
  induction x with
  | zero => exact ⟨0,1,rfl⟩
  | succ x ih =>
    have h := ih.add (step24_3 x)
    have e : (24+64*(x+1)+60*(x+1)*(x+1)+20*(x+1)*(x+1)*(x+1)) + ((0)+(0)) = (0) + ((24+64*x+60*x*x+20*x*x*x)+(144+180*x+60*x*x)) :=
      RExpr.nf [x] ((24+64*(X 0+1)+60*(X 0+1)*(X 0+1)+20*(X 0+1)*(X 0+1)*(X 0+1))+((0)+(0))) ((0)+((24+64*X 0+60*X 0*X 0+20*X 0*X 0*X 0)+(144+180*X 0+60*X 0*X 0))) rfl
    have t := (reflC 24 (0)).add h
    rw [← e] at t
    exact t.drop

theorem step24_1 (x : Nat) : Cong 24 (2*x+7*x*x+10*x*x*x+5*x*x*x*x) (0) := by
  induction x with
  | zero => exact ⟨0,0,rfl⟩
  | succ x ih =>
    have h := ih.add (step24_2 x)
    have e : (2*(x+1)+7*(x+1)*(x+1)+10*(x+1)*(x+1)*(x+1)+5*(x+1)*(x+1)*(x+1)*(x+1)) + ((0)+(0)) = (0) + ((2*x+7*x*x+10*x*x*x+5*x*x*x*x)+(24+64*x+60*x*x+20*x*x*x)) :=
      RExpr.nf [x] ((2*(X 0+1)+7*(X 0+1)*(X 0+1)+10*(X 0+1)*(X 0+1)*(X 0+1)+5*(X 0+1)*(X 0+1)*(X 0+1)*(X 0+1))+((0)+(0))) ((0)+((2*X 0+7*X 0*X 0+10*X 0*X 0*X 0+5*X 0*X 0*X 0*X 0)+(24+64*X 0+60*X 0*X 0+20*X 0*X 0*X 0))) rfl
    have t := (reflC 24 (0)).add h
    rw [← e] at t
    exact t.drop

theorem step24_0 (x : Nat) : Cong 24 (x*x*x*x*x) (x*x*x) := by
  induction x with
  | zero => exact ⟨0,0,rfl⟩
  | succ x ih =>
    have h := ih.add (step24_1 x)
    have e : ((x+1)*(x+1)*(x+1)*(x+1)*(x+1)) + ((x*x*x)+(0)) = ((x+1)*(x+1)*(x+1)) + ((x*x*x*x*x)+(2*x+7*x*x+10*x*x*x+5*x*x*x*x)) :=
      RExpr.nf [x] (((X 0+1)*(X 0+1)*(X 0+1)*(X 0+1)*(X 0+1))+((X 0*X 0*X 0)+(0))) (((X 0+1)*(X 0+1)*(X 0+1))+((X 0*X 0*X 0*X 0*X 0)+(2*X 0+7*X 0*X 0+10*X 0*X 0*X 0+5*X 0*X 0*X 0*X 0))) rfl
    have t := (reflC 24 ((x+1)*(x+1)*(x+1))).add h
    rw [← e] at t
    exact t.drop


theorem swap_sum (f : Nat → Nat → Nat) (n m : Nat) :
    total (fun i => total (f i) m) n = total (fun j => total (fun i => f i j) n) m := by
  induction n with
  | zero => exact (total_zero.mpr (fun _ _ _ => rfl)).symm
  | succ n ih =>
    change total _ n + total (f (n+1)) m = total (fun j => total (fun i => f i j) n + f (n+1) j) m
    rw [ih, total_add]

theorem rectangle (n a : Nat) :
    a*sigma 1 n = total (fun i => total (fun j => hit i n j * (a*i)) n) n := by
  unfold sigma
  rw [← total_mul]
  apply total_eq
  intro i _ _
  change a*(total (hit i n) n * (1*i)) = _
  rw [Nat.one_mul,mul_left_comm',Nat.mul_comm (total _ _),← total_mul]
  exact total_eq (fun _ _ _ => Nat.mul_comm _ _)

theorem symmetry6 (n : Nat) : Cong 6 (n*n*sigma 1 n) (n*sigma 1 n) := by
  rw [rectangle,rectangle,swap_sum (fun i j => hit i n j * (n*i))]
  apply Cong.sum
  intro i
  apply Cong.sum
  intro j
  unfold hit
  rw [Nat.mul_comm j i]
  cases Nat.decEq (i*j) n with
  | isFalse h => rw [ite_eq_right h,Nat.zero_mul,Nat.zero_mul]; exact reflC _ _
  | isTrue h =>
    rw [ite_eq_left h,Nat.one_mul,Nat.one_mul,← h]
    have e : i*j*(i*j)*i = i*i*i*(j*j) :=
      RExpr.nf [i, j] (X 0*X 1*(X 0*X 1)*X 0) (X 0*X 0*X 0*(X 1*X 1)) rfl
    rw [e,mul_assoc' i j j]
    exact (step6_0 i).right _

theorem sigma_shift (r n : Nat) (h : ∀ i : Nat, Cong p (i^(r+2)) (i^r)) :
    Cong p (sigma (r+2) n) (sigma r n) :=
  Cong.sum n (fun i => (h i).left (indicator n i))

theorem shift6 (r n : Nat) : Cong 6 (sigma (r+1+2) n) (sigma (r+1) n) := by
  apply sigma_shift
  intro i
  rw [Nat.add_assoc,power_add i r,pow_succ' i r]
  change Cong 6 (i^r*(1*i*i*i)) _
  rw [Nat.one_mul]
  exact (step6_0 i).left _

theorem shift24 (r n : Nat) : Cong 24 (sigma (r+3+2) n) (sigma (r+3) n) := by
  apply sigma_shift
  intro i
  rw [Nat.add_assoc,power_add i r,power_add i r 3]
  change Cong 24 (i^r*(1*i*i*i*i*i)) (i^r*(1*i*i*i))
  rw [Nat.one_mul]
  exact (step24_0 i).left _


theorem Cong.difference (h : Cong p a b) : p ∣ a-b := by
  cases Nat.le_total b a with
  | inl l =>
    apply Cong.dvd
    apply Cong.drop (c := b)
    rw [sub_add_cancel' l,Nat.zero_add]; exact h
  | inr l =>
    obtain ⟨k,e⟩ := exists_add_of_le l
    rw [e,Nat.add_comm]
    have z : ∀ x y : Nat, x-(y+x) = 0 := by
      intro x y
      induction x with
      | zero => exact Nat.zero_sub _
      | succ x ih => rw [← Nat.add_assoc,Nat.succ_sub_succ]; exact ih
    rw [z]; exact ⟨0,rfl⟩

theorem integral6 (n : Nat) (hn : 0 < n) : 6 ∣ b6Scaled n := by
  apply Cong.difference
  refine Cong.trans ?_ (shift6 0 n).symm
  apply Cong.drop (c := n*sigma 1 n)
  rw [← add_mul']
  have l := Nat.mul_le_mul_left n hn
  rw [Nat.mul_one] at l
  unfold factor
  rw [Nat.add_right_comm,sub_add_cancel' l,add_mul',Nat.one_mul,Nat.add_comm]
  exact (reflC _ _).add (symmetry6 n)

theorem integral24 (r n : Nat) (h : 4 ∣ n*n) : 24 ∣ higher (r+1) n := by
  obtain ⟨k,e⟩ := h
  apply Cong.difference
  rw [add_mul',Nat.one_mul,e,Nat.mul_comm 4,mul_assoc',mul_assoc' k]
  exact (((shift6 r n).scale 4).left k).add (shift24 r n).symm

theorem scale_sum {x y z : Nat} (hx : p ∣ x) (hy : p ∣ y) (hz : p ∣ z) (n : Nat) :
    p ∣ (n+1)*y - (n*x+z) :=
  Cong.difference (((multiple hy).left (n+1)).trans
    (((multiple hx).left n).add (multiple hz)).symm)

theorem thirds (n : Nat) : ∃ k, n = 3*k ∨ n = 3*k+1 ∨ n = 3*k+2 := by
  induction n with
  | zero => exact ⟨0,.inl rfl⟩
  | succ n ih =>
    obtain ⟨k,h⟩ := ih
    cases h with
    | inl e => exact ⟨k,.inr (.inl (congrArg Nat.succ e))⟩
    | inr h =>
      cases h with
      | inl e => exact ⟨k,.inr (.inr (congrArg Nat.succ e))⟩
      | inr e => exact ⟨k+1,.inl (congrArg Nat.succ e)⟩

theorem strip2 (h : ¬ 2 ∣ p) (t : p ∣ 2*a) : p ∣ a := by
  obtain ⟨k,e⟩ := parity p
  cases e with
  | inl v => exact False.elim (h ⟨k,v⟩)
  | inr v =>
    have g : Cong p (a+k*(2*a)) (0+k*(2*a)) := by
      rw [Nat.zero_add]
      refine (multiple (show p ∣ a+k*(2*a) from ⟨a,?_⟩)).trans ((multiple t).left k).symm
      rw [v]
      exact RExpr.nf [a, k] (X 0+X 1*(2*X 0)) ((2*X 1+1)*X 0) rfl
    exact g.drop.dvd

theorem strip3 (h : ¬ 3 ∣ p) (t : p ∣ 3*a) : p ∣ a := by
  obtain ⟨k,e⟩ := thirds p
  cases e with
  | inl v => exact False.elim (h ⟨k,v⟩)
  | inr v =>
    cases v with
    | inl v =>
      have g : Cong p (a+k*(3*a)) (0+k*(3*a)) := by
        rw [Nat.zero_add]
        refine (multiple (show p ∣ a+k*(3*a) from ⟨a,?_⟩)).trans ((multiple t).left k).symm
        rw [v]
        exact RExpr.nf [a, k] (X 0+X 1*(3*X 0)) ((3*X 1+1)*X 0) rfl
      exact g.drop.dvd
    | inr v =>
      have g : Cong p (a+p*a) (0+p*a) := by
        rw [Nat.zero_add]
        refine Cong.trans ?_ (multiple (Nat.dvd_mul_right _ _)).symm
        rw [v,show a+(3*k+2)*a = (k+1)*(3*a) from ?_]
        · exact (multiple (p := 3*k+2) (by rw [← v]; exact t)).left _
        · exact RExpr.nf [a, k] (X 0+(3*X 1+2)*X 0) ((X 1+1)*(3*X 0)) rfl
      exact g.drop.dvd

/-- Exact divisibility of a rational coefficient with denominator D. -/
def DivCoeff (p D x : Nat) := ∃ q, x = D*(p*q)

def strength (p : Nat) := if p = 3 then 9 else p

theorem clear_den (hp : IsPrimeNat p) (l : 3 ≤ p) (k : Nat)
    (hx : (2^k*3) ∣ a) (t : strength p ∣ a) : DivCoeff p (2^k*3) a := by
  have h : ¬ 2 ∣ p := hp.2 2 (Nat.succ_pos 0 |> Nat.succ_le_succ) l
  have hs : ¬ 2 ∣ strength p := by
    unfold strength
    cases Nat.decEq p 3 with
    | isFalse u => rw [ite_eq_right u]; exact h
    | isTrue u =>
      rw [ite_eq_left u]
      intro v
      obtain ⟨i,e⟩ := v
      exact even_ne i 4 e.symm
  obtain ⟨b,e⟩ := hx
  rw [e,mul_assoc'] at t
  have strip : ∀ j : Nat, strength p ∣ 2^j*(3*b) → strength p ∣ 3*b := by
    intro j
    induction j with
    | zero => rw [show (2:Nat)^0 = 1 from rfl,Nat.one_mul]; exact id
    | succ j ih =>
      rw [pow_succ',Nat.mul_comm _ 2,mul_assoc']
      exact fun u => ih (strip2 hs u)
  have u := strip k t
  have v : p ∣ b := by
    unfold strength at u
    cases Nat.lt_or_eq_of_le l with
    | inl g =>
      rw [ite_eq_right (fun (w : p=3) => Nat.lt_irrefl _ (w ▸ g : 3 < 3))] at u
      exact strip3 (hp.2 3 (Nat.succ_le_succ (Nat.succ_pos _)) g) u
    | inr g =>
      rw [ite_eq_left g.symm] at u
      obtain ⟨i,w⟩ := u
      rw [← g]
      exact ⟨i,cancel (Nat.succ_pos 2) (w.trans (mul_assoc' 3 3 i))⟩
  obtain ⟨q,w⟩ := v
  exact ⟨q,by rw [e,w]⟩


def repairedIndex (d p n : Nat) := 2^(d*p)*n + 2^(d*p-1)

theorem exp_bound (hp : 2^d = p+1) (l : 3 ≤ p) : 2 ≤ d*p := by
  cases d with
  | zero =>
    have h : 0 = p := Nat.succ.inj hp
    rw [← h] at l
    exact False.elim (Nat.not_lt_of_le l (Nat.succ_pos _))
  | succ d =>
    have t := Nat.mul_le_mul (Nat.succ_pos d) l
    exact Nat.le_trans (Nat.le.step (Nat.le_refl 2)) t

theorem index_eq (hp : 2^d = p+1) (l : 3 ≤ p) (n : Nat) :
    repairedIndex d p n = 2^(d*p-1)*(2*n+1) := by
  have u := sub_add_cancel' (Nat.le_trans (Nat.succ_pos 1) (exp_bound hp l))
  unfold repairedIndex
  rw [Nat.left_distrib, Nat.mul_one, ← mul_assoc', ← pow_succ', u]

theorem repaired_sigma (hp : 2^d = p+1) (l : 3 ≤ p) (n r : Nat) :
    p ∣ sigma r (repairedIndex d p n) := by
  rw [index_eq hp l, sigma_geom, ← series_geom,
    sub_add_cancel' (Nat.le_trans (Nat.succ_pos 1) (exp_bound hp l))]
  exact ((multiple (mersenne_series hp r)).right _ |>.trans
    (by rw [Nat.zero_mul]; exact reflC _ _)).dvd

theorem strong_sigma (hp : 2^d = p+1) (l : 3 ≤ p) (n m : Nat) :
    strength p ∣ sigma (2*m+1) (repairedIndex d p n) := by
  unfold strength
  cases Nat.decEq p 3 with
  | isFalse t => rw [ite_eq_right t]; exact repaired_sigma hp l _ _
  | isTrue t =>
    rw [ite_eq_left t,index_eq hp l,sigma_geom,← series_geom,
      sub_add_cancel' (Nat.le_trans (Nat.succ_pos 1) (exp_bound hp l))]
    have u : d = 2 := by
      rw [t] at hp
      cases d with
      | zero => contradiction
      | succ d =>
        cases d with
        | zero => contradiction
        | succ d =>
          cases d with
          | zero => rfl
          | succ d =>
            have h := Nat.mul_le_mul (Nat.pow_pos (a := 2) (n := d) (Nat.succ_pos _)) (Nat.le_refl 8)
            have w : 2^(d+3) = 2^d*8 := power_add 2 d 3
            rw [← w,hp] at h
            exact False.elim (Nat.not_lt_of_le h (by decide))
    rw [u,t]
    obtain ⟨k,e⟩ := nine_series m
    rw [show 2*3 = 6 from rfl,e,mul_assoc']
    exact Nat.dvd_mul_right _ _

def AllWeights (p n : Nat) :=
  DivCoeff p 6 (b6Scaled n) ∧ ∀ m, DivCoeff p 24 (bkScaled m n)

theorem repaired (hp : 2^d = p+1) (l : 3 ≤ p) (prime : IsPrimeNat p) (n : Nat) :
    AllWeights p (repairedIndex d p n) := by
  have hn : 0 < repairedIndex d p n := by
    rw [index_eq hp l]; exact Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.succ_pos _)
  have even : 4 ∣ repairedIndex d p n * repairedIndex d p n := by
    obtain ⟨k,e⟩ := exists_add_of_le (exp_bound hp l)
    rw [Nat.add_comm] at e
    rw [index_eq hp l,e,show k+2-1 = k+1 from rfl,pow_succ',Nat.mul_comm _ 2,mul_assoc' 2 (2^k)]
    generalize 2^k*(2*n+1) = x
    refine ⟨x*x,?_⟩
    exact RExpr.nf [x] (2*X 0*(2*X 0)) (4*(X 0*X 0)) rfl
  constructor
  · apply clear_den prime l 1 (integral6 _ hn)
    exact Cong.difference (((multiple (strong_sigma hp l n 0)).left _).trans
      (multiple (strong_sigma hp l n 1)).symm)
  · intro m
    apply clear_den prime l 3 (integral24 (2*m) _ even)
    exact scale_sum (strong_sigma hp l n m) (strong_sigma hp l n (m+1))
      (strong_sigma hp l n (m+2)) _

theorem scan_prime (n : Nat) (hn : 2 ≤ n) (h : inner n (fun _ => 1) = 0) : IsPrimeNat n :=
  (detects n hn _ (fun _ _ _ => Nat.succ_pos _)).mp h

theorem repaired_three (n : Nat) : AllWeights 3 (2^6*n+2^5) :=
  repaired (d := 2) rfl (Nat.le_refl _) (scan_prime 3 (by decide) rfl) n

theorem repaired_seven (n : Nat) : AllWeights 7 (2^21*n+2^20) :=
  repaired (d := 3) rfl (by decide) (scan_prime 7 (by decide) rfl) n



/-! ## Integer algebra via differences of naturals -/

abbrev delta := Int.subNatNat

theorem diag (x y k : Nat) : delta (x+k) (y+k) = delta x y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change delta (x+k+1) (y+k+1) = _
    unfold delta Int.subNatNat at *
    rw [Nat.succ_sub_succ,Nat.succ_sub_succ]; exact ih

theorem dpos (x : Nat) : delta x 0 = Int.ofNat x := by
  unfold delta Int.subNatNat
  rw [Nat.zero_sub]; rfl

theorem dneg (x : Nat) : delta 0 x = Int.negOfNat x := by cases x <;> rfl

theorem reprI (x : Int) : ∃ i j, x = delta i j := by
  cases x with
  | ofNat n => exact ⟨n,0,(dpos n).symm⟩
  | negSucc n => exact ⟨0,n+1,rfl⟩

theorem reduce_pair (P : Nat → Nat → Prop) (l : ∀ x, P x 0) (r : ∀ y, P 0 y)
    (step : ∀ x y, P x y → P (x+1) (y+1)) (x y : Nat) : P x y := by
  induction x generalizing y with
  | zero => exact r _
  | succ x ih =>
    cases y with
    | zero => exact l _
    | succ y => exact step _ _ (ih y)

theorem izadd (x : Int) : 0 + x = x := by
  cases x with
  | ofNat n => exact congrArg Int.ofNat (Nat.zero_add n)
  | negSucc n => exact dneg (n+1)

theorem izmul (x : Int) : 0 * x = 0 := by
  cases x with
  | ofNat n => exact congrArg Int.ofNat (Nat.zero_mul n)
  | negSucc n => exact congrArg Int.negOfNat (Nat.zero_mul (n+1))

theorem delta_add (i j k l : Nat) :
    delta i j + delta k l = delta (i+k) (j+l) := by
  induction i, j using reduce_pair generalizing k l with
  | step i j ih =>
    rw [diag i j 1,Nat.succ_add,Nat.succ_add,diag _ _ 1,ih]
  | l i =>
    induction k, l using reduce_pair with
    | step k l ih => rw [diag k l 1,Nat.add_succ,Nat.add_succ,diag (i+k) (0+l) 1,ih]
    | l k => rw [dpos,dpos,dpos]; rfl
    | r l =>
      rw [dpos,dneg,Nat.zero_add]
      cases l with
      | zero => exact (dpos i).symm
      | succ => rfl
  | r j =>
    induction k, l using reduce_pair with
    | step k l ih => rw [diag k l 1,Nat.add_succ,Nat.add_succ,diag (0+k) (j+l) 1,ih]
    | l k =>
      rw [dneg,dpos,Nat.zero_add]
      cases j with
      | zero => rw [← dpos k]; exact izadd _
      | succ => rfl
    | r l =>
      rw [dneg,dneg,dneg]
      cases j with
      | zero => rw [Nat.zero_add]; exact izadd _
      | succ j =>
        cases l with
        | zero => exact Int.add_zero _
        | succ l => rw [Nat.succ_add]; rfl

theorem delta_mul (i j k l : Nat) :
    delta i j * delta k l = delta (i*k+j*l) (i*l+j*k) := by
  induction i, j using reduce_pair generalizing k l with
  | step i j ih =>
    rw [diag i j 1,ih,Nat.succ_mul,Nat.succ_mul,Nat.succ_mul,Nat.succ_mul]
    have shuffle (a b c d : Nat) : a+b+(c+d) = a+c+(b+d) := by
      rw [Nat.add_assoc,Nat.add_left_comm b,Nat.add_assoc]
    rw [shuffle (i*k),shuffle (i*l),Nat.add_comm l k,diag]
  | l i =>
    rw [dpos,Nat.zero_mul,Nat.zero_mul,Nat.add_zero,Nat.add_zero]
    induction k, l using reduce_pair with
    | step k l ih => rw [diag k l 1,ih,Nat.mul_succ,Nat.mul_succ,diag]
    | l k => rw [Nat.mul_zero,dpos,dpos]; rfl
    | r l =>
      rw [Nat.mul_zero,dneg,dneg]
      cases l <;> rfl
  | r j =>
    rw [dneg,Nat.zero_mul,Nat.zero_mul,Nat.zero_add,Nat.zero_add]
    induction k, l using reduce_pair with
    | step k l ih => rw [diag k l 1,ih,Nat.mul_succ,Nat.mul_succ,diag]
    | l k =>
      rw [Nat.mul_zero,dpos,dneg]
      cases j with
      | zero => rw [Nat.zero_mul]; exact izmul _
      | succ => rfl
    | r l =>
      rw [Nat.mul_zero,dneg,dpos]
      cases j with
      | zero => rw [Nat.zero_mul]; exact izmul _
      | succ => cases l <;> rfl

theorem iassoc (x y z : Int) : x+y+z = x+(y+z) := by
  obtain ⟨i,j,rfl⟩ := reprI x
  obtain ⟨k,l,rfl⟩ := reprI y
  obtain ⟨m,n,rfl⟩ := reprI z
  rw [delta_add,delta_add,delta_add,delta_add,Nat.add_assoc,Nat.add_assoc]

theorem idist (x y z : Int) : x*(y+z) = x*y+x*z := by
  obtain ⟨i,j,rfl⟩ := reprI x
  obtain ⟨k,l,rfl⟩ := reprI y
  obtain ⟨m,n,rfl⟩ := reprI z
  have shuffle (a b c d : Nat) : a+b+(c+d) = a+c+(b+d) := by
    rw [Nat.add_assoc,Nat.add_left_comm b,Nat.add_assoc]
  rw [delta_add,delta_mul,delta_mul,delta_mul,delta_add,
      Nat.left_distrib,Nat.left_distrib,Nat.left_distrib,Nat.left_distrib,
      shuffle (i*k) (i*m),shuffle (i*l) (i*n)]

theorem imcomm (x y : Int) : x*y = y*x := by
  obtain ⟨i,j,rfl⟩ := reprI x
  obtain ⟨k,l,rfl⟩ := reprI y
  rw [delta_mul,delta_mul,Nat.mul_comm k i,Nat.mul_comm l j,
      Nat.mul_comm k j,Nat.mul_comm l i,Nat.add_comm (j*k)]

theorem complement (s : Int) : s+(1-s) = 1 := by
  rw [Int.sub_eq_add_neg]
  change s+(delta 1 0 + -s) = delta 1 0
  cases s with
  | ofNat n =>
    change Int.ofNat n + (delta 1 0 + Int.negOfNat n) = _
    rw [← dpos n,← dneg n,delta_add,delta_add,Nat.add_comm n, Nat.zero_add,Nat.zero_add]
    have h := diag 1 0 n
    rw [Nat.zero_add] at h
    exact h
  | negSucc n =>
    change Int.negOfNat (n+1) + (delta 1 0 + Int.ofNat (n+1)) = _
    rw [← dneg (n+1),← dpos (n+1),delta_add,delta_add,Nat.zero_add]
    have h := diag 1 0 (n+1)
    rw [Nat.zero_add] at h
    exact h

/-! ## Denominator-cleared SOS partitions -/

/-- Horner form of the sum of powers from 0 through r. -/
def geometric (s : Int) : Nat → Int
  | 0 => 1
  | r+1 => 1 + s * geometric s r

/-- Summing the first r geometric sums counts s^i exactly r-i times for i < r. -/
def weighted (s : Int) : Nat → Int
  | 0 => 0
  | r+1 => geometric s r + weighted s r

theorem partition (r : Nat) (s : Int) :
    geometric s r + (1-s)*weighted s r = Int.ofNat (r+1) := by
  induction r with
  | zero => rw [weighted,Int.mul_zero,Int.add_zero]; rfl
  | succ r ih =>
    rw [geometric,weighted,idist,iassoc,← iassoc (s * geometric s r),
        imcomm s,imcomm (1-s) (geometric s r),← idist,complement,
        imcomm _ 1,Int.one_mul,ih]
    exact congrArg Int.ofNat (Nat.add_comm 1 (r+1))

/-- The descending coefficients in Horner form. -/
theorem weighted_step (r : Nat) (s : Int) :
    weighted s (r+1) = Int.ofNat (r+1) + s * weighted s r := by
  induction r with
  | zero => rw [weighted,weighted,Int.mul_zero,Int.add_zero]; rfl
  | succ r ih =>
    rw [weighted,geometric]
    refine (congrArg (fun t => (1+s*geometric s r)+t) ih).trans ?_
    rw [weighted,idist]
    have swap (x y : Int) : x+y = y+x := by
      obtain ⟨i,j,rfl⟩ := reprI x
      obtain ⟨k,l,rfl⟩ := reprI y
      rw [delta_add,delta_add,Nat.add_comm i,Nat.add_comm j]
    rw [iassoc,← iassoc (s * geometric s r),swap (s * geometric s r),
        iassoc (Int.ofNat _),← iassoc]
    exact congrArg (fun t => Int.ofNat t + (s*geometric s r + s*weighted s r))
      (Nat.add_comm 1 (r+1))

/-- Degree four on the two-dimensional ball, with denominator 3. -/
theorem ball_two (x y : Int) :
    let s := x*x + y*y
    (1 + s*(1+s)) + (1-s)*(2+s) = 3 := by
  let s := x*x + y*y
  have h := partition 2 s
  rw [weighted_step,weighted_step,weighted,Int.mul_zero,Int.add_zero,
      geometric,geometric,geometric] at h
  have u : s * 1 = s := (imcomm s 1).trans (Int.one_mul _)
  change (1+s*(1+s*1)) + (1-s)*(2+s*1) = 3 at h
  rw [u] at h
  exact h

def boxFactor (r : Nat) (z : Int) :=
  geometric (z*z) r + (1-z*z)*weighted (z*z) r

def boxProduct (r : Nat) : List Int → Int
  | [] => 1
  | z :: zs => boxProduct r zs * boxFactor r z

theorem box_tensor (r : Nat) (zs : List Int) :
    boxProduct r zs = Int.ofNat ((r+1)^zs.length) := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    rw [boxProduct,ih,boxFactor,partition]
    rfl

theorem box_three (x y z : Int) :
    boxFactor 3 x * boxFactor 3 y * boxFactor 3 z = 64 := by
  unfold boxFactor
  rw [partition,partition,partition]
  rfl

end PDQ
