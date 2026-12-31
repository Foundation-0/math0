import Init

/-!
Binary Pauli propagation, CSS measurement order, and circuit distance.

All wire sets are parameters. A list enumerating the wires is supplied for
sums and weights. Count each wire once. The CSS network uses the two
triangular directions X ancilla to data and data to Z ancilla. Measurements
are represented by their binary flips. Global Pauli phase has no effect.
-/
namespace FaultTolerantCircuit

abbrev Vec (Q : Type) := Q → Bool
variable {Q X Z S A B : Type}

def zeroVec : Vec Q := fun _ => false
def add (a b : Vec Q) : Vec Q := fun q => a q ^^ b q
def unitAt [DecidableEq Q] (q : Q) : Vec Q := fun i => decide (i = q)
def toggle [DecidableEq Q] (v : Vec Q) (q : Q) (b : Bool) : Vec Q :=
  fun i => v i ^^ (decide (i = q) && b)

theorem add_zero (a : Vec Q) : add a zeroVec = a := by
  funext i
  simp [add, zeroVec]

theorem add_self (a : Vec Q) : add a a = zeroVec := by
  funext i
  simp [add, zeroVec]

theorem add_comm (a b : Vec Q) : add a b = add b a := by
  funext i
  exact Bool.xor_comm _ _

theorem add_assoc (a b c : Vec Q) : add (add a b) c = add a (add b c) := by
  funext i
  exact Bool.xor_assoc _ _ _

theorem toggle_false [DecidableEq Q] (a : Vec Q) (i : Q) :
    toggle a i false = a := by
  funext j
  simp [toggle]

theorem toggle_true [DecidableEq Q] (a : Vec Q) (i : Q) :
    toggle a i true = add a (unitAt i) := by
  funext j
  simp [toggle, add, unitAt]

theorem toggle_comm [DecidableEq Q] (a : Vec Q) (i j : Q) (b c : Bool) :
    toggle (toggle a i b) j c = toggle (toggle a j c) i b := by
  funext k
  exact Bool.xor_right_comm _ _ _

theorem toggle_twice [DecidableEq Q] (a : Vec Q) (i : Q) (b c : Bool) :
    toggle a i (b ^^ c) = toggle (toggle a i b) i c := by
  funext k
  simp only [toggle, Bool.and_xor_distrib_left, Bool.xor_assoc]

def parity (n : Nat) : Bool := decide (n % 2 = 1)

theorem parity_add (n m : Nat) : parity (n + m) = (parity n ^^ parity m) := by
  unfold parity
  rw [Nat.add_mod]
  rcases Nat.mod_two_eq_zero_or_one n with h|h <;>
    rcases Nat.mod_two_eq_zero_or_one m with k|k <;> rw [h,k] <;> decide

theorem parity_false (n : Nat) : parity n = false ↔ n % 2 = 0 := by
  simp [parity]

def sumBits (a : Vec Q) : List Q → Bool
  | [] => false
  | i :: l => a i ^^ sumBits a l

theorem sum_add (a b : Vec Q) (l : List Q) :
    sumBits (add a b) l = (sumBits a l ^^ sumBits b l) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [sumBits, ih, add]
    rw [Bool.xor_assoc, Bool.xor_left_comm (b i), ← Bool.xor_assoc]

theorem sum_unit [DecidableEq Q] (i : Q) (l : List Q) :
    sumBits (unitAt i) l = parity (l.count i) := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    rw [sumBits, ih, List.count_cons, parity_add, Bool.xor_comm]
    by_cases e : q = i <;> simp [unitAt, e, parity]

theorem count_one [DecidableEq Q] {i : Q} {l : List Q} (h : l.Nodup)
    (m : i ∈ l) : l.count i = 1 := by
  induction l with
  | nil => simp at m
  | cons j l ih =>
    obtain ⟨hn, hl⟩ := List.nodup_cons.mp h
    rw [List.count_cons]
    by_cases e : j = i
    · subst j
      simp [List.count_eq_zero.mpr hn]
    · simp [e, ih hl (by simpa [Ne.symm e] using m)]

structure Pauli (Q : Type) where
  x : Vec Q
  z : Vec Q

def product (p r : Pauli Q) : Pauli Q := ⟨add p.x r.x, add p.z r.z⟩
def localForm (p r : Pauli Q) : Vec Q :=
  fun i => (p.x i && r.z i) ^^ (p.z i && r.x i)
def symp (l : List Q) (p r : Pauli Q) : Bool := sumBits (localForm p r) l

theorem symp_add (l : List Q) (p r u : Pauli Q) :
    symp l (product p r) u = (symp l p u ^^ symp l r u) := by
  unfold symp
  rw [← sum_add]
  congr 1
  funext i
  simp only [localForm, product, add, Bool.and_xor_distrib_right]
  rw [Bool.xor_assoc, Bool.xor_left_comm (r.x i && u.z i), ← Bool.xor_assoc]

theorem symp_comm (l : List Q) (p r : Pauli Q) :
    symp l p r = symp l r p := by
  unfold symp
  congr 1
  funext i
  simp only [localForm]
  rw [Bool.xor_comm, Bool.and_comm (p.z i), Bool.and_comm (p.x i)]

theorem symp_self (l : List Q) (p : Pauli Q) : symp l p p = false := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change (localForm p p i ^^ symp l p p) = false
    simp [ih, localForm, Bool.and_comm]

section Gates
variable [DecidableEq Q]

def cnot (c t : Q) (p : Pauli Q) : Pauli Q :=
  ⟨toggle p.x t (p.x c), toggle p.z c (p.z t)⟩
def xAt (q : Q) : Pauli Q := ⟨unitAt q, zeroVec⟩
def zAt (q : Q) : Pauli Q := ⟨zeroVec, unitAt q⟩

theorem cnot_Xc (c t : Q) : cnot c t (xAt c) = product (xAt c) (xAt t) := by
  simp [cnot, xAt, product, add_zero, toggle_false, toggle_true, unitAt, zeroVec]

theorem cnot_Zt (c t : Q) : cnot c t (zAt t) = product (zAt t) (zAt c) := by
  simp [cnot, zAt, product, add_zero, toggle_false, toggle_true, unitAt, zeroVec]

theorem cnot_Xt {c t : Q} (h : c ≠ t) : cnot c t (xAt t) = xAt t := by
  simp [cnot, xAt, toggle_false, unitAt, zeroVec, h]

theorem cnot_Zc {c t : Q} (h : c ≠ t) : cnot c t (zAt c) = zAt c := by
  simp [cnot, zAt, toggle_false, unitAt, zeroVec, Ne.symm h]

theorem cnot_involutive {c t : Q} (h : c ≠ t) (p : Pauli Q) :
    cnot c t (cnot c t p) = p := by
  simp [cnot, toggle, h, Ne.symm h, ← toggle_twice, toggle_false]

theorem cnot_linear (c t : Q) (p r : Pauli Q) :
    cnot c t (product p r) = product (cnot c t p) (cnot c t r) := by
  simp only [cnot, product, add, Pauli.mk.injEq]
  constructor <;> funext i <;>
    simp only [add, toggle, Bool.and_xor_distrib_left, Bool.xor_assoc, Bool.xor_left_comm, Bool.xor_comm]

/-- Identical cross terms appear at the control and target. -/
private theorem local_change {c t : Q} (h : c ≠ t) (p r : Pauli Q) :
    localForm (cnot c t p) (cnot c t r) =
    add (localForm p r)
      (fun i => (unitAt c i ^^ unitAt t i) &&
        ((p.x c && r.z t) ^^ (p.z t && r.x c))) := by
  funext i
  by_cases a : i = c
  · subst i
    simp only [localForm, add, unitAt, cnot, toggle]
    simp [h, Bool.and_xor_distrib_left, Bool.and_xor_distrib_right,
      Bool.xor_left_comm, Bool.xor_comm]
  by_cases b : i = t
  · subst i
    simp only [localForm, add, unitAt, cnot, toggle]
    simp [Ne.symm h, Bool.and_xor_distrib_left, Bool.and_xor_distrib_right,
      Bool.xor_left_comm, Bool.xor_comm]
  simp [localForm, add, unitAt, cnot, toggle, a, b]

theorem cnot_symplectic {c t : Q} (h : c ≠ t) (p r : Pauli Q)
    (l : List Q) (hl : l.Nodup) (hc : c ∈ l) (ht : t ∈ l) :
    symp l (cnot c t p) (cnot c t r) = symp l p r := by
  unfold symp
  rw [local_change h, sum_add]
  cases e : ((p.x c && r.z t) ^^ (p.z t && r.x c)) with
  | false =>
    have hz : sumBits (zeroVec : Vec Q) l = false := by
      clear hl hc ht
      induction l <;> simp_all only [sumBits, zeroVec, Bool.false_xor]
    simp only [Bool.and_false]
    rw [show (fun _ : Q => false) = zeroVec from rfl, hz, Bool.xor_false]
  | true =>
    simp only [Bool.and_true]
    change (_ ^^ sumBits (add (unitAt c) (unitAt t)) l) = _
    rw [sum_add, sum_unit, sum_unit, count_one hl hc, count_one hl ht,
      Bool.xor_self, Bool.xor_false]

end Gates

/-! CSS order. Each word is in forward time order. For X flips, the
X controls are unchanged and the Z targets have no outgoing propagation.
For Z flips, exchange the names X and Z in the same chronological word. -/
inductive Gate (X Z Q : Type)
  | xc (x : X) (q : Q)
  | zc (z : Z) (q : Q)

abbrev Word (X Z Q : Type) := List (Gate X Z Q)

def site : Gate X Z Q → Q
  | .xc _ q | .zc _ q => q

def swapGate : Gate X Z Q → Gate Z X Q
  | .xc x q => .zc x q
  | .zc z q => .xc z q

def dual (s : Word X Z Q) : Word Z X Q := s.map swapGate

def xSites [DecidableEq X] (x : X) : Word X Z Q → List Q
  | [] => []
  | .xc y q :: s => if y = x then q :: xSites x s else xSites x s
  | .zc _ _ :: s => xSites x s

def zSites [DecidableEq Z] (z : Z) : Word X Z Q → List Q
  | [] => []
  | .xc _ _ :: s => zSites z s
  | .zc w q :: s => if w = z then q :: zSites z s else zSites z s

theorem zSites_dual [DecidableEq X] (x : X) (s : Word X Z Q) :
    zSites x (dual s) = xSites x s := by
  induction s with
  | nil => rfl
  | cons g s ih =>
    change zSites x (swapGate g :: dual s) = _
    cases g <;> simp only [swapGate, zSites, xSites, ih]

theorem zSites_append [DecidableEq Z] (z : Z) (s t : Word X Z Q) :
    zSites z (s ++ t) = zSites z s ++ zSites z t := by
  induction s with
  | nil => rfl
  | cons g s ih =>
    cases g with
    | xc => exact ih
    | zc w q => by_cases h : w = z <;> simp [zSites, h, ih]

theorem zSites_mem [DecidableEq Z] (z : Z) {q : Q} {s : Word X Z Q}
    (h : q ∈ zSites z s) : q ∈ s.map site := by
  induction s with
  | nil => simp [zSites] at h
  | cons g s ih =>
    simp only [List.map_cons, List.mem_cons]
    cases g with
    | xc => exact Or.inr (ih h)
    | zc w r =>
      by_cases e : w = z
      · simp [zSites, e] at h
        exact h.imp id ih
      · exact Or.inr (ih (by simpa [zSites, e] using h))

section CSS
variable [DecidableEq X] [DecidableEq Z] [DecidableEq Q]

/-- Target flip of check z, omitting its unchanged initial target bit.
The two recursions are precisely data XOR control, and target XOR data. -/
def readout : Word X Z Q → Vec X → Vec Q → Vec Z
  | [], _, _, _ => false
  | .xc x q :: s, a, d, z => readout s a (toggle d q (a x)) z
  | .zc w q :: s, a, d, z => (decide (w = z) && d q) ^^ readout s a d z

def Extracts (s : Word X Z Q) : Prop :=
  ∀ (a : Vec X) (d : Vec Q) (z : Z), readout s a d z = sumBits d (zSites z s)

def overlap : List Q → List Q → Nat
  | [], _ => 0
  | q :: l, r => r.count q + overlap l r

/-- Pairs of gates at a common datum with X strictly earlier in the word. -/
def ordered (x : X) (z : Z) : Word X Z Q → Nat
  | [] => 0
  | .xc y q :: s =>
      (if y = x then (zSites z s).count q else 0) + ordered x z s
  | .zc _ _ :: s => ordered x z s

private theorem overlap_cons (l : List Q) (q : Q) (r : List Q) :
    overlap l (q :: r) = l.count q + overlap l r := by
  induction l with
  | nil => simp [overlap]
  | cons t l ih =>
    simp only [overlap, List.count_cons, ih]
    by_cases h : t = q
    · subst t
      omega
    · simp [h, Ne.symm h]
      omega

theorem two_orders (s : Word X Z Q) (x : X) (z : Z) :
    ordered x z s + ordered z x (dual s) = overlap (xSites x s) (zSites z s) := by
  induction s with
  | nil => rfl
  | cons g s ih =>
    change _ + ordered z x (swapGate g :: dual s) = _
    cases g with
    | xc y q =>
      by_cases e : y = x <;>
        simp only [swapGate, xSites, zSites, ordered, e, ite_true, ite_false, overlap] <;>
        omega
    | zc w q =>
      by_cases e : w = z <;>
        simp only [swapGate, xSites, zSites, ordered, e, ite_true, ite_false,
          zSites_dual, overlap_cons] <;> omega

omit [DecidableEq X] in
theorem data_response (s : Word X Z Q) (a : Vec X) (d : Vec Q) (z : Z) (q : Q) :
    readout s a (toggle d q true) z =
      (readout s a d z ^^ parity ((zSites z s).count q)) := by
  induction s generalizing d with
  | nil => rfl
  | cons g s ih =>
    cases g with
    | xc x r =>
      simp only [readout, zSites]
      rw [toggle_comm, ih]
    | zc w r =>
      simp only [readout, ih, zSites]
      by_cases e : w = z
      · simp only [e, decide_true, Bool.true_and, ite_true, List.count_cons, parity_add]
        by_cases f : r = q <;> simp [toggle, f, parity]
      · simp [e]

/-- Exact change under toggling one X ancilla with all other bits arbitrary. -/
theorem source_response (s : Word X Z Q) (a : Vec X) (d : Vec Q) (z : Z) (x : X) :
    readout s (toggle a x true) d z = (readout s a d z ^^ parity (ordered x z s)) := by
  induction s generalizing d with
  | nil => rfl
  | cons g s ih =>
    cases g with
    | xc y q =>
      simp only [readout, ih, ordered]
      by_cases e : y = x
      · subst y
        simp only [toggle, decide_true, Bool.true_and, ite_true, parity_add]
        rw [toggle_twice, data_response, Bool.xor_assoc]
      · simp [toggle, e]
    | zc w q => simp only [readout, ordered, ih, Bool.xor_assoc]

omit [DecidableEq X] in
private theorem quiet_controls (s : Word X Z Q) (a : Vec X) (d : Vec Q) (z : Z)
    (h : ∀ x q, Gate.xc x q ∈ s → a x = false) :
    readout s a d z = sumBits d (zSites z s) := by
  induction s with
  | nil => rfl
  | cons g s ih =>
    have e := ih (fun x q hm => h x q (List.mem_cons_of_mem _ hm))
    cases g with
    | xc y q => simp [readout, zSites, h y q (by simp), toggle_false, e]
    | zc w q => by_cases hw : w = z <;> simp [readout, zSites, hw, e, sumBits]

private theorem quiet_if_even (s : Word X Z Q) (d : Vec Q) (z : Z)
    (h : ∀ x, ordered x z s % 2 = 0) (a : Vec X) (xs : List X)
    (covers : ∀ x q, Gate.xc x q ∈ s → a x = true → x ∈ xs) :
    readout s a d z = sumBits d (zSites z s) := by
  induction xs generalizing a with
  | nil =>
    apply quiet_controls
    intro x q g
    cases e : a x with
    | false => rfl
    | true => exact False.elim (List.not_mem_nil (covers x q g e))
  | cons y xs ih =>
    cases e : a y with
    | false =>
      apply ih a
      intro x q g hx
      rcases List.mem_cons.mp (covers x q g hx) with he|he
      · subst x
        simp [e] at hx
      · exact he
    | true =>
      rw [← Bool.xor_false (readout _ _ _ _), ← (parity_false _).mpr (h y),
        ← source_response]
      apply ih
      intro x q g hx
      by_cases k : x = y
      · simp [toggle, k, e] at hx
      · exact (List.mem_cons.mp (covers x q g (by simpa [toggle, k] using hx))).resolve_left k

theorem extracts_iff (s : Word X Z Q) :
    Extracts s ↔ ∀ x z, ordered x z s % 2 = 0 := by
  constructor
  · intro h x z
    have e := source_response s zeroVec zeroVec z x
    rw [h, h] at e
    apply (parity_false _).mp
    apply (Bool.xor_right_inj (x := sumBits zeroVec (zSites z s))).mp
    rw [Bool.xor_false, ← e]
  · intro h a d z
    let f : Gate X Z Q → Option X
      | .xc x _ => some x
      | .zc _ _ => none
    apply quiet_if_even s d z (fun x => h x z) a (s.filterMap f)
    exact fun x q hx _ => List.mem_filterMap.mpr ⟨.xc x q, hx, rfl⟩

end CSS

section Ticks
variable [DecidableEq X] [DecidableEq Z] [DecidableEq Q]

def Simultaneous (ts : List (Word X Z Q)) : Prop :=
  ∀ t ∈ ts, (t.map site).Nodup

/-- Count shared data at strictly separated ticks. When each matrix entry
is scheduled once, each shared site contributes at most one. -/
def earlier (x : X) (z : Z) : List (Word X Z Q) → Nat
  | [] => 0
  | t :: ts =>
      overlap (xSites x t) (zSites z ts.flatten) + earlier x z ts

theorem ordered_append (x : X) (z : Z) (s t : Word X Z Q) :
    ordered x z (s ++ t) =
      ordered x z s + overlap (xSites x s) (zSites z t) + ordered x z t := by
  induction s with
  | nil => simp [ordered, xSites, overlap]
  | cons g s ih =>
    cases g with
    | zc => exact ih
    | xc y q =>
      by_cases e : y = x <;>
        simp only [List.cons_append, ordered, xSites, e, ite_true, ite_false,
          zSites_append, List.count_append, overlap, ih] <;> omega

theorem no_ties (x : X) (z : Z) (t : Word X Z Q) (h : (t.map site).Nodup) :
    ordered x z t = 0 := by
  induction t with
  | nil => rfl
  | cons g t ih =>
    rw [List.map_cons, List.nodup_cons] at h
    cases g with
    | zc => exact ih h.2
    | xc y q =>
      have hc : (zSites z t).count q = 0 :=
        List.count_eq_zero.mpr (fun hm => h.1 (zSites_mem z hm))
      simp [ordered, hc, ih h.2]

theorem earlier_eq_ordered (ts : List (Word X Z Q)) (h : Simultaneous ts) (x : X) (z : Z) :
    earlier x z ts = ordered x z ts.flatten := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have ht : Simultaneous ts := fun a ha => h a (List.mem_cons_of_mem _ ha)
    rw [earlier, List.flatten_cons, ordered_append, no_ties x z t (h t (by simp)),
      Nat.zero_add, ih ht]

/-- CSS orthogonality makes the two chronological directions agree in
parity. Thus one parity test is necessary and sufficient for *both*
readout equations, for all controls and all incoming data Paulis. -/
theorem css_ticks (ts : List (Word X Z Q)) (h : Simultaneous ts)
    (css : ∀ x z, overlap (xSites x ts.flatten) (zSites z ts.flatten) % 2 = 0) :
    (Extracts ts.flatten ∧ Extracts (dual ts.flatten)) ↔
      ∀ x z, earlier x z ts % 2 = 0 := by
  simp only [extracts_iff, earlier_eq_ordered ts h]
  constructor
  · exact And.left
  · intro hx
    refine ⟨hx, ?_⟩
    intro z x
    have ho := two_orders ts.flatten x z
    have ht := css x z
    have hp := hx x z
    omega

end Ticks

/-! Weight in a single CSS sector. Only the data projection is shortened
by the check row. This operation alone does not preserve a history of
detectors, which must use the original propagated columns. -/
def weight (w : List Q) (v : Vec Q) : Nat := w.countP v

theorem weight_zero (w : List Q) : weight w zeroVec = 0 := by
  exact List.countP_eq_zero.mpr (by simp [zeroVec])

theorem weight_add (w : List Q) (u v : Vec Q) :
    weight w (add u v) ≤ weight w u + weight w v := by
  unfold weight
  induction w with
  | nil => simp
  | cons q w ih =>
    simp only [List.countP_cons, add]
    by_cases hu : u q = true <;> by_cases hv : v q = true <;> simp [hu, hv] <;> omega

theorem weight_disjoint (w : List Q) (u v : Vec Q) (h : ∀ i, u i = true → v i = false) :
    weight w (add u v) = weight w u + weight w v := by
  unfold weight
  induction w with
  | nil => simp
  | cons q w ih =>
    simp only [List.countP_cons, add, ih]
    by_cases hu : u q = true
    · simp [hu, h q hu, Nat.add_right_comm]
    · simp [hu, Nat.add_assoc]

section Hook
variable [DecidableEq Q]

def mask (l : List Q) : Vec Q := fun q => parity (l.count q)

theorem mask_cons (q : Q) (l : List Q) : mask (q :: l) = add (unitAt q) (mask l) := by
  funext i
  simp only [mask, List.count_cons, parity_add, add, unitAt]
  by_cases e : q = i
  · subst q
    simp [parity, Bool.xor_comm]
  · simp [e, Ne.symm e, parity]

theorem mask_append (l r : List Q) : mask (l ++ r) = add (mask l) (mask r) := by
  funext i
  simp only [mask, List.count_append, parity_add, add]

theorem weight_unit (w : List Q) (q : Q) : weight w (unitAt q) = w.count q := by
  unfold weight
  rw [List.count_eq_countP]
  exact List.countP_congr (by simp [unitAt])

theorem weight_mask (w l : List Q) (hw : w.Nodup) (hl : l.Nodup)
    (cover : ∀ q ∈ l, q ∈ w) : weight w (mask l) = l.length := by
  induction l with
  | nil => exact weight_zero w
  | cons q l ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp hl
    obtain ⟨hq, hc⟩ := List.forall_mem_cons.mp cover
    rw [mask_cons, weight_disjoint, weight_unit, count_one hw hq, ih ht hc,
      List.length_cons, Nat.add_comm]
    intro i hi
    have eq : i = q := of_decide_eq_true hi
    subst i
    rw [mask, List.count_eq_zero.mpr hn]
    rfl

/-- Multiplication by the measured stabilizer complements a suffix to
the prefix. These are its exact two weights modulo this one generator. -/
theorem hook_weights (w l r : List Q) (hw : w.Nodup) (h : (l ++ r).Nodup)
    (cover : ∀ q ∈ l ++ r, q ∈ w) :
    weight w (mask r) = r.length ∧
    weight w (add (mask r) (mask (l ++ r))) = l.length := by
  obtain ⟨hl, hr, _⟩ := List.nodup_append.mp h
  constructor
  · exact weight_mask w r hw hr (fun q hq => cover q (List.mem_append_right l hq))
  · rw [mask_append, add_comm (mask r), add_assoc, add_self, add_zero]
    exact weight_mask w l hw hl (fun q hq => cover q (List.mem_append_left r hq))

def Shortens (w row : List Q) (e : Vec Q) : Prop :=
  ∃ v, (v = e ∨ v = add e (mask row)) ∧ weight w v ≤ row.length / 2

theorem hook_bound (w l r : List Q) (hw : w.Nodup) (h : (l ++ r).Nodup)
    (cover : ∀ q ∈ l ++ r, q ∈ w) : Shortens w (l ++ r) (mask r) := by
  obtain ⟨a, b⟩ := hook_weights w l r hw h cover
  by_cases k : r.length ≤ l.length
  · refine ⟨_, Or.inl rfl, ?_⟩
    rw [a, List.length_append]
    omega
  · refine ⟨_, Or.inr rfl, ?_⟩
    rw [b, List.length_append]
    omega

def outputData : Word X Z Q → Vec X → Vec Q → Vec Q
  | [], _, d => d
  | .xc x q :: s, a, d => outputData s a (toggle d q (a x))
  | .zc _ _ :: s, a, d => outputData s a d

theorem hook_suffix [DecidableEq X] (s : Word X Z Q) (x : X) (d : Vec Q) :
    outputData s (unitAt x) d = add d (mask (xSites x s)) := by
  induction s generalizing d with
  | nil => exact (add_zero d).symm
  | cons g s ih =>
    cases g with
    | zc => exact ih d
    | xc y q =>
      by_cases e : y = x <;>
        simp [outputData, ih, xSites, unitAt, e, toggle_true, toggle_false,
          add_assoc, mask_cons]

/-- A joint CNOT fault with a propagating ancilla component and an
optional error on the struck data wire moves the cut by zero or one
edge. Apply to the dual schedule for a propagating Z hook. -/
theorem cnot_hook [DecidableEq X] (s : Word X Z Q) (x : X)
    (w l : List Q) (q : Q) (bit : Bool) (hw : w.Nodup)
    (h : (l ++ q :: xSites x s).Nodup)
    (cover : ∀ i ∈ l ++ q :: xSites x s, i ∈ w) :
    Shortens w (l ++ q :: xSites x s)
      (outputData s (unitAt x) (toggle zeroVec q bit)) := by
  rw [hook_suffix]
  cases bit with
  | true =>
    rw [toggle_true, add_comm zeroVec, add_zero, ← mask_cons]
    exact hook_bound w l _ hw h cover
  | false =>
    rw [toggle_false, add_comm zeroVec, add_zero]
    have eq : l ++ q :: xSites x s = (l ++ [q]) ++ xSites x s := by simp
    rw [eq] at h cover ⊢
    exact hook_bound w (l ++ [q]) _ hw h cover

end Hook

/-! Unit-cost physical faults. A syndrome and a logical label can be
concatenated into one column over the disjoint union of their index sets.
Legal lists can enforce at most one fault per physical location. -/
def total (col : A → Vec S) : List A → Vec S
  | [] => zeroVec
  | a :: fs => add (col a) (total col fs)

def Undetected {D L : Type} (s : Vec (Sum D L)) : Prop :=
  (∀ j, s (.inl j) = false) ∧ (∃ j, s (.inr j) = true)

def Lower (legal : List A → Prop) (col : A → Vec S) (bad : Vec S → Prop)
    (d : Nat) : Prop :=
  ∀ fs, legal fs → bad (total col fs) → d ≤ fs.length

def maybeColumn (col : B → Vec S) : Option B → Vec S
  | none => zeroVec
  | some b => col b

theorem class_sum (f : A → Vec S) (g : B → Vec S) (rep : A → Option B)
    (h : ∀ a, f a = maybeColumn g (rep a)) (fs : List A) :
    total f fs = total g (fs.filterMap rep) := by
  induction fs with
  | nil => rfl
  | cons a fs ih =>
    rw [total, h, ih, List.filterMap_cons]
    cases rep a with
    | none => exact (add_comm _ _).trans (add_zero _)
    | some => rfl

/-- A lower bound after merging equal columns, dropping zero columns and
relaxing location restrictions is also a physical lower bound. -/
theorem distance_mono {f : A → Vec S} {g : B → Vec S} {bad : Vec S → Prop}
    {real : List A → Prop} {relaxed : List B → Prop} {d : Nat}
    (rep : A → Option B) (h : ∀ a, f a = maybeColumn g (rep a))
    (allowed : ∀ fs, real fs → relaxed (fs.filterMap rep))
    (lb : Lower relaxed g bad d) : Lower real f bad d := by
  intro fs legal hit
  rw [class_sum f g rep h] at hit
  exact Nat.le_trans (lb _ (allowed fs legal) hit) (List.length_filterMap_le rep fs)

/-- With lifts in both directions every unit-cost lower bound agrees. -/
theorem equivalent_bounds {f : A → Vec S} {g : B → Vec S} {bad : Vec S → Prop}
    {p : List A → Prop} {q : List B → Prop} (d : Nat)
    (r : A → Option B) (t : B → Option A)
    (hr : ∀ a, f a = maybeColumn g (r a)) (ht : ∀ b, g b = maybeColumn f (t b))
    (pr : ∀ fs, p fs → q (fs.filterMap r)) (pt : ∀ fs, q fs → p (fs.filterMap t)) :
    Lower p f bad d ↔ Lower q g bad d :=
  ⟨distance_mono t ht pt, distance_mono r hr pr⟩

/-- If a physical failure implies a data failure, and each projected data
error has a short representative modulo a stabilizer, the number of faults
times the maximum representative weight is at least the data distance. -/
theorem hook_distance (w : List Q) (col : A → Vec S) (data : A → Vec Q)
    (bad : Vec S → Prop) (logical : Vec Q → Prop) (legal : List A → Prop)
    (d H : Nat) (fs : List A) (ok : legal fs) (hit : bad (total col fs))
    (project : ∀ l, legal l → bad (total col l) → logical (total data l))
    (code : ∀ e, logical e → d ≤ weight w e)
    (short : ∀ a, ∃ r, weight w r ≤ H ∧
      ∀ e, logical (add (data a) e) → logical (add r e)) :
    d ≤ H * fs.length := by
  have aux : ∀ (l : List A) v, logical (add v (total data l)) →
      d ≤ weight w v + H * l.length := by
    intro l
    induction l with
    | nil =>
      intro v hv
      rw [total, add_zero] at hv
      simpa using code v hv
    | cons a l ih =>
      intro v hv
      obtain ⟨r, hr, substitute⟩ := short a
      rw [total, ← add_assoc, add_comm v, add_assoc] at hv
      have he := substitute _ hv
      rw [← add_assoc] at he
      have hi := ih _ he
      have hw := weight_add w r v
      rw [List.length_cons, Nat.mul_succ]
      omega
  have hs : logical (add zeroVec (total data fs)) := by
    rw [add_comm, add_zero]
    exact project fs ok hit
  simpa [weight_zero] using aux fs zeroVec hs

end FaultTolerantCircuit
