/-
Exact F_2 block-circulant CSS commutation (pure Init).

For square integer matrices A, B of size n (entries read mod 2), set
  H_X = [A | B],   H_Z = [B^T | A^T].
Then (H_X H_Z^T)_{ij} = (AB)_{ij} + (BA)_{ij}, so for ALL commuting A, B
(e.g. the commuting circulant / bivariate-bicycle pair of BB144) every entry is
2 (AB)_{ij}, i.e. H_X H_Z^T = 0 over F_2.  The block product is computed with a
genuine length-2n dot product over the concatenated rows (no restated conclusion).
-/

namespace CircCSS

def sumTo : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumTo n f + f n

theorem sumTo_congr (n : Nat) (f g : Nat → Int) (h : ∀ k, k < n → f k = g k) :
    sumTo n f = sumTo n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumTo]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

theorem sumTo_split (n m : Nat) (f : Nat → Int) :
    sumTo (n + m) f = sumTo n f + sumTo m (fun k => f (n + k)) := by
  induction m with
  | zero => simp only [Nat.add_zero, sumTo, Int.add_zero]
  | succ m ih =>
    rw [← Nat.add_assoc]
    simp only [sumTo]
    rw [ih, Int.add_assoc]

def mmul (n : Nat) (A B : Nat → Nat → Int) (i j : Nat) : Int := sumTo n (fun k => A i k * B k j)

/-- Row i of H_X = [A | B]. -/
def HX (n : Nat) (A B : Nat → Nat → Int) (i k : Nat) : Int := if k < n then A i k else B i (k - n)

/-- Row j of H_Z = [B^T | A^T]. -/
def HZ (n : Nat) (A B : Nat → Nat → Int) (j k : Nat) : Int := if k < n then B k j else A (k - n) j

/-- (H_X H_Z^T)_{ij} as a genuine dot product of length 2n. -/
def cssProd (n : Nat) (A B : Nat → Nat → Int) (i j : Nat) : Int :=
  sumTo (n + n) (fun k => HX n A B i k * HZ n A B j k)

/-- Block decomposition: (H_X H_Z^T)_{ij} = (AB)_{ij} + (BA)_{ij}. -/
theorem css_block_entry (n : Nat) (A B : Nat → Nat → Int) (i j : Nat) :
    cssProd n A B i j = mmul n A B i j + mmul n B A i j := by
  unfold cssProd mmul
  rw [sumTo_split]
  have h1 : sumTo n (fun k => HX n A B i k * HZ n A B j k) = sumTo n (fun k => A i k * B k j) := by
    apply sumTo_congr
    intro k hk
    simp only [HX, HZ, hk, ↓reduceIte]
  have h2 : sumTo n (fun k => HX n A B i (n + k) * HZ n A B j (n + k))
      = sumTo n (fun k => B i k * A k j) := by
    apply sumTo_congr
    intro k _
    have hn : ¬ (n + k < n) := Nat.not_lt.mpr (Nat.le_add_right n k)
    simp only [HX, HZ, hn, ↓reduceIte, Nat.add_sub_cancel_left]
  rw [h1, h2]

/-- Theorem E(1): for ALL commuting A, B, H_X H_Z^T = 2 AB entrywise. -/
theorem theoremE_css_commutation (n : Nat) (A B : Nat → Nat → Int)
    (hcomm : ∀ i j, mmul n A B i j = mmul n B A i j) (i j : Nat) :
    cssProd n A B i j = mmul n A B i j + mmul n A B i j := by
  rw [css_block_entry, hcomm i j]

/-- Theorem E(1), F_2 form: every entry of H_X H_Z^T vanishes mod 2. -/
theorem theoremE_css_zero_mod2 (n : Nat) (A B : Nat → Nat → Int)
    (hcomm : ∀ i j, mmul n A B i j = mmul n B A i j) (i j : Nat) :
    cssProd n A B i j % 2 = 0 := by
  rw [theoremE_css_commutation n A B hcomm i j]
  omega

/-- 3x3 circulants a = (1,1,0), b = (0,1,1): circ(c)_{ij} = c((j - i) mod 3). -/
def circ3 (c : Nat → Int) (i j : Nat) : Int := c ((j + 3 - i % 3) % 3)
def ca : Nat → Int := fun k => if k = 0 then 1 else if k = 1 then 1 else 0
def cb : Nat → Int := fun k => if k = 1 then 1 else if k = 2 then 1 else 0

/-- NonVacuity: a concrete commuting circulant pair (all 9 entries), so the
commutation hypothesis bundle of Theorem E(1) is satisfiable non-trivially. -/
theorem nonvacuity_theoremE_css_commutation :
    (mmul 3 (circ3 ca) (circ3 cb) 0 0 = mmul 3 (circ3 cb) (circ3 ca) 0 0) ∧
    (mmul 3 (circ3 ca) (circ3 cb) 0 1 = mmul 3 (circ3 cb) (circ3 ca) 0 1) ∧
    (mmul 3 (circ3 ca) (circ3 cb) 0 2 = mmul 3 (circ3 cb) (circ3 ca) 0 2) ∧
    (mmul 3 (circ3 ca) (circ3 cb) 1 0 = mmul 3 (circ3 cb) (circ3 ca) 1 0) ∧
    (mmul 3 (circ3 ca) (circ3 cb) 1 1 = mmul 3 (circ3 cb) (circ3 ca) 1 1) ∧
    (mmul 3 (circ3 ca) (circ3 cb) 1 2 = mmul 3 (circ3 cb) (circ3 ca) 1 2) ∧
    (mmul 3 (circ3 ca) (circ3 cb) 2 0 = mmul 3 (circ3 cb) (circ3 ca) 2 0) ∧
    (mmul 3 (circ3 ca) (circ3 cb) 2 1 = mmul 3 (circ3 cb) (circ3 ca) 2 1) ∧
    (mmul 3 (circ3 ca) (circ3 cb) 2 2 = mmul 3 (circ3 cb) (circ3 ca) 2 2) ∧
    cssProd 3 (circ3 ca) (circ3 cb) 0 0 = 2 := by decide

theorem nonvacuity_theoremE_css_zero_mod2 :
    (mmul 3 (circ3 ca) (circ3 cb) 0 0 = mmul 3 (circ3 cb) (circ3 ca) 0 0) ∧
    cssProd 3 (circ3 ca) (circ3 cb) 1 2 % 2 = 0 ∧ cssProd 3 (circ3 ca) (circ3 cb) 1 2 ≠ 0 := by decide

/-- Must-fail sanity (non-commuting pair): the conclusion genuinely depends on the hypothesis. -/
def na : Nat → Nat → Int := fun i j => if i = 0 ∧ j = 1 then 1 else 0
def nb : Nat → Nat → Int := fun i j => if i = 1 ∧ j = 0 then 1 else 0

theorem noncommuting_pair_odd_entry : cssProd 2 na nb 0 0 % 2 = 1 := by decide

/-! ### Genuine circulant commutation (no assumed conclusion; closes the T4c1 gap)

Circulant with Int-periodic symbol `a` (period n): `circ a i j = a (j - i)`.
We prove `(circ a)(circ b) = (circ b)(circ a)` for ALL periodic symbols by the
reindexing k -> i + j - k, built from a reflection lemma and a periodic shift lemma. -/

def circ (a : Int → Int) (i j : Nat) : Int := a ((j : Int) - (i : Int))

theorem sumTo_succ_front (n : Nat) (f : Nat → Int) :
    sumTo (n + 1) f = f 0 + sumTo n (fun k => f (k + 1)) := by
  induction n with
  | zero => simp only [sumTo, Int.zero_add, Int.add_zero]
  | succ n ih =>
    show sumTo (n + 1) f + f (n + 1) = f 0 + (sumTo n (fun k => f (k + 1)) + f (n + 1))
    rw [ih, Int.add_assoc]

/-- Periodic shift invariance: sum_{k<n} f(k+s) = sum_{k<n} f(k). -/
theorem sumTo_shift (n : Nat) (f : Int → Int) (hper : ∀ x, f (x + n) = f x) (s : Nat) :
    sumTo n (fun k => f ((k : Int) + s)) = sumTo n (fun k => f k) := by
  induction s with
  | zero => apply sumTo_congr; intro k _; simp only [Int.natCast_zero, Int.add_zero]
  | succ s ih =>
    have hfront := sumTo_succ_front n (fun k => f ((k : Int) + s))
    have hback : sumTo (n + 1) (fun k => f ((k : Int) + s))
        = sumTo n (fun k => f ((k : Int) + s)) + f ((n : Int) + s) := rfl
    have hwrap : f ((n : Int) + s) = f (((0 : Nat) : Int) + s) := by
      rw [Int.add_comm (n : Int) s, hper]
      simp only [Int.natCast_zero, Int.zero_add]
    have hcong : sumTo n (fun k => f (((k + 1 : Nat) : Int) + s))
        = sumTo n (fun k => f ((k : Int) + ((s + 1 : Nat) : Int))) := by
      apply sumTo_congr; intro k _
      have : ((k + 1 : Nat) : Int) + s = (k : Int) + ((s + 1 : Nat) : Int) := by omega
      rw [this]
    rw [← ih, ← hcong]
    rw [hfront, hwrap] at hback
    omega

/-- Reflection: sum_{k<n} f(k) = sum_{k<n} f(n-1-k). -/
theorem sumTo_reflect (n : Nat) : ∀ f : Int → Int,
    sumTo n (fun k => f k) = sumTo n (fun k => f ((n : Int) - 1 - k)) := by
  induction n with
  | zero => intro f; rfl
  | succ n ih =>
    intro f
    rw [sumTo_succ_front n (fun k => f k)]
    have h1 := ih (fun x => f (x + 1))
    have hc1 : sumTo n (fun k => f (((k + 1 : Nat) : Int))) = sumTo n (fun k => f ((k : Int) + 1)) := by
      apply sumTo_congr; intro k _; simp only [Int.natCast_add, Int.natCast_one]
    have hc2 : sumTo n (fun k => f ((n : Int) - 1 - k + 1))
        = sumTo n (fun k => f (((n + 1 : Nat) : Int) - 1 - k)) := by
      apply sumTo_congr; intro k _
      have : (n : Int) - 1 - k + 1 = ((n + 1 : Nat) : Int) - 1 - k := by omega
      rw [this]
    have hlast : f (((n + 1 : Nat) : Int) - 1 - ((n : Nat) : Int)) = f (((0 : Nat) : Int)) := by
      have : ((n + 1 : Nat) : Int) - 1 - ((n : Nat) : Int) = ((0 : Nat) : Int) := by omega
      rw [this]
    show f ((0 : Nat) : Int) + sumTo n (fun k => f (((k + 1 : Nat) : Int)))
        = sumTo n (fun k => f (((n + 1 : Nat) : Int) - 1 - k)) + f (((n + 1 : Nat) : Int) - 1 - ((n : Nat) : Int))
    rw [hc1, h1, hc2, hlast, Int.add_comm]

/-- Theorem E(1'): circulants with periodic symbols commute, for every n. -/
theorem circulant_comm (n : Nat) (a b : Int → Int)
    (ha : ∀ x, a (x + n) = a x) (hb : ∀ x, b (x + n) = b x) (i j : Nat) :
    mmul n (circ a) (circ b) i j = mmul n (circ b) (circ a) i j := by
  let f : Int → Int := fun x => a (x - i) * b ((j : Int) - x)
  have hf : ∀ x, f (x + n) = f x := by
    intro x
    show a (x + n - i) * b ((j : Int) - (x + n)) = a (x - i) * b ((j : Int) - x)
    have e1 : x + n - i = (x - i) + n := by omega
    have e2 : (j : Int) - x = ((j : Int) - (x + n)) + n := by omega
    rw [e1, ha, e2, hb]
  have hL : mmul n (circ a) (circ b) i j = sumTo n (fun k => f k) := rfl
  have hR : mmul n (circ b) (circ a) i j = sumTo n (fun k => f ((i : Int) + j - k)) := by
    apply sumTo_congr; intro k _
    show b ((k : Int) - i) * a ((j : Int) - k) = a ((i : Int) + j - k - i) * b ((j : Int) - ((i : Int) + j - k))
    have e1 : (i : Int) + j - k - i = (j : Int) - k := by omega
    have e2 : (j : Int) - ((i : Int) + j - k) = (k : Int) - i := by omega
    rw [e1, e2, Int.mul_comm]
  rw [hL, hR, sumTo_reflect n (fun x => f ((i : Int) + j - x))]
  have hc : sumTo n (fun k => f ((i : Int) + j - ((n : Int) - 1 - k)))
      = sumTo n (fun k => f ((k : Int) + ((i + j + 1 : Nat) : Int))) := by
    apply sumTo_congr; intro k _
    have e : (k : Int) + ((i + j + 1 : Nat) : Int) = ((i : Int) + j - ((n : Int) - 1 - k)) + n := by omega
    rw [e, hf]
  rw [hc, sumTo_shift n f hf]

/-- Theorem E(1''): unconditional F_2 CSS orthogonality for every circulant pair. -/
theorem theoremE_circulant_css_zero_mod2 (n : Nat) (a b : Int → Int)
    (ha : ∀ x, a (x + n) = a x) (hb : ∀ x, b (x + n) = b x) (i j : Nat) :
    cssProd n (circ a) (circ b) i j % 2 = 0 :=
  theoremE_css_zero_mod2 n (circ a) (circ b) (fun i j => circulant_comm n a b ha hb i j) i j

/-- Period-n symbol from a finite list via Int.emod. -/
def sym (n : Nat) (c : Nat → Int) : Int → Int := fun x => c (Int.toNat (x % (n : Int)))

theorem sym_periodic (n : Nat) (c : Nat → Int) : ∀ x, sym n c (x + n) = sym n c x := by
  intro x
  simp only [sym, Int.add_emod_right]

theorem nonvacuity_circulant_comm :
    sym 3 ca (2 + 3) = sym 3 ca 2 ∧
    sym 3 cb (2 + 3) = sym 3 cb 2 ∧
    mmul 3 (circ (sym 3 ca)) (circ (sym 3 cb)) 0 2 = 2 ∧
    cssProd 3 (circ (sym 3 ca)) (circ (sym 3 cb)) 0 2 = 4 := by decide

theorem nonvacuity_theoremE_circulant_css_zero_mod2 :
    sym 3 ca (2 + 3) = sym 3 ca 2 ∧
    sym 3 cb (2 + 3) = sym 3 cb 2 ∧
    cssProd 3 (circ (sym 3 ca)) (circ (sym 3 cb)) 0 2 % 2 = 0 := by decide

def caAlt : Nat → Int := fun k => if k < 3 then ca k else 99

theorem nonvacuity_sumTo_congr :
    (∀ k, k < 3 → ca k = caAlt k) ∧ ca 3 ≠ caAlt 3 ∧ sumTo 3 ca = 2 ∧ sumTo 3 caAlt = 2 := by
  decide

theorem nonvacuity_sumTo_shift : sym 3 ca (2 + 3) = sym 3 ca 2 ∧ sym 3 ca 1 = 1 := by decide

end CircCSS

#print axioms CircCSS.sumTo_congr
#print axioms CircCSS.sumTo_split
#print axioms CircCSS.css_block_entry
#print axioms CircCSS.theoremE_css_commutation
#print axioms CircCSS.theoremE_css_zero_mod2
#print axioms CircCSS.nonvacuity_theoremE_css_commutation
#print axioms CircCSS.nonvacuity_theoremE_css_zero_mod2
#print axioms CircCSS.noncommuting_pair_odd_entry
#print axioms CircCSS.sumTo_succ_front
#print axioms CircCSS.sumTo_shift
#print axioms CircCSS.sumTo_reflect
#print axioms CircCSS.circulant_comm
#print axioms CircCSS.theoremE_circulant_css_zero_mod2
#print axioms CircCSS.sym_periodic
#print axioms CircCSS.nonvacuity_circulant_comm
#print axioms CircCSS.nonvacuity_theoremE_circulant_css_zero_mod2
#print axioms CircCSS.nonvacuity_sumTo_congr
#print axioms CircCSS.nonvacuity_sumTo_shift
