import Init

namespace Defect
abbrev L := List Nat
abbrev Weight := Nat → Nat
def deg (r : L) (b : Nat) := r.countP b.testBit
def hit (a : L) (i : Nat) := a.filter (fun b => b.testBit i)
def free (l : Nat) : Nat → L → L → Bool
  | 0, _, a => decide (a.length ≤ l)
  | s+1, r, a => r.all fun i => free l s (r.erase i) (hit a i)
def sum (a : L) (f : Weight) := (a.map f).sum
def score (r a : L) (f : Weight) := sum a fun b => f (deg r b)
def ones (r a : L) := score r a id
def Has (m s l n e : Nat) (a : L) : Prop :=
  a.length = n ∧ ones (List.range m) a = e ∧ free l s (List.range m) a = true
def Exact (m s l n e : Nat) : Prop :=
  (∃ a, Has m s l n e a) ∧
  ∀ a : L, a.length = n → free l s (List.range m) a = true → ones (List.range m) a ≤ e

@[simp] theorem sc (r a : L) (b : Nat) (f : Weight) :
    score r (b::a) f = f (deg r b) + score r a f := rfl
@[simp] theorem sn (r : L) (f : Weight) : score r [] f = 0 := rfl
@[simp] theorem sm (a : L) (b : Nat) (f : Weight) :
    sum (b::a) f = f b + sum a f := rfl
@[simp] theorem sz (f : Weight) : sum [] f = 0 := rfl

theorem deg_le (r : L) (b : Nat) : deg r b ≤ r.length := List.countP_le_length
theorem peel {r : L} {i b : Nat} (hi : i ∈ r) (hb : b.testBit i = true) :
    deg r b = deg (r.erase i) b + 1 := by
  unfold deg
  induction r with
  | nil => simp at hi
  | cons x xs ih =>
    by_cases h : x = i
    · subst x; simp [hb]
    rw [List.erase_cons_tail (by simpa using h), List.countP_cons,
        List.countP_cons, ih ((List.mem_cons.mp hi).resolve_left (Ne.symm h))]
    omega

theorem link {s l : Nat} {r a : L} (h : free l (s+1) r a = true)
    (i : Nat) (hi : i ∈ r) : free l s (r.erase i) (hit a i) = true :=
  List.all_eq_true.mp h i hi

theorem lin {a : L} {f g : Weight} {c d u v : Nat}
    (h : ∀ b ∈ a, c * f b + d ≤ u * g b + v) :
    c * sum a f + a.length * d ≤ u * sum a g + a.length * v := by
  induction a with
  | nil => simp
  | cons b bs ih =>
    have t := h b (by simp)
    have p := ih fun i hi => h i (by simp [hi])
    simp only [sm, List.length_cons, Nat.mul_add, Nat.add_mul, Nat.one_mul]
    omega

theorem sumAdd (a : L) (f g : Weight) :
    sum a (fun x => f x + g x) = sum a f + sum a g := by
  induction a <;> simp_all <;> omega

theorem sumScale (a : L) (c : Nat) (f : Weight) :
    sum a (fun x => c * f x) = c * sum a f := by
  induction a <;> simp_all [Nat.mul_add]

theorem sumCong {a : L} {f g : Weight} (h : ∀ i ∈ a, f i = g i) :
    sum a f = sum a g := by
  unfold sum; rw [List.map_congr_left h]

theorem sumBound {a : L} {f : Weight} {v : Nat} (h : ∀ i ∈ a, f i ≤ v) :
    sum a f ≤ a.length * v := by
  induction a with
  | nil => simp
  | cons x xs ih =>
    have p := ih fun i hi => h i (by simp [hi])
    have q := h x (by simp)
    simp only [sm, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem exchange (r a : L) (f : Nat → Weight) :
    sum r (fun i => sum (hit a i) (f i)) =
    sum a (fun b => sum r fun i => if b.testBit i then f i b else 0) := by
  induction a with
  | nil => induction r <;> simp_all [hit]
  | cons b bs ih =>
    rw [sm, ← ih, ← sumAdd]
    apply sumCong
    intro i _
    cases p : b.testBit i <;> simp [hit, p]

theorem indicator (r : L) (b x : Nat) :
    sum r (fun i => if b.testBit i then x else 0) = deg r b * x := by
  unfold deg
  induction r with
  | nil => simp
  | cons i is ih =>
    cases p : b.testBit i <;> simp [p, ih, Nat.add_mul, Nat.add_comm]

def up (f : Weight) (k : Nat) := k * f (k-1)
theorem incidence (r a : L) (f : Weight) :
    score r a (up f) = sum r (fun i => score (r.erase i) (hit a i) f) := by
  unfold score
  rw [exchange r a (fun i b => f (deg (r.erase i) b))]
  apply sumCong
  intro b _
  unfold up
  rw [← indicator]
  apply sumCong
  intro i hi
  cases p : b.testBit i with
  | false => rfl
  | true => rw [peel hi p]; simp

theorem lift {r a : L} {f : Weight} {v : Nat}
    (h : ∀ i ∈ r, score (r.erase i) (hit a i) f ≤ v) :
    score r a (up f) ≤ r.length * v := by
  rw [incidence]; exact sumBound h

def iter : Nat → Weight → Weight
  | 0, f => f
  | t+1, f => up (iter t f)
def fall (n t : Nat) := iter t (fun _ => 1) n
theorem iterEq (t k : Nat) (f : Weight) :
    iter t f k = fall k t * f (k-t) := by
  induction t generalizing k with
  | zero => simp [fall,iter]
  | succ t ih =>
    change k * iter t f (k-1) = k * fall (k-1) t * _
    rw [ih, Nat.mul_assoc, Nat.sub_sub, Nat.add_comm 1]

theorem countOne (r a : L) : score r a (fun _ => 1) = a.length := by
  induction a <;> simp_all [Nat.add_comm]

theorem capacity {l s : Nat} {r a : L} (h : free l s r a = true) :
    score r a (iter s (fun _ => 1)) ≤ fall r.length s * l := by
  induction s generalizing r a with
  | zero =>
    have u : a.length ≤ l := of_decide_eq_true h
    simpa [iter,fall,countOne] using u
  | succ t ih =>
    change score r a (up _) ≤ r.length * fall (r.length-1) t * l
    rw [Nat.mul_assoc]
    apply lift
    intro i hi
    have p := ih (link h i hi)
    rw [List.length_erase_of_mem hi] at p
    exact p

theorem single {r a : L} {l : Nat} (h : free l 1 r a = true) :
    score r a id ≤ r.length * l := by
  have e : iter 1 (fun _ => 1) = id := by funext k; simp [iter,up]
  have p := capacity h
  unfold fall at p; rwa [e] at p

-- The multiplier p and divisor d are arbitrary. Each link rounds independently.
def frac (p d k : Nat) := p*k/d
theorem rounding {l t : Nat} {r a : L} (p d : Nat)
    (h : free l (t+1) r a = true) :
    score r a (iter t (frac p d)) ≤
      fall r.length t * (p*((r.length-t)*l)/d) := by
  induction t generalizing r a with
  | zero =>
    have e := single h
    have b := Nat.mul_le_mul_left p e
    have c : d * score r a (frac p d) ≤ p * score r a id := by
      clear e b h
      induction a with
      | nil => simp
      | cons x xs ih =>
        simp only [sc, Nat.mul_add, id_eq]
        exact Nat.add_le_add (by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _) ih
    simp only [iter, fall, Nat.one_mul, Nat.sub_zero]
    by_cases hd : d = 0
    · subst d; clear h b c e; induction a <;> simp_all [frac]
    exact (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr
      (by rw [Nat.mul_comm]; exact Nat.le_trans c b)
  | succ t ih =>
    change score r a (up _) ≤ r.length * fall (r.length-1) t * _
    rw [Nat.mul_assoc]
    apply lift
    intro i hi
    have q := ih (link h i hi)
    rw [List.length_erase_of_mem hi,Nat.sub_sub, Nat.add_comm 1] at q
    exact q

theorem weighted {l t A B C D p d : Nat} {r a : L}
    (h : free l (t+1) r a = true)
    (w : ∀ k, k ≤ r.length → C*k ≤ D +
       A * fall k (t+1) + B * iter t (frac p d) k) :
    C * ones r a ≤ D * a.length + A * (fall r.length (t+1) * l) +
        B * (fall r.length t * (p*((r.length-t)*l)/d)) := by
  have e := capacity h
  have g := rounding p d h
  refine Nat.le_trans ?_ (Nat.add_le_add
    (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_left A e)) (Nat.mul_le_mul_left B g))
  clear h e g
  unfold ones
  induction a with
  | nil => simp
  | cons b bs ih =>
    have z := w _ (deg_le r b)
    unfold fall at z
    simp only [sc, id_eq, List.length_cons, Nat.mul_add, Nat.mul_one]
    omega
end Defect

namespace Defect
abbrev R := List.range 10
abbrev f₂ := iter 2 (fun _ => 1)
abbrev f₃ := iter 3 (fun _ => 1)

theorem restrict {s l : Nat} {r x a : L} (h : free l s r a = true)
    (nd : x.Nodup) (sub : x ⊆ r) : free l s x a = true := by
  induction s generalizing r x a with
  | zero => exact h
  | succ s ih =>
    apply List.all_eq_true.mpr
    intro i hi
    apply ih (link h i (sub hi)) (nd.erase i)
    intro j hj
    obtain ⟨ne,mem⟩ := nd.mem_erase_iff.mp hj
    have p := (List.perm_cons_erase (sub hi)).mem_iff.mp (sub mem)
    exact (List.mem_cons.mp p).resolve_left ne

theorem transfer {a b r : L} {l s : Nat} (h : free l s r a = true)
    (p : a.Perm b) : free l s r b = true := by
  induction s generalizing a b r with
  | zero => simpa [free,p.length_eq] using h
  | succ s ih =>
    apply List.all_eq_true.mpr
    intro i hi
    exact ih (link h i hi) (p.filter _)

theorem remove {a r : L} {l s b : Nat} (h : free l s r (b::a) = true) :
    free l s r a = true := by
  induction s generalizing r a with
  | zero => simp [free] at *; omega
  | succ s ih =>
    apply List.all_eq_true.mpr
    intro i hi
    have p := link h i hi
    cases e : b.testBit i with
    | true => apply ih; simpa [hit,e] using p
    | false => simpa [hit,e] using p

theorem move {r a : L} {b : Nat} (hb : b ∈ a) (f : Weight) :
    score r a f = f (deg r b) + score r (a.erase b) f := by
  induction a with
  | nil => simp at hb
  | cons x xs ih =>
    by_cases e : x = b
    · subst x; simp
    rw [List.erase_cons_tail (by simpa using e),sc,sc,ih ((List.mem_cons.mp hb).resolve_left (Ne.symm e))]; omega

theorem cut (a : L) {r : L} {i : Nat} (hi : i ∈ r) (hr : r.length = 10) :
    score r a f₃ = score (r.erase i) a f₃ + 3 * score (r.erase i) (hit a i) f₂ := by
  induction a with
  | nil => simp [hit]
  | cons b bs ih =>
    have e := (List.perm_cons_erase hi).countP_eq b.testBit
    rw [List.countP_cons] at e
    have t : deg (r.erase i) b < 10 := by
      have u := deg_le (r.erase i) b
      rw [List.length_erase_of_mem hi,hr] at u
      omega
    have tab : ∀ d : Fin 10, f₃ (d.val+1) = f₃ d.val + 3 * f₂ d.val := by decide
    cases w : b.testBit i with
    | false =>
      have p : deg r b = deg (r.erase i) b := by simpa [deg,w] using e
      simp [hit,w,p,ih,Nat.add_assoc] at *
    | true =>
      rw [sc,sc,peel hi w, tab ⟨_,t⟩]
      simp only [hit,List.filter_cons,w,ite_true,sc] at *
      omega

def six (k : Nat) := if k = 6 then 1 else 0
def oddSize (k : Nat) := if k = 4 ∨ k = 5 then 0 else 1

theorem budget (a : L) :
    36 * ones R a + 24 * score R a six ≤ 120*a.length + score R a f₃ ∧
    36 * ones R a + 18 * score R a oddSize ≤ 120*a.length + score R a f₃ := by
  have tab : ∀ k : Fin 11,
    36*k.val + 24*six k.val ≤ 120 + f₃ k.val ∧
    36*k.val + 18*oddSize k.val ≤ 120 + f₃ k.val := by decide
  unfold ones
  induction a with
  | nil => simp
  | cons b bs ih =>
    have h := tab ⟨_,Nat.lt_succ_of_le (show deg R b ≤ 10 from deg_le _ _)⟩
    dsimp only at h
    simp only [sc,id_eq,List.length_cons]; omega

theorem localCount {r : L} {i : Nat} (hi : i ∈ r) (a : L) (f : Weight) :
    score (r.erase i) (hit a i) (fun d => f (d+1)) ≤ score r a f := by
  induction a with
  | nil => simp [hit]
  | cons b bs ih =>
    cases e : b.testBit i with
    | true =>
      simp only [hit,List.filter_cons,e,ite_true,sc,← peel hi e] at *
      omega
    | false =>
      simp [hit,e] at *
      omega

theorem tenCap {l : Nat} {a : L} (h : free l 3 R a = true) :
    score R a f₃ ≤ 720*l := capacity h

theorem rowDiv (r a : L) (h : score r a (fun d => oddSize (d+1)) = 0) :
    score r a f₂ % 6 = 0 := by
  induction a with
  | nil => rfl
  | cons b bs ih =>
    rw [sc,Nat.add_eq_zero_iff] at h
    have q := ih h.2
    have t := h.1
    simp [oddSize] at t
    rw [sc]
    rcases (show deg r b = 3 ∨ deg r b = 4 by omega) with p|p
    · rw [show deg r b = 3 by omega,show f₂ 3 = 6 by decide]; omega
    · rw [show deg r b = 4 by omega,show f₂ 4 = 12 by decide]; omega

theorem constantSum (a : L) (v : Nat) : sum a (fun _ => v) = a.length*v := by
  induction a <;> simp_all [Nat.add_mul,Nat.add_comm]

-- The point congruence for c = 3q + 2 on ten rows.
theorem tenUpper {l q : Nat} {a : L} (h : free l 3 R a = true)
    (n : a.length + 3*q + 2 = 30*l) : ones R a ≤ 4*a.length + 2*q := by
  apply Nat.le_of_not_gt
  intro bad
  have g := tenCap h
  have b := (budget a).2
  have v : score R a oddSize = 0 := by omega
  have eq : ∀ i ∈ R, score (R.erase i) (hit a i) f₂ = 72*l := by
    intro i hi
    have p := localCount hi a oddSize
    have z := rowDiv _ _ (Nat.eq_zero_of_le_zero (Nat.le_trans p (Nat.le_of_eq v)))
    have d := capacity (link h i hi)
    have s := capacity (restrict h ((List.nodup_range).erase i) (List.erase_subset (a:=i)))
    have len : (R.erase i).length = 9 := by rw [List.length_erase_of_mem hi]; rfl
    rw [len,show fall 9 2 = 72 by decide] at d
    rw [len,show fall 9 3 = 504 by decide] at s
    change score (R.erase i) (hit a i) f₂ ≤ _ at d
    change score (R.erase i) a f₃ ≤ _ at s
    have y := cut a hi rfl
    omega
  have tot : score R a f₃ = 720*l := by
    change score R a (up f₂) = _
    rw [incidence,sumCong (g := fun _ => 72*l) eq,constantSum,show R.length = 10 by rfl]
    omega
  have hard : ∀ (xs : L), score R xs oddSize = 0 →
      36 * ones R xs = 120*xs.length + score R xs f₃ := by
    intro xs
    unfold ones
    induction xs with
    | nil => simp
    | cons x xs ih =>
      intro hx
      rw [sc,Nat.add_eq_zero_iff] at hx
      have t := ih hx.2
      have k := hx.1
      simp [oddSize] at k
      simp only [sc,id_eq,List.length_cons]
      rcases (show deg R x = 4 ∨ deg R x = 5 by omega) with e|e
      · rw [e,show f₃ 4 = 24 by decide]; omega
      · rw [e,show f₃ 5 = 60 by decide]; omega
  have last := hard a v
  omega
end Defect
