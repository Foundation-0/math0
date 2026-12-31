import AbelianWalsh.Linear

/-
Character sums, orthogonality and inversion, the reduction of safety to zero integer weights, and
closure of safety under affine maps, deletion and contraction.
-/

namespace AbelianWalsh

/-! ## Characters -/

theorem chi_comm {k : Nat} (s x : V k) : chi s x = chi x s := by
  unfold chi; rw [dot_comm]

theorem chi_add_right {k : Nat} (s x y : V k) : chi s (x + y) = chi s x * chi s y := by
  unfold chi; rw [dot_add_right]; cases dot s x <;> cases dot s y <;> rfl

theorem chi_add_left {k : Nat} (s t x : V k) : chi (s + t) x = chi s x * chi t x := by
  rw [chi_comm, chi_add_right, chi_comm x s, chi_comm x t]

theorem chi_zero_left {k : Nat} (x : V k) : chi 0 x = 1 := by
  unfold chi; rw [dot_zero_left]; rfl

theorem chi_zero_right {k : Nat} (s : V k) : chi s 0 = 1 := by rw [chi_comm, chi_zero_left]

theorem chi_cases {k : Nat} (s x : V k) : chi s x = 1 ∨ chi s x = -1 := by
  unfold chi; cases dot s x
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem chi_cons {k : Nat} (b c : Bool) (s x : V k) :
    chi (cons b s) (cons c x) = (if (b && c) = true then -1 else 1) * chi s x := by
  unfold chi
  show (if ((b && c) ^^ dot s x) = true then (-1 : Int) else 1) = _
  cases (b && c) <;> cases dot s x <;> rfl

theorem chi_ff {k : Nat} (s x : V k) : chi (cons false s) (cons false x) = chi s x := by
  rw [chi_cons]; exact Int.one_mul _

theorem chi_ft {k : Nat} (s x : V k) : chi (cons false s) (cons true x) = chi s x := by
  rw [chi_cons]; exact Int.one_mul _

theorem chi_tf {k : Nat} (s x : V k) : chi (cons true s) (cons false x) = chi s x := by
  rw [chi_cons]; exact Int.one_mul _

theorem chi_tt {k : Nat} (s x : V k) : chi (cons true s) (cons true x) = -chi s x := by
  rw [chi_cons]; exact Int.neg_one_mul _

theorem chi_false_left {k : Nat} (s : V k) (b : Bool) (x : V k) :
    chi (cons false s) (cons b x) = chi s x := by
  cases b
  · exact chi_ff s x
  · exact chi_ft s x

theorem chi_false_right {k : Nat} (b : Bool) (s x : V k) :
    chi (cons b s) (cons false x) = chi s x := by
  cases b
  · exact chi_ff s x
  · exact chi_tf s x

/-! ## Sums -/

theorem isum_succ {k : Nat} (f : V (k + 1) → Int) :
    isum f = isum (fun x => f (cons false x)) + isum (fun x => f (cons true x)) := rfl

theorem isum_congr {k : Nat} {f g : V k → Int} (h : ∀ x, f x = g x) : isum f = isum g := by
  rw [show f = g from funext h]

theorem isum_add {k : Nat} (f g : V k → Int) : isum (fun x => f x + g x) = isum f + isum g := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [isum_succ, ih]; omega

theorem isum_sub {k : Nat} (f g : V k → Int) : isum (fun x => f x - g x) = isum f - isum g := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [isum_succ, ih]; omega

theorem isum_mul_left {k : Nat} (c : Int) (f : V k → Int) :
    isum (fun x => c * f x) = c * isum f := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [isum_succ, ih, Int.mul_add]

theorem isum_mul_right {k : Nat} (c : Int) (f : V k → Int) :
    isum (fun x => f x * c) = isum f * c := by
  rw [isum_congr (fun x => Int.mul_comm (f x) c), isum_mul_left, Int.mul_comm]

theorem isum_zero (k : Nat) : isum (fun _ : V k => (0 : Int)) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [isum_succ, ih]; rfl

theorem isum_eq_zero {k : Nat} {f : V k → Int} (h : ∀ x, f x = 0) : isum f = 0 := by
  rw [isum_congr h, isum_zero]

theorem isum_one (k : Nat) : isum (fun _ : V k => (1 : Int)) = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [isum_succ, ih, Int.pow_succ]; omega

theorem isum_swap {k m : Nat} (f : V k → V m → Int) :
    isum (fun x => isum (fun y => f x y)) = isum (fun y => isum (fun x => f x y)) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [isum_succ, ih, isum_add]

theorem isum_single {k : Nat} (a : V k) (f : V k → Int) :
    isum (fun x => if x = a then f x else 0) = f a := by
  induction k with
  | zero => show (if a = a then f a else 0) = f a; exact ite_eq_left rfl
  | succ k ih =>
    rw [← cons_head_tail a, isum_succ]
    generalize head a = b
    generalize tail a = a
    have same : ∀ c : Bool, isum (fun x => if cons c x = cons c a then f (cons c x) else 0) =
        f (cons c a) := by
      intro c
      refine Eq.trans (isum_congr (fun x => ?_)) (ih a (fun x => f (cons c x)))
      by_cases h : x = a
      · rw [ite_eq_left h, ite_eq_left (congrArg (cons c) h)]
      · rw [ite_eq_right h, ite_eq_right (fun e : cons c x = cons c a => h (Prod.mk.inj e).2)]
    have diff : ∀ c c' : Bool, c ≠ c' →
        isum (fun x => if cons c x = cons c' a then f (cons c x) else 0) = 0 :=
      fun c c' h => isum_eq_zero (fun x =>
        ite_eq_right (fun e : cons c x = cons c' a => h (Prod.mk.inj e).1))
    cases b
    · rw [same false, diff true false (by decide), Int.add_zero]
    · rw [same true, diff false true (by decide), Int.zero_add]

theorem isum_translate {k : Nat} (f : V k → Int) (a : V k) : isum (fun x => f (x + a)) = isum f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← cons_head_tail a]
    generalize head a = b
    generalize tail a = a
    simp only [isum_succ, add_mk]
    cases b
    · simp only [Bool.xor_false]
      rw [ih (fun x => f (cons false x)), ih (fun x => f (cons true x))]
    · simp only [Bool.xor_true, Bool.not_false, Bool.not_true]
      rw [ih (fun x => f (cons false x)), ih (fun x => f (cons true x)), Int.add_comm]

/-- Change of variables along a bijection. -/
theorem isum_bij {k : Nat} (g h : V k → V k) (gh : ∀ y, g (h y) = y) (hg : ∀ x, h (g x) = x)
    (f : V k → Int) : isum (fun x => f (g x)) = isum f := by
  have e1 : ∀ x, f (g x) = isum (fun y => if y = g x then f y else 0) :=
    fun x => (isum_single (g x) f).symm
  rw [isum_congr e1, isum_swap]
  refine isum_congr (fun y => ?_)
  refine Eq.trans (isum_congr (fun x => ?_)) (isum_single (h y) (fun _ => f y))
  by_cases hx : x = h y
  · rw [ite_eq_left hx, ite_eq_left (by rw [hx, gh])]
  · rw [ite_eq_right hx, ite_eq_right (fun e => hx (by rw [e, hg]))]

/-! ## Orthogonality and inversion -/

theorem isum_chi {k : Nat} (s : V k) : isum (chi s) = if s = 0 then (2 : Int) ^ k else 0 := by
  by_cases hs : s = 0
  · rw [ite_eq_left hs, hs, isum_congr chi_zero_left, isum_one]
  · rw [ite_eq_right hs]
    obtain ⟨y, hy⟩ := exists_dot_true hs
    have h1 := isum_translate (chi s) y
    have h2 : ∀ x, chi s (x + y) = (-1) * chi s x := by
      intro x
      rw [chi_add_right, show chi s y = -1 by unfold chi; rw [hy]; rfl, Int.mul_comm]
    rw [isum_congr h2, isum_mul_left] at h1
    omega

theorem isum_chi_mul {k : Nat} (s t : V k) :
    isum (fun x => chi s x * chi t x) = if s = t then (2 : Int) ^ k else 0 := by
  rw [isum_congr (fun x => (chi_add_left s t x).symm), isum_chi]
  by_cases h : s = t
  · rw [ite_eq_left h, ite_eq_left (add_eq_zero.2 h)]
  · rw [ite_eq_right h, ite_eq_right (add_ne_zero h)]

theorem walsh_inversion {k : Nat} (d : V k → Int) (x : V k) :
    isum (fun s => chi s x * walsh s d) = 2 ^ k * d x := by
  unfold walsh
  rw [isum_congr (fun s => (isum_mul_left (chi s x) _).symm), isum_swap]
  have h : ∀ y, isum (fun s => chi s x * (chi s y * d y)) =
      if y = x then (2 : Int) ^ k * d y else 0 := by
    intro y
    have e : ∀ s, chi s x * (chi s y * d y) = chi x s * chi y s * d y := by
      intro s; rw [chi_comm s x, chi_comm s y, Int.mul_assoc]
    rw [isum_congr e, isum_mul_right, isum_chi_mul]
    by_cases hy : y = x
    · rw [ite_eq_left hy, ite_eq_left hy.symm]
    · rw [ite_eq_right hy, ite_eq_right (Ne.symm hy), Int.zero_mul]
  rw [isum_congr h, isum_single x (fun y => (2 : Int) ^ k * d y)]

theorem two_pow_int_ne (k : Nat) : (2 : Int) ^ k ≠ 0 := Int.ne_of_gt (Int.pow_pos (by decide))

theorem eq_zero_of_walsh {k : Nat} {d : V k → Int} (h : ∀ s, walsh s d = 0) (x : V k) : d x = 0 := by
  have e := walsh_inversion d x
  rw [isum_eq_zero (fun s => by rw [h s, Int.mul_zero])] at e
  exact (Int.mul_eq_zero.1 e.symm).resolve_left (two_pow_int_ne k)

theorem walsh_add {k : Nat} (s : V k) (u v : V k → Int) :
    walsh s (fun x => u x + v x) = walsh s u + walsh s v := by
  unfold walsh
  rw [← isum_add]
  exact isum_congr (fun x => Int.mul_add _ _ _)

theorem walsh_sub {k : Nat} (s : V k) (u v : V k → Int) :
    walsh s (fun x => u x - v x) = walsh s u - walsh s v := by
  unfold walsh
  rw [← isum_sub]
  exact isum_congr (fun x => Int.mul_sub _ _ _)

theorem walsh_cons_false {k : Nat} (s : V k) (v : V (k + 1) → Int) :
    walsh (cons false s) v =
      walsh s (fun u => v (cons false u)) + walsh s (fun u => v (cons true u)) := by
  unfold walsh
  rw [isum_succ]
  congr 1
  · exact isum_congr (fun x => by rw [chi_ff])
  · exact isum_congr (fun x => by rw [chi_ft])

theorem walsh_cons_true {k : Nat} (s : V k) (v : V (k + 1) → Int) :
    walsh (cons true s) v =
      walsh s (fun u => v (cons false u)) - walsh s (fun u => v (cons true u)) := by
  unfold walsh
  rw [isum_succ, Int.sub_eq_add_neg, ← Int.neg_one_mul (isum _), ← isum_mul_left]
  congr 1
  · exact isum_congr (fun x => by rw [chi_tf])
  · exact isum_congr (fun x => by rw [chi_tt, Int.neg_mul, Int.neg_one_mul])

/-! ## The box -/

theorem box_zero {q z : Int} (hq : 0 < q) (h1 : -q < q * z) (h2 : q * z < q) : z = 0 := by
  have a : q * (-1) < q * z := by omega
  have b : q * z < q * 1 := by omega
  have a' := Int.lt_of_mul_lt_mul_left a (Int.le_of_lt hq)
  have b' := Int.lt_of_mul_lt_mul_left b (Int.le_of_lt hq)
  omega

theorem InBox.zero {k : Nat} {q : Int} {v z : V k → Int} (hq : 0 < q) (h : InBox q v z) {x : V k}
    (hv : v x = 0) : z x = 0 := by
  have := h x
  rw [hv] at this
  exact box_zero hq (by omega) (by omega)

/-! ## Safety with zero integer weights -/

theorem safe_iff_zero {k : Nat} {S : Subset k} :
    Safe k S ↔ ∀ q : Int, 0 < q → ∀ d : V k → Int, IsNull S d →
      ∃ z : V k → Int, InBox q d z ∧ IsNull S z := by
  constructor
  · intro h q hq d hd
    obtain ⟨z, hz, hn⟩ := h q hq (fun _ => 0) d hd
    refine ⟨z, fun x => ?_, fun s hs => ?_⟩
    · have := hz x
      simp only [Int.mul_zero, Int.zero_add] at this
      exact this
    · rw [hn s hs]
      exact isum_eq_zero (fun x => Int.mul_zero _)
  · intro h q hq w0 d hd
    obtain ⟨z, hz, hn⟩ := h q hq d hd
    refine ⟨fun x => w0 x + z x, fun x => ?_, fun s hs => ?_⟩
    · have := hz x
      show q * w0 x + d x - q < q * (w0 x + z x) ∧ q * (w0 x + z x) < q * w0 x + d x + q
      rw [Int.mul_add]
      exact ⟨by omega, by omega⟩
    · rw [walsh_add, hn s hs, Int.add_zero]

/-! ## The transpose of a linear map -/

/-- The transpose of an additive map for `dot`. -/
def adj {k : Nat} (g : V k → V k) (s : V k) : V k :=
  find (fun t => decide (∀ x, dot t x = dot s (g x)))

theorem adj_spec {k : Nat} {g : V k → V k} (hg : ∀ x y, g (x + y) = g x + g y) (s x : V k) :
    dot (adj g s) x = dot s (g x) := by
  have hl : Lin (fun x => dot s (g x)) := by
    intro x y
    show dot s (g (x + y)) = (dot s (g x) ^^ dot s (g y))
    rw [hg, dot_add_right]
  obtain ⟨t, ht⟩ := hl.exists_dot
  have h := find_spec (p := fun t => decide (∀ x, dot t x = dot s (g x)))
    ⟨t, decide_eq_true (fun x => (ht x).symm)⟩
  exact of_decide_eq_true h x

theorem dot_ext {k : Nat} {s t : V k} (h : ∀ x, dot s x = dot t x) : s = t := by
  by_cases e : s = t
  · exact e
  · obtain ⟨x, hx⟩ := exists_dot_true (add_ne_zero e)
    rw [dot_add_left, h x, Bool.xor_self] at hx
    exact Bool.noConfusion hx

theorem chi_adj {k : Nat} {g : V k → V k} (hg : ∀ x y, g (x + y) = g x + g y) (s x : V k) :
    chi (adj g s) x = chi s (g x) := by
  unfold chi; rw [adj_spec hg]

theorem adj_add {k : Nat} {g : V k → V k} (hg : ∀ x y, g (x + y) = g x + g y) (s t : V k) :
    adj g (s + t) = adj g s + adj g t :=
  dot_ext (fun x => by rw [dot_add_left, adj_spec hg, adj_spec hg, adj_spec hg, dot_add_left])

theorem adj_adj_inv {k : Nat} (f : LinIso k) (s : V k) : adj f.to (adj f.inv s) = s :=
  dot_ext (fun x => by rw [adj_spec f.map_add, adj_spec f.inv_add, f.inv_to])

theorem adj_inv_adj {k : Nat} (f : LinIso k) (s : V k) : adj f.inv (adj f.to s) = s :=
  dot_ext (fun x => by rw [adj_spec f.inv_add, adj_spec f.map_add, f.to_inv])

/-! ## Affine invariance -/

theorem chi_mul_cancel {k : Nat} (b x : V k) (v : Int) : chi b x * (chi b x * v) = v := by
  rcases chi_cases b x with h | h <;> rw [h] <;> omega

theorem box_sign {k : Nat} {q v z : Int} (b x : V k) (h : v - q < q * z ∧ q * z < v + q) :
    chi b x * v - q < q * (chi b x * z) ∧ q * (chi b x * z) < chi b x * v + q := by
  rcases chi_cases b x with e | e <;> rw [e]
  · rw [Int.one_mul, Int.one_mul]; exact h
  · rw [Int.neg_one_mul, Int.neg_one_mul, Int.mul_neg]
    exact ⟨by omega, by omega⟩

/-- Safety is invariant under affine changes of the channel coordinates. -/
theorem Safe.affine {k} {S : Subset k} (f : LinIso k) (b : V k) (h : Safe k S) :
    Safe k (fun x => S (f.to x + b)) := by
  rw [safe_iff_zero] at h ⊢
  intro q hq d hd
  -- the transposed coordinates
  have hg : ∀ u, adj f.to (adj f.inv u) = u := adj_adj_inv f
  have hgi : ∀ u, adj f.inv (adj f.to u) = u := adj_inv_adj f
  have key : ∀ (x : V k) (v : V k → Int),
      walsh (f.to x + b) v = walsh x (fun u => chi b (adj f.inv u) * v (adj f.inv u)) := by
    intro x v
    unfold walsh
    rw [← isum_bij (adj f.to) (adj f.inv) hg hgi
      (fun u => chi x u * (chi b (adj f.inv u) * v (adj f.inv u)))]
    refine isum_congr (fun y => ?_)
    rw [hgi, chi_add_left, chi_comm x (adj f.to y), chi_adj f.map_add, chi_comm y, Int.mul_assoc]
  have hd' : IsNull S (fun y => chi b y * d (adj f.to y)) := by
    intro t ht
    have e : f.to (f.inv (t + b)) + b = t := by rw [f.to_inv, add_right_cancel']
    have h1 := hd (f.inv (t + b)) (by
      show S (f.to (f.inv (t + b)) + b) = true
      rw [e]; exact ht)
    have h2 := key (f.inv (t + b)) (fun y => chi b y * d (adj f.to y))
    rw [e] at h2
    rw [h2, ← h1]
    unfold walsh
    refine isum_congr (fun u => ?_)
    show _ * (chi b (adj f.inv u) * (chi b (adj f.inv u) * d (adj f.to (adj f.inv u)))) = _
    rw [chi_mul_cancel, hg]
  obtain ⟨z, hz, hn⟩ := h q hq _ hd'
  refine ⟨fun u => chi b (adj f.inv u) * z (adj f.inv u), fun u => ?_, fun x hx => ?_⟩
  · have := box_sign b (adj f.inv u) (hz (adj f.inv u))
    rw [chi_mul_cancel, hg] at this
    exact this
  · rw [← key]
    exact hn _ hx

/-! ## Deletion and contraction along the first coordinate -/

theorem safe_delete {k : Nat} {T : Subset (k + 1)} (h : Safe (k + 1) T) :
    Safe k (fun x => T (cons false x) || T (cons true x)) := by
  rw [safe_iff_zero] at h ⊢
  intro q hq d hd
  have key : ∀ (c : Bool) (x : V k) (v : V (k + 1) → Int), (∀ u, v (cons true u) = 0) →
      walsh (cons c x) v = walsh x (fun u => v (cons false u)) := by
    intro c x v hv
    unfold walsh
    rw [isum_succ, isum_eq_zero (f := fun y => chi (cons c x) (cons true y) * v (cons true y))
      (fun u => by rw [hv, Int.mul_zero]), Int.add_zero]
    exact isum_congr (fun u => by rw [chi_false_right])
  let D : V (k + 1) → Int := fun y => if head y = true then 0 else d (tail y)
  have hD : IsNull T D := by
    intro s hs
    rw [← cons_head_tail s] at hs ⊢
    rw [key _ _ D (fun u => rfl)]
    refine hd (tail s) ?_
    show (T (cons false (tail s)) || T (cons true (tail s))) = true
    revert hs
    cases head s
    · intro hs; rw [hs]; rfl
    · intro hs; rw [hs, Bool.or_true]
  obtain ⟨z, hz, hn⟩ := h q hq D hD
  have h0 : ∀ u, z (cons true u) = 0 := fun u => hz.zero hq rfl
  refine ⟨fun u => z (cons false u), fun u => hz (cons false u), fun x hx => ?_⟩
  rw [Bool.or_eq_true] at hx
  rcases hx with hx | hx
  · rw [← key false x z h0]; exact hn _ hx
  · rw [← key true x z h0]; exact hn _ hx

theorem safe_contract {k : Nat} {T : Subset (k + 1)} (h : Safe (k + 1) T) :
    Safe k (fun x => T (cons false x) && T (cons true x)) := by
  rw [safe_iff_zero] at h ⊢
  intro q hq d hd
  let lift : V k → V (k + 1) := fun t => cons (T (cons false t)) t
  let D : V (k + 1) → Int := fun y => isum (fun t => walsh t d * chi (lift t) y)
  have hD0 : ∀ u, D (cons false u) = 2 ^ k * d u := by
    intro u
    rw [← walsh_inversion d u]
    refine isum_congr (fun t => ?_)
    show walsh t d * chi (cons _ t) (cons false u) = _
    rw [chi_false_right, Int.mul_comm]
  have hD : IsNull T D := by
    intro s hs
    have e : walsh s D = isum (fun t => walsh t d * isum (fun y => chi s y * chi (lift t) y)) := by
      show isum (fun y => chi s y * D y) = _
      rw [isum_congr (fun y => (isum_mul_left (chi s y) _).symm), isum_swap]
      refine isum_congr (fun t => ?_)
      rw [← isum_mul_left]
      exact isum_congr (fun y => Int.mul_left_comm _ _ _)
    rw [e]
    refine isum_eq_zero (fun t => ?_)
    rw [isum_chi_mul]
    by_cases hs' : s = lift t
    · have hP : (T (cons false t) && T (cons true t)) = true := by
        rw [hs'] at hs
        change T (cons (T (cons false t)) t) = true at hs
        cases h0 : T (cons false t)
        · rw [h0, h0] at hs; exact Bool.noConfusion hs
        · rw [h0] at hs; rw [hs]; rfl
      rw [hd t hP, Int.zero_mul]
    · rw [ite_eq_right hs', Int.mul_zero]
  have hq' : 0 < q * 2 ^ k := Int.mul_pos hq (Int.pow_pos (by decide))
  obtain ⟨z, hz, hn⟩ := h _ hq' D hD
  refine ⟨fun u => z (cons false u), fun u => ?_, fun x hx => ?_⟩
  · have := hz (cons false u)
    rw [hD0] at this
    have hp : (0 : Int) < 2 ^ k := Int.pow_pos (by decide)
    have e1 : (2 : Int) ^ k * d u - q * 2 ^ k = 2 ^ k * (d u - q) := by
      rw [Int.mul_sub, Int.mul_comm q]
    have e2 : (2 : Int) ^ k * d u + q * 2 ^ k = 2 ^ k * (d u + q) := by
      rw [Int.mul_add, Int.mul_comm q]
    have e3 : q * 2 ^ k * z (cons false u) = 2 ^ k * (q * z (cons false u)) := by
      rw [Int.mul_comm q, Int.mul_assoc]
    rw [e1, e2, e3] at this
    exact ⟨Int.lt_of_mul_lt_mul_left this.1 (Int.le_of_lt hp),
      Int.lt_of_mul_lt_mul_left this.2 (Int.le_of_lt hp)⟩
  · rw [Bool.and_eq_true] at hx
    have h0 := hn _ hx.1
    have h1 := hn _ hx.2
    rw [walsh_cons_false] at h0
    rw [walsh_cons_true] at h1
    omega

/-! ## Deletion and contraction along any direction -/

/-- Safety passes to the full fibres over the quotient by `a`. -/
theorem Safe.full {k} {S : Subset (k+1)} {a : V (k+1)} (ha : a ≠ 0) (h : Safe (k+1) S) :
    Safe k (comp (AbelianWalsh.proj a (comp S))) := by
  have h' := safe_contract (Safe.affine (frame a ha) 0 h)
  have e : comp (AbelianWalsh.proj a (comp S)) = fun x =>
      S ((frame a ha).to (cons false x) + 0) && S ((frame a ha).to (cons true x) + 0) := by
    funext x
    rw [AbelianWalsh.add_zero, AbelianWalsh.add_zero, frame_false ha, frame_true ha]
    show (!((!S (sec a x)) || (!S (sec a x + a)))) = _
    rw [Bool.not_or, Bool.not_not, Bool.not_not]
  rw [e]; exact h'

/-- Safety passes to the image in the quotient by `a`. -/
theorem Safe.proj {k} {S : Subset (k+1)} {a : V (k+1)} (ha : a ≠ 0) (h : Safe (k+1) S) :
    Safe k (proj a S) := by
  have h' := safe_delete (Safe.affine (frame a ha) 0 h)
  have e : AbelianWalsh.proj a S = fun x =>
      S ((frame a ha).to (cons false x) + 0) || S ((frame a ha).to (cons true x) + 0) := by
    funext x
    rw [AbelianWalsh.add_zero, AbelianWalsh.add_zero, frame_false ha, frame_true ha]
    rfl
  rw [e]; exact h'

end AbelianWalsh
