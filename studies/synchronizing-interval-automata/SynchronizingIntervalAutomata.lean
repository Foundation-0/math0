import Init

abbrev Letter (n k d : Nat) := Fin (d+1) ⊕ (Fin n → Fin (k+1))
variable {n k d : Nat}

def step (c : Letter n k d) (x : Fin n) : Fin n :=
  let j := match c with
    | .inl s => s.val
    | .inr f => min (k-x.val) (f x).val
  ⟨(x.val+j)%n, Nat.mod_lt _ (Nat.zero_lt_of_lt x.isLt)⟩

-- The head is applied last.
def run : List (Letter n k d) → Fin n → Fin n
  | [], x => x
  | c::w, x => step c (run w x)

def reset (w : List (Letter n k d)) :=
  ∃ y, ∀ x, run w x = y

def dist : List (Letter n k d) → Nat
  | [] => 0
  | .inl s::w => dist w + s.val
  | .inr _::w => dist w

def gates : List (Letter n k d) → Nat
  | [] => 0
  | .inl _::w => gates w
  | .inr _::w => gates w + 1

theorem cost (w : List (Letter n k d)) :
    dist w + gates w*d ≤ w.length*d := by
  induction w with
  | nil => simp [dist, gates]
  | cons c w ih =>
    cases c <;> simp only [dist, gates, List.length_cons, Nat.add_mul, Nat.one_mul] <;> omega

def budget (n k a g q : Nat) : Prop :=
  g = 0 ∨ ∃ t : Nat, g ≤ t*k + min q k ∧ t*(n-k) + (q-k) ≤ a

theorem track (hk : k < n) (hd : d ≤ n-k)
    (w : List (Letter n k d)) (x : Fin n) :
    ∃ g, (run w x).val = (x.val + dist w + g)%n ∧
      g ≤ gates w*k ∧ budget n k (dist w) g (run w x).val := by
  induction w with
  | nil => exact ⟨0, (Nat.mod_eq_of_lt x.isLt).symm, Nat.zero_le _, Or.inl rfl⟩
  | cons c w ih =>
    obtain ⟨g,e,b,u⟩ := ih
    let q := (run w x).val
    have hq : q < n := (run w x).isLt
    change q = _ at e
    change budget n k _ _ q at u
    cases c with
    | inl s =>
      refine ⟨g, ?_, b, ?_⟩
      · change (q+s.val)%n = (x.val+(dist w+s.val)+g)%n
        rw [e, Nat.mod_add_mod, show x.val+dist w+g+s.val = x.val+(dist w+s.val)+g by omega]
      · change budget n k (dist w+s.val) g ((q+s.val)%n)
        rcases u with z | ⟨t,h,j⟩
        · exact Or.inl z
        right
        by_cases l : q+s.val < n
        · rw [Nat.mod_eq_of_lt l]
          exact ⟨t, by omega, by omega⟩
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          refine ⟨t+1, ?_, ?_⟩ <;> rw [Nat.succ_mul] <;> omega
    | inr f =>
      let v := min (k-q) (f (run w x)).val
      have hv : v ≤ k-q := Nat.min_le_left _ _
      refine ⟨g+v, ?_, ?_, ?_⟩
      · change (q+v)%n = (x.val+dist w+(g+v))%n
        rw [e, Nat.mod_add_mod, Nat.add_assoc]
      · rw [gates, Nat.succ_mul]
        omega
      · change budget n k (dist w) (g+v) ((q+v)%n)
        rw [Nat.mod_eq_of_lt (by omega)]
        rcases u with z | ⟨t,h,j⟩
        · by_cases a : v = 0
          · exact Or.inl (by omega)
          · exact Or.inr ⟨0, by simp only [Nat.zero_mul]; omega, by simp only [Nat.zero_mul]; omega⟩
        · exact Or.inr ⟨t, by omega, by omega⟩

theorem lower (hk : k < n) (hp : 0 < k) (hd : 0 < d)
    (r : Nat) (hr : r*d = n-k) (hs : d ≤ n-k)
    (w : List (Letter n k d)) (hw : reset w) :
    (n-2)/k * (r+1) + 1 ≤ w.length := by
  obtain ⟨y,hy⟩ := hw
  have hn : 0 < n := by omega
  let a := dist w
  let x : Fin n := ⟨(y.val+1+(n-a%n))%n, Nat.mod_lt _ hn⟩
  obtain ⟨g,e,b,u⟩ := track hk hs w x
  rw [hy] at e
  have h : n-1 ≤ g := by
    change y.val = ((y.val+1+(n-a%n))%n+a+g)%n at e
    rw [← Nat.mod_add_mod _ n g, Nat.mod_add_mod _ n a, ← Nat.add_mod_mod (y.val+1+(n-a%n)) a n, Nat.add_assoc (y.val+1),
        Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt a hn)), Nat.mod_add_mod,
        Nat.add_right_comm (y.val+1) n g, Nat.add_mod_right] at e
    apply Classical.byContradiction
    intro bad
    by_cases l : y.val+1+g < n
    · rw [Nat.mod_eq_of_lt l] at e
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at e
      omega
  let m := (n-2)/k
  have hm : m*k ≤ n-2 := Nat.div_mul_le_self _ _
  have bg : m+1 ≤ gates w := by
    apply Classical.byContradiction
    intro bad
    have := Nat.mul_le_mul_right k (show gates w ≤ m by omega)
    omega
  rcases u with z | ⟨t,hg,ha⟩
  · omega
  have ht : m ≤ t := by
    apply Classical.byContradiction
    intro bad
    have p := Nat.mul_le_mul_right k (show t+1 ≤ m by omega)
    rw [Nat.succ_mul] at p
    omega
  have v := Nat.mul_le_mul_right (n-k) ht
  have j := Nat.mul_le_mul_right d bg
  have c := cost w
  change m*(r+1)+1 ≤ _
  apply Nat.le_of_mul_le_mul_right _ hd
  rw [Nat.mul_add m, Nat.mul_one, Nat.add_assoc, Nat.add_mul, Nat.mul_assoc m r, hr]
  omega

def word (n k d r : Nat) : Nat → List (Letter n k d)
  | 0 => [.inr (fun _ => ⟨k, Nat.lt_succ_self k⟩)]
  | m+1 => word n k d r m ++ List.replicate r (.inl ⟨d, Nat.lt_succ_self d⟩)
      ++ [.inr (fun _ => ⟨k, Nat.lt_succ_self k⟩)]

theorem app (v w : List (Letter n k d)) (x : Fin n) :
    run (v++w) x = run v (run w x) := by
  induction v <;> simp_all [run]

theorem spin (x : Fin n) (r : Nat) :
    (run (k:=k) (List.replicate r (.inl (⟨d, Nat.lt_succ_self d⟩ : Fin (d+1)))) x).val =
      (x.val+r*d)%n := by
  induction r with
  | zero => simp [run, Nat.mod_eq_of_lt x.isLt]
  | succ r ih =>
    rw [List.replicate_succ, run]
    simp only [step, ih, Nat.mod_add_mod, Nat.succ_mul, Nat.add_assoc]

theorem win (hk : k < n) (r : Nat) (hr : r*d = n-k)
    (m : Nat) (x : Fin n) (h : x.val ≤ m*k+k) :
    (run (word n k d r m) x).val = k := by
  have fold (z : Fin n) :
      (run (word n k d r 0) z).val = max k z.val := by
    change (z.val + min (k-z.val) k)%n = _
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  induction m generalizing x with
  | zero =>
    rw [fold]
    simp only [Nat.zero_mul] at h
    omega
  | succ m ih =>
    rw [word, app, app]
    apply ih
    rw [spin]
    change ((run (word n k d r 0) x).val+r*d)%n ≤ _
    rw [fold, hr, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [Nat.succ_mul] at h
    omega

theorem threshold (hk : k < n) (hp : 0 < k) (hd : 0 < d)
    (r : Nat) (hr : r*d = n-k) :
    let m := (n-2)/k
    reset (word n k d r m) ∧ (word n k d r m).length = m*(r+1)+1 ∧
    ∀ w : List (Letter n k d), reset w → m*(r+1)+1 ≤ w.length := by
  dsimp only
  refine ⟨⟨⟨k,hk⟩, fun x => Fin.ext (win hk r hr _ x ?_)⟩, ?_, ?_⟩
  · have := Nat.lt_div_mul_add (a:=n-2) hp
    omega
  · generalize (n-2)/k = m
    induction m with
    | zero => simp [word]
    | succ m ih => simp only [word, List.length_append, List.length_replicate,
        List.length_cons, List.length_nil, ih, Nat.succ_mul]; omega
  · apply lower hk hp hd r hr
    have : 1 ≤ r := by
      cases r with
      | zero => rw [Nat.zero_mul] at hr; omega
      | succ => omega
    have := Nat.mul_le_mul_right d this
    omega

/-!
## Extensions: Explicit Černý Reduction & Unconditional Non-Divisible Reset Threshold
-/

/-- For `k = d = 1` and `n ≥ 2`, every letter in `Letter n 1 1` acts either as the
identity, the unit cyclic shift `x ↦ (x + 1) % n`, or the classical Černý merge
`0 ↦ 1`, `x ↦ x` (`x ≥ 1`). -/
theorem cerny_letter_dichotomy (hn : 2 ≤ n) (c : Letter n 1 1) :
    (∀ x : Fin n, step c x = x) ∨
    (∀ x : Fin n, (step c x).val = (x.val + 1) % n) ∨
    (∀ x : Fin n, (step c x).val = if x.val = 0 then 1 else x.val) := by
  cases c with
  | inl s =>
    by_cases hs : s.val = 0
    · left
      intro x
      apply Fin.ext
      simp only [step, hs, Nat.add_zero]
      exact Nat.mod_eq_of_lt x.isLt
    · right; left
      intro x
      have hs1 : s.val = 1 := by omega
      simp only [step, hs1]
  | inr f =>
    have h0 : 0 < n := by omega
    by_cases hf : (f ⟨0, h0⟩).val = 0
    · left
      intro x
      apply Fin.ext
      simp only [step]
      by_cases hx : x.val = 0
      · have hxf : x = ⟨0, h0⟩ := Fin.ext hx
        rw [hxf, hf]
        simp only [Nat.sub_zero, Nat.min_zero, Nat.add_zero]
        exact Nat.mod_eq_of_lt h0
      · have hmin : min (1 - x.val) (f x).val = 0 := by omega
        rw [hmin, Nat.add_zero]
        exact Nat.mod_eq_of_lt x.isLt
    · right; right
      intro x
      simp only [step]
      by_cases hx : x.val = 0
      · have hxf : x = ⟨0, h0⟩ := Fin.ext hx
        have hf1 : (f ⟨0, h0⟩).val = 1 := by omega
        rw [hxf, hf1]
        simp only [↓reduceIte]
        exact Nat.mod_eq_of_lt (by omega)
      · have hmin : min (1 - x.val) (f x).val = 0 := by omega
        rw [hmin, Nat.add_zero]
        simp only [hx, ↓reduceIte]
        exact Nat.mod_eq_of_lt x.isLt

/-- Explicit `k = d = 1` Černý benchmark reduction: `rt(n, 1, 1) = (n - 1)^2` for all `n ≥ 2`. -/
theorem cerny_reduction (hn : 2 ≤ n) :
    reset (word n 1 1 (n - 1) (n - 2)) ∧
    (word n 1 1 (n - 1) (n - 2)).length = (n - 1) * (n - 1) ∧
    ∀ w : List (Letter n 1 1), reset w → (n - 1) * (n - 1) ≤ w.length := by
  have hth := threshold (n := n) (k := 1) (d := 1) (by omega) (by omega) (by omega) (n - 1) (by omega)
  simp only [Nat.div_one] at hth
  have hlen : (n - 2) * (n - 1 + 1) + 1 = (n - 1) * (n - 1) := by
    have h1 : n - 1 + 1 = n := by omega
    rw [h1]
    cases n with
    | zero => omega
    | succ m =>
      cases m with
      | zero => omega
      | succ m' =>
        simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
        rw [Nat.mul_succ, Nat.succ_mul, Nat.mul_succ]
        omega
  rw [hlen] at hth
  exact hth

/-!
### Unconditional Exact Threshold for ALL `1 ≤ k < n` and ALL `d ≥ 1`

Dropping both `d ∣ (n - k)` and `d ≤ n - k`, the exact reset threshold is
`rt(n, k, d) = 1 + ⌊(n - 2) / k⌋ * (1 + ⌈(n - k) / d⌉)`.
-/

/-- Exact integer ceiling division `⌈a / d⌉` for `d > 0`. -/
def ceilDiv (a d : Nat) : Nat := (a + d - 1) / d

/-- Number of rotation letters in a word. -/
def rots : List (Letter n k d) → Nat
  | [] => 0
  | .inl _ :: w => rots w + 1
  | .inr _ :: w => rots w

theorem rots_add_gates (w : List (Letter n k d)) :
    rots w + gates w = w.length := by
  induction w with
  | nil => simp [rots, gates]
  | cons c w ih =>
    cases c <;> simp only [rots, gates, List.length_cons] <;> omega

theorem ceilDiv_mono {a b d : Nat} (h : a ≤ b) :
    ceilDiv a d ≤ ceilDiv b d := by
  unfold ceilDiv
  exact Nat.div_le_div_right (by omega)

theorem ceilDiv_zero {d : Nat} (hd : 0 < d) :
    ceilDiv 0 d = 0 := by
  unfold ceilDiv
  exact Nat.div_eq_of_lt (by omega)

theorem ceilDiv_le_one {a d : Nat} (hd : 0 < d) (ha : a ≤ d) :
    ceilDiv a d ≤ 1 := by
  unfold ceilDiv
  have h1 : a + d - 1 < 2 * d := by omega
  have h2 : (a + d - 1) / d < 2 := (Nat.div_lt_iff_lt_mul hd).mpr h1
  omega

theorem ceilDiv_eq_one {a d : Nat} (hd : 0 < d) (ha0 : 0 < a) (had : a ≤ d) :
    ceilDiv a d = 1 := by
  unfold ceilDiv
  have hlo : 1 ≤ (a + d - 1) / d := (Nat.le_div_iff_mul_le hd).mpr (by omega)
  have hhi : (a + d - 1) / d < 2 := (Nat.div_lt_iff_lt_mul hd).mpr (by omega)
  omega

theorem ceilDiv_add_d {a d : Nat} (hd : 0 < d) :
    ceilDiv (a + d) d = ceilDiv a d + 1 := by
  unfold ceilDiv
  have h : a + d + d - 1 = (a + d - 1) + d := by omega
  rw [h, Nat.add_div_right _ hd]

theorem ceilDiv_mul_exact {r d : Nat} (hd : 0 < d) :
    ceilDiv (r * d) d = r := by
  unfold ceilDiv
  cases r with
  | zero =>
    simp only [Nat.zero_mul, Nat.zero_add]
    exact Nat.div_eq_of_lt (by omega)
  | succ r =>
    have h1 : (r + 1) * d + d - 1 = (d - 1) + (r + 1) * d := by omega
    rw [h1, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt (by omega), Nat.zero_add]

theorem ceilDiv_pos {a d : Nat} (ha : 0 < a) (hd : 0 < d) :
    0 < ceilDiv a d := by
  unfold ceilDiv
  exact (Nat.le_div_iff_mul_le hd).mpr (by omega)

theorem ceilDiv_pred_mul_lt {a d : Nat} (ha : 0 < a) (hd : 0 < d) :
    (ceilDiv a d - 1) * d < a := by
  have hpos : 0 < ceilDiv a d := ceilDiv_pos ha hd
  have hq : ceilDiv a d * d ≤ a + d - 1 := Nat.div_mul_le_self (a + d - 1) d
  have hsub : (ceilDiv a d - 1) * d + d = ceilDiv a d * d := by
    cases h : ceilDiv a d with
    | zero => omega
    | succ r => rw [Nat.succ_sub_one, Nat.succ_mul]
  omega

theorem lt_ceilDiv_mul_add {a d : Nat} (hd : 0 < d) :
    a ≤ ceilDiv a d * d := by
  unfold ceilDiv
  have h := Nat.lt_div_mul_add (a := a + d - 1) hd
  omega

/-- Discrete rotation-count trajectory invariant, tracking `u = rots w` with ceiling
progress `⌈(q - k)_+ / d⌉` and lap cost `⌈(n - k) / d⌉`. -/
def budgetGen (n k d u g q : Nat) : Prop :=
  g = 0 ∨ ∃ t : Nat, g ≤ t * k + min q k ∧ t * ceilDiv (n - k) d + ceilDiv (q - k) d ≤ u

/-- Unconditional trajectory tracking theorem: holds for all `k < n` and all `0 < d`,
with no divisibility or `d ≤ n - k` restriction. -/
theorem trackGen (hk : k < n) (hd : 0 < d)
    (w : List (Letter n k d)) (x : Fin n) :
    ∃ g, (run w x).val = (x.val + dist w + g) % n ∧
      g ≤ gates w * k ∧ budgetGen n k d (rots w) g (run w x).val := by
  induction w with
  | nil => exact ⟨0, (Nat.mod_eq_of_lt x.isLt).symm, Nat.zero_le _, Or.inl rfl⟩
  | cons c w ih =>
    obtain ⟨g, e, b, u⟩ := ih
    let q := (run w x).val
    have hq : q < n := (run w x).isLt
    change q = _ at e
    change budgetGen n k d (rots w) g q at u
    cases c with
    | inl s =>
      refine ⟨g, ?_, b, ?_⟩
      · change (q + s.val) % n = (x.val + (dist w + s.val) + g) % n
        rw [e, Nat.mod_add_mod, show x.val + dist w + g + s.val = x.val + (dist w + s.val) + g by omega]
      · change budgetGen n k d (rots w + 1) g ((q + s.val) % n)
        rcases u with z | ⟨t, hg, hr⟩
        · exact Or.inl z
        right
        let q' := (q + s.val) % n
        have hq' : q' < n := Nat.mod_lt _ (by omega)
        have hs : s.val ≤ d := Nat.le_of_lt_succ s.isLt
        by_cases l : q + s.val < n
        · -- No wraparound: keep the same lap count `t`.
          have hq'eq : q' = q + s.val := Nat.mod_eq_of_lt l
          refine ⟨t, ?_, ?_⟩
          · change g ≤ t * k + min q' k
            rw [hq'eq]; omega
          · change t * ceilDiv (n - k) d + ceilDiv (q' - k) d ≤ rots w + 1
            have hstep : ceilDiv (q' - k) d ≤ ceilDiv (q - k) d + 1 := by
              rw [hq'eq, ← ceilDiv_add_d hd]
              exact ceilDiv_mono (by omega)
            omega
        · -- Wraparound occurred (`q + s.val ≥ n`).
          by_cases hk' : k ≤ q'
          · -- Landed at or above `k`: keep the same `t`, since `min q' k = k ≥ min q k`.
            refine ⟨t, ?_, ?_⟩
            · change g ≤ t * k + min q' k
              omega
            · change t * ceilDiv (n - k) d + ceilDiv (q' - k) d ≤ rots w + 1
              have hphi : ceilDiv (q' - k) d ≤ ceilDiv (q - k) d + 1 := by
                by_cases hdn : n - k ≤ d
                · have h1 : ceilDiv (q' - k) d ≤ 1 := ceilDiv_le_one hd (by omega)
                  omega
                · have hlt2n : q + s.val - n < n := by omega
                  have hq'sub : q' = q + s.val - n := by
                    show (q + s.val) % n = q + s.val - n
                    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2n]
                  have hmono : ceilDiv (q' - k) d ≤ ceilDiv (q - k) d :=
                    ceilDiv_mono (by omega)
                  omega
              omega
          · -- Landed strictly inside `[0, k - 1]`: advance lap count `t ↦ t + 1` and use `⌈(q' - k)_+ / d⌉ = 0`.
            refine ⟨t + 1, ?_, ?_⟩
            · change g ≤ (t + 1) * k + min q' k
              rw [Nat.succ_mul]; omega
            · change (t + 1) * ceilDiv (n - k) d + ceilDiv (q' - k) d ≤ rots w + 1
              have hzero : ceilDiv (q' - k) d = 0 := by
                have hq0 : q' - k = 0 := by omega
                rw [hq0, ceilDiv_zero hd]
              have hlap : ceilDiv (n - k) d ≤ ceilDiv (q - k) d + 1 := by
                by_cases hdn : n - k ≤ d
                · have h1 : ceilDiv (n - k) d = 1 := ceilDiv_eq_one hd (by omega) hdn
                  omega
                · rw [← ceilDiv_add_d hd]
                  exact ceilDiv_mono (by omega)
              rw [hzero, Nat.add_zero, Nat.succ_mul]
              omega
    | inr f =>
      let v := min (k - q) (f (run w x)).val
      have hv : v ≤ k - q := Nat.min_le_left _ _
      refine ⟨g + v, ?_, ?_, ?_⟩
      · change (q + v) % n = (x.val + dist w + (g + v)) % n
        rw [e, Nat.mod_add_mod, Nat.add_assoc]
      · rw [gates, Nat.succ_mul]
        omega
      · change budgetGen n k d (rots w) (g + v) ((q + v) % n)
        rw [Nat.mod_eq_of_lt (by omega)]
        rcases u with z | ⟨t, hg, hr⟩
        · by_cases hv0 : v = 0
          · exact Or.inl (by omega)
          · refine Or.inr ⟨0, ?_, ?_⟩
            · simp only [Nat.zero_mul]; omega
            · have hqk : (q + v) - k = 0 := by omega
              rw [hqk, ceilDiv_zero hd, Nat.zero_mul, Nat.add_zero]
              exact Nat.zero_le _
        · refine Or.inr ⟨t, ?_, ?_⟩
          · omega
          · by_cases hqk : q < k
            · have h1 : (q + v) - k = 0 := by omega
              have h2 : q - k = 0 := by omega
              rw [h2] at hr
              rw [h1]
              exact hr
            · have hv0 : v = 0 := by omega
              rw [hv0, Nat.add_zero]
              exact hr

/-- Unconditional lower bound: for ALL `0 < k < n` and ALL `0 < d`, every reset word
has length at least `1 + ⌊(n - 2) / k⌋ * (1 + ⌈(n - k) / d⌉)`. -/
theorem lowerGen (hk : k < n) (hp : 0 < k) (hd : 0 < d)
    (w : List (Letter n k d)) (hw : reset w) :
    (n - 2) / k * (ceilDiv (n - k) d + 1) + 1 ≤ w.length := by
  obtain ⟨y, hy⟩ := hw
  have hn : 0 < n := by omega
  let a := dist w
  let x : Fin n := ⟨(y.val + 1 + (n - a % n)) % n, Nat.mod_lt _ hn⟩
  obtain ⟨g, e, b, u⟩ := trackGen hk hd w x
  rw [hy] at e
  have h : n - 1 ≤ g := by
    change y.val = ((y.val + 1 + (n - a % n)) % n + a + g) % n at e
    rw [← Nat.mod_add_mod _ n g, Nat.mod_add_mod _ n a, ← Nat.add_mod_mod (y.val + 1 + (n - a % n)) a n,
        Nat.add_assoc (y.val + 1), Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt a hn)),
        Nat.mod_add_mod, Nat.add_right_comm (y.val + 1) n g, Nat.add_mod_right] at e
    apply Classical.byContradiction
    intro bad
    by_cases l : y.val + 1 + g < n
    · rw [Nat.mod_eq_of_lt l] at e
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at e
      omega
  let m := (n - 2) / k
  have hm : m * k ≤ n - 2 := Nat.div_mul_le_self _ _
  have bg : m + 1 ≤ gates w := by
    apply Classical.byContradiction
    intro bad
    have := Nat.mul_le_mul_right k (show gates w ≤ m by omega)
    omega
  rcases u with z | ⟨t, hg, hr⟩
  · omega
  have ht : m ≤ t := by
    apply Classical.byContradiction
    intro bad
    have p := Nat.mul_le_mul_right k (show t + 1 ≤ m by omega)
    rw [Nat.succ_mul] at p
    omega
  have hmul : m * ceilDiv (n - k) d ≤ t * ceilDiv (n - k) d :=
    Nat.mul_le_mul_right _ ht
  have hrots : m * ceilDiv (n - k) d ≤ rots w := by omega
  have hlen := rots_add_gates w
  change m * (ceilDiv (n - k) d + 1) + 1 ≤ w.length
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-- Minimal rotation block of length `⌈(n - k) / d⌉` whose total displacement is exactly `n - k`. -/
def rotBlock (n k d : Nat) (hk : k < n) (hd : 0 < d) : List (Letter n k d) :=
  let r := ceilDiv (n - k) d
  let rem := (n - k) - (r - 1) * d
  have hrem : rem < d + 1 := by
    have h1 : n - k ≤ r * d := lt_ceilDiv_mul_add hd
    have h2 : 0 < r := ceilDiv_pos (by omega) hd
    have h3 : (r - 1) * d + d = r * d := by
      cases h : r with
      | zero => omega
      | succ r' => rw [Nat.succ_sub_one, Nat.succ_mul]
    omega
  List.replicate (r - 1) (.inl ⟨d, Nat.lt_succ_self d⟩) ++ [.inl ⟨rem, hrem⟩]

theorem rotBlock_length (hk : k < n) (hd : 0 < d) :
    (rotBlock n k d hk hd).length = ceilDiv (n - k) d := by
  have hpos : 0 < ceilDiv (n - k) d := ceilDiv_pos (by omega) hd
  unfold rotBlock
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  omega

theorem spinBlock (hk : k < n) (hd : 0 < d) (x : Fin n) :
    (run (rotBlock n k d hk hd) x).val = (x.val + (n - k)) % n := by
  have hlt : (ceilDiv (n - k) d - 1) * d < n - k := ceilDiv_pred_mul_lt (by omega) hd
  unfold rotBlock
  rw [app, spin]
  change (((x.val + ((n - k) - (ceilDiv (n - k) d - 1) * d)) % n) + (ceilDiv (n - k) d - 1) * d) % n = _
  rw [Nat.mod_add_mod]
  congr 1
  omega

/-- Optimal reset word for arbitrary `1 ≤ k < n` and `d ≥ 1`. -/
def wordGen (n k d : Nat) (hk : k < n) (hd : 0 < d) : Nat → List (Letter n k d)
  | 0 => [.inr (fun _ => ⟨k, Nat.lt_succ_self k⟩)]
  | m + 1 => wordGen n k d hk hd m ++ rotBlock n k d hk hd ++ [.inr (fun _ => ⟨k, Nat.lt_succ_self k⟩)]

theorem wordGen_length (hk : k < n) (hd : 0 < d) (m : Nat) :
    (wordGen n k d hk hd m).length = m * (ceilDiv (n - k) d + 1) + 1 := by
  induction m with
  | zero => simp [wordGen]
  | succ m ih =>
    simp only [wordGen, List.length_append, rotBlock_length hk hd,
      List.length_cons, List.length_nil, ih, Nat.succ_mul]
    omega

theorem winGen (hk : k < n) (hd : 0 < d) (m : Nat) (x : Fin n) (h : x.val ≤ m * k + k) :
    (run (wordGen n k d hk hd m) x).val = k := by
  have fold (z : Fin n) :
      (run (wordGen n k d hk hd 0) z).val = max k z.val := by
    change (z.val + min (k - z.val) k) % n = _
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  induction m generalizing x with
  | zero =>
    rw [fold]
    simp only [Nat.zero_mul] at h
    omega
  | succ m ih =>
    rw [wordGen, app, app]
    apply ih
    rw [spinBlock hk hd]
    change ((run (wordGen n k d hk hd 0) x).val + (n - k)) % n ≤ _
    rw [fold, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [Nat.succ_mul] at h
    omega

/-- Unconditional exact reset threshold theorem: for EVERY `1 ≤ k < n` and EVERY `d ≥ 1`
(without assuming `d ∣ (n - k)` or `d ≤ n - k`),
`rt(n, k, d) = 1 + ⌊(n - 2) / k⌋ * (1 + ⌈(n - k) / d⌉)`. -/
theorem thresholdGen (hk : k < n) (hp : 0 < k) (hd : 0 < d) :
    let m := (n - 2) / k
    let r := ceilDiv (n - k) d
    reset (wordGen n k d hk hd m) ∧
    (wordGen n k d hk hd m).length = m * (r + 1) + 1 ∧
    ∀ w : List (Letter n k d), reset w → m * (r + 1) + 1 ≤ w.length := by
  dsimp only
  refine ⟨⟨⟨k, hk⟩, fun x => Fin.ext (winGen hk hd _ x ?_)⟩, wordGen_length hk hd _, lowerGen hk hp hd⟩
  have := Nat.lt_div_mul_add (a := n - 2) hp
  omega

/-- Corollary for unbounded rotations (`d ≥ n - k`): `⌈(n - k) / d⌉ = 1`, so
`rt(n, k, d) = 1 + 2 * ⌊(n - 2) / k⌋`. -/
theorem threshold_unbounded_rotations (hk : k < n) (hp : 0 < k) (hd : 0 < d) (hbig : n - k ≤ d) :
    let m := (n - 2) / k
    reset (wordGen n k d hk hd m) ∧
    (wordGen n k d hk hd m).length = 2 * m + 1 ∧
    ∀ w : List (Letter n k d), reset w → 2 * m + 1 ≤ w.length := by
  have h := thresholdGen hk hp hd
  have hr : ceilDiv (n - k) d = 1 := ceilDiv_eq_one hd (by omega) hbig
  dsimp only at h ⊢
  rw [hr] at h
  have h2 : (n - 2) / k * (1 + 1) + 1 = 2 * ((n - 2) / k) + 1 := by omega
  rw [h2] at h
  exact h

/-- Explicit non-divisible witness `(n, k, d) = (4, 1, 2)`: the exact threshold is `7`,
strictly exceeding the amortized displacement bound `1 + m + ⌈m(n - k)/d⌉ = 6`. -/
theorem nondivisible_witness_4_1_2 :
    (∀ w : List (Letter 4 1 2), reset w → 7 ≤ w.length) ∧
    ∃ w : List (Letter 4 1 2), reset w ∧ w.length = 7 := by
  have h := thresholdGen (n := 4) (k := 1) (d := 2) (by decide) (by decide) (by decide)
  dsimp only at h
  have hval : (4 - 2) / 1 * (ceilDiv (4 - 1) 2 + 1) + 1 = 7 := by decide
  rw [hval] at h
  exact ⟨h.2.2, wordGen 4 1 2 (by decide) (by decide) ((4 - 2) / 1), h.1, h.2.1⟩
