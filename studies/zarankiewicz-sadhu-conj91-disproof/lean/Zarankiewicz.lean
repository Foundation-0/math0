import Init

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

abbrev L := List Nat
def rows : L := List.range 10
def deg (r : L) (b : Nat) := r.countP (Nat.testBit b)
def hit (i : Nat) (a : L) := a.filter (fun b => b.testBit i)
def free (l : Nat) : Nat → L → L → Bool
  | 0, _, a => decide (a.length ≤ l)
  | s+1, r, a => r.all fun i => free l s (r.erase i) (hit i a)

def total (a : L) (f : Nat → Nat) := (a.map f).sum
def score (r a : L) (f : Nat → Nat) := total a (fun b => f (deg r b))
def up (f : Nat → Nat) (k : Nat) := k * f (k-1)

theorem eraseDeg (r : L) (i b : Nat) (hi : i ∈ r) (hb : b.testBit i = true) :
    deg r b = deg (r.erase i) b + 1 := by
  unfold deg
  induction r with
  | nil => simp at hi
  | cons x xs ih =>
    by_cases e : x = i
    · subst x
      simp [hb]
    · rw [List.erase_cons_tail (by simpa using e), List.countP_cons,
          List.countP_cons, ih ((List.mem_cons.mp hi).resolve_left (Ne.symm e))]
      omega

theorem addTotal (r : L) (f g h : Nat → Nat)
    (p : ∀ i ∈ r, f i = g i + h i) :
    total r f = total r g + total r h := by
  induction r with
  | nil => rfl
  | cons x xs ih =>
    have e := ih (fun i hi => p i (by simp [hi]))
    unfold total at *
    simp only [List.map_cons, List.sum_cons, e, p x (by simp)]
    omega

theorem singleCol (r : L) (b v : Nat) :
    total r (fun i => if b.testBit i then v else 0) = deg r b * v := by
  unfold total deg
  induction r with
  | nil => simp
  | cons i is ih =>
    cases e : b.testBit i <;> simp [e, ih, Nat.add_mul, Nat.add_comm]

theorem doubleCount (r a : L) (f : Nat → Nat) :
    total r (fun i => score (r.erase i) (hit i a) f) = score r a (up f) := by
  induction a with
  | nil => induction r <;> simp_all [hit, score, total]
  | cons b bs ih =>
    rw [addTotal r _ (fun i => if b.testBit i then f (deg r b - 1) else 0)
          (fun i => score (r.erase i) (hit i bs) f) ?_, ih, singleCol]
    · rfl
    · intro i hi
      by_cases e : b.testBit i = true
      · simp [hit, score, total, e, eraseDeg r i b hi e]
      · simp [hit, e, score]

theorem liftBound {r a : L} {f : Nat → Nat} {u : Nat}
    (h : ∀ i ∈ r, score (r.erase i) (hit i a) f ≤ u) :
    score r a (up f) ≤ r.length * u := by
  rw [← doubleCount]
  suffices ∀ (xs : L) (g : Nat → Nat),
      (∀ i ∈ xs, g i ≤ u) → total xs g ≤ xs.length * u from
    this _ _ h
  intro xs g hg
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have e := ih (fun i hi => hg i (by simp [hi]))
    have t := hg x (by simp)
    unfold total at *
    simp only [List.map_cons, List.sum_cons, List.length_cons,
      Nat.add_mul, Nat.one_mul]
    omega

@[simp] theorem scCons (r a : L) (b : Nat) (f : Nat → Nat) :
    score r (b::a) f = f (deg r b) + score r a f := rfl

@[simp] theorem scNil (r : L) (f : Nat → Nat) :
    score r [] f = 0 := rfl

def frac (d : Nat) := (2*d)/3
def six (k : Nat) := if k = 6 then 1 else 0
def adj (d : Nat) := if d = 3 then 15 else if d = 4 then 36 else
                    if d = 5 then 51 else if d ≥ 6 then 81 else 0
def price (d : Nat) := 2 * adj d + up frac d

theorem oneRow {r a : L} {l : Nat} (h : free l 1 r a = true) :
    score r a id ≤ r.length * l := by
  have e : id = up (fun _ => 1) := by funext k; simp [up]
  rw [e]
  apply liftBound
  intro i hi
  have t := List.all_eq_true.mp h i hi
  have u : (hit i a).length ≤ l := of_decide_eq_true t
  suffices ∀ xs, score (r.erase i) xs (fun _ => 1) = xs.length by
    rw [this]
    exact u
  intro xs
  induction xs <;> simp_all [Nat.add_comm]

theorem truncBound (r a : L) : 3 * score r a frac ≤ 2 * score r a id := by
  induction a with
  | nil => simp
  | cons b bs ih => simp only [scCons, frac, id_eq]; omega

theorem middle {r a : L} {q : Nat} (hr : r.length = 9)
    (h : free (2+3*q) 2 r a = true) :
    score r a (up id) ≤ 144+216*q ∧
    score r a (up frac) ≤ 90+144*q := by
  have h₁ : ∀ i ∈ r, score (r.erase i) (hit i a) id ≤ 16+24*q := by
    intro i hi
    have t := oneRow (r := r.erase i) (a := hit i a)
      (l := 2+3*q) (List.all_eq_true.mp h i hi)
    rw [List.length_erase_of_mem hi, hr] at t
    omega
  have h₂ : ∀ i ∈ r, score (r.erase i) (hit i a) frac ≤ 10+16*q := by
    intro i hi
    have t := truncBound (r.erase i) (hit i a)
    have u := h₁ i hi
    omega
  have e := liftBound h₁
  have g := liftBound h₂
  rw [hr] at e g
  omega

theorem sixLimit (a : L) :
    36 * score rows a id + 24 * score rows a six ≤
    120 * a.length + score rows a (up (up id)) := by
  have table : ∀ k : Fin 11,
      36*k.val + 24*six k.val ≤ 120 + up (up id) k.val := by decide
  induction a with
  | nil => simp
  | cons b bs ih =>
    have t := table ⟨deg rows b, Nat.lt_succ_of_le List.countP_le_length⟩
    dsimp only at t
    simp only [scCons, List.length_cons, id_eq]
    omega

theorem localSix (a : L) (i : Nat) (hi : i ∈ rows) :
    score (rows.erase i) (hit i a) (fun d => six (d+1)) ≤
      score rows a six := by
  induction a with
  | nil => simp [hit]
  | cons b bs ih =>
    by_cases e : b.testBit i = true
    · simp only [hit, List.filter_cons, e, ite_true, scCons,
        ← eraseDeg rows i b hi e] at *
      omega
    · simp [hit, e] at *
      omega

theorem roundRow (r a : L) (hr : r.length = 9) :
    score r a adj % 3 = 0 ∧
    score r a adj ≤ score r a (up id) + 3 * score r a (up frac) +
                        score r a (fun d => six (d+1)) ∧
    score r a price = 2 * score r a adj + score r a (up frac) := by
  have table : ∀ d : Fin 10, adj d.val % 3 = 0 ∧
      adj d.val ≤ up id d.val + 3 * up frac d.val +
        six (d.val+1) := by decide
  induction a with
  | nil => simp
  | cons b bs ih =>
    have hb : deg r b ≤ 9 :=
      hr ▸ (List.countP_le_length (p := Nat.testBit b) (l := r))
    have t := table ⟨deg r b, Nat.lt_succ_of_le hb⟩
    dsimp only at t
    simp only [scCons, price]
    omega

theorem cost (a : L) :
    268 * score rows a id ≤ 940 * a.length + score rows a (up price) := by
  have table : ∀ k : Fin 11,
      268*k.val ≤ 940 + up price k.val := by decide
  induction a with
  | nil => simp
  | cons b bs ih =>
    have t := table ⟨deg rows b, Nat.lt_succ_of_le List.countP_le_length⟩
    dsimp only at t
    simp only [scCons, List.length_cons, id_eq]
    omega

theorem upper (q : Nat) (a : L) (n : a.length = 25+36*q)
    (h : free (2+3*q) 3 rows a = true) :
    score rows a id ≤ 121+180*q := by
  apply Nat.le_of_not_gt
  intro bad
  have m : ∀ i ∈ rows, score (rows.erase i) (hit i a) (up id) ≤ 144+216*q ∧
      score (rows.erase i) (hit i a) (up frac) ≤ 90+144*q := by
    intro i hi
    exact middle (by rw [List.length_erase_of_mem hi]; rfl)
      (List.all_eq_true.mp h i hi)
  have cap := liftBound (fun i hi => (m i hi).1)
  have len : rows.length = 10 := rfl
  rw [len] at cap
  have small : score rows a six ≤ 2 := by
    have t := sixLimit a
    omega
  have hc : ∀ i ∈ rows,
      score (rows.erase i) (hit i a) price ≤ 918+1440*q := by
    intro i hi
    have p := m i hi
    have t := localSix a i hi
    have u := roundRow (rows.erase i) (hit i a)
      (by rw [List.length_erase_of_mem hi]; rfl)
    omega
  have x := liftBound hc
  rw [len] at x
  have y := cost a
  omega

def seed : L :=
  [15,15,464,720,960,828,47,199,775,91,203,307,659,
   787,355,675,157,781,117,341,405,661,613,613,421,569,
   569,345,425,425,713,841,241,961,62,782,182,310,598,
   598,678,454,454,602,410,410,362,618,682,906,242,866,
   348,668,236,364,716,932,248,880,944]

def extra : L :=
  [47,94,188,241,279,376,395,453,482,107,179,205,214,
   309,345,358,410,428,541,570,628,647,744,782,835,929,
   976,595,613,665,678,714,809,818,844,916]

theorem seed_ok :
    seed.length = 61 ∧ score rows seed id = 301 ∧
      free 5 3 rows seed = true := by
  decide +kernel

theorem extra_ok :
    extra.length = 36 ∧ score rows extra id = 180 ∧
      free 3 3 rows extra = true := by
  decide +kernel

theorem combine {l m : Nat} {a b : L} (s : Nat) (r : L)
    (ha : free l s r a = true) (hb : free m s r b = true) :
    free (l+m) s r (a++b) = true := by
  induction s generalizing r a b with
  | zero => simp [free] at *; omega
  | succ s ih =>
    apply List.all_eq_true.mpr
    intro i hi
    have t := ih (r.erase i) (a := hit i a) (b := hit i b)
      (List.all_eq_true.mp ha i hi) (List.all_eq_true.mp hb i hi)
    simpa [hit, List.filter_append] using t

def build : Nat → L
  | 0 => seed
  | j+1 => build j ++ extra

theorem lower (j : Nat) :
    (build j).length = 61+36*j ∧ score rows (build j) id = 301+180*j ∧
    free (5+3*j) 3 rows (build j) = true := by
  induction j with
  | zero => exact seed_ok
  | succ j ih =>
    have sc : score rows (build j ++ extra) id =
        score rows (build j) id + score rows extra id := by
      simp [score, total, List.sum_append]
    rw [build, List.length_append, sc, ih.1, ih.2.1,
        extra_ok.1, extra_ok.2.1,
        show 5+3*(j+1) = 5+3*j+3 by omega]
    exact ⟨by omega, by omega, combine 3 rows ih.2.2 extra_ok.2.2⟩

theorem exactValue (j : Nat) :
    (∃ a : L, a.length = 61+36*j ∧ score rows a id = 301+180*j ∧
      free (5+3*j) 3 rows a = true) ∧
    (∀ a : L, a.length = 61+36*j → free (5+3*j) 3 rows a = true →
      score rows a id ≤ 301+180*j) := by
  refine ⟨⟨_, lower j⟩, ?_⟩
  intro a n h
  have t := upper (j+1) a (by omega)
    (by rwa [show 2+3*(j+1) = 5+3*j by omega])
  omega

def two : L :=
  [27,45,54,78,113,149,170,195,216,228,284,291,325,
   338,360,390,393,432,519,568,585,596,610,652,658,673,
   778,785,804,960,23,43,77,102,120,142,153,180,210,
   225,282,300,305,323,340,389,418,456,540,549,562,586,
   593,643,680,708,774,777,864,912]

def five : L :=
  (List.range 1024).filter fun b => deg rows b == 4 && !(two.contains b)

def cover (l : Nat) : Nat → L → L → Bool
  | 0, _, a => a.length == l
  | s+1, r, a => r.all fun i => cover l s (r.erase i) (hit i a)

def design (a : L) (l : Nat) : Prop :=
  a.Nodup ∧ a.length = 30*l ∧
  (a.all fun b => b < 1024 && deg rows b == 4) = true ∧
  cover l 3 rows a = true

theorem designs : design two 2 ∧ design five 5 := by
  unfold design
  decide +kernel

def roman (n c : Nat) := 4*n + 2*c/3

theorem refutation (q : Nat) :
    let l := 2+3*q
    let n := 25+36*q
    let t := 30*l
    let c := t-n
    1 ≤ c ∧ 5*c ≤ 3*t ∧ c%3 = 2 ∧ (36*l)%3 = 0 ∧
    roman n c = 123+180*q ∧
    ∀ a : L, a.length = n → free l 3 rows a = true →
      score rows a id < roman n c - 1 := by
  dsimp [roman]
  refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
  intro a hn h
  have e := upper q a hn h
  omega

def small : L :=
  [43,481,364,625,404,614,55,199,676,712,250,93,852,
   180,824,653,773,930,293,398,338,659,542,409,843]

theorem small_ok :
    small.length = 25 ∧ score rows small id = 119 ∧
      free 2 3 rows small = true := by
  decide +kernel

#print axioms exactValue
#print axioms designs
#print axioms refutation
