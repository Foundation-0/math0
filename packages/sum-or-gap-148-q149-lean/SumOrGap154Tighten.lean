abbrev Matrix := Nat → Nat → Bool

def kron (innerRows innerCols : Nat) (A B : Matrix) : Matrix :=
  fun i j => A (i / innerRows) (j / innerCols) && B (i % innerRows) (j % innerCols)

def sumN : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => sumN n f + f n

def matWeight (m n : Nat) (A : Matrix) : Nat :=
  sumN m (fun i => sumN n (fun j => (A i j).toNat))

def IsK22Free (m n : Nat) (A : Matrix) : Prop :=
  ∀ i1 i2 : Fin m, ∀ j1 j2 : Fin n,
    ¬(i1 ≠ i2 ∧ j1 ≠ j2 ∧
      A i1 j1 = true ∧ A i1 j2 = true ∧ A i2 j1 = true ∧ A i2 j2 = true)

structure Rect where
  rows : List Nat
  cols : List Nat

def rectCover (r : Rect) (i j : Nat) : Nat :=
  (r.rows.contains i && r.cols.contains j).toNat

def cover : List Rect → Nat → Nat → Nat
  | [], _, _ => 0
  | r::rs, i, j => rectCover r i j + cover rs i j

def IsDisjointRectPartition (m n : Nat) (A : Matrix) (rs : List Rect) : Prop :=
  ∀ i : Fin m, ∀ j : Fin n, cover rs i j = (A i j).toNat

def boolListAt : List Bool → Nat → Bool
  | [], _ => false
  | b::_, 0 => b
  | _::bs, n+1 => boolListAt bs n

def watsonBRow : Nat → List Bool
  | 0 => [true, false, true, true, false]
  | 1 => [true, true, false, false, true]
  | 2 => [false, true, true, false, false]
  | 3 => [false, false, false, true, true]
  | 4 => [true, true, true, true, true]
  | _ => []

def watsonB : Matrix := fun i j => boolListAt (watsonBRow i) j

def watsonT : Matrix
  | 0, j => watsonB 0 j
  | 1, j => watsonB 1 j
  | 2, j => watsonB 2 j
  | 3, j => watsonB 3 j
  | _, _ => false

def watsonBB : Matrix := kron 5 5 watsonB watsonB

def det3 (a b c d e f g h i : Int) : Int :=
  a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)

def det4 (a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 : Int) : Int :=
  a00 * det3 a11 a12 a13 a21 a22 a23 a31 a32 a33 -
    a01 * det3 a10 a12 a13 a20 a22 a23 a30 a32 a33 +
    a02 * det3 a10 a11 a13 a20 a21 a23 a30 a31 a33 -
    a03 * det3 a10 a11 a12 a20 a21 a22 a30 a31 a32

theorem watsonT_left4_det :
    det4 (watsonT 0 0).toNat (watsonT 0 1).toNat (watsonT 0 2).toNat (watsonT 0 3).toNat
      (watsonT 1 0).toNat (watsonT 1 1).toNat (watsonT 1 2).toNat (watsonT 1 3).toNat
      (watsonT 2 0).toNat (watsonT 2 1).toNat (watsonT 2 2).toNat (watsonT 2 3).toNat
      (watsonT 3 0).toNat (watsonT 3 1).toNat (watsonT 3 2).toNat (watsonT 3 3).toNat = 2 := rfl

theorem watsonB_row_sum_eq_two_row4 :
    ∀ j : Fin 5, sumN 4 (fun i => (watsonB i j).toNat) = 2 * (watsonB 4 j).toNat := by
  decide

theorem watsonB_weight : matWeight 5 5 watsonB = 15 := rfl

theorem watsonBB_weight : matWeight 25 25 watsonBB = 225 := rfl

theorem watsonT_k22_free : IsK22Free 4 5 watsonT := by
  change ∀ i1 i2 : Fin 4, ∀ j1 j2 : Fin 5,
    ¬(i1 ≠ i2 ∧ j1 ≠ j2 ∧
      watsonT i1 j1 = true ∧ watsonT i1 j2 = true ∧ watsonT i2 j1 = true ∧ watsonT i2 j2 = true)
  decide

def watsonBB_rects24 : List Rect := [
  { rows := [0,4,5,20], cols := [0,2,3] },
  { rows := [0,4,10,14,20], cols := [10,12,13] },
  { rows := [0,4,15,20], cols := [15,17,18] },
  { rows := [1,4,21], cols := [1,4,11,14,16,19] },
  { rows := [1,24], cols := [0,10,15] },
  { rows := [2,9], cols := [1,2] },
  { rows := [2,22,24], cols := [11,12,16,17] },
  { rows := [3,9], cols := [3,4] },
  { rows := [3,23,24], cols := [13,14,18,19] },
  { rows := [5,9,10,14,20], cols := [5,7,8] },
  { rows := [5,9,15,20], cols := [20,22,23] },
  { rows := [6], cols := [1,4] },
  { rows := [6,9,21], cols := [0,6,9,21,24] },
  { rows := [6,24], cols := [5,20] },
  { rows := [7,22,24], cols := [1,2,6,7,21,22] },
  { rows := [8,23,24], cols := [3,4,8,9,23,24] },
  { rows := [11,14], cols := [6,9,11,14] },
  { rows := [11,21], cols := [5,10] },
  { rows := [12], cols := [6,7,11,12] },
  { rows := [13], cols := [8,9,13,14] },
  { rows := [16], cols := [16,19,21,24] },
  { rows := [16,19,21], cols := [15,20] },
  { rows := [17,19], cols := [16,17,21,22] },
  { rows := [18,19], cols := [18,19,23,24] }
]

def rectPWeight : List Rect → Nat
  | [] => 0
  | r::rs => r.rows.length + rectPWeight rs

def rectQWeight : List Rect → Nat
  | [] => 0
  | r::rs => r.cols.length + rectQWeight rs

def areaSum : List Rect → Nat
  | [] => 0
  | r::rs => r.rows.length * r.cols.length + areaSum rs

def natListAllBelow (b : Nat) : List Nat → Bool
  | [] => true
  | x::xs => (if x < b then true else false) && natListAllBelow b xs

def allRowsBelow (b : Nat) : List Rect → Bool
  | [] => true
  | r::rs => natListAllBelow b r.rows && allRowsBelow b rs

def allColsBelow (b : Nat) : List Rect → Bool
  | [] => true
  | r::rs => natListAllBelow b r.cols && allColsBelow b rs

def listNonDupRec : List Nat → Bool
  | [] => true
  | x::xs => !(xs.contains x) && listNonDupRec xs

def allRowsNonDup : List Rect → Bool
  | [] => true
  | r::rs => listNonDupRec r.rows && allRowsNonDup rs

def allColsNonDup : List Rect → Bool
  | [] => true
  | r::rs => listNonDupRec r.cols && allColsNonDup rs

theorem watsonBB_rects24_len : watsonBB_rects24.length = 24 := rfl

theorem watsonBB_rects24_P_weight : rectPWeight watsonBB_rects24 = 63 := rfl

theorem watsonBB_rects24_Q_weight : rectQWeight watsonBB_rects24 = 85 := rfl

theorem watsonBB_rects24_PQ_sum :
    rectPWeight watsonBB_rects24 + rectQWeight watsonBB_rects24 = 148 := rfl

theorem watsonBB_rects24_strictly_below_154 :
    rectPWeight watsonBB_rects24 + rectQWeight watsonBB_rects24 < 154 := by
  decide

theorem watsonBB_rects24_strictly_below_157 :
    rectPWeight watsonBB_rects24 + rectQWeight watsonBB_rects24 < 157 := by
  decide

theorem watsonBB_rects24_area_sum : areaSum watsonBB_rects24 = 225 := rfl

theorem watsonBB_rects24_rows_in_bounds : allRowsBelow 25 watsonBB_rects24 = true := rfl

theorem watsonBB_rects24_cols_in_bounds : allColsBelow 25 watsonBB_rects24 = true := rfl

theorem watsonBB_rects24_rows_nonduplicated : allRowsNonDup watsonBB_rects24 = true := rfl

theorem watsonBB_rects24_cols_nonduplicated : allColsNonDup watsonBB_rects24 = true := rfl

theorem watsonBB_rects24_valid_partition :
    IsDisjointRectPartition 25 25 watsonBB watsonBB_rects24 := by
  change ∀ i : Fin 25, ∀ j : Fin 25, cover watsonBB_rects24 i j = (watsonBB i j).toNat
  decide

-- Top entries count the ten size-four fooling sets times 16, 1024 penalizes zeros, and last-row triangle bits separate the tight cases.
def testW : Nat → Nat → Nat := fun i j => match i, j with
  | 0,0 => 64 | 0,1 => 1024 | 0,2 => 48 | 0,3 => 48 | 0,4 => 1024
  | 1,0 => 64 | 1,1 => 48 | 1,2 => 1024 | 1,3 => 1024 | 1,4 => 48
  | 2,0 => 1024 | 2,1 => 80 | 2,2 => 80 | 2,3 => 1024 | 2,4 => 1024
  | 3,0 => 1024 | 3,1 => 1024 | 3,2 => 1024 | 3,3 => 80 | 3,4 => 80
  | 4,0 => 1 | 4,1 => 1 | 4,2 => 1 | 4,3 => 0 | 4,4 => 0
  | _,_ => 0

def score (f : Nat → Nat → Nat) : Nat :=
  sumN 5 (fun i => sumN 5 (fun j => testW i j * f i j))

def rowBoolSel (r0 r1 r2 r3 r4 : Bool) (i : Nat) : Bool :=
  match i with
  | 0 => r0
  | 1 => r1
  | 2 => r2
  | 3 => r3
  | 4 => r4
  | _ => false

def certScore (r0 r1 r2 r3 r4 c0 c1 c2 c3 c4 : Bool) : Nat :=
  score (fun i j => (rowBoolSel r0 r1 r2 r3 r4 i && rowBoolSel c0 c1 c2 c3 c4 j).toNat)

def rectScore (r : Rect) : Nat :=
  score (fun i j => (r.rows.contains i && r.cols.contains j).toNat)

theorem rectScore_eq_cert (r : Rect) :
    rectScore r =
      certScore (r.rows.contains 0) (r.rows.contains 1) (r.rows.contains 2) (r.rows.contains 3) (r.rows.contains 4)
        (r.cols.contains 0) (r.cols.contains 1) (r.cols.contains 2) (r.cols.contains 3) (r.cols.contains 4) := rfl

theorem cert_score_classify (r0 r1 r2 r3 r4 c0 c1 c2 c3 c4 : Bool) :
    certScore r0 r1 r2 r3 r4 c0 c1 c2 c3 c4 ≤ 147 ∨
    certScore r0 r1 r2 r3 r4 c0 c1 c2 c3 c4 = 160 ∨
    certScore r0 r1 r2 r3 r4 c0 c1 c2 c3 c4 = 162 ∨
    1024 ≤ certScore r0 r1 r2 r3 r4 c0 c1 c2 c3 c4 := by
  decide +revert

theorem rect_score_classify (r : Rect) :
    rectScore r ≤ 147 ∨ rectScore r = 160 ∨ rectScore r = 162 ∨ 1024 ≤ rectScore r := by
  rw [rectScore_eq_cert r]
  exact cert_score_classify (r.rows.contains 0) (r.rows.contains 1) (r.rows.contains 2) (r.rows.contains 3) (r.rows.contains 4)
    (r.cols.contains 0) (r.cols.contains 1) (r.cols.contains 2) (r.cols.contains 3) (r.cols.contains 4)

theorem addmix (a b c d : Nat) : a+b+(c+d)=a+c+(b+d) := by
  calc
    a+b+(c+d) = a+(b+(c+d)) := Nat.add_assoc a b (c+d)
    _ = a+(c+(b+d)) := congrArg (fun x => a+x) (Nat.add_left_comm b c d)
    _ = a+c+(b+d) := (Nat.add_assoc a c (b+d)).symm

theorem sumN_add (k:Nat) (f g:Nat→Nat) :
    sumN k (fun i => f i + g i) = sumN k f + sumN k g := by
  induction k with
  | zero => rfl
  | succ n ih =>
      calc
        sumN (n+1) (fun i => f i + g i)
            = sumN n (fun i => f i + g i) + (f n + g n) := rfl
        _ = (sumN n f + sumN n g) + (f n + g n) := congrArg (fun x => x + (f n + g n)) ih
        _ = (sumN n f + f n) + (sumN n g + g n) := addmix (sumN n f) (sumN n g) (f n) (g n)
        _ = sumN (n+1) f + sumN (n+1) g := rfl

theorem sumN_congr (f g : Nat → Nat) : ∀ k : Nat,
    (∀ i : Nat, i < k → f i = g i) → sumN k f = sumN k g := by
  intro k
  induction k with
  | zero =>
      intro h
      rfl
  | succ n ih =>
      intro h
      calc
        sumN (n+1) f = sumN n f + f n := rfl
        _ = sumN n g + f n := congrArg (fun x => x + f n) (ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self n))))
        _ = sumN n g + g n := congrArg (fun x => sumN n g + x) (h n (Nat.lt_succ_self n))
        _ = sumN (n+1) g := rfl

theorem row_score_add (f g : Nat→Nat→Nat) (i:Nat) :
  sumN 5 (fun j => testW i j * (f i j + g i j)) =
  sumN 5 (fun j => testW i j * f i j) + sumN 5 (fun j => testW i j * g i j) := by
  calc
    sumN 5 (fun j => testW i j * (f i j + g i j))
      = sumN 5 (fun j => testW i j * f i j + testW i j * g i j) :=
        sumN_congr _ _ 5 (fun j hj => Nat.mul_add (testW i j) (f i j) (g i j))
    _ = sumN 5 (fun j => testW i j * f i j) + sumN 5 (fun j => testW i j * g i j) :=
        sumN_add 5 _ _

theorem score_add (f g : Nat→Nat→Nat) :
  score (fun i j => f i j + g i j) = score f + score g := by
  calc
    score (fun i j => f i j + g i j)
      = sumN 5 (fun i =>
          sumN 5 (fun j => testW i j * f i j) +
          sumN 5 (fun j => testW i j * g i j)) :=
        sumN_congr _ _ 5 (fun i hi => row_score_add f g i)
    _ = sumN 5 (fun i => sumN 5 (fun j => testW i j * f i j)) +
        sumN 5 (fun i => sumN 5 (fun j => testW i j * g i j)) :=
        sumN_add 5 _ _
    _ = score f + score g := rfl

def rectScoreSum : List Rect → Nat
  | [] => 0
  | r::rs => rectScore r + rectScoreSum rs

theorem score_cover : ∀ rs : List Rect, score (cover rs) = rectScoreSum rs := by
  intro rs
  induction rs with
  | nil => rfl
  | cons r tail ih =>
      calc
        score (cover (r::tail)) = score (fun i j => rectCover r i j + cover tail i j) := rfl
        _ = score (fun i j => rectCover r i j) + score (cover tail) := score_add (fun i j => rectCover r i j) (cover tail)
        _ = rectScore r + rectScoreSum tail := congrArg (fun x => rectScore r + x) ih
        _ = rectScoreSum (r::tail) := rfl

theorem score_congr (f g : Nat→Nat→Nat)
    (h : ∀ i j : Nat, i < 5 → j < 5 → f i j = g i j) :
    score f = score g := by
  apply sumN_congr
  intro i hi
  apply sumN_congr
  intro j hj
  exact congrArg (fun x => testW i j * x) (h i j hi hj)

def sum4 (a b c d : Nat) : Nat := a+(b+(c+(d+0)))

theorem sum4_high0 (a b c d : Nat) (ha : 1024 ≤ a) : sum4 a b c d ≠ 643 := by
  intro hs
  have hpos : a ≤ sum4 a b c d := Nat.le_add_right a (b+(c+(d+0)))
  have hle : 1024 ≤ sum4 a b c d := Nat.le_trans ha hpos
  exact (by decide : ¬ 1024 ≤ 643) (hs ▸ hle)

theorem sum4_high1 (a b c d : Nat) (hb : 1024 ≤ b) : sum4 a b c d ≠ 643 := by
  intro hs
  have h1 : b ≤ b+(c+(d+0)) := Nat.le_add_right b (c+(d+0))
  have h2 : b+(c+(d+0)) ≤ a+(b+(c+(d+0))) := Nat.le_add_left (b+(c+(d+0))) a
  have hle : 1024 ≤ sum4 a b c d := Nat.le_trans hb (Nat.le_trans h1 h2)
  exact (by decide : ¬ 1024 ≤ 643) (hs ▸ hle)

theorem sum4_high2 (a b c d : Nat) (hc : 1024 ≤ c) : sum4 a b c d ≠ 643 := by
  intro hs
  have h1 : c ≤ c+(d+0) := Nat.le_add_right c (d+0)
  have h2 : c+(d+0) ≤ b+(c+(d+0)) := Nat.le_add_left (c+(d+0)) b
  have h3 : b+(c+(d+0)) ≤ a+(b+(c+(d+0))) := Nat.le_add_left (b+(c+(d+0))) a
  have hle : 1024 ≤ sum4 a b c d := Nat.le_trans hc (Nat.le_trans h1 (Nat.le_trans h2 h3))
  exact (by decide : ¬ 1024 ≤ 643) (hs ▸ hle)

theorem sum4_high3 (a b c d : Nat) (hd : 1024 ≤ d) : sum4 a b c d ≠ 643 := by
  intro hs
  have h1 : d ≤ d+0 := Nat.le_add_right d 0
  have h2 : d+0 ≤ c+(d+0) := Nat.le_add_left (d+0) c
  have h3 : c+(d+0) ≤ b+(c+(d+0)) := Nat.le_add_left (c+(d+0)) b
  have h4 : b+(c+(d+0)) ≤ a+(b+(c+(d+0))) := Nat.le_add_left (b+(c+(d+0))) a
  have hle : 1024 ≤ sum4 a b c d := Nat.le_trans hd (Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_trans h3 h4)))
  exact (by decide : ¬ 1024 ≤ 643) (hs ▸ hle)

theorem cat_le162_of_le147 (x : Nat) (h : x ≤ 147) : x ≤ 162 :=
  Nat.le_trans h (by decide)

theorem cat_le162_of_eq160 (x : Nat) (h : x = 160) : x ≤ 162 := by
  rw [h]
  decide

theorem cat_le162_of_eq162 (x : Nat) (h : x = 162) : x ≤ 162 := by
  rw [h]
  decide

theorem sum4_low0 (a b c d : Nat) (ha : a ≤ 147) (hb : b ≤ 162) (hc : c ≤ 162) (hd : d ≤ 162) :
    sum4 a b c d ≠ 643 := by
  intro hs
  have hd0 : d+(0:Nat) ≤ 162+0 := Nat.add_le_add hd (Nat.le_refl 0)
  have hcd : c+(d+0) ≤ 162+(162+0) := Nat.add_le_add hc hd0
  have hbcd : b+(c+(d+0)) ≤ 162+(162+(162+0)) := Nat.add_le_add hb hcd
  have hle : a+(b+(c+(d+0))) ≤ 147+(162+(162+(162+0))) := Nat.add_le_add ha hbcd
  exact (by decide : ¬ 643 ≤ 633) (hs ▸ hle)

theorem sum4_low1 (a b c d : Nat) (ha : a ≤ 162) (hb : b ≤ 147) (hc : c ≤ 162) (hd : d ≤ 162) :
    sum4 a b c d ≠ 643 := by
  intro hs
  have hd0 : d+(0:Nat) ≤ 162+0 := Nat.add_le_add hd (Nat.le_refl 0)
  have hcd : c+(d+0) ≤ 162+(162+0) := Nat.add_le_add hc hd0
  have hbcd : b+(c+(d+0)) ≤ 147+(162+(162+0)) := Nat.add_le_add hb hcd
  have hle : a+(b+(c+(d+0))) ≤ 162+(147+(162+(162+0))) := Nat.add_le_add ha hbcd
  exact (by decide : ¬ 643 ≤ 633) (hs ▸ hle)

theorem sum4_low2 (a b c d : Nat) (ha : a ≤ 162) (hb : b ≤ 162) (hc : c ≤ 147) (hd : d ≤ 162) :
    sum4 a b c d ≠ 643 := by
  intro hs
  have hd0 : d+(0:Nat) ≤ 162+0 := Nat.add_le_add hd (Nat.le_refl 0)
  have hcd : c+(d+0) ≤ 147+(162+0) := Nat.add_le_add hc hd0
  have hbcd : b+(c+(d+0)) ≤ 162+(147+(162+0)) := Nat.add_le_add hb hcd
  have hle : a+(b+(c+(d+0))) ≤ 162+(162+(147+(162+0))) := Nat.add_le_add ha hbcd
  exact (by decide : ¬ 643 ≤ 633) (hs ▸ hle)

theorem sum4_low3 (a b c d : Nat) (ha : a ≤ 162) (hb : b ≤ 162) (hc : c ≤ 162) (hd : d ≤ 147) :
    sum4 a b c d ≠ 643 := by
  intro hs
  have hd0 : d+(0:Nat) ≤ 147+0 := Nat.add_le_add hd (Nat.le_refl 0)
  have hcd : c+(d+0) ≤ 162+(147+0) := Nat.add_le_add hc hd0
  have hbcd : b+(c+(d+0)) ≤ 162+(162+(147+0)) := Nat.add_le_add hb hcd
  have hle : a+(b+(c+(d+0))) ≤ 162+(162+(162+(147+0))) := Nat.add_le_add ha hbcd
  exact (by decide : ¬ 643 ≤ 633) (hs ▸ hle)

theorem good4 (a b c d : Nat)
    (ha : a ≤ 147 ∨ a = 160 ∨ a = 162 ∨ 1024 ≤ a)
    (hb : b ≤ 147 ∨ b = 160 ∨ b = 162 ∨ 1024 ≤ b)
    (hc : c ≤ 147 ∨ c = 160 ∨ c = 162 ∨ 1024 ≤ c)
    (hd : d ≤ 147 ∨ d = 160 ∨ d = 162 ∨ 1024 ≤ d) :
    sum4 a b c d ≠ 643 := by
  rcases ha with ha|ha|ha|ha
  ·
    rcases hb with hb|hb|hb|hb
    ·
      rcases hc with hc|hc|hc|hc
      ·
        rcases hd with hd|hd|hd|hd
        ·
          exact sum4_low0 a b c d ha (cat_le162_of_le147 b hb) (cat_le162_of_le147 c hc) (cat_le162_of_le147 d hd)
        ·
          exact sum4_low0 a b c d ha (cat_le162_of_le147 b hb) (cat_le162_of_le147 c hc) (cat_le162_of_eq160 d hd)
        ·
          exact sum4_low0 a b c d ha (cat_le162_of_le147 b hb) (cat_le162_of_le147 c hc) (cat_le162_of_eq162 d hd)
        ·
          exact sum4_high3 a b c d hd
      ·
        rcases hd with hd|hd|hd|hd
        ·
          exact sum4_low0 a b c d ha (cat_le162_of_le147 b hb) (cat_le162_of_eq160 c hc) (cat_le162_of_le147 d hd)
        ·
          exact sum4_low0 a b c d ha (cat_le162_of_le147 b hb) (cat_le162_of_eq160 c hc) (cat_le162_of_eq160 d hd)
        ·
          exact sum4_low0 a b c d ha (cat_le162_of_le147 b hb) (cat_le162_of_eq160 c hc) (cat_le162_of_eq162 d hd)
        ·
          exact sum4_high3 a b c d hd
      ·
        rcases hd with hd|hd|hd|hd
        ·
          exact sum4_low0 a b c d ha (cat_le162_of_le147 b hb) (cat_le162_of_eq162 c hc) (cat_le162_of_le147 d hd)
        ·
          exact sum4_low0 a b c d ha (cat_le162_of_le147 b hb) (cat_le162_of_eq162 c hc) (cat_le162_of_eq160 d hd)
        ·
          exact sum4_low0 a b c d ha (cat_le162_of_le147 b hb) (cat_le162_of_eq162 c hc) (cat_le162_of_eq162 d hd)
        ·
          exact sum4_high3 a b c d hd
      ·
        exact sum4_high2 a b c d hc
    ·
      rcases hc with hc|hc|hc|hc
      ·
        rcases hd with hd|hd|hd|hd
        ·
          exact sum4_low0 a b c d ha (cat_le162_of_eq160 b hb) (cat_le162_of_le147 c hc) (cat_le162_of_le147 d hd)
        ·
          exact sum4_low0 a b c d ha (cat_le162_of_eq160 b hb) (cat_le162_of_le147 c hc) (cat_le162_of_eq160 d hd)
        ·
          exact sum4_low0 a b c d ha (cat_le162_of_eq160 b hb) (cat_le162_of_le147 c hc) (cat_le162_of_eq162 d hd)
        ·
          exact sum4_high3 a b c d hd
      ·
        rcases hd with hd|hd|hd|hd
        ·
          exact sum4_low0 a b c d ha (cat_le162_of_eq160 b hb) (cat_le162_of_eq160 c hc) (cat_le162_of_le147 d hd)
        ·
          exact sum4_low0 a b c d ha (cat_le162_of_eq160 b hb) (cat_le162_of_eq160 c hc) (cat_le162_of_eq160 d hd)
        ·
          exact sum4_low0 a b c d ha (cat_le162_of_eq160 b hb) (cat_le162_of_eq160 c hc) (cat_le162_of_eq162 d hd)
        ·
          exact sum4_high3 a b c d hd
      ·
        rcases hd with hd|hd|hd|hd
        ·
          exact sum4_low0 a b c d ha (cat_le162_of_eq160 b hb) (cat_le162_of_eq162 c hc) (cat_le162_of_le147 d hd)
        ·
          exact sum4_low0 a b c d ha (cat_le162_of_eq160 b hb) (cat_le162_of_eq162 c hc) (cat_le162_of_eq160 d hd)
        ·
          exact sum4_low0 a b c d ha (cat_le162_of_eq160 b hb) (cat_le162_of_eq162 c hc) (cat_le162_of_eq162 d hd)
        ·
          exact sum4_high3 a b c d hd
      ·
        exact sum4_high2 a b c d hc
    ·
      rcases hc with hc|hc|hc|hc
      ·
        rcases hd with hd|hd|hd|hd
        ·
          exact sum4_low0 a b c d ha (cat_le162_of_eq162 b hb) (cat_le162_of_le147 c hc) (cat_le162_of_le147 d hd)
        ·
          exact sum4_low0 a b c d ha (cat_le162_of_eq162 b hb) (cat_le162_of_le147 c hc) (cat_le162_of_eq160 d hd)
        ·
          exact sum4_low0 a b c d ha (cat_le162_of_eq162 b hb) (cat_le162_of_le147 c hc) (cat_le162_of_eq162 d hd)
        ·
          exact sum4_high3 a b c d hd
      ·
        rcases hd with hd|hd|hd|hd
        ·
          exact sum4_low0 a b c d ha (cat_le162_of_eq162 b hb) (cat_le162_of_eq160 c hc) (cat_le162_of_le147 d hd)
        ·
          exact sum4_low0 a b c d ha (cat_le162_of_eq162 b hb) (cat_le162_of_eq160 c hc) (cat_le162_of_eq160 d hd)
        ·
          exact sum4_low0 a b c d ha (cat_le162_of_eq162 b hb) (cat_le162_of_eq160 c hc) (cat_le162_of_eq162 d hd)
        ·
          exact sum4_high3 a b c d hd
      ·
        rcases hd with hd|hd|hd|hd
        ·
          exact sum4_low0 a b c d ha (cat_le162_of_eq162 b hb) (cat_le162_of_eq162 c hc) (cat_le162_of_le147 d hd)
        ·
          exact sum4_low0 a b c d ha (cat_le162_of_eq162 b hb) (cat_le162_of_eq162 c hc) (cat_le162_of_eq160 d hd)
        ·
          exact sum4_low0 a b c d ha (cat_le162_of_eq162 b hb) (cat_le162_of_eq162 c hc) (cat_le162_of_eq162 d hd)
        ·
          exact sum4_high3 a b c d hd
      ·
        exact sum4_high2 a b c d hc
    ·
      exact sum4_high1 a b c d hb
  ·
    rcases hb with hb|hb|hb|hb
    ·
      rcases hc with hc|hc|hc|hc
      ·
        rcases hd with hd|hd|hd|hd
        ·
          exact sum4_low1 a b c d (cat_le162_of_eq160 a ha) hb (cat_le162_of_le147 c hc) (cat_le162_of_le147 d hd)
        ·
          exact sum4_low1 a b c d (cat_le162_of_eq160 a ha) hb (cat_le162_of_le147 c hc) (cat_le162_of_eq160 d hd)
        ·
          exact sum4_low1 a b c d (cat_le162_of_eq160 a ha) hb (cat_le162_of_le147 c hc) (cat_le162_of_eq162 d hd)
        ·
          exact sum4_high3 a b c d hd
      ·
        rcases hd with hd|hd|hd|hd
        ·
          exact sum4_low1 a b c d (cat_le162_of_eq160 a ha) hb (cat_le162_of_eq160 c hc) (cat_le162_of_le147 d hd)
        ·
          exact sum4_low1 a b c d (cat_le162_of_eq160 a ha) hb (cat_le162_of_eq160 c hc) (cat_le162_of_eq160 d hd)
        ·
          exact sum4_low1 a b c d (cat_le162_of_eq160 a ha) hb (cat_le162_of_eq160 c hc) (cat_le162_of_eq162 d hd)
        ·
          exact sum4_high3 a b c d hd
      ·
        rcases hd with hd|hd|hd|hd
        ·
          exact sum4_low1 a b c d (cat_le162_of_eq160 a ha) hb (cat_le162_of_eq162 c hc) (cat_le162_of_le147 d hd)
        ·
          exact sum4_low1 a b c d (cat_le162_of_eq160 a ha) hb (cat_le162_of_eq162 c hc) (cat_le162_of_eq160 d hd)
        ·
          exact sum4_low1 a b c d (cat_le162_of_eq160 a ha) hb (cat_le162_of_eq162 c hc) (cat_le162_of_eq162 d hd)
        ·
          exact sum4_high3 a b c d hd
      ·
        exact sum4_high2 a b c d hc
    ·
      rcases hc with hc|hc|hc|hc
      ·
        rcases hd with hd|hd|hd|hd
        ·
          exact sum4_low2 a b c d (cat_le162_of_eq160 a ha) (cat_le162_of_eq160 b hb) hc (cat_le162_of_le147 d hd)
        ·
          exact sum4_low2 a b c d (cat_le162_of_eq160 a ha) (cat_le162_of_eq160 b hb) hc (cat_le162_of_eq160 d hd)
        ·
          exact sum4_low2 a b c d (cat_le162_of_eq160 a ha) (cat_le162_of_eq160 b hb) hc (cat_le162_of_eq162 d hd)
        ·
          exact sum4_high3 a b c d hd
      ·
        rcases hd with hd|hd|hd|hd
        ·
          exact sum4_low3 a b c d (cat_le162_of_eq160 a ha) (cat_le162_of_eq160 b hb) (cat_le162_of_eq160 c hc) hd
        ·
          rw [ha,hb,hc,hd]
          decide
        ·
          rw [ha,hb,hc,hd]
          decide
        ·
          exact sum4_high3 a b c d hd
      ·
        rcases hd with hd|hd|hd|hd
        ·
          exact sum4_low3 a b c d (cat_le162_of_eq160 a ha) (cat_le162_of_eq160 b hb) (cat_le162_of_eq162 c hc) hd
        ·
          rw [ha,hb,hc,hd]
          decide
        ·
          rw [ha,hb,hc,hd]
          decide
        ·
          exact sum4_high3 a b c d hd
      ·
        exact sum4_high2 a b c d hc
    ·
      rcases hc with hc|hc|hc|hc
      ·
        rcases hd with hd|hd|hd|hd
        ·
          exact sum4_low2 a b c d (cat_le162_of_eq160 a ha) (cat_le162_of_eq162 b hb) hc (cat_le162_of_le147 d hd)
        ·
          exact sum4_low2 a b c d (cat_le162_of_eq160 a ha) (cat_le162_of_eq162 b hb) hc (cat_le162_of_eq160 d hd)
        ·
          exact sum4_low2 a b c d (cat_le162_of_eq160 a ha) (cat_le162_of_eq162 b hb) hc (cat_le162_of_eq162 d hd)
        ·
          exact sum4_high3 a b c d hd
      ·
        rcases hd with hd|hd|hd|hd
        ·
          exact sum4_low3 a b c d (cat_le162_of_eq160 a ha) (cat_le162_of_eq162 b hb) (cat_le162_of_eq160 c hc) hd
        ·
          rw [ha,hb,hc,hd]
          decide
        ·
          rw [ha,hb,hc,hd]
          decide
        ·
          exact sum4_high3 a b c d hd
      ·
        rcases hd with hd|hd|hd|hd
        ·
          exact sum4_low3 a b c d (cat_le162_of_eq160 a ha) (cat_le162_of_eq162 b hb) (cat_le162_of_eq162 c hc) hd
        ·
          rw [ha,hb,hc,hd]
          decide
        ·
          rw [ha,hb,hc,hd]
          decide
        ·
          exact sum4_high3 a b c d hd
      ·
        exact sum4_high2 a b c d hc
    ·
      exact sum4_high1 a b c d hb
  ·
    rcases hb with hb|hb|hb|hb
    ·
      rcases hc with hc|hc|hc|hc
      ·
        rcases hd with hd|hd|hd|hd
        ·
          exact sum4_low1 a b c d (cat_le162_of_eq162 a ha) hb (cat_le162_of_le147 c hc) (cat_le162_of_le147 d hd)
        ·
          exact sum4_low1 a b c d (cat_le162_of_eq162 a ha) hb (cat_le162_of_le147 c hc) (cat_le162_of_eq160 d hd)
        ·
          exact sum4_low1 a b c d (cat_le162_of_eq162 a ha) hb (cat_le162_of_le147 c hc) (cat_le162_of_eq162 d hd)
        ·
          exact sum4_high3 a b c d hd
      ·
        rcases hd with hd|hd|hd|hd
        ·
          exact sum4_low1 a b c d (cat_le162_of_eq162 a ha) hb (cat_le162_of_eq160 c hc) (cat_le162_of_le147 d hd)
        ·
          exact sum4_low1 a b c d (cat_le162_of_eq162 a ha) hb (cat_le162_of_eq160 c hc) (cat_le162_of_eq160 d hd)
        ·
          exact sum4_low1 a b c d (cat_le162_of_eq162 a ha) hb (cat_le162_of_eq160 c hc) (cat_le162_of_eq162 d hd)
        ·
          exact sum4_high3 a b c d hd
      ·
        rcases hd with hd|hd|hd|hd
        ·
          exact sum4_low1 a b c d (cat_le162_of_eq162 a ha) hb (cat_le162_of_eq162 c hc) (cat_le162_of_le147 d hd)
        ·
          exact sum4_low1 a b c d (cat_le162_of_eq162 a ha) hb (cat_le162_of_eq162 c hc) (cat_le162_of_eq160 d hd)
        ·
          exact sum4_low1 a b c d (cat_le162_of_eq162 a ha) hb (cat_le162_of_eq162 c hc) (cat_le162_of_eq162 d hd)
        ·
          exact sum4_high3 a b c d hd
      ·
        exact sum4_high2 a b c d hc
    ·
      rcases hc with hc|hc|hc|hc
      ·
        rcases hd with hd|hd|hd|hd
        ·
          exact sum4_low2 a b c d (cat_le162_of_eq162 a ha) (cat_le162_of_eq160 b hb) hc (cat_le162_of_le147 d hd)
        ·
          exact sum4_low2 a b c d (cat_le162_of_eq162 a ha) (cat_le162_of_eq160 b hb) hc (cat_le162_of_eq160 d hd)
        ·
          exact sum4_low2 a b c d (cat_le162_of_eq162 a ha) (cat_le162_of_eq160 b hb) hc (cat_le162_of_eq162 d hd)
        ·
          exact sum4_high3 a b c d hd
      ·
        rcases hd with hd|hd|hd|hd
        ·
          exact sum4_low3 a b c d (cat_le162_of_eq162 a ha) (cat_le162_of_eq160 b hb) (cat_le162_of_eq160 c hc) hd
        ·
          rw [ha,hb,hc,hd]
          decide
        ·
          rw [ha,hb,hc,hd]
          decide
        ·
          exact sum4_high3 a b c d hd
      ·
        rcases hd with hd|hd|hd|hd
        ·
          exact sum4_low3 a b c d (cat_le162_of_eq162 a ha) (cat_le162_of_eq160 b hb) (cat_le162_of_eq162 c hc) hd
        ·
          rw [ha,hb,hc,hd]
          decide
        ·
          rw [ha,hb,hc,hd]
          decide
        ·
          exact sum4_high3 a b c d hd
      ·
        exact sum4_high2 a b c d hc
    ·
      rcases hc with hc|hc|hc|hc
      ·
        rcases hd with hd|hd|hd|hd
        ·
          exact sum4_low2 a b c d (cat_le162_of_eq162 a ha) (cat_le162_of_eq162 b hb) hc (cat_le162_of_le147 d hd)
        ·
          exact sum4_low2 a b c d (cat_le162_of_eq162 a ha) (cat_le162_of_eq162 b hb) hc (cat_le162_of_eq160 d hd)
        ·
          exact sum4_low2 a b c d (cat_le162_of_eq162 a ha) (cat_le162_of_eq162 b hb) hc (cat_le162_of_eq162 d hd)
        ·
          exact sum4_high3 a b c d hd
      ·
        rcases hd with hd|hd|hd|hd
        ·
          exact sum4_low3 a b c d (cat_le162_of_eq162 a ha) (cat_le162_of_eq162 b hb) (cat_le162_of_eq160 c hc) hd
        ·
          rw [ha,hb,hc,hd]
          decide
        ·
          rw [ha,hb,hc,hd]
          decide
        ·
          exact sum4_high3 a b c d hd
      ·
        rcases hd with hd|hd|hd|hd
        ·
          exact sum4_low3 a b c d (cat_le162_of_eq162 a ha) (cat_le162_of_eq162 b hb) (cat_le162_of_eq162 c hc) hd
        ·
          rw [ha,hb,hc,hd]
          decide
        ·
          rw [ha,hb,hc,hd]
          decide
        ·
          exact sum4_high3 a b c d hd
      ·
        exact sum4_high2 a b c d hc
    ·
      exact sum4_high1 a b c d hb
  ·
    exact sum4_high0 a b c d ha

theorem nat_le4_cases (n : Nat) (h : n ≤ 4) :
    n=0∨n=1∨n=2∨n=3∨n=4 := by
  cases n with
  | zero => exact Or.inl rfl
  | succ n0 =>
    cases n0 with
    | zero => exact Or.inr (Or.inl rfl)
    | succ n1 =>
      cases n1 with
      | zero => exact Or.inr (Or.inr (Or.inl rfl))
      | succ n2 =>
        cases n2 with
        | zero => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        | succ n3 =>
          cases n3 with
          | zero => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
          | succ n4 =>
            have h1 : n4.succ.succ.succ.succ ≤ 3 := Nat.le_of_succ_le_succ h
            exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h1))))

theorem rect_list_len0 (rs : List Rect) (h : rs.length = 0) : rs = [] := by
  cases rs with
  | nil => rfl
  | cons r tail => contradiction

theorem rect_list_len1 (rs : List Rect) (h : rs.length = 1) : ∃ r0, rs = [r0] := by
  cases rs with
  | nil => contradiction
  | cons r0 tail =>
    cases tail with
    | nil => exact ⟨r0, rfl⟩
    | cons r1 tail2 => exact False.elim (Nat.noConfusion (Nat.succ.inj h))

theorem rect_list_len2 (rs : List Rect) (h : rs.length = 2) : ∃ r0 r1, rs = [r0,r1] := by
  cases rs with
  | nil => contradiction
  | cons r0 tail =>
    cases tail with
    | nil => exact False.elim ((by decide : (1:Nat) ≠ 2) h)
    | cons r1 tail2 =>
      cases tail2 with
      | nil => exact ⟨r0, r1, rfl⟩
      | cons r2 tail3 => exact False.elim (Nat.noConfusion (Nat.succ.inj (Nat.succ.inj h)))

theorem rect_list_len3 (rs : List Rect) (h : rs.length = 3) : ∃ r0 r1 r2, rs = [r0,r1,r2] := by
  cases rs with
  | nil => contradiction
  | cons r0 tail =>
    cases tail with
    | nil => exact False.elim ((by decide : (1:Nat) ≠ 3) h)
    | cons r1 tail2 =>
      cases tail2 with
      | nil => exact False.elim ((by decide : (2:Nat) ≠ 3) h)
      | cons r2 tail3 =>
        cases tail3 with
        | nil => exact ⟨r0, r1, r2, rfl⟩
        | cons r3 tail4 => exact False.elim (Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h))))

theorem rect_list_len4 (rs : List Rect) (h : rs.length = 4) : ∃ r0 r1 r2 r3, rs = [r0,r1,r2,r3] := by
  cases rs with
  | nil => contradiction
  | cons r0 tail =>
    cases tail with
    | nil => exact False.elim ((by decide : (1:Nat) ≠ 4) h)
    | cons r1 tail2 =>
      cases tail2 with
      | nil => exact False.elim ((by decide : (2:Nat) ≠ 4) h)
      | cons r2 tail3 =>
        cases tail3 with
        | nil => exact False.elim ((by decide : (3:Nat) ≠ 4) h)
        | cons r3 tail4 =>
          cases tail4 with
          | nil => exact ⟨r0, r1, r2, r3, rfl⟩
          | cons r4 tail5 => exact False.elim (Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h)))))

def HasSumRankLe (m n : Nat) (A : Matrix) (k : Nat) : Prop :=
  ∃ rs : List Rect, rs.length ≤ k ∧ IsDisjointRectPartition m n A rs

theorem watsonB_score : score (fun i j => (watsonB i j).toNat) = 643 := rfl

theorem partition_score (rs : List Rect) (hpart : IsDisjointRectPartition 5 5 watsonB rs) :
    score (cover rs) = 643 := by
  calc
    score (cover rs) = score (fun i j => (watsonB i j).toNat) := by
      apply score_congr
      intro i j hi hj
      exact hpart ⟨i,hi⟩ ⟨j,hj⟩
    _ = 643 := watsonB_score

theorem watsonB_no_4_partition : ¬ HasSumRankLe 5 5 watsonB 4 := by
  intro h
  rcases h with ⟨rs, hlen, hpart⟩
  have hcover : score (cover rs) = 643 := partition_score rs hpart
  have hsum : rectScoreSum rs = 643 := by
    calc
      rectScoreSum rs = score (cover rs) := (score_cover rs).symm
      _ = 643 := hcover
  have hn := nat_le4_cases rs.length hlen
  rcases hn with hn|hn|hn|hn|hn
  · have hr := rect_list_len0 rs hn
    rw [hr] at hsum
    exact (by decide : (0:Nat) ≠ 643) hsum
  · rcases rect_list_len1 rs hn with ⟨r0, hr⟩
    rw [hr] at hsum
    have h0 := rect_score_classify r0
    have hz : (0:Nat) ≤ 147 ∨ (0:Nat) = 160 ∨ (0:Nat) = 162 ∨ 1024 ≤ (0:Nat) := Or.inl (by decide)
    exact good4 (rectScore r0) 0 0 0 h0 hz hz hz hsum
  · rcases rect_list_len2 rs hn with ⟨r0, r1, hr⟩
    rw [hr] at hsum
    have h0 := rect_score_classify r0
    have h1 := rect_score_classify r1
    have hz : (0:Nat) ≤ 147 ∨ (0:Nat) = 160 ∨ (0:Nat) = 162 ∨ 1024 ≤ (0:Nat) := Or.inl (by decide)
    exact good4 (rectScore r0) (rectScore r1) 0 0 h0 h1 hz hz hsum
  · rcases rect_list_len3 rs hn with ⟨r0, r1, r2, hr⟩
    rw [hr] at hsum
    have h0 := rect_score_classify r0
    have h1 := rect_score_classify r1
    have h2 := rect_score_classify r2
    have hz : (0:Nat) ≤ 147 ∨ (0:Nat) = 160 ∨ (0:Nat) = 162 ∨ 1024 ≤ (0:Nat) := Or.inl (by decide)
    exact good4 (rectScore r0) (rectScore r1) (rectScore r2) 0 h0 h1 h2 hz hsum
  · rcases rect_list_len4 rs hn with ⟨r0, r1, r2, r3, hr⟩
    rw [hr] at hsum
    have h0 := rect_score_classify r0
    have h1 := rect_score_classify r1
    have h2 := rect_score_classify r2
    have h3 := rect_score_classify r3
    exact good4 (rectScore r0) (rectScore r1) (rectScore r2) (rectScore r3) h0 h1 h2 h3 hsum

def watsonBColRects5 : List Rect := [
  { rows := [0,1,4], cols := [0] },
  { rows := [1,2,4], cols := [1] },
  { rows := [0,2,4], cols := [2] },
  { rows := [0,3,4], cols := [3] },
  { rows := [1,3,4], cols := [4] }
]

theorem watsonB_colrects5_valid_partition :
    IsDisjointRectPartition 5 5 watsonB watsonBColRects5 := by
  change ∀ i : Fin 5, ∀ j : Fin 5, cover watsonBColRects5 i j = (watsonB i j).toNat
  decide

theorem watsonB_rank_sum_le_5 : HasSumRankLe 5 5 watsonB 5 := by
  exists watsonBColRects5
  constructor
  · decide
  · exact watsonB_colrects5_valid_partition

theorem watsonB_rank_sum_eq_5 :
    HasSumRankLe 5 5 watsonB 5 ∧ ¬ HasSumRankLe 5 5 watsonB 4 :=
  ⟨watsonB_rank_sum_le_5, watsonB_no_4_partition⟩

def NatPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Fin p, 2 ≤ d.val → p % d.val ≠ 0

theorem prime_2 : NatPrime 2 := by
  change 2 ≤ 2 ∧ ∀ d : Fin 2, 2 ≤ d.val → 2 % d.val ≠ 0
  decide

theorem prime_3 : NatPrime 3 := by
  change 2 ≤ 3 ∧ ∀ d : Fin 3, 2 ≤ d.val → 3 % d.val ≠ 0
  decide

theorem prime_5 : NatPrime 5 := by
  change 2 ≤ 5 ∧ ∀ d : Fin 5, 2 ≤ d.val → 5 % d.val ≠ 0
  decide

theorem prime_7 : NatPrime 7 := by
  change 2 ≤ 7 ∧ ∀ d : Fin 7, 2 ≤ d.val → 7 % d.val ≠ 0
  decide

theorem prime_149 : NatPrime 149 := by
  change 2 ≤ 149 ∧ ∀ d : Fin 149, 2 ≤ d.val → 149 % d.val ≠ 0
  decide

theorem prime_151 : NatPrime 151 := by
  change 2 ≤ 151 ∧ ∀ d : Fin 151, 2 ≤ d.val → 151 % d.val ≠ 0
  decide

theorem prime_157 : NatPrime 157 := by
  change 2 ≤ 157 ∧ ∀ d : Fin 157, 2 ≤ d.val → 157 % d.val ≠ 0
  decide

theorem pow_one_clean (p : Nat) : p^1=p := by
  calc
    p^1 = p^0*p := Nat.pow_succ p 0
    _ = 1*p := rfl
    _ = p := Nat.one_mul p

theorem pow_ge_self_pos (p k : Nat) (hp : 1 ≤ p) : p ≤ p^(k+1) := by
  induction k with
  | zero =>
      exact Nat.le_of_eq (pow_one_clean p).symm
  | succ n ih =>
      have hm : p*1 ≤ p^(n+1)*p := Nat.mul_le_mul ih hp
      have hw : (p*1 ≤ p^(n+1)*p) = (p ≤ p^(n+1)*p) :=
        congrArg (fun z => z ≤ p^(n+1)*p) (Nat.mul_one p)
      have hm2 : p ≤ p^(n+1)*p := Eq.mp hw hm
      change p ≤ p ^ (n+1).succ
      exact (Nat.pow_succ p (n+1)).symm ▸ hm2

theorem pow148_exp_bound (p k : Nat) (hp2 : 2 ≤ p) (hpow : p^k=148) : k < 8 := by
  apply Nat.lt_of_not_ge
  intro hk8
  have h1 : 2^8 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) hk8
  have h2 : 2^k ≤ p^k := Nat.pow_le_pow_left hp2 k
  have h3 : p^k ≤ 148 := Nat.le_of_eq hpow
  have h4 : 2^8 ≤ 148 := Nat.le_trans h1 (Nat.le_trans h2 h3)
  exact (by decide : ¬ 256 ≤ 148) h4

theorem no_prime_power_148_finite : ∀ p : Fin 149, ∀ k : Fin 8,
    ¬(NatPrime p.val ∧ 0 < k.val ∧ p.val ^ k.val = 148) := by
  change ∀ p : Fin 149, ∀ k : Fin 8,
    ¬((2 ≤ p.val ∧ ∀ d : Fin p.val, 2 ≤ d.val → p.val % d.val ≠ 0) ∧ 0 < k.val ∧ p.val ^ k.val = 148)
  decide

theorem not_prime_power_148 : ¬ ∃ p k : Nat, NatPrime p ∧ 0 < k ∧ p^k = 148 := by
  intro h
  rcases h with ⟨p, k, hprime, hk, hpow⟩
  cases k with
  | zero =>
      exact (by decide : ¬ 0 < 0) hk
  | succ n =>
      have hp2 : 2 ≤ p := hprime.left
      have hp1 : 1 ≤ p := Nat.le_trans (by decide : 1 ≤ 2) hp2
      have hlepow : p ≤ p^(n+1) := pow_ge_self_pos p n hp1
      have hp148 : p ≤ 148 := Nat.le_trans hlepow (Nat.le_of_eq hpow)
      have hplt : p < 149 := Nat.lt_succ_of_le hp148
      have hklt : n+1 < 8 := pow148_exp_bound p (n+1) hp2 hpow
      exact no_prime_power_148_finite ⟨p,hplt⟩ ⟨n+1,hklt⟩ ⟨hprime,hk,hpow⟩

def pg2Size (q : Nat) : Nat := q*q+q+1

def pg2Weight (q : Nat) : Nat := (q+1)*pg2Size q

def upper (q : Nat) : Nat := (24*(q+1)+148)*pg2Size q

def lower (q : Nat) : Nat := 25*(q+1)*pg2Size q

theorem pg2Size_149 : pg2Size 149 = 22351 := rfl

theorem pg2Weight_149 : pg2Weight 149 = 3352650 := rfl

theorem upper_149 : upper 149 = 83771548 := rfl

theorem lower_149 : lower 149 = 83816250 := rfl

theorem gap_149 : lower 149 - upper 149 = 44702 := rfl

theorem equal_upper_149 : upper 149 * pg2Size 149 = 1872377869348 := rfl

theorem equal_lower_149 : lower 149 * pg2Size 149 = 1873377003750 := rfl

theorem equal_gap_149 :
    lower 149 * pg2Size 149 - upper 149 * pg2Size 149 = 999134402 := rfl

theorem ratio_crossmultiply_149 :
    upper 149 * 1875 = lower 149 * 1874 := rfl

theorem pg2Size_157 : pg2Size 157 = 24807 := rfl

theorem pg2Weight_157 : pg2Weight 157 = 3919506 := rfl

theorem upper_157 : upper 157 = 97739580 := rfl

theorem lower_157 : lower 157 = 97987650 := rfl

theorem gap_157 : lower 157 - upper 157 = 248070 := rfl

theorem equal_upper_157 : upper 157 * pg2Size 157 = 2424625761060 := rfl

theorem equal_lower_157 : lower 157 * pg2Size 157 = 2430779633550 := rfl

theorem equal_gap_157 :
    lower 157 * pg2Size 157 - upper 157 * pg2Size 157 = 6153872490 := rfl

theorem ratio_crossmultiply_157 :
    upper 157 * 395 = lower 157 * 394 := rfl

theorem crossover_sharp_148 :
    24*148 + (rectPWeight watsonBB_rects24 + rectQWeight watsonBB_rects24) = 25*148 ∧
    24*149 + (rectPWeight watsonBB_rects24 + rectQWeight watsonBB_rects24) < 25*149 := by
  constructor
  · rfl
  · decide

theorem scalar_exchange_25_24 (x : Nat) : 25*(24*x)=24*(25*x) := by
  induction x with
  | zero => rfl
  | succ n ih =>
    calc
      25*(24*(n+1)) = 25*(24*n+24) := rfl
      _ = 25*(24*n)+25*24 := Nat.mul_add 25 (24*n) 24
      _ = 24*(25*n)+25*24 := congrArg (fun z => z+25*24) ih
      _ = 24*(25*n)+24*25 := congrArg (fun z => 24*(25*n)+z) (Nat.mul_comm 25 24)
      _ = 24*(25*n+25) := (Nat.mul_add 24 (25*n) 25).symm
      _ = 24*(25*(n+1)) := rfl

theorem asymptotic_ratio_remainder (q : Nat) :
    25*(24*(q+1)+148) = 24*(25*(q+1))+3700 := by
  calc
    25*(24*(q+1)+148) = 25*(24*(q+1))+25*148 := Nat.mul_add 25 (24*(q+1)) 148
    _ = 24*(25*(q+1))+3700 := congrArg (fun z => z+3700) (scalar_exchange_25_24 (q+1))


theorem eq_add {a b c d : Nat} (h1 : a=b) (h2 : c=d) : a+c=b+d := by
  rw [h1,h2]

theorem add_cancel_left_clean (a b c : Nat) (h : a+b=a+c) : b=c := by
  induction a with
  | zero =>
    calc
      b = 0+b := (Nat.zero_add b).symm
      _ = 0+c := h
      _ = c := Nat.zero_add c
  | succ n ih =>
    have h2 : (n+b).succ=(n+c).succ := by
      calc
        (n+b).succ = n+1+b := (Nat.succ_add n b).symm
        _ = n+1+c := h
        _ = (n+c).succ := Nat.succ_add n c
    exact ih (Nat.succ.inj h2)

theorem add_cancel_right_clean (a b c : Nat) (h : a+c=b+c) : a=b := by
  have h2 : c+a=c+b := by
    calc
      c+a = a+c := Nat.add_comm c a
      _ = b+c := h
      _ = c+b := Nat.add_comm b c
  exact add_cancel_left_clean c a b h2

theorem mul_add_right_clean (a b c : Nat) : (a+b)*c=a*c+b*c := by
  calc
    (a+b)*c = c*(a+b) := Nat.mul_comm (a+b) c
    _ = c*a+c*b := Nat.mul_add c a b
    _ = a*c+b*c := eq_add (Nat.mul_comm c a) (Nat.mul_comm c b)

theorem mul_assoc_clean (a b c : Nat) : (a*b)*c=a*(b*c) := by
  induction c with
  | zero => rfl
  | succ n ih =>
    calc
      (a*b)*(n+1) = (a*b)*n+a*b := rfl
      _ = a*(b*n)+a*b := congrArg (fun z => z+a*b) ih
      _ = a*(b*n+b) := (Nat.mul_add a (b*n) b).symm
      _ = a*(b*(n+1)) := rfl


def Cong (p a b : Nat) : Prop := ∃ k l : Nat, a+k*p=b+l*p

theorem perm4 (a x b y : Nat) : (a+x)+(b+y)=b+(a+(x+y)) := by
  calc
    (a+x)+(b+y) = a+(x+(b+y)) := Nat.add_assoc a x (b+y)
    _ = a+(b+(x+y)) := congrArg (fun z => a+z) (Nat.add_left_comm x b y)
    _ = b+(a+(x+y)) := Nat.add_left_comm a b (x+y)

theorem Cong.refl (p a : Nat) : Cong p a a := ⟨0,0,rfl⟩

theorem Cong.sym {p a b : Nat} (h : Cong p a b) : Cong p b a := by
  rcases h with ⟨k,l,heq⟩
  exact ⟨l,k,heq.symm⟩

theorem Cong.add {p a b c d : Nat} (h1 : Cong p a b) (h2 : Cong p c d) :
    Cong p (a+c) (b+d) := by
  rcases h1 with ⟨k1,l1,e1⟩
  rcases h2 with ⟨k2,l2,e2⟩
  exists k1+k2
  exists l1+l2
  calc
    a+c+((k1+k2)*p) = a+c+(k1*p+k2*p) := congrArg (fun z => a+c+z) (mul_add_right_clean k1 k2 p)
    _ = (a+k1*p)+(c+k2*p) := addmix a c (k1*p) (k2*p)
    _ = (b+l1*p)+(d+l2*p) := eq_add e1 e2
    _ = b+d+(l1*p+l2*p) := (addmix b d (l1*p) (l2*p)).symm
    _ = b+d+((l1+l2)*p) := congrArg (fun z => b+d+z) (mul_add_right_clean l1 l2 p).symm

theorem Cong.trans {p a b c : Nat} (h1 : Cong p a b) (h2 : Cong p b c) : Cong p a c := by
  rcases h1 with ⟨k1,l1,e1⟩
  rcases h2 with ⟨k2,l2,e2⟩
  exists k1+k2
  exists l1+l2
  have esum : (a+k1*p)+(b+k2*p) = (b+l1*p)+(c+l2*p) := eq_add e1 e2
  have el : (a+k1*p)+(b+k2*p) = b+(a+(k1*p+k2*p)) := perm4 a (k1*p) b (k2*p)
  have er1 : (b+l1*p)+(c+l2*p) = c+(b+(l1*p+l2*p)) := perm4 b (l1*p) c (l2*p)
  have er2 : c+(b+(l1*p+l2*p)) = b+(c+(l1*p+l2*p)) := Nat.add_left_comm c b (l1*p+l2*p)
  have both : b+(a+(k1*p+k2*p)) = b+(c+(l1*p+l2*p)) := by
    calc
      b+(a+(k1*p+k2*p)) = (a+k1*p)+(b+k2*p) := el.symm
      _ = (b+l1*p)+(c+l2*p) := esum
      _ = c+(b+(l1*p+l2*p)) := er1
      _ = b+(c+(l1*p+l2*p)) := er2
  have core : a+(k1*p+k2*p) = c+(l1*p+l2*p) := add_cancel_left_clean b _ _ both
  calc
    a+((k1+k2)*p) = a+(k1*p+k2*p) := congrArg (fun z => a+z) (mul_add_right_clean k1 k2 p)
    _ = c+(l1*p+l2*p) := core
    _ = c+((l1+l2)*p) := congrArg (fun z => c+z) (mul_add_right_clean l1 l2 p).symm


theorem coeff_succ_eq (k p : Nat) : p+k*p=(k+1)*p := by
  calc
    p+k*p = k*p+p := Nat.add_comm p (k*p)
    _ = k*p+1*p := congrArg (fun z => k*p+z) (Nat.one_mul p).symm
    _ = (k+1)*p := (mul_add_right_clean k 1 p).symm

theorem Cong_bounded_gap_false {p x y k l : Nat}
    (hx : x < p) (hkl : k < l) (heq : x+k*p=y+l*p) : False := by
  have hlt1 : x+k*p < p+k*p := Nat.add_lt_add_right hx (k*p)
  have hlt2 : x+k*p < (k+1)*p := Nat.lt_of_lt_of_eq hlt1 (coeff_succ_eq k p)
  have hle1 : (k+1)*p ≤ l*p := Nat.mul_le_mul_right p (Nat.succ_le_of_lt hkl)
  have hle2 : l*p ≤ y+l*p := Nat.le_add_left (l*p) y
  have hlt : x+k*p < y+l*p := Nat.lt_of_lt_of_le hlt2 (Nat.le_trans hle1 hle2)
  exact Nat.lt_irrefl (y+l*p) (heq ▸ hlt)

theorem Cong.bounded {p x y : Nat} (hx : x < p) (hy : y < p) (h : Cong p x y) : x=y := by
  rcases h with ⟨k,l,heq⟩
  rcases Nat.lt_or_ge k l with hkl|hge
  · exact False.elim (Cong_bounded_gap_false hx hkl heq)
  · rcases Nat.eq_or_lt_of_le hge with hleq|hllt
    · cases hleq
      exact add_cancel_right_clean x y (k*p) heq
    · have hfalse : False := by
        have hsym : y+l*p=x+k*p := heq.symm
        exact Cong_bounded_gap_false hy hllt hsym
      exact False.elim hfalse


theorem sub_add_cancel_clean (x p : Nat) (h : p ≤ x) : x-p+p=x := by
  induction p generalizing x with
  | zero => rfl
  | succ n ih =>
    cases x with
    | zero =>
      exact False.elim (Nat.not_succ_le_zero n h)
    | succ x =>
      have hx : n ≤ x := Nat.le_of_succ_le_succ h
      calc
        x+1-(n+1)+(n+1) = (x-n)+n+1 := congrArg (fun z => z+(n+1)) (Nat.succ_sub_succ x n)
        _ = x+1 := congrArg Nat.succ (ih x hx)


theorem Cong.mul (p n : Nat) : Cong p (n*p) 0 := by
  exists 0
  exists n
  calc
    n*p+0*p = n*p+0 := congrArg (fun z => n*p+z) (Nat.zero_mul p)
    _ = n*p := rfl
    _ = 0+n*p := (Nat.zero_add (n*p)).symm

theorem Cong.sub_self (p x : Nat) (h : p ≤ x) : Cong p x (x-p) := by
  exists 0
  exists 1
  calc
    x+0*p = x+0 := congrArg (fun z => x+z) (Nat.zero_mul p)
    _ = x := rfl
    _ = x-p+p := (sub_add_cancel_clean x p h).symm
    _ = x-p+1*p := congrArg (fun z => x-p+z) (Nat.one_mul p).symm


theorem cong_modCore_go (p : Nat) (hp : 0 < p) :
    ∀ fuel x hf, Cong p x (Nat.modCore.go p hp fuel x hf) := by
  intro fuel
  induction fuel with
  | zero =>
    intro x hf
    exact False.elim (Nat.not_lt_zero x hf)
  | succ fuel ih =>
    intro x hf
    rw [Nat.modCore.go.eq_1 p hp x fuel hf]
    cases Nat.decLe p x with
    | isTrue hl =>
      exact Cong.trans (Cong.sub_self p x hl) (ih (x-p) _)
    | isFalse hnl =>
      exact Cong.refl p x


theorem cong_modCore (p x : Nat) (hp : 0 < p) : Cong p x (Nat.modCore x p) := by
  unfold Nat.modCore
  cases Nat.decLt 0 p with
  | isTrue h =>
    exact cong_modCore_go p hp (x+1) x (Nat.lt_succ_self x)
  | isFalse hn =>
    exact False.elim (hn hp)


theorem Cong.mod (p n : Nat) (hp : 0 < p) : Cong p n (n%p) := by
  cases n with
  | zero => exact Cong.refl p 0
  | succ n =>
    change Cong p (n+1) (ite (p ≤ n+1) (Nat.modCore (n+1) p) (n+1))
    cases Nat.decLe p (n+1) with
    | isTrue h => exact cong_modCore p (n+1) hp
    | isFalse hn => exact Cong.refl p (n+1)


inductive Span (a b : Nat) : Nat → Prop
  | left : Span a b a
  | right : Span a b b
  | gap {u v : Nat} : Span a b u → Span a b (u+v) → Span a b v

theorem Span.subst {a b c d : Nat} (ha : Span c d a) (hb : Span c d b) :
    ∀ z : Nat, Span a b z → Span c d z := by
  intro z hz
  induction hz with
  | left => exact ha
  | right => exact hb
  | gap hu hus ihu ihus =>
    exact Span.gap ihu ihus


theorem dvd_zero_clean (g : Nat) : g ∣ 0 := ⟨0,rfl⟩

theorem dvd_self_clean (g : Nat) : g ∣ g := ⟨1,(Nat.mul_one g).symm⟩

theorem dvd_sum {g a d b : Nat} (hsum : a+d=b) (ha : g ∣ a) (hd : g ∣ d) : g ∣ b := by
  rcases ha with ⟨x,hx⟩
  rcases hd with ⟨y,hy⟩
  exists x+y
  calc
    b = a+d := hsum.symm
    _ = g*x+g*y := eq_add hx hy
    _ = g*(x+y) := (Nat.mul_add g x y).symm

theorem smaller_pair_left {a d b : Nat} (ha : 0 < a) (hb : a+d=b) : a+d<a+b := by
  have h0 : 0+(a+d)<a+(a+d) := Nat.add_lt_add_right ha (a+d)
  have h1 : a+d<a+(a+d) := lt_of_eq_of_lt (Nat.zero_add (a+d)).symm h0
  have heq : a+(a+d)=a+b := congrArg (fun z => a+z) hb
  exact Nat.lt_of_lt_of_eq h1 heq

theorem smaller_pair_right {a d b : Nat} (hb : 0 < b) (ha : b+d=a) : b+d<b+a := by
  have h0 : 0+(b+d)<b+(b+d) := Nat.add_lt_add_right hb (b+d)
  have h1 : b+d<b+(b+d) := lt_of_eq_of_lt (Nat.zero_add (b+d)).symm h0
  have heq : b+(b+d)=b+a := congrArg (fun z => b+z) ha
  exact Nat.lt_of_lt_of_eq h1 heq

theorem gcd_span_aux : ∀ n a b : Nat, a+b=n → ∃ g : Nat, g ∣ a ∧ g ∣ b ∧ Span a b g := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b hn
    cases a with
    | zero =>
      exists b
      constructor
      · exact dvd_zero_clean b
      · constructor
        · exact dvd_self_clean b
        · exact Span.right
    | succ a =>
      cases b with
      | zero =>
        exists a+1
        constructor
        · exact dvd_self_clean (a+1)
        · constructor
          · exact dvd_zero_clean (a+1)
          · exact Span.left
      | succ b =>
        rcases Nat.le_total (a+1) (b+1) with hab|hba
        · rcases Nat.le.dest hab with ⟨d,hd⟩
          have hlt0 : a+1+d < (a+1)+(b+1) := smaller_pair_left (Nat.zero_lt_succ a) hd
          have hlt : a+1+d < n := Nat.lt_of_lt_of_eq hlt0 hn
          rcases ih (a+1+d) hlt (a+1) d rfl with ⟨g,hga,hgd,hspan⟩
          exists g
          constructor
          · exact hga
          · constructor
            · exact dvd_sum hd hga hgd
            · have hsumspan : Span (a+1) (b+1) ((a+1)+d) :=
                Eq.mpr (congrArg (Span (a+1) (b+1)) hd) Span.right
              have hdspan : Span (a+1) (b+1) d := Span.gap Span.left hsumspan
              exact Span.subst Span.left hdspan g hspan
        · rcases Nat.le.dest hba with ⟨d,hd⟩
          have hlt0 : b+1+d < (b+1)+(a+1) := smaller_pair_right (Nat.zero_lt_succ b) hd
          have hcomm : (b+1)+(a+1)=(a+1)+(b+1) := Nat.add_comm (b+1) (a+1)
          have hlt1 : b+1+d < (a+1)+(b+1) := Nat.lt_of_lt_of_eq hlt0 hcomm
          have hlt : b+1+d < n := Nat.lt_of_lt_of_eq hlt1 hn
          rcases ih (b+1+d) hlt (b+1) d rfl with ⟨g,hgb,hgd,hspan⟩
          exists g
          constructor
          · exact dvd_sum hd hgb hgd
          · constructor
            · exact hgb
            · have hsumspan : Span (a+1) (b+1) ((b+1)+d) :=
                Eq.mpr (congrArg (Span (a+1) (b+1)) hd) Span.left
              have hdspan : Span (a+1) (b+1) d := Span.gap Span.right hsumspan
              exact Span.subst Span.right hdspan g hspan

theorem gcd_span (a b : Nat) : ∃ g : Nat, g ∣ a ∧ g ∣ b ∧ Span a b g :=
  gcd_span_aux (a+b) a b rfl

theorem nat_pos_of_le_pos {x y : Nat} (hy : 0 < y) (hle : y ≤ x) : 0 < x :=
  Nat.lt_of_lt_of_le hy hle

theorem div_go_fuel_irrel (y : Nat) (hy : 0 < y) (x : Nat) :
    ∀ fuel1 fuel2 : Nat, ∀ hf1 : x < fuel1, ∀ hf2 : x < fuel2,
      Nat.div.go y hy fuel1 x hf1 = Nat.div.go y hy fuel2 x hf2 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro fuel1 fuel2 hf1 hf2
    cases fuel1 with
    | zero => exact False.elim (Nat.not_lt_zero x hf1)
    | succ f1 =>
      cases fuel2 with
      | zero => exact False.elim (Nat.not_lt_zero x hf2)
      | succ f2 =>
        rw [Nat.div.go.eq_1]
        rw [Nat.div.go.eq_1]
        cases Nat.decLe y x with
        | isFalse hnl => rfl
        | isTrue hl =>
          have hxpos : 0 < x := nat_pos_of_le_pos hy hl
          have hlt : x-y < x := Nat.sub_lt hxpos hy
          have hrec := ih (x-y) hlt f1 f2 (Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ hf1)) (Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ hf2))
          exact congrArg (fun z => z+1) hrec

theorem divstep (x y : Nat) (hp:0<y) (hle:y≤x) : x / y = (x-y)/y+1 := by
  change x.div y = (x-y).div y+1
  rw [Nat.div.eq_1]
  rw [dite_eq_left hp]
  rw [Nat.div.go.eq_1]
  rw [dite_eq_left hle]
  have hxpos : 0 < x := nat_pos_of_le_pos hp hle
  have hlt : x-y < x := Nat.sub_lt hxpos hp
  rw [div_go_fuel_irrel y hp (x-y) x (x-y).succ hlt (Nat.lt_succ_self (x-y))]
  have hback : (x-y).div y = Nat.div.go y hp (x-y).succ (x-y) (Nat.lt_succ_self (x-y)) := by
    rw [Nat.div.eq_1]
    rw [dite_eq_left hp]
  rw [hback]

theorem add_sub_cancel_right (x p : Nat) : x+p-p=x := by
  induction p with
  | zero => rfl
  | succ n ih =>
    change (x+n).succ - n.succ = x
    rw [Nat.succ_sub_succ]
    exact ih

theorem div_eq_zero_of_lt_pos (x y : Nat) (hp:0<y) (hlt:x<y) : x/y=0 := by
  change x.div y = 0
  rw [Nat.div.eq_1]
  rw [dite_eq_left hp]
  rw [Nat.div.go.eq_1]
  cases Nat.decLe y x with
  | isTrue hle => exact False.elim ((Nat.not_le_of_gt hlt) hle)
  | isFalse hn => rfl

theorem add_right_swapped (a b c : Nat) : (a+c)+b=(a+b)+c := by
  calc
    (a+c)+b = a+(c+b) := Nat.add_assoc a c b
    _ = a+(b+c) := congrArg (fun z => a+z) (Nat.add_comm c b)
    _ = (a+b)+c := (Nat.add_assoc a b c).symm

theorem mul_succ_left_eq (x p : Nat) : (x+1)*p=x*p+p := by
  calc
    (x+1)*p = x*p+1*p := mul_add_right_clean x 1 p
    _ = x*p+p := congrArg (fun z => x*p+z) (Nat.one_mul p)

theorem div_mul_add_clean (p x y : Nat) (hp:0<p) (hy:y<p) : (x*p+y)/p=x := by
  induction x with
  | zero =>
    rw [Nat.zero_mul]
    rw [Nat.zero_add]
    exact div_eq_zero_of_lt_pos y p hp hy
  | succ x ih =>
    have hle : p ≤ (x*p+y)+p := Nat.le_add_left p (x*p+y)
    have hs : (x+1)*p+y=(x*p+y)+p := by
      calc
        (x+1)*p+y = (x*p+p)+y := congrArg (fun z => z+y) (mul_succ_left_eq x p)
        _ = (x*p+y)+p := add_right_swapped (x*p) y p
    calc
      ((x+1)*p+y)/p = ((x*p+y)+p)/p := congrArg (fun z => z/p) hs
      _ = (((x*p+y)+p)-p)/p+1 := divstep ((x*p+y)+p) p hp hle
      _ = (x*p+y)/p+1 := congrArg (fun z => z/p+1) (add_sub_cancel_right (x*p+y) p)
      _ = x+1 := congrArg (fun z => z+1) ih

theorem modCore_go_fuel_irrel (y : Nat) (hy : 0 < y) (x : Nat) :
    ∀ fuel1 fuel2 : Nat, ∀ hf1 : x < fuel1, ∀ hf2 : x < fuel2,
      Nat.modCore.go y hy fuel1 x hf1 = Nat.modCore.go y hy fuel2 x hf2 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro fuel1 fuel2 hf1 hf2
    cases fuel1 with
    | zero => exact False.elim (Nat.not_lt_zero x hf1)
    | succ f1 =>
      cases fuel2 with
      | zero => exact False.elim (Nat.not_lt_zero x hf2)
      | succ f2 =>
        rw [Nat.modCore.go.eq_1]
        rw [Nat.modCore.go.eq_1]
        cases Nat.decLe y x with
        | isFalse hnl => rfl
        | isTrue hl =>
          have hxpos : 0 < x := nat_pos_of_le_pos hy hl
          have hlt : x-y < x := Nat.sub_lt hxpos hy
          exact ih (x-y) hlt f1 f2 (Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ hf1)) (Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ hf2))

theorem modCore_eq_self_of_lt (x y : Nat) (hy:0<y) (hlt:x<y) : x.modCore y=x := by
  rw [Nat.modCore.eq_1]
  rw [dite_eq_left hy]
  rw [Nat.modCore.go.eq_1]
  cases Nat.decLe y x with
  | isTrue hle => exact False.elim ((Nat.not_le_of_gt hlt) hle)
  | isFalse hn => rfl

theorem mod_eq_modCore_pos (x y : Nat) (hy:0<y) : x%y=x.modCore y := by
  cases x with
  | zero =>
    change Nat.mod 0 y = Nat.modCore 0 y
    rw [Nat.mod.eq_1]
    rw [Nat.modCore.eq_1]
    rw [dite_eq_left hy]
    rw [Nat.modCore.go.eq_1]
    cases Nat.decLe y 0 with
    | isTrue hle => exact False.elim (Nat.not_lt_zero 0 (Nat.lt_of_lt_of_le hy hle))
    | isFalse hn => rfl
  | succ n =>
    change Nat.mod (n+1) y = Nat.modCore (n+1) y
    rw [Nat.mod.eq_2]
    cases Nat.decLe y (n+1) with
    | isTrue hle => rfl
    | isFalse hn =>
      have hlt : n+1 < y := Nat.lt_of_not_ge hn
      rw [ite_eq_right hn]
      exact (modCore_eq_self_of_lt (n+1) y hy hlt).symm

theorem modCorestep (x y : Nat) (hp:0<y) (hle:y≤x) : x.modCore y = (x-y).modCore y := by
  rw [Nat.modCore.eq_1]
  rw [dite_eq_left hp]
  rw [Nat.modCore.go.eq_1]
  rw [dite_eq_left hle]
  have hxpos : 0 < x := nat_pos_of_le_pos hp hle
  have hlt : x-y < x := Nat.sub_lt hxpos hp
  rw [modCore_go_fuel_irrel y hp (x-y) x (x-y).succ hlt (Nat.lt_succ_self (x-y))]
  have hback : (x-y).modCore y = Nat.modCore.go y hp (x-y).succ (x-y) (Nat.lt_succ_self (x-y)) := by
    rw [Nat.modCore.eq_1]
    rw [dite_eq_left hp]
  rw [hback]

theorem modstep_clean (x y : Nat) (hp:0<y) (hle:y≤x) : x%y=(x-y)%y := by
  rw [mod_eq_modCore_pos x y hp]
  rw [mod_eq_modCore_pos (x-y) y hp]
  exact modCorestep x y hp hle


theorem mod_mul_add_clean (p x y : Nat) (hp:0<p) (hy:y<p) : (x*p+y)%p=y := by
  have hadd0 : Cong p (x*p+y) (0+y) := Cong.add (Cong.mul p x) (Cong.refl p y)
  have hdirect0 : Cong p (x*p+y) y := by
    rw [Nat.zero_add] at hadd0
    exact hadd0
  have hmod : Cong p (x*p+y) ((x*p+y)%p) := Cong.mod p (x*p+y) hp
  have hres : Cong p y ((x*p+y)%p) := Cong.trans (Cong.sym hdirect0) hmod
  exact (Cong.bounded hy (Nat.mod_lt (x*p+y) hp) hres).symm

theorem mod_eq_self_of_lt_clean (x y : Nat) (hy:0<y) (hlt:x<y) : x%y=x := by
  rw [mod_eq_modCore_pos x y hy]
  exact modCore_eq_self_of_lt x y hy hlt

theorem div_add_mod_clean (x y : Nat) (hp:0<y) : y*(x/y)+x%y=x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    cases Nat.decLe y x with
    | isFalse hn =>
      have hlt : x < y := Nat.lt_of_not_ge hn
      rw [div_eq_zero_of_lt_pos x y hp hlt]
      rw [mod_eq_self_of_lt_clean x y hp hlt]
      rw [Nat.mul_zero]
      exact Nat.zero_add x
    | isTrue hle =>
      have hxpos : 0 < x := nat_pos_of_le_pos hp hle
      have hsub : x-y < x := Nat.sub_lt hxpos hp
      have ihr := ih (x-y) hsub
      calc
        y*(x/y)+x%y = y*((x-y)/y+1)+(x-y)%y := by
          rw [divstep x y hp hle]
          rw [modstep_clean x y hp hle]
        _ = (y*((x-y)/y)+y)+(x-y)%y := rfl
        _ = (y*((x-y)/y)+(x-y)%y)+y := add_right_swapped (y*((x-y)/y)) ((x-y)%y) y
        _ = (x-y)+y := congrArg (fun z => z+y) ihr
        _ = x := sub_add_cancel_clean x y hle

theorem sumN_split (a b : Nat) (f : Nat → Nat) :
    sumN (a+b) f = sumN a f + sumN b (fun j => f (a+j)) := by
  induction b with
  | zero => rfl
  | succ n ih =>
    calc
      sumN (a+(n+1)) f = sumN (a+n) f + f (a+n) := rfl
      _ = (sumN a f + sumN n (fun j => f (a+j))) + f (a+n) := congrArg (fun z => z+ f (a+n)) ih
      _ = sumN a f + (sumN n (fun j => f (a+j)) + f (a+n)) := (Nat.add_assoc (sumN a f) (sumN n (fun j => f (a+j))) (f (a+n)))
      _ = sumN a f + sumN (n+1) (fun j => f (a+j)) := rfl

theorem sumN_zero_of_eq_zero (n : Nat) (f : Nat → Nat) (h : ∀ i, i<n → f i=0) : sumN n f=0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc
      sumN (n+1) f = sumN n f + f n := rfl
      _ = 0 + f n := congrArg (fun z => z+f n) (ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self n))))
      _ = 0 + 0 := congrArg (fun z => 0+z) (h n (Nat.lt_succ_self n))
      _ = 0 := rfl

theorem sumN_const (n c : Nat) : sumN n (fun _ => c)=c*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc
      sumN (n+1) (fun _ => c) = sumN n (fun _ => c) + c := rfl
      _ = c*n+c := congrArg (fun z => z+c) ih
      _ = c*(n+1) := rfl

theorem sumN_singleton (n r : Nat) (f : Nat → Nat)
    (hr : r < n) (hone : f r = 1) (hzero : ∀ i, i<n → i≠r → f i=0) :
    sumN n f = 1 := by
  rcases Nat.le.dest (Nat.succ_le_of_lt hr) with ⟨t, ht⟩
  rw [← ht]
  rw [sumN_split (r+1) t]
  rw [sumN_split r 1]
  have hbefore : sumN r f = 0 := sumN_zero_of_eq_zero r f (fun i hi => hzero i (Nat.lt_trans hi hr) (Nat.ne_of_lt hi))
  have hsingle : sumN 1 (fun j => f (r+j)) = 1 := by
    change 0 + f r = 1
    rw [Nat.zero_add]
    exact hone
  have htail : sumN t (fun j => f (r+1+j)) = 0 := by
    apply sumN_zero_of_eq_zero
    intro j hj
    apply hzero
    · have hj2 : (r+1)+j < (r+1)+t := Nat.add_lt_add_left hj (r+1)
      exact Nat.lt_of_lt_of_eq hj2 ht
    · have hrpos : r < r+1+j := Nat.lt_of_lt_of_le (Nat.lt_succ_self r) (Nat.le_add_right (r+1) j)
      exact Nat.ne_of_gt hrpos
  rw [hbefore, hsingle, htail]

theorem Cong.add_cancel_right {p a b c : Nat} (h : Cong p (a+c) (b+c)) : Cong p a b := by
  rcases h with ⟨k,l,heq⟩
  exists k
  exists l
  have heq2 : a+k*p+c = b+l*p+c := by
    calc
      a+k*p+c = a+c+k*p := add_right_swapped a c (k*p)
      _ = b+c+l*p := heq
      _ = b+l*p+c := (add_right_swapped b c (l*p)).symm
  exact add_cancel_right_clean (a+k*p) (b+l*p) c heq2

theorem Cong.add_cancel_left {p a b c : Nat} (h : Cong p (c+a) (c+b)) : Cong p a b := by
  rw [Nat.add_comm c a, Nat.add_comm c b] at h
  exact Cong.add_cancel_right h

theorem Cong.mul_scale {p a b : Nat} (z : Nat) (h : Cong p a b) : Cong p (z*a) (z*b) := by
  rcases h with ⟨k,l,heq⟩
  exists z*k
  exists z*l
  calc
    z*a+(z*k)*p = z*a+z*(k*p) := congrArg (fun q => z*a+q) (mul_assoc_clean z k p)
    _ = z*(a+k*p) := (Nat.mul_add z a (k*p)).symm
    _ = z*(b+l*p) := congrArg (fun q => z*q) heq
    _ = z*b+z*(l*p) := Nat.mul_add z b (l*p)
    _ = z*b+(z*l)*p := congrArg (fun q => z*b+q) (mul_assoc_clean z l p).symm

theorem cong_of_mod_eq (p a b : Nat) (hp : 0 < p) (h : a%p=b%p) : Cong p a b := by
  have ca : Cong p a (a%p) := Cong.mod p a hp
  have cb : Cong p b (b%p) := Cong.mod p b hp
  rw [h] at ca
  exact Cong.trans ca (Cong.sym cb)

theorem mod_eq_of_cong (p a b : Nat) (hp : 0 < p) (h : Cong p a b) : a%p=b%p := by
  have ca : Cong p a (a%p) := Cong.mod p a hp
  have cb : Cong p b (b%p) := Cong.mod p b hp
  have hres : Cong p (a%p) (b%p) := Cong.trans (Cong.trans (Cong.sym ca) h) cb
  exact Cong.bounded (Nat.mod_lt a hp) (Nat.mod_lt b hp) hres

inductive PGChart where
  | aff (x y : Nat) | inf (x : Nat) | pole

def pgChart (p i : Nat) : PGChart :=
  if i < p*p then .aff (i/p) (i%p) else if i < p*p+p then .inf (i-p*p) else .pole

def pgIncident (p : Nat) : PGChart → PGChart → Bool
  | .aff x y, .aff u v => ((x*u)%p == (y+v)%p)
  | .aff x _, .inf u => x == u
  | .aff _ _, .pole => false
  | .inf u, .aff x _ => x == u
  | .inf _, .inf _ => false
  | .inf _, .pole => true
  | .pole, .aff _ _ => false
  | .pole, .inf _ => true
  | .pole, .pole => true

def pg2Mat (p : Nat) : Matrix := fun i j => pgIncident p (pgChart p i) (pgChart p j)

theorem pg2Mat_symm (p i j : Nat) : pg2Mat p i j = pg2Mat p j i := by
  unfold pg2Mat
  cases pgChart p i with
  | aff x y =>
    cases pgChart p j with
    | aff u v =>
      change ((x*u)%p == (y+v)%p) = ((u*x)%p == (v+y)%p)
      rw [Nat.mul_comm x u, Nat.add_comm y v]
    | inf u => rfl
    | pole => rfl
  | inf x =>
    cases pgChart p j with
    | aff u v => rfl
    | inf u => rfl
    | pole => rfl
  | pole =>
    cases pgChart p j with
    | aff u v => rfl
    | inf u => rfl
    | pole => rfl

theorem pgChart_affine (p x y : Nat) (hp : 0 < p) (hx : x < p) (hy : y < p) :
    pgChart p (x*p+y) = .aff x y := by
  unfold pgChart
  have h1 : x*p+y < x*p+p := Nat.add_lt_add_left hy (x*p)
  have h2 : x*p+p = (x+1)*p := (mul_succ_left_eq x p).symm
  have h3 : (x+1)*p ≤ p*p := Nat.mul_le_mul (Nat.succ_le_of_lt hx) (Nat.le_refl p)
  have hlt : x*p+y < p*p := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_eq h1 h2) h3
  rw [ite_eq_left hlt]
  rw [div_mul_add_clean p x y hp hy]
  rw [mod_mul_add_clean p x y hp hy]

theorem pgChart_inf (p x : Nat) (_hp : 0 < p) (hx : x < p) :
    pgChart p (p*p+x) = .inf x := by
  unfold pgChart
  have hn : ¬ p*p+x < p*p := by
    intro hlt
    have hle : p*p ≤ p*p+x := Nat.le_add_right (p*p) x
    exact Nat.lt_irrefl (p*p+x) (Nat.lt_of_lt_of_le hlt hle)
  rw [ite_eq_right hn]
  have hlt : p*p+x < p*p+p := Nat.add_lt_add_left hx (p*p)
  rw [ite_eq_left hlt]
  rw [Nat.add_comm (p*p) x]
  rw [add_sub_cancel_right x (p*p)]

theorem pgChart_pole (p : Nat) : pgChart p (p*p+p) = .pole := by
  unfold pgChart
  have hn1 : ¬ p*p+p < p*p := by
    intro hlt
    have hle : p*p ≤ p*p+p := Nat.le_add_right (p*p) p
    exact Nat.lt_irrefl (p*p+p) (Nat.lt_of_lt_of_le hlt hle)
  have hn2 : ¬ p*p+p < p*p+p := Nat.lt_irrefl (p*p+p)
  rw [ite_eq_right hn1]
  rw [ite_eq_right hn2]

theorem pgChart_spec (p i : Nat) :
    (i < p*p ∧ pgChart p i = .aff (i/p) (i%p)) ∨
    (p*p ≤ i ∧ i < p*p+p ∧ pgChart p i = .inf (i-p*p)) ∨
    (p*p+p ≤ i ∧ pgChart p i = .pole) := by
  unfold pgChart
  cases Nat.decLt i (p*p) with
  | isTrue h =>
    rw [ite_eq_left h]
    exact Or.inl ⟨h,rfl⟩
  | isFalse hn =>
    rw [ite_eq_right hn]
    have hle : p*p ≤ i := Nat.le_of_not_gt hn
    cases Nat.decLt i (p*p+p) with
    | isTrue h =>
      rw [ite_eq_left h]
      exact Or.inr (Or.inl ⟨hle,h,rfl⟩)
    | isFalse hn2 =>
      rw [ite_eq_right hn2]
      exact Or.inr (Or.inr ⟨Nat.le_of_not_gt hn2,rfl⟩)

theorem div_lt_of_lt_mul_self (p i : Nat) (hp : 0 < p) (h : i < p*p) : i/p < p := by
  apply Nat.lt_of_not_ge
  intro hq
  have hm1 : p*p ≤ p*(i/p) := Nat.mul_le_mul_left p hq
  have heuc : (i/p)*p+i%p=i := by
    have h0 := div_add_mod_clean i p hp
    rw [Nat.mul_comm p (i/p)] at h0
    exact h0
  have hm2 : p*(i/p) ≤ (i/p)*p+i%p := by
    rw [Nat.mul_comm p (i/p)]
    exact Nat.le_add_right ((i/p)*p) (i%p)
  have hle : p*p ≤ i := Nat.le_trans hm1 (Nat.le_trans hm2 (Nat.le_of_eq heuc))
  exact (Nat.not_le_of_gt h) hle

theorem pgChart_affine_valid (p i x y : Nat) (hp : 0 < p)
    (_hi : i < pg2Size p) (hc : pgChart p i = .aff x y) : x < p ∧ y < p := by
  rcases pgChart_spec p i with hcase|hcase|hcase
  · rcases hcase with ⟨hib,hceq⟩
    rw [hceq] at hc
    cases hc
    constructor
    · exact div_lt_of_lt_mul_self p i hp hib
    · exact Nat.mod_lt i hp
  · rcases hcase with ⟨hlo,hib,hceq⟩
    rw [hceq] at hc
    contradiction
  · rcases hcase with ⟨hlo,hceq⟩
    rw [hceq] at hc
    contradiction

theorem pgChart_inf_valid (p i x : Nat) (_hp : 0 < p)
    (_hi : i < pg2Size p) (hc : pgChart p i = .inf x) : x < p := by
  rcases pgChart_spec p i with hcase|hcase|hcase
  · rcases hcase with ⟨hib,hceq⟩
    rw [hceq] at hc
    contradiction
  · rcases hcase with ⟨hlo,hib,hceq⟩
    rw [hceq] at hc
    cases hc
    apply Nat.lt_of_not_ge
    intro hq
    have hs := sub_add_cancel_clean i (p*p) hlo
    have hrecom : p*p+(i-p*p)=i := by
      calc
        p*p+(i-p*p) = i-p*p+p*p := Nat.add_comm (p*p) (i-p*p)
        _ = i := hs
    have hadd : p*p+p ≤ p*p+(i-p*p) := Nat.add_le_add_left hq (p*p)
    have hlei : p*p+p ≤ i := Nat.le_trans hadd (Nat.le_of_eq hrecom)
    exact (Nat.not_le_of_gt hib) hlei
  · rcases hcase with ⟨hlo,hceq⟩
    rw [hceq] at hc
    contradiction

def pgEncode (p : Nat) : PGChart → Nat
  | .aff x y => x*p+y
  | .inf x => p*p+x
  | .pole => p*p+p

theorem pgEncode_pgChart (p i : Nat) (hp : 0 < p) (hi : i < pg2Size p) :
    pgEncode p (pgChart p i) = i := by
  rcases pgChart_spec p i with hcase|hcase|hcase
  · rcases hcase with ⟨hib,hceq⟩
    rw [hceq]
    have h0 := div_add_mod_clean i p hp
    rw [Nat.mul_comm p (i/p)] at h0
    exact h0
  · rcases hcase with ⟨hlo,hib,hceq⟩
    rw [hceq]
    calc
      p*p+(i-p*p) = i-p*p+p*p := Nat.add_comm (p*p) (i-p*p)
      _ = i := sub_add_cancel_clean i (p*p) hlo
  · rcases hcase with ⟨hlo,hceq⟩
    rw [hceq]
    have hi1 : i ≤ p*p+p := Nat.le_of_lt_succ hi
    exact Nat.le_antisymm hlo hi1

theorem pgChart_injective_range (p i j : Nat) (hp : 0 < p)
    (hi : i < pg2Size p) (hj : j < pg2Size p)
    (h : pgChart p i = pgChart p j) : i = j := by
  calc
    i = pgEncode p (pgChart p i) := (pgEncode_pgChart p i hp hi).symm
    _ = pgEncode p (pgChart p j) := congrArg (pgEncode p) h
    _ = j := pgEncode_pgChart p j hp hj

theorem nat_beq_true_eq_clean : ∀ a b : Nat, (a==b)=true → a=b := by
  intro a
  induction a with
  | zero =>
    intro b h
    cases b with
    | zero => rfl
    | succ b =>
      change (Nat.zero.beq b.succ)=true at h
      rw [Nat.beq.eq_2] at h
      contradiction
  | succ a ih =>
    intro b h
    cases b with
    | zero =>
      change (Nat.succ a).beq Nat.zero=true at h
      rw [Nat.beq.eq_3] at h
      contradiction
    | succ b =>
      change (Nat.succ a).beq (Nat.succ b)=true at h
      rw [Nat.beq.eq_def] at h
      have hb := ih b h
      exact congrArg Nat.succ hb

theorem nat_eq_beq_true_clean : ∀ a b : Nat, a=b → (a==b)=true := by
  intro a
  induction a with
  | zero =>
    intro b h
    cases h
    rfl
  | succ a ih =>
    intro b h
    cases b with
    | zero => contradiction
    | succ b =>
      have hb : a=b := Nat.succ.inj h
      change (Nat.succ a).beq (Nat.succ b)=true
      rw [Nat.beq.eq_def]
      exact ih b hb

theorem bool_toNat_eq_one_clean (b : Bool) (h : b.toNat=1) : b=true := by
  cases b with
  | false => exact False.elim (Nat.noConfusion h)
  | true => rfl

theorem add_rotate3_clean (a b c : Nat) : a+(b+c)=b+(a+c) := by
  calc
    a+(b+c) = a+(c+b) := congrArg (fun z => a+z) (Nat.add_comm b c)
    _ = (a+c)+b := (Nat.add_assoc a c b).symm
    _ = b+(a+c) := Nat.add_comm (a+c) b

theorem Cong.add_modulus (p r : Nat) : Cong p (r+p) r := by
  exists 0
  exists 1
  calc
    r+p+0*p = r+p+0 := congrArg (fun z => r+p+z) (Nat.zero_mul p)
    _ = r+p := rfl
    _ = r+1*p := congrArg (fun z => r+z) (Nat.one_mul p).symm

theorem cong_affine_solution (p a y : Nat) (hp : 0 < p) (hy : y < p) :
    Cong p (y + (((a%p)+(p-y))%p)) a := by
  have hyclean : y+(p-y)=p := by
    calc
      y+(p-y) = p-y+y := Nat.add_comm y (p-y)
      _ = p := sub_add_cancel_clean p y (Nat.le_of_lt hy)
  have hrewrite : y+((a%p)+(p-y))=(a%p)+p := by
    calc
      y+((a%p)+(p-y)) = (a%p)+(y+(p-y)) := add_rotate3_clean y (a%p) (p-y)
      _ = (a%p)+p := congrArg (fun z => (a%p)+z) hyclean
  have hvmod : Cong p ((a%p)+(p-y)) (((a%p)+(p-y))%p) :=
    Cong.mod p ((a%p)+(p-y)) hp
  have hadd : Cong p (y+((a%p)+(p-y))) (y+(((a%p)+(p-y))%p)) :=
    Cong.add (Cong.refl p y) hvmod
  rw [hrewrite] at hadd
  have hback : Cong p (y+(((a%p)+(p-y))%p)) ((a%p)+p) := Cong.sym hadd
  have hmodp : Cong p ((a%p)+p) (a%p) := Cong.add_modulus p (a%p)
  have hra : Cong p (a%p) a := Cong.sym (Cong.mod p a hp)
  exact Cong.trans (Cong.trans hback hmodp) hra

theorem pgIncident_aff_aff_true_of_cong (p x y u v : Nat) (hp : 0 < p)
    (h : Cong p (x*u) (y+v)) :
    pgIncident p (.aff x y) (.aff u v) = true := by
  change ((x*u)%p == (y+v)%p) = true
  exact nat_eq_beq_true_clean ((x*u)%p) ((y+v)%p) (mod_eq_of_cong p (x*u) (y+v) hp h)

theorem pgIncident_aff_aff_cong_of_true (p x y u v : Nat) (hp : 0 < p)
    (h : pgIncident p (.aff x y) (.aff u v) = true) :
    Cong p (x*u) (y+v) := by
  change ((x*u)%p == (y+v)%p) = true at h
  exact cong_of_mod_eq p (x*u) (y+v) hp (nat_beq_true_eq_clean ((x*u)%p) ((y+v)%p) h)

theorem sumN_blocks (p q : Nat) (f : Nat → Nat) :
    sumN (q*p) f = sumN q (fun u => sumN p (fun v => f (u*p+v))) := by
  induction q with
  | zero =>
    rw [Nat.zero_mul]
    rfl
  | succ q ih =>
    calc
      sumN ((q+1)*p) f = sumN (q*p+p) f := congrArg (fun z => sumN z f) (mul_succ_left_eq q p)
      _ = sumN (q*p) f + sumN p (fun j => f (q*p+j)) := sumN_split (q*p) p f
      _ = sumN q (fun u => sumN p (fun v => f (u*p+v))) + sumN p (fun v => f (q*p+v)) :=
        congrArg (fun z => z + sumN p (fun j => f (q*p+j))) ih
      _ = sumN (q+1) (fun u => sumN p (fun v => f (u*p+v))) := rfl

theorem sumN_pg2_split (p : Nat) (f : Nat → Nat) :
    sumN (pg2Size p) f =
      sumN (p*p) f + sumN p (fun j => f (p*p+j)) + f (p*p+p) := by
  calc
    sumN (pg2Size p) f = sumN (p*p+(p+1)) f := rfl
    _ = sumN (p*p) f + sumN (p+1) (fun j => f (p*p+j)) := sumN_split (p*p) (p+1) f
    _ = sumN (p*p) f + (sumN p (fun j => f (p*p+j)) + f (p*p+p)) := rfl
    _ = sumN (p*p) f + sumN p (fun j => f (p*p+j)) + f (p*p+p) := (Nat.add_assoc _ _ _).symm

theorem sumN_singleton_value (n r c : Nat) (f : Nat → Nat)
    (hr : r < n) (hone : f r = c) (hzero : ∀ i, i<n → i≠r → f i=0) :
    sumN n f = c := by
  rcases Nat.le.dest (Nat.succ_le_of_lt hr) with ⟨t, ht⟩
  rw [← ht]
  rw [sumN_split (r+1) t]
  rw [sumN_split r 1]
  have hbefore : sumN r f = 0 := sumN_zero_of_eq_zero r f (fun i hi => hzero i (Nat.lt_trans hi hr) (Nat.ne_of_lt hi))
  have hsingle : sumN 1 (fun j => f (r+j)) = c := by
    change 0 + f r = c
    rw [Nat.zero_add]
    exact hone
  have htail : sumN t (fun j => f (r+1+j)) = 0 := by
    apply sumN_zero_of_eq_zero
    intro j hj
    apply hzero
    · have hj2 : (r+1)+j < (r+1)+t := Nat.add_lt_add_left hj (r+1)
      exact Nat.lt_of_lt_of_eq hj2 ht
    · have hrpos : r < r+1+j := Nat.lt_of_lt_of_le (Nat.lt_succ_self r) (Nat.le_add_right (r+1) j)
      exact Nat.ne_of_gt hrpos
  rw [hbefore, hsingle, htail]
  exact Nat.zero_add c

theorem nat_beq_false_of_ne_clean (a b : Nat) (h : a≠b) : (a==b)=false := by
  cases hb : (a==b) with
  | false => rfl
  | true =>
    exact False.elim (h (nat_beq_true_eq_clean a b hb))

theorem pg_aff_col_block_count (p x y u : Nat) (hp : 0 < p)
    (hy : y < p) (hu : u < p) :
    sumN p (fun v => (pgIncident p (.aff x y) (pgChart p (u*p+v))).toNat) = 1 := by
  let r := (((x*u)%p)+(p-y))%p
  have hr : r < p := Nat.mod_lt _ hp
  apply sumN_singleton p r (fun v => (pgIncident p (.aff x y) (pgChart p (u*p+v))).toNat) hr
  · have hcr : pgChart p (u*p+r) = .aff u r := pgChart_affine p u r hp hu hr
    have hsol0 : Cong p (y+r) (x*u) := cong_affine_solution p (x*u) y hp hy
    have hsol : Cong p (x*u) (y+r) := Cong.sym hsol0
    have hb : pgIncident p (.aff x y) (.aff u r) = true :=
      pgIncident_aff_aff_true_of_cong p x y u r hp hsol
    rw [hcr]
    rw [hb]
    rfl
  · intro v hv hne
    have hcv : pgChart p (u*p+v) = .aff u v := pgChart_affine p u v hp hu hv
    rw [hcv]
    cases hb : pgIncident p (.aff x y) (.aff u v) with
    | false => rfl
    | true =>
      have hvc0 : Cong p (x*u) (y+v) := pgIncident_aff_aff_cong_of_true p x y u v hp hb
      have hsol0 : Cong p (y+r) (x*u) := cong_affine_solution p (x*u) y hp hy
      have hsol : Cong p (x*u) (y+r) := Cong.sym hsol0
      have hboth : Cong p (y+v) (y+r) := Cong.trans (Cong.sym hvc0) hsol
      have hcore : Cong p v r := Cong.add_cancel_left hboth
      have heq : v = r := Cong.bounded hv hr hcore
      exact False.elim (hne heq)

theorem pg_aff_aff_count (p x y : Nat) (hp : 0 < p) (_hx : x < p) (hy : y < p) :
    sumN (p*p) (fun j => (pgIncident p (.aff x y) (pgChart p j)).toNat) = p := by
  rw [sumN_blocks p p]
  have hblocks : sumN p (fun u => sumN p (fun v => (pgIncident p (.aff x y) (pgChart p (u*p+v))).toNat)) =
      sumN p (fun _ => 1) := by
    apply sumN_congr
    intro u hu
    exact pg_aff_col_block_count p x y u hp hy hu
  calc
    sumN p (fun u => sumN p (fun v => (pgIncident p (.aff x y) (pgChart p (u*p+v))).toNat)) =
        sumN p (fun _ => 1) := hblocks
    _ = 1*p := sumN_const p 1
    _ = p := Nat.one_mul p

theorem pg_aff_inf_count (p x y : Nat) (hp : 0 < p) (hx : x < p) :
    sumN p (fun j => (pgIncident p (.aff x y) (pgChart p (p*p+j))).toNat) = 1 := by
  apply sumN_singleton p x _ hx
  · rw [pgChart_inf p x hp hx]
    change ((x == x).toNat = 1)
    rw [nat_eq_beq_true_clean x x rfl]
    rfl
  · intro j hj hne
    rw [pgChart_inf p j hp hj]
    change ((x == j).toNat = 0)
    rw [nat_beq_false_of_ne_clean x j (fun h => hne h.symm)]
    rfl

theorem pg_inf_aff_count (p x : Nat) (hp : 0 < p) (hx : x < p) :
    sumN (p*p) (fun j => (pgIncident p (.inf x) (pgChart p j)).toNat) = p := by
  rw [sumN_blocks p p]
  apply sumN_singleton_value p x p _ hx
  · have hfun : sumN p (fun v => (pgIncident p (.inf x) (pgChart p (x*p+v))).toNat) =
        sumN p (fun _ => 1) := by
      apply sumN_congr
      intro v hv
      rw [pgChart_affine p x v hp hx hv]
      change ((x == x).toNat = 1)
      rw [nat_eq_beq_true_clean x x rfl]
      rfl
    calc
      sumN p (fun v => (pgIncident p (.inf x) (pgChart p (x*p+v))).toNat) = sumN p (fun _ => 1) := hfun
      _ = 1*p := sumN_const p 1
      _ = p := Nat.one_mul p
  · intro u hu hne
    apply sumN_zero_of_eq_zero
    intro v hv
    rw [pgChart_affine p u v hp hu hv]
    change ((u == x).toNat = 0)
    rw [nat_beq_false_of_ne_clean u x hne]
    rfl

theorem pg_inf_inf_count_zero (p x : Nat) (hp : 0 < p) :
    sumN p (fun j => (pgIncident p (.inf x) (pgChart p (p*p+j))).toNat) = 0 := by
  apply sumN_zero_of_eq_zero
  intro j hj
  rw [pgChart_inf p j hp hj]
  rfl

theorem pg_inf_pole_value (p x : Nat) :
    (pgIncident p (.inf x) (pgChart p (p*p+p))).toNat = 1 := by
  rw [pgChart_pole]
  rfl

theorem pg_pole_aff_count_zero (p : Nat) (hp : 0 < p) :
    sumN (p*p) (fun j => (pgIncident p .pole (pgChart p j)).toNat) = 0 := by
  rw [sumN_blocks p p]
  apply sumN_zero_of_eq_zero
  intro u hu
  apply sumN_zero_of_eq_zero
  intro v hv
  rw [pgChart_affine p u v hp hu hv]
  rfl

theorem pg_pole_inf_count (p : Nat) (hp : 0 < p) :
    sumN p (fun j => (pgIncident p .pole (pgChart p (p*p+j))).toNat) = p := by
  have hfun : sumN p (fun j => (pgIncident p .pole (pgChart p (p*p+j))).toNat) =
      sumN p (fun _ => 1) := by
    apply sumN_congr
    intro j hj
    rw [pgChart_inf p j hp hj]
    rfl
  calc
    sumN p (fun j => (pgIncident p .pole (pgChart p (p*p+j))).toNat) = sumN p (fun _ => 1) := hfun
    _ = 1*p := sumN_const p 1
    _ = p := Nat.one_mul p

theorem pg_pole_pole_value (p : Nat) :
    (pgIncident p .pole (pgChart p (p*p+p))).toNat = 1 := by
  rw [pgChart_pole]
  rfl

theorem prime_pos_clean (p : Nat) (hp : NatPrime p) : 0 < p :=
  Nat.lt_of_lt_of_le (by decide : 0 < 2) hp.left

theorem pg2Mat_row_weight (p : Nat) (hp : NatPrime p) (i : Fin (pg2Size p)) :
    sumN (pg2Size p) (fun j => (pg2Mat p i j).toNat) = p+1 := by
  rw [sumN_pg2_split]
  unfold pg2Mat
  cases hc : pgChart p i.val with
  | aff x y =>
    have hp0 : 0 < p := prime_pos_clean p hp
    have hb := pgChart_affine_valid p i x y hp0 i.isLt hc
    have haa : sumN (p*p) (fun j => (pgIncident p (.aff x y) (pgChart p j)).toNat) = p :=
      pg_aff_aff_count p x y hp0 hb.left hb.right
    have hai : sumN p (fun j => (pgIncident p (.aff x y) (pgChart p (p*p+j))).toNat) = 1 :=
      pg_aff_inf_count p x y hp0 hb.left
    have hpole : (pgIncident p (.aff x y) (pgChart p (p*p+p))).toNat = 0 := by
      rw [pgChart_pole]
      rfl
    rw [haa, hai, hpole]
  | inf x =>
    have hp0 : 0 < p := prime_pos_clean p hp
    have hx : x < p := pgChart_inf_valid p i x hp0 i.isLt hc
    have hia : sumN (p*p) (fun j => (pgIncident p (.inf x) (pgChart p j)).toNat) = p :=
      pg_inf_aff_count p x hp0 hx
    have hii : sumN p (fun j => (pgIncident p (.inf x) (pgChart p (p*p+j))).toNat) = 0 :=
      pg_inf_inf_count_zero p x hp0
    have hpole : (pgIncident p (.inf x) (pgChart p (p*p+p))).toNat = 1 :=
      pg_inf_pole_value p x
    rw [hia, hii, hpole]
  | pole =>
    have hp0 : 0 < p := prime_pos_clean p hp
    have hpa : sumN (p*p) (fun j => (pgIncident p .pole (pgChart p j)).toNat) = 0 :=
      pg_pole_aff_count_zero p hp0
    have hpi : sumN p (fun j => (pgIncident p .pole (pgChart p (p*p+j))).toNat) = p :=
      pg_pole_inf_count p hp0
    have hpole : (pgIncident p .pole (pgChart p (p*p+p))).toNat = 1 :=
      pg_pole_pole_value p
    rw [hpa, hpi, hpole]
    rw [Nat.zero_add]

theorem pg2Mat_col_weight (p : Nat) (hp : NatPrime p) (j : Fin (pg2Size p)) :
    sumN (pg2Size p) (fun i => (pg2Mat p i j).toNat) = p+1 := by
  have hcongr : sumN (pg2Size p) (fun i => (pg2Mat p i j).toNat) =
      sumN (pg2Size p) (fun i => (pg2Mat p j i).toNat) := by
    apply sumN_congr
    intro i hi
    exact congrArg Bool.toNat (pg2Mat_symm p i j)
  rw [hcongr]
  exact pg2Mat_row_weight p hp j

theorem pg2Mat_weight (p : Nat) (hp : NatPrime p) :
    matWeight (pg2Size p) (pg2Size p) (pg2Mat p) = (p+1)*pg2Size p := by
  unfold matWeight
  have hrows : sumN (pg2Size p) (fun i => sumN (pg2Size p) (fun j => (pg2Mat p i j).toNat)) =
      sumN (pg2Size p) (fun _ => p+1) := by
    apply sumN_congr
    intro i hi
    exact pg2Mat_row_weight p hp ⟨i,hi⟩
  calc
    sumN (pg2Size p) (fun i => sumN (pg2Size p) (fun j => (pg2Mat p i j).toNat)) =
        sumN (pg2Size p) (fun _ => p+1) := hrows
    _ = (p+1)*pg2Size p := sumN_const (pg2Size p) (p+1)

theorem Cong.mul_leftmod (p n : Nat) : Cong p (p*n) 0 := by
  rw [Nat.mul_comm p n]
  exact Cong.mul p n

theorem cong_transport_span (p d u v z : Nat) (hz : Span d p z)
    (h : Cong p (d*u) (d*v)) : Cong p (z*u) (z*v) := by
  induction hz with
  | left => exact h
  | right =>
    exact Cong.trans (Cong.mul_leftmod p u) (Cong.sym (Cong.mul_leftmod p v))
  | gap hu hus ihu ihus =>
    rename_i cu cv
    rw [mul_add_right_clean cu cv u, mul_add_right_clean cu cv v] at ihus
    have hrep : Cong p ((cu*u)+(cv*u)) ((cu*v)+(cv*u)) := Cong.add ihu (Cong.refl p (cv*u))
    have hboth : Cong p ((cu*v)+(cv*u)) ((cu*v)+(cv*v)) := Cong.trans (Cong.sym hrep) ihus
    exact Cong.add_cancel_left hboth

theorem le_of_dvd_pos_clean {g d : Nat} (hd : 0 < d) (h : g ∣ d) : g ≤ d := by
  rcases h with ⟨a,ha⟩
  cases a with
  | zero =>
    rw [Nat.mul_zero] at ha
    exact False.elim ((Nat.not_lt_zero d) (ha.symm ▸ hd))
  | succ a =>
    calc
      g ≤ g*a+g := Nat.le_add_left g (g*a)
      _ = g*(a+1) := rfl
      _ = d := ha.symm

theorem mul_mod_self_left_clean (g q : Nat) (hg : 0 < g) : (g*q)%g=0 := by
  have hc : Cong g (g*q) 0 := Cong.mul_leftmod g q
  have hm := mod_eq_of_cong g (g*q) 0 hg hc
  exact hm

theorem prime_span_one (p d : Nat) (hp : NatPrime p) (hd0 : 0 < d) (hdp : d < p) :
    Span d p 1 := by
  rcases gcd_span d p with ⟨g,hgd,hgp,hs⟩
  have hgpos : 0 < g := by
    cases g with
    | zero =>
      rcases hgd with ⟨a,ha⟩
      rw [Nat.zero_mul] at ha
      exact False.elim ((Nat.not_lt_zero d) (ha.symm ▸ hd0))
    | succ g => exact Nat.zero_lt_succ g
  have hgdle : g ≤ d := le_of_dvd_pos_clean hd0 hgd
  have hgp_lt : g < p := Nat.lt_of_le_of_lt hgdle hdp
  have hg1 : g = 1 := by
    cases g with
    | zero => exact False.elim (Nat.not_lt_zero 0 hgpos)
    | succ g0 =>
      cases g0 with
      | zero => rfl
      | succ g1 =>
        have hg2 : 2 ≤ g1.succ.succ := Nat.le_add_left 2 g1
        rcases hgp with ⟨q,hq⟩
        have hmod0 : p % g1.succ.succ = 0 := by
          rw [hq]
          exact mul_mod_self_left_clean g1.succ.succ q hgpos
        exact False.elim ((hp.right ⟨g1.succ.succ,hgp_lt⟩ hg2) hmod0)
  rw [hg1] at hs
  exact hs

theorem cong_slope_gap (p x1 y1 x2 y2 u t d : Nat)
    (h1 : Cong p (x1*u) (y1+t)) (h2 : Cong p (x2*u) (y2+t))
    (hd : x1+d=x2) : Cong p (y1+d*u) y2 := by
  rw [← hd] at h2
  rw [mul_add_right_clean x1 d u] at h2
  have hsum : Cong p ((y1+t)+d*u) (x1*u+d*u) :=
    Cong.add (Cong.sym h1) (Cong.refl p (d*u))
  have hboth : Cong p ((y1+t)+d*u) (y2+t) := Cong.trans hsum h2
  rw [← add_right_swapped y1 t (d*u)] at hboth
  exact Cong.add_cancel_right hboth

theorem pos_of_ne_zero_clean (n : Nat) (h : n≠0) : 0<n := by
  cases n with
  | zero => exact False.elim (h rfl)
  | succ n => exact Nat.zero_lt_succ n

theorem pg_aff_common_lines_unique_ordered (p x1 y1 x2 y2 u1 v1 u2 v2 d : Nat)
    (hp : NatPrime p)
    (_hx2 : x2 < p)
    (_hy1 : y1 < p) (_hy2 : y2 < p)
    (hu1 : u1 < p) (hv1 : v1 < p) (hu2 : u2 < p) (hv2 : v2 < p)
    (hdpos : 0 < d) (hdp : d < p) (hd : x1+d=x2)
    (h11 : pgIncident p (.aff x1 y1) (.aff u1 v1) = true)
    (h12 : pgIncident p (.aff x1 y1) (.aff u2 v2) = true)
    (h21 : pgIncident p (.aff x2 y2) (.aff u1 v1) = true)
    (h22 : pgIncident p (.aff x2 y2) (.aff u2 v2) = true) :
    .aff u1 v1 = (.aff u2 v2 : PGChart) := by
  have hp0 : 0 < p := prime_pos_clean p hp
  have c11 : Cong p (x1*u1) (y1+v1) := pgIncident_aff_aff_cong_of_true p x1 y1 u1 v1 hp0 h11
  have c12 : Cong p (x1*u2) (y1+v2) := pgIncident_aff_aff_cong_of_true p x1 y1 u2 v2 hp0 h12
  have c21 : Cong p (x2*u1) (y2+v1) := pgIncident_aff_aff_cong_of_true p x2 y2 u1 v1 hp0 h21
  have c22 : Cong p (x2*u2) (y2+v2) := pgIncident_aff_aff_cong_of_true p x2 y2 u2 v2 hp0 h22
  have g1 : Cong p (y1+d*u1) y2 := cong_slope_gap p x1 y1 x2 y2 u1 v1 d c11 c21 hd
  have g2 : Cong p (y1+d*u2) y2 := cong_slope_gap p x1 y1 x2 y2 u2 v2 d c12 c22 hd
  have hboth : Cong p (y1+d*u1) (y1+d*u2) := Cong.trans g1 (Cong.sym g2)
  have hdc : Cong p (d*u1) (d*u2) := Cong.add_cancel_left hboth
  have hspan : Span d p 1 := prime_span_one p d hp hdpos hdp
  have hscale : Cong p (1*u1) (1*u2) := cong_transport_span p d u1 u2 1 hspan hdc
  rw [Nat.one_mul, Nat.one_mul] at hscale
  have hu : u1 = u2 := Cong.bounded hu1 hu2 hscale
  rw [hu] at c11
  have hvv0 : Cong p (y1+v1) (y1+v2) := Cong.trans (Cong.sym c11) c12
  have hvv1 : Cong p v1 v2 := Cong.add_cancel_left hvv0
  have hv : v1 = v2 := Cong.bounded hv1 hv2 hvv1
  rw [hu,hv]

theorem pg_aff_common_lines_unique (p x1 y1 x2 y2 u1 v1 u2 v2 : Nat)
    (hp : NatPrime p)
    (hx1 : x1 < p) (hx2 : x2 < p)
    (hy1 : y1 < p) (hy2 : y2 < p)
    (hu1 : u1 < p) (hv1 : v1 < p) (hu2 : u2 < p) (hv2 : v2 < p)
    (hxne : x1 ≠ x2)
    (h11 : pgIncident p (.aff x1 y1) (.aff u1 v1) = true)
    (h12 : pgIncident p (.aff x1 y1) (.aff u2 v2) = true)
    (h21 : pgIncident p (.aff x2 y2) (.aff u1 v1) = true)
    (h22 : pgIncident p (.aff x2 y2) (.aff u2 v2) = true) :
    .aff u1 v1 = (.aff u2 v2 : PGChart) := by
  rcases Nat.lt_or_ge x1 x2 with hlt|hge
  · rcases Nat.le.dest (Nat.le_of_lt hlt) with ⟨d,hd⟩
    have hd0 : 0 < d := by
      apply pos_of_ne_zero_clean
      intro hz
      rw [hz] at hd
      exact hxne hd
    have hdle : d ≤ x1+d := Nat.le_add_left d x1
    have hdle2 : d ≤ x2 := hd ▸ hdle
    have hdp : d < p := Nat.lt_of_le_of_lt hdle2 hx2
    exact pg_aff_common_lines_unique_ordered p x1 y1 x2 y2 u1 v1 u2 v2 d hp hx2 hy1 hy2 hu1 hv1 hu2 hv2 hd0 hdp hd h11 h12 h21 h22
  · rcases Nat.eq_or_lt_of_le hge with heq|hlt2
    · exact False.elim (hxne heq.symm)
    · rcases Nat.le.dest (Nat.le_of_lt hlt2) with ⟨d,hd⟩
      have hd0 : 0 < d := by
        apply pos_of_ne_zero_clean
        intro hz
        rw [hz] at hd
        exact (fun h => hxne h.symm) hd
      have hdle : d ≤ x2+d := Nat.le_add_left d x2
      have hdle1 : d ≤ x1 := hd ▸ hdle
      have hdp : d < p := Nat.lt_of_le_of_lt hdle1 hx1
      exact pg_aff_common_lines_unique_ordered p x2 y2 x1 y1 u1 v1 u2 v2 d hp hx1 hy2 hy1 hu1 hv1 hu2 hv2 hd0 hdp hd h21 h22 h11 h12

def PGValidChart (p : Nat) : PGChart → Prop
  | .aff x y => x < p ∧ y < p
  | .inf x => x < p
  | .pole => True

theorem pgChart_valid (p i : Nat) (hp : 0 < p) (hi : i < pg2Size p) :
    PGValidChart p (pgChart p i) := by
  cases hc : pgChart p i with
  | aff x y =>
    exact pgChart_affine_valid p i x y hp hi hc
  | inf x =>
    exact pgChart_inf_valid p i x hp hi hc
  | pole =>
    trivial

theorem pgIncident_aff_inf_eq_of_true (p x y u : Nat)
    (h : pgIncident p (.aff x y) (.inf u) = true) : x = u := by
  change (x == u) = true at h
  exact nat_beq_true_eq_clean x u h

theorem pgIncident_inf_aff_eq_of_true (p z u v : Nat)
    (h : pgIncident p (.inf z) (.aff u v) = true) : u = z := by
  change (u == z) = true at h
  exact nat_beq_true_eq_clean u z h

theorem pg_unique_common_aff_inf (p x y z : Nat) (hp0 : 0 < p) (_hy : y < p)
    (c1 c2 : PGChart) (vc1 : PGValidChart p c1) (vc2 : PGValidChart p c2)
    (h11 : pgIncident p (.aff x y) c1 = true)
    (h12 : pgIncident p (.aff x y) c2 = true)
    (h21 : pgIncident p (.inf z) c1 = true)
    (h22 : pgIncident p (.inf z) c2 = true) : c1 = c2 := by
  cases c1 with
  | aff u1 v1 =>
    cases c2 with
    | aff u2 v2 =>
      have hu1 : u1 = z := pgIncident_inf_aff_eq_of_true p z u1 v1 h21
      have hu2 : u2 = z := pgIncident_inf_aff_eq_of_true p z u2 v2 h22
      have c11 : Cong p (x*u1) (y+v1) := pgIncident_aff_aff_cong_of_true p x y u1 v1 hp0 h11
      have c12 : Cong p (x*u2) (y+v2) := pgIncident_aff_aff_cong_of_true p x y u2 v2 hp0 h12
      rw [hu1] at c11
      rw [hu2] at c12
      have hvv0 : Cong p (y+v1) (y+v2) := Cong.trans (Cong.sym c11) c12
      have hvv1 : Cong p v1 v2 := Cong.add_cancel_left hvv0
      have hv : v1 = v2 := Cong.bounded vc1.right vc2.right hvv1
      rw [hu1,hu2,hv]
    | inf u2 =>
      contradiction
    | pole =>
      contradiction
  | inf u1 =>
    contradiction
  | pole =>
    contradiction

theorem pg_unique_common_aff_pole (p x y : Nat)
    (c1 c2 : PGChart)
    (h11 : pgIncident p (.aff x y) c1 = true)
    (h12 : pgIncident p (.aff x y) c2 = true)
    (h21 : pgIncident p .pole c1 = true)
    (h22 : pgIncident p .pole c2 = true) : c1 = c2 := by
  cases c1 with
  | aff u1 v1 => contradiction
  | inf u1 =>
    cases c2 with
    | aff u2 v2 => contradiction
    | inf u2 =>
      have hu1 : x = u1 := pgIncident_aff_inf_eq_of_true p x y u1 h11
      have hu2 : x = u2 := pgIncident_aff_inf_eq_of_true p x y u2 h12
      rw [← hu1, ← hu2]
    | pole => contradiction
  | pole => contradiction

theorem pg_common_col_inf_inf_eq_pole (p x1 x2 : Nat) (hx : x1 ≠ x2) (c : PGChart)
    (h1 : pgIncident p (.inf x1) c = true)
    (h2 : pgIncident p (.inf x2) c = true) : c = .pole := by
  cases c with
  | aff u v =>
    have h1e : u = x1 := pgIncident_inf_aff_eq_of_true p x1 u v h1
    have h2e : u = x2 := pgIncident_inf_aff_eq_of_true p x2 u v h2
    exact False.elim (hx (h1e.symm.trans h2e))
  | inf u =>
    contradiction
  | pole =>
    rfl

theorem pg_unique_common_inf_inf (p x1 x2 : Nat) (hx : x1 ≠ x2)
    (c1 c2 : PGChart)
    (h11 : pgIncident p (.inf x1) c1 = true)
    (h12 : pgIncident p (.inf x1) c2 = true)
    (h21 : pgIncident p (.inf x2) c1 = true)
    (h22 : pgIncident p (.inf x2) c2 = true) : c1 = c2 := by
  rw [pg_common_col_inf_inf_eq_pole p x1 x2 hx c1 h11 h21]
  rw [pg_common_col_inf_inf_eq_pole p x1 x2 hx c2 h12 h22]

theorem pg_common_col_inf_pole_eq_pole (p x : Nat) (c : PGChart)
    (h1 : pgIncident p (.inf x) c = true)
    (h2 : pgIncident p .pole c = true) : c = .pole := by
  cases c with
  | aff u v => contradiction
  | inf u => contradiction
  | pole => rfl

theorem pg_unique_common_inf_pole (p x : Nat)
    (c1 c2 : PGChart)
    (h11 : pgIncident p (.inf x) c1 = true)
    (h12 : pgIncident p (.inf x) c2 = true)
    (h21 : pgIncident p .pole c1 = true)
    (h22 : pgIncident p .pole c2 = true) : c1 = c2 := by
  rw [pg_common_col_inf_pole_eq_pole p x c1 h11 h21]
  rw [pg_common_col_inf_pole_eq_pole p x c2 h12 h22]

theorem pg_aff_same_x_no_shared_line (p x y1 y2 u v : Nat) (hp0 : 0 < p)
    (hy1 : y1 < p) (hy2 : y2 < p) (hyne : y1 ≠ y2)
    (h1 : pgIncident p (.aff x y1) (.aff u v) = true)
    (h2 : pgIncident p (.aff x y2) (.aff u v) = true) : False := by
  have c1 : Cong p (x*u) (y1+v) := pgIncident_aff_aff_cong_of_true p x y1 u v hp0 h1
  have c2 : Cong p (x*u) (y2+v) := pgIncident_aff_aff_cong_of_true p x y2 u v hp0 h2
  have hboth : Cong p (y1+v) (y2+v) := Cong.trans (Cong.sym c1) c2
  have hy : Cong p y1 y2 := Cong.add_cancel_right hboth
  exact hyne (Cong.bounded hy1 hy2 hy)

theorem pg_unique_common_aff_aff (p x1 y1 x2 y2 : Nat) (hp : NatPrime p)
    (hx1 : x1 < p) (hy1 : y1 < p) (hx2 : x2 < p) (hy2 : y2 < p)
    (hrows : (.aff x1 y1 : PGChart) ≠ .aff x2 y2)
    (c1 c2 : PGChart) (vc1 : PGValidChart p c1) (vc2 : PGValidChart p c2)
    (h11 : pgIncident p (.aff x1 y1) c1 = true)
    (h12 : pgIncident p (.aff x1 y1) c2 = true)
    (h21 : pgIncident p (.aff x2 y2) c1 = true)
    (h22 : pgIncident p (.aff x2 y2) c2 = true) : c1 = c2 := by
  have hp0 : 0 < p := prime_pos_clean p hp
  cases c1 with
  | aff u1 v1 =>
    cases c2 with
    | aff u2 v2 =>
      by_cases hxeq : x1 = x2
      · have hyne : y1 ≠ y2 := by
          intro hyeq
          apply hrows
          rw [hxeq, hyeq]
        rw [← hxeq] at h21
        exact False.elim (pg_aff_same_x_no_shared_line p x1 y1 y2 u1 v1 hp0 hy1 hy2 hyne h11 h21)
      · exact pg_aff_common_lines_unique p x1 y1 x2 y2 u1 v1 u2 v2 hp hx1 hx2 hy1 hy2 vc1.left vc1.right vc2.left vc2.right hxeq h11 h12 h21 h22
    | inf a2 =>
      have ha21 : x1 = a2 := pgIncident_aff_inf_eq_of_true p x1 y1 a2 h12
      have ha22 : x2 = a2 := pgIncident_aff_inf_eq_of_true p x2 y2 a2 h22
      have hxeq : x1 = x2 := ha21.trans ha22.symm
      have hyne : y1 ≠ y2 := by
        intro hyeq
        apply hrows
        rw [hxeq, hyeq]
      rw [← hxeq] at h21
      exact False.elim (pg_aff_same_x_no_shared_line p x1 y1 y2 u1 v1 hp0 hy1 hy2 hyne h11 h21)
    | pole =>
      contradiction
  | inf a1 =>
    cases c2 with
    | aff u2 v2 =>
      have ha11 : x1 = a1 := pgIncident_aff_inf_eq_of_true p x1 y1 a1 h11
      have ha12 : x2 = a1 := pgIncident_aff_inf_eq_of_true p x2 y2 a1 h21
      have hxeq : x1 = x2 := ha11.trans ha12.symm
      have hyne : y1 ≠ y2 := by
        intro hyeq
        apply hrows
        rw [hxeq, hyeq]
      rw [← hxeq] at h22
      exact False.elim (pg_aff_same_x_no_shared_line p x1 y1 y2 u2 v2 hp0 hy1 hy2 hyne h12 h22)
    | inf a2 =>
      have ha11 : x1 = a1 := pgIncident_aff_inf_eq_of_true p x1 y1 a1 h11
      have ha12 : x1 = a2 := pgIncident_aff_inf_eq_of_true p x1 y1 a2 h12
      rw [← ha11, ← ha12]
    | pole =>
      contradiction
  | pole =>
    contradiction

theorem pg_common_unique (p : Nat) (hp : NatPrime p) (a b c d : PGChart)
    (va : PGValidChart p a) (vb : PGValidChart p b) (vc : PGValidChart p c) (vd : PGValidChart p d) (hne : a ≠ b)
    (hac : pgIncident p a c = true) (had : pgIncident p a d = true)
    (hbc : pgIncident p b c = true) (hbd : pgIncident p b d = true) : c = d := by
  cases a <;> cases b
  case aff.aff x1 y1 x2 y2 =>
    exact pg_unique_common_aff_aff p x1 y1 x2 y2 hp va.left va.right vb.left vb.right hne c d vc vd hac had hbc hbd
  case aff.inf x y z =>
    exact pg_unique_common_aff_inf p x y z (prime_pos_clean p hp) va.right c d vc vd hac had hbc hbd
  case aff.pole x y =>
    exact pg_unique_common_aff_pole p x y c d hac had hbc hbd
  case inf.aff z x y =>
    exact pg_unique_common_aff_inf p x y z (prime_pos_clean p hp) vb.right c d vc vd hbc hbd hac had
  case inf.inf x1 x2 =>
    exact pg_unique_common_inf_inf p x1 x2 (fun he => hne (congrArg PGChart.inf he)) c d hac had hbc hbd
  case inf.pole x =>
    exact pg_unique_common_inf_pole p x c d hac had hbc hbd
  case pole.aff x y =>
    exact pg_unique_common_aff_pole p x y c d hbc hbd hac had
  case pole.inf x =>
    exact pg_unique_common_inf_pole p x c d hbc hbd hac had
  case pole.pole =>
    exact False.elim (hne rfl)

theorem pg2Mat_k22_free (p : Nat) (hp : NatPrime p) : IsK22Free (pg2Size p) (pg2Size p) (pg2Mat p) := by
  intro a b c d h
  obtain ⟨hab,hcd,hac,had,hbc,hbd⟩ := h
  have hpos := prime_pos_clean p hp
  have hinj (i j : Fin (pg2Size p)) (e : pgChart p i = pgChart p j) : i = j := Fin.ext (pgChart_injective_range p i j hpos i.isLt j.isLt e)
  exact hcd (hinj c d (pg_common_unique p hp _ _ _ _ (pgChart_valid p a hpos a.isLt) (pgChart_valid p b hpos b.isLt) (pgChart_valid p c hpos c.isLt) (pgChart_valid p d hpos d.isLt) (fun e => hab (hinj a b e)) hac had hbc hbd))

abbrev Port := Nat × Nat

inductive SumCircuit where
  | empty
  | wire (dst src : Port)
  | overlay (a b : SumCircuit)
  | relabel (outMap inMap : Port → Port) (c : SumCircuit)
  | gather (k : Port) (src : List Port) (c : SumCircuit)
  | scatter (k : Port) (dst : List Port) (c : SumCircuit)

def portDot (xs : List Port) (f : Port → Nat) : Nat := xs.foldr (fun i z => f i + z) 0

def overridePort (f : Port → Nat) (k : Port) (v : Nat) (i : Port) := if i = k then v else f i

def SumCircuit.eval : SumCircuit → (Port → Nat) → (Port → Nat) → Nat
  | .empty, _, _ => 0
  | .wire o i, g, f => g o * f i
  | .overlay a b, g, f => a.eval g f + b.eval g f
  | .relabel om im c, g, f => c.eval (fun i => g (om i)) (fun j => f (im j))
  | .gather k xs c, g, f => c.eval g (overridePort f k (portDot xs f))
  | .scatter k xs c, g, f => c.eval (overridePort g k (portDot xs g)) f

def SumCircuit.wires : SumCircuit → Nat
  | .empty => 0
  | .wire _ _ => 1
  | .overlay a b => a.wires + b.wires
  | .relabel _ _ c => c.wires
  | .gather _ xs c => xs.length + c.wires
  | .scatter _ xs c => xs.length + c.wires

def portDelta (i j : Port) : Nat := if j=i then 1 else 0

def SumCircuit.pathCount (c : SumCircuit) (o i : Port) := c.eval (portDelta o) (portDelta i)

def ComputesSum (C : SumCircuit) (m n h w : Nat) (B H : Matrix) : Prop :=
  ∀ a : Fin m, ∀ b : Fin n, ∀ x : Fin h, ∀ y : Fin w,
    C.pathCount (a.val,x.val) (b.val,y.val) = ((B a b && H x y).toNat)

theorem portDot_congr (xs : List Port) (f1 f2 : Port → Nat)
    (h : ∀ i, f1 i = f2 i) : portDot xs f1 = portDot xs f2 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change f1 x + portDot xs f1 = f2 x + portDot xs f2
    rw [h x, ih]

theorem SumCircuit.eval_congr (c : SumCircuit) (g1 g2 f1 f2 : Port → Nat)
    (hg : ∀ i, g1 i = g2 i) (hf : ∀ i, f1 i = f2 i) :
    c.eval g1 f1 = c.eval g2 f2 := by
  induction c generalizing g1 g2 f1 f2 with
  | empty => rfl
  | wire o i =>
    change g1 o * f1 i = g2 o * f2 i
    rw [hg o, hf i]
  | overlay a b iha ihb =>
    change a.eval g1 f1 + b.eval g1 f1 = a.eval g2 f2 + b.eval g2 f2
    rw [iha g1 g2 f1 f2 hg hf, ihb g1 g2 f1 f2 hg hf]
  | relabel om im c ih =>
    apply ih
    · intro i
      exact hg (om i)
    · intro i
      exact hf (im i)
  | gather k xs c ih =>
    apply ih
    · intro i
      exact hg i
    · intro i
      unfold overridePort
      rw [hf i]
      have hd := portDot_congr xs f1 f2 hf
      rw [hd]
  | scatter k xs c ih =>
    apply ih
    · intro i
      unfold overridePort
      rw [hg i]
      have hd := portDot_congr xs g1 g2 hg
      rw [hd]
    · intro i
      exact hf i

def edgeRow (H : Matrix) (x : Nat) : Nat → SumCircuit
  | 0 => .empty
  | y+1 => .overlay (edgeRow H x y) (if H x y then .wire (0,x) (0,y) else .empty)

def edgeGridX (N : Nat) (H : Matrix) : Nat → SumCircuit
  | 0 => .empty
  | x+1 => .overlay (edgeGridX N H x) (edgeRow H x N)

def baseDAG (N : Nat) (H : Matrix) : SumCircuit := edgeGridX N H N

theorem edgeRow_wires (N : Nat) (H : Matrix) (x : Nat) :
    (edgeRow H x N).wires = sumN N (fun y => (H x y).toNat) := by
  induction N with
  | zero => rfl
  | succ n ih =>
    change (edgeRow H x n).wires + (if H x n then SumCircuit.wire (0,x) (0,n) else SumCircuit.empty).wires =
      sumN n (fun y => (H x y).toNat) + (H x n).toNat
    rw [ih]
    cases H x n <;> rfl

theorem edgeGridX_wires (N nx : Nat) (H : Matrix) :
    (edgeGridX N H nx).wires = sumN nx (fun x => sumN N (fun y => (H x y).toNat)) := by
  induction nx with
  | zero => rfl
  | succ n ih =>
    change (edgeGridX N H n).wires + (edgeRow H n N).wires =
      sumN n (fun x => sumN N (fun y => (H x y).toNat)) + sumN N (fun y => (H n y).toNat)
    rw [ih, edgeRow_wires N H n]

theorem baseDAG_wires (N : Nat) (H : Matrix) :
    (baseDAG N H).wires = matWeight N N H := by
  unfold baseDAG matWeight
  exact edgeGridX_wires N N H

theorem edgeRow_eval (N : Nat) (H : Matrix) (x : Nat) (g f : Port → Nat) :
    (edgeRow H x N).eval g f = sumN N (fun y => if H x y then g (0,x) * f (0,y) else 0) := by
  induction N generalizing g f with
  | zero => rfl
  | succ n ih =>
    change (edgeRow H x n).eval g f + (if H x n then SumCircuit.wire (0,x) (0,n) else SumCircuit.empty).eval g f =
      sumN n (fun y => if H x y then g (0,x) * f (0,y) else 0) + (if H x n then g (0,x) * f (0,n) else 0)
    rw [ih]
    cases H x n <;> rfl

theorem edgeGridX_eval (N nx : Nat) (H : Matrix) (g f : Port → Nat) :
    (edgeGridX N H nx).eval g f =
      sumN nx (fun x => sumN N (fun y => if H x y then g (0,x) * f (0,y) else 0)) := by
  induction nx generalizing g f with
  | zero => rfl
  | succ n ih =>
    change (edgeGridX N H n).eval g f + (edgeRow H n N).eval g f =
      sumN n (fun x => sumN N (fun y => if H x y then g (0,x) * f (0,y) else 0)) +
        sumN N (fun y => if H n y then g (0,n) * f (0,y) else 0)
    rw [ih, edgeRow_eval N H n g f]

theorem baseDAG_eval (N : Nat) (H : Matrix) (g f : Port → Nat) :
    (baseDAG N H).eval g f =
      sumN N (fun x => sumN N (fun y => if H x y then g (0,x) * f (0,y) else 0)) := by
  unfold baseDAG
  exact edgeGridX_eval N N H g f

def scatterVec (rows : List Nat) : Nat → (Port → Nat) → Port → Nat
  | 0, g => g
  | n+1, g => scatterVec rows n (overridePort g (0,n) (portDot (rows.map (fun a => (a,n))) g))

def gatherVec (cols : List Nat) : Nat → (Port → Nat) → Port → Nat
  | 0, f => f
  | n+1, f => gatherVec cols n (overridePort f (0,n) (portDot (cols.map (fun b => (b,n))) f))

def scatterBank (rows : List Nat) : Nat → SumCircuit → SumCircuit
  | 0, c => c
  | n+1, c => .scatter (0,n) (rows.map (fun a => (a,n))) (scatterBank rows n c)

def gatherBank (cols : List Nat) : Nat → SumCircuit → SumCircuit
  | 0, c => c
  | n+1, c => .gather (0,n) (cols.map (fun b => (b,n))) (gatherBank cols n c)

theorem scatterBank_eval (rows : List Nat) (n : Nat) (c : SumCircuit) (g f : Port → Nat) :
    (scatterBank rows n c).eval g f = c.eval (scatterVec rows n g) f := by
  induction n generalizing c g f with
  | zero => rfl
  | succ n ih =>
    exact ih (c := c) (overridePort g (0,n) (portDot (rows.map (fun a => (a,n))) g)) f

theorem gatherBank_eval (cols : List Nat) (n : Nat) (c : SumCircuit) (g f : Port → Nat) :
    (gatherBank cols n c).eval g f = c.eval g (gatherVec cols n f) := by
  induction n generalizing c g f with
  | zero => rfl
  | succ n ih =>
    exact ih (c := c) g (overridePort f (0,n) (portDot (cols.map (fun b => (b,n))) f))

theorem list_length_map_clean {α β : Type} (f : α → β) : ∀ xs : List α,
    (xs.map f).length = xs.length := by
  intro xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (xs.map f).length + 1 = xs.length + 1
    exact congrArg (fun z => z+1) ih

theorem scatterBank_wires (rows : List Nat) (n : Nat) (c : SumCircuit) :
    (scatterBank rows n c).wires = n * rows.length + c.wires := by
  induction n generalizing c with
  | zero =>
    rw [Nat.zero_mul, Nat.zero_add]
    rfl
  | succ n ih =>
    calc
      (scatterBank rows (n+1) c).wires
          = (rows.map (fun a => (a,n))).length + (scatterBank rows n c).wires := rfl
      _ = rows.length + (scatterBank rows n c).wires := congrArg (fun z => z + (scatterBank rows n c).wires) (list_length_map_clean (fun a => (a,n)) rows)
      _ = rows.length + (n * rows.length + c.wires) := congrArg (fun z => rows.length + z) (ih c)
      _ = (rows.length + n * rows.length) + c.wires := (Nat.add_assoc rows.length (n*rows.length) c.wires).symm
      _ = (n * rows.length + rows.length) + c.wires := congrArg (fun z => z + c.wires) (Nat.add_comm rows.length (n*rows.length))
      _ = (n+1) * rows.length + c.wires := congrArg (fun z => z + c.wires) (Nat.succ_mul n rows.length).symm

theorem gatherBank_wires (cols : List Nat) (n : Nat) (c : SumCircuit) :
    (gatherBank cols n c).wires = n * cols.length + c.wires := by
  induction n generalizing c with
  | zero =>
    rw [Nat.zero_mul, Nat.zero_add]
    rfl
  | succ n ih =>
    calc
      (gatherBank cols (n+1) c).wires
          = (cols.map (fun b => (b,n))).length + (gatherBank cols n c).wires := rfl
      _ = cols.length + (gatherBank cols n c).wires := congrArg (fun z => z + (gatherBank cols n c).wires) (list_length_map_clean (fun b => (b,n)) cols)
      _ = cols.length + (n * cols.length + c.wires) := congrArg (fun z => cols.length + z) (ih c)
      _ = (cols.length + n * cols.length) + c.wires := (Nat.add_assoc cols.length (n*cols.length) c.wires).symm
      _ = (n * cols.length + cols.length) + c.wires := congrArg (fun z => z + c.wires) (Nat.add_comm cols.length (n*cols.length))
      _ = (n+1) * cols.length + c.wires := congrArg (fun z => z + c.wires) (Nat.succ_mul n cols.length).symm

theorem pair_ne_of_second_ne (a x z n : Nat) (h : x ≠ n) : (a,x) ≠ (z,n) := by
  intro he
  exact h (congrArg Prod.snd he)

theorem portDot_map_override_ne (xs : List Nat) (x n : Nat) (v : Nat) (g : Port → Nat)
    (h : x ≠ n) :
    portDot (xs.map (fun a => (a,x))) (overridePort g (0,n) v) =
      portDot (xs.map (fun a => (a,x))) g := by
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    change (overridePort g (0,n) v (z,x) + portDot (xs.map (fun a => (a,x))) (overridePort g (0,n) v)) =
      (g (z,x) + portDot (xs.map (fun a => (a,x))) g)
    rw [ih]
    unfold overridePort
    rw [ite_eq_right (pair_ne_of_second_ne z x 0 n h)]

theorem scatterVec_apply_ge (rows : List Nat) (n x : Nat) (g : Port → Nat) (h : n ≤ x) :
    scatterVec rows n g (0,x) = g (0,x) := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    change scatterVec rows n (overridePort g (0,n) (portDot (rows.map (fun a => (a,n))) g)) (0,x) = g (0,x)
    rw [ih (overridePort g (0,n) (portDot (rows.map (fun a => (a,n))) g)) (Nat.le_of_succ_le h)]
    unfold overridePort
    rw [ite_eq_right]
    intro he
    have hxn : x = n := congrArg Prod.snd he
    rw [hxn] at h
    exact Nat.not_succ_le_self n h

theorem scatterVec_apply_of_lt (rows : List Nat) (n x : Nat) (g : Port → Nat) (h : x < n) :
    scatterVec rows n g (0,x) = portDot (rows.map (fun a => (a,x))) g := by
  induction n generalizing x g with
  | zero => exact False.elim (Nat.not_lt_zero x h)
  | succ n ih =>
    change scatterVec rows n (overridePort g (0,n) (portDot (rows.map (fun a => (a,n))) g)) (0,x) = _
    rcases Nat.lt_or_ge x n with hxlt|hxge
    · rw [ih x (overridePort g (0,n) (portDot (rows.map (fun a => (a,n))) g)) hxlt]
      have hxne : x ≠ n := Nat.ne_of_lt hxlt
      exact portDot_map_override_ne rows x n _ g hxne
    · have hxle : x ≤ n := Nat.le_of_lt_succ h
      have hxeq : x = n := Nat.le_antisymm hxle hxge
      subst x
      rw [scatterVec_apply_ge rows n n _ (Nat.le_refl n)]
      unfold overridePort
      rw [ite_eq_left rfl]

theorem gatherVec_apply_ge (cols : List Nat) (n x : Nat) (f : Port → Nat) (h : n ≤ x) :
    gatherVec cols n f (0,x) = f (0,x) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    change gatherVec cols n (overridePort f (0,n) (portDot (cols.map (fun b => (b,n))) f)) (0,x) = f (0,x)
    rw [ih (overridePort f (0,n) (portDot (cols.map (fun b => (b,n))) f)) (Nat.le_of_succ_le h)]
    unfold overridePort
    rw [ite_eq_right]
    intro he
    have hxn : x = n := congrArg Prod.snd he
    rw [hxn] at h
    exact Nat.not_succ_le_self n h

theorem gatherVec_apply_of_lt (cols : List Nat) (n x : Nat) (f : Port → Nat) (h : x < n) :
    gatherVec cols n f (0,x) = portDot (cols.map (fun b => (b,x))) f := by
  induction n generalizing x f with
  | zero => exact False.elim (Nat.not_lt_zero x h)
  | succ n ih =>
    change gatherVec cols n (overridePort f (0,n) (portDot (cols.map (fun b => (b,n))) f)) (0,x) = _
    rcases Nat.lt_or_ge x n with hxlt|hxge
    · rw [ih x (overridePort f (0,n) (portDot (cols.map (fun b => (b,n))) f)) hxlt]
      have hxne : x ≠ n := Nat.ne_of_lt hxlt
      exact portDot_map_override_ne cols x n _ f hxne
    · have hxle : x ≤ n := Nat.le_of_lt_succ h
      have hxeq : x = n := Nat.le_antisymm hxle hxge
      subst x
      rw [gatherVec_apply_ge cols n n _ (Nat.le_refl n)]
      unfold overridePort
      rw [ite_eq_left rfl]

def hits : List Nat → Nat → Nat
  | [], _ => 0
  | z::zs, a => (if z = a then 1 else 0) + hits zs a

theorem portDot_map_delta (xs : List Nat) (x a x0 : Nat) :
    portDot (xs.map (fun z => (z,x))) (portDelta (a,x0)) =
      if x = x0 then hits xs a else 0 := by
  induction xs with
  | nil =>
    by_cases hx : x = x0
    · rw [ite_eq_left hx]
      rfl
    · rw [ite_eq_right hx]
      rfl
  | cons z zs ih =>
    change (portDelta (a,x0) (z,x) + portDot (zs.map (fun w => (w,x))) (portDelta (a,x0))) =
      (if x = x0 then (if z = a then 1 else 0) + hits zs a else 0)
    by_cases hx : x = x0
    · subst x
      rw [ite_eq_left rfl] at ih
      rw [ih]
      rw [ite_eq_left rfl]
      unfold portDelta
      by_cases hza : z = a
      · subst z
        rw [ite_eq_left rfl, ite_eq_left rfl]
      · rw [ite_eq_right hza]
        rw [ite_eq_right (fun he => hza (congrArg Prod.fst he))]
    · rw [ite_eq_right hx] at ih
      rw [ih]
      rw [ite_eq_right hx]
      unfold portDelta
      rw [ite_eq_right (fun he => hx (congrArg Prod.snd he))]

def rectangleDAG (N : Nat) (H : Matrix) (r : Rect) : SumCircuit :=
  gatherBank r.cols N (scatterBank r.rows N (baseDAG N H))

theorem scatterVec_delta (rows : List Nat) (N x a x0 : Nat) (hx : x < N) :
    scatterVec rows N (portDelta (a,x0)) (0,x) =
      (if x = x0 then hits rows a else 0) := by
  calc
    scatterVec rows N (portDelta (a,x0)) (0,x)
        = portDot (rows.map (fun z => (z,x))) (portDelta (a,x0)) :=
          scatterVec_apply_of_lt rows N x (portDelta (a,x0)) hx
    _ = if x = x0 then hits rows a else 0 := portDot_map_delta rows x a x0

theorem gatherVec_delta (cols : List Nat) (N y b y0 : Nat) (hy : y < N) :
    gatherVec cols N (portDelta (b,y0)) (0,y) =
      (if y = y0 then hits cols b else 0) := by
  calc
    gatherVec cols N (portDelta (b,y0)) (0,y)
        = portDot (cols.map (fun z => (z,y))) (portDelta (b,y0)) :=
          gatherVec_apply_of_lt cols N y (portDelta (b,y0)) hy
    _ = if y = y0 then hits cols b else 0 := portDot_map_delta cols y b y0

theorem bool_select_mul (h : Bool) (v : Nat) :
    (if h then v else 0) = v * h.toNat := by
  cases h
  · change 0 = v * 0
    exact (Nat.mul_zero v).symm
  · change v = v * 1
    exact (Nat.mul_one v).symm

theorem sumN_edge_inner_delta (N x x0 y0 R C : Nat) (H : Matrix) (hy0 : y0 < N) :
    sumN N (fun y => if H x y then (if x = x0 then R else 0) * (if y = y0 then C else 0) else 0) =
      if H x y0 then (if x = x0 then R else 0) * C else 0 := by
  apply sumN_singleton_value N y0 (if H x y0 then (if x = x0 then R else 0) * C else 0)
      (fun y => if H x y then (if x = x0 then R else 0) * (if y = y0 then C else 0) else 0) hy0
  · rw [ite_eq_left rfl]
  · intro y hy hne
    rw [ite_eq_right hne, Nat.mul_zero]
    cases H x y <;> rfl

theorem sumN_edge_outer_delta (N x0 y0 R C : Nat) (H : Matrix) (hx0 : x0 < N) :
    sumN N (fun x => if H x y0 then (if x = x0 then R else 0) * C else 0) =
      if H x0 y0 then R * C else 0 := by
  apply sumN_singleton_value N x0 (if H x0 y0 then R * C else 0)
      (fun x => if H x y0 then (if x = x0 then R else 0) * C else 0) hx0
  · rw [ite_eq_left rfl]
  · intro x hx hne
    rw [ite_eq_right hne, Nat.zero_mul]
    cases H x y0 <;> rfl

theorem rectangleDAG_eval (N : Nat) (H : Matrix) (r : Rect) (g f : Port → Nat) :
    (rectangleDAG N H r).eval g f =
      (baseDAG N H).eval (scatterVec r.rows N g) (gatherVec r.cols N f) := by
  unfold rectangleDAG
  rw [gatherBank_eval, scatterBank_eval]

theorem rectangleDAG_pathCount (N : Nat) (H : Matrix) (r : Rect)
    (a b : Nat) (x0 y0 : Nat) (hx0 : x0 < N) (hy0 : y0 < N) :
    (rectangleDAG N H r).pathCount (a,x0) (b,y0) =
      hits r.rows a * hits r.cols b * (H x0 y0).toNat := by
  unfold SumCircuit.pathCount
  calc
    (rectangleDAG N H r).eval (portDelta (a,x0)) (portDelta (b,y0))
        = (baseDAG N H).eval (scatterVec r.rows N (portDelta (a,x0))) (gatherVec r.cols N (portDelta (b,y0))) :=
          rectangleDAG_eval N H r _ _
    _ = sumN N (fun x => sumN N (fun y =>
          if H x y then (scatterVec r.rows N (portDelta (a,x0)) (0,x)) *
            (gatherVec r.cols N (portDelta (b,y0)) (0,y)) else 0)) :=
          baseDAG_eval N H _ _
    _ = sumN N (fun x => sumN N (fun y =>
          if H x y then (if x = x0 then hits r.rows a else 0) *
            (if y = y0 then hits r.cols b else 0) else 0)) := by
          apply sumN_congr
          intro x hx
          apply sumN_congr
          intro y hy
          rw [scatterVec_delta r.rows N x a x0 hx, gatherVec_delta r.cols N y b y0 hy]
    _ = sumN N (fun x => if H x y0 then (if x = x0 then hits r.rows a else 0) * hits r.cols b else 0) := by
          apply sumN_congr
          intro x hx
          exact sumN_edge_inner_delta N x x0 y0 (hits r.rows a) (hits r.cols b) H hy0
    _ = if H x0 y0 then hits r.rows a * hits r.cols b else 0 :=
          sumN_edge_outer_delta N x0 y0 (hits r.rows a) (hits r.cols b) H hx0
    _ = hits r.rows a * hits r.cols b * (H x0 y0).toNat :=
          bool_select_mul (H x0 y0) (hits r.rows a * hits r.cols b)

theorem nat_add_mul_clean (a b c : Nat) : (a+b)*c = a*c+b*c := by
  calc
    (a+b)*c = c*(a+b) := Nat.mul_comm (a+b) c
    _ = c*a+c*b := Nat.mul_add c a b
    _ = a*c+b*c := by
      rw [Nat.mul_comm c a, Nat.mul_comm c b]

def overlayRects (N : Nat) (H : Matrix) : List Rect → SumCircuit
  | [] => .empty
  | r::rs => .overlay (rectangleDAG N H r) (overlayRects N H rs)

def rectHitSum : List Rect → Nat → Nat → Nat
  | [], _, _ => 0
  | r::rs, a, b => hits r.rows a * hits r.cols b + rectHitSum rs a b

theorem overlayRects_pathCount (N : Nat) (H : Matrix) (rs : List Rect)
    (a b x0 y0 : Nat) (hx0 : x0 < N) (hy0 : y0 < N) :
    (overlayRects N H rs).pathCount (a,x0) (b,y0) =
      rectHitSum rs a b * (H x0 y0).toNat := by
  induction rs with
  | nil =>
    unfold SumCircuit.pathCount overlayRects rectHitSum
    change 0 = 0 * (H x0 y0).toNat
    rw [Nat.zero_mul]
  | cons r rs ih =>
    change (rectangleDAG N H r).pathCount (a,x0) (b,y0) +
      (overlayRects N H rs).pathCount (a,x0) (b,y0) = _
    rw [rectangleDAG_pathCount N H r a b x0 y0 hx0 hy0, ih]
    change hits r.rows a * hits r.cols b * (H x0 y0).toNat +
        rectHitSum rs a b * (H x0 y0).toNat =
      (hits r.rows a * hits r.cols b + rectHitSum rs a b) * (H x0 y0).toNat
    exact (nat_add_mul_clean (hits r.rows a * hits r.cols b) (rectHitSum rs a b) (H x0 y0).toNat).symm

theorem rectangleDAG_wires (N : Nat) (H : Matrix) (r : Rect) :
    (rectangleDAG N H r).wires =
      1 * matWeight N N H + N * (r.rows.length + r.cols.length) := by
  unfold rectangleDAG
  rw [gatherBank_wires, scatterBank_wires, baseDAG_wires]
  calc
    N * r.cols.length + (N * r.rows.length + matWeight N N H)
        = (N * r.cols.length + N * r.rows.length) + matWeight N N H :=
          (Nat.add_assoc (N*r.cols.length) (N*r.rows.length) (matWeight N N H)).symm
    _ = (N * r.rows.length + N * r.cols.length) + matWeight N N H :=
          congrArg (fun z => z + matWeight N N H) (Nat.add_comm (N*r.cols.length) (N*r.rows.length))
    _ = N * (r.rows.length + r.cols.length) + matWeight N N H :=
          congrArg (fun z => z + matWeight N N H) (Nat.mul_add N r.rows.length r.cols.length).symm
    _ = matWeight N N H + N * (r.rows.length + r.cols.length) :=
          Nat.add_comm (N * (r.rows.length + r.cols.length)) (matWeight N N H)
    _ = 1 * matWeight N N H + N * (r.rows.length + r.cols.length) :=
          congrArg (fun z => z + N * (r.rows.length + r.cols.length)) (Nat.one_mul (matWeight N N H)).symm

theorem linear_matrix_cost_add (a1 a2 b1 b2 M N : Nat) :
    (a1*M + N*b1) + (a2*M + N*b2) = (a1+a2)*M + N*(b1+b2) := by
  calc
    (a1*M + N*b1) + (a2*M + N*b2)
        = (a1*M + a2*M) + (N*b1 + N*b2) := addmix (a1*M) (N*b1) (a2*M) (N*b2)
    _ = (a1+a2)*M + (N*b1 + N*b2) :=
          congrArg (fun z => z + (N*b1+N*b2)) (nat_add_mul_clean a1 a2 M).symm
    _ = (a1+a2)*M + N*(b1+b2) :=
          congrArg (fun z => (a1+a2)*M + z) (Nat.mul_add N b1 b2).symm

theorem overlayRects_wires (N : Nat) (H : Matrix) (rs : List Rect) :
    (overlayRects N H rs).wires =
      rs.length * matWeight N N H + N * (rectPWeight rs + rectQWeight rs) := by
  induction rs with
  | nil =>
    change 0 = 0 * matWeight N N H + N * (0 + 0)
    rw [Nat.zero_mul, Nat.add_zero, Nat.mul_zero, Nat.add_zero]
  | cons r rs ih =>
    change (rectangleDAG N H r).wires + (overlayRects N H rs).wires = _
    rw [rectangleDAG_wires N H r, ih]
    change (1 * matWeight N N H + N * (r.rows.length + r.cols.length)) +
        (rs.length * matWeight N N H + N * (rectPWeight rs + rectQWeight rs)) = _
    calc
      (1 * matWeight N N H + N * (r.rows.length + r.cols.length)) +
          (rs.length * matWeight N N H + N * (rectPWeight rs + rectQWeight rs))
          = (1+rs.length) * matWeight N N H +
            N * ((r.rows.length + r.cols.length) + (rectPWeight rs + rectQWeight rs)) :=
            linear_matrix_cost_add 1 rs.length (r.rows.length+r.cols.length) (rectPWeight rs+rectQWeight rs) (matWeight N N H) N
      _ = (rs.length+1) * matWeight N N H +
            N * ((r.rows.length + r.cols.length) + (rectPWeight rs + rectQWeight rs)) :=
            congrArg (fun z => z * matWeight N N H +
              N * ((r.rows.length + r.cols.length) + (rectPWeight rs + rectQWeight rs)))
              (Nat.add_comm 1 rs.length)
      _ = (rs.length+1) * matWeight N N H +
            N * ((r.rows.length + rectPWeight rs) + (r.cols.length + rectQWeight rs)) :=
            congrArg (fun z => (rs.length+1) * matWeight N N H + N*z)
              (addmix r.rows.length r.cols.length (rectPWeight rs) (rectQWeight rs))

theorem watsonBB_rects24_hit_partition :
    ∀ a b : Fin 25, rectHitSum watsonBB_rects24 a.val b.val = (watsonBB a b).toNat := by
  decide

theorem bool_and_toNat (u v : Bool) : (u && v).toNat = u.toNat * v.toNat := by
  cases u <;> cases v <;> rfl

def threeLayerDAG (N : Nat) (H : Matrix) : SumCircuit :=
  overlayRects N H watsonBB_rects24

theorem threeLayerDAG_computes (N : Nat) (H : Matrix) :
    ComputesSum (threeLayerDAG N H) 25 25 N N watsonBB H := by
  intro a b x y
  calc
    (threeLayerDAG N H).pathCount (a.val,x.val) (b.val,y.val)
        = rectHitSum watsonBB_rects24 a.val b.val * (H x.val y.val).toNat :=
          overlayRects_pathCount N H watsonBB_rects24 a.val b.val x.val y.val x.isLt y.isLt
    _ = (watsonBB a b).toNat * (H x y).toNat :=
          congrArg (fun z => z * (H x y).toNat) (watsonBB_rects24_hit_partition a b)
    _ = ((watsonBB a b && H x y).toNat) :=
          (bool_and_toNat (watsonBB a b) (H x y)).symm

theorem threeLayerDAG_wires (N : Nat) (H : Matrix) :
    (threeLayerDAG N H).wires = 24 * matWeight N N H + 148*N := by
  unfold threeLayerDAG
  rw [overlayRects_wires, watsonBB_rects24_len, watsonBB_rects24_PQ_sum, Nat.mul_comm N 148]

def copyPortMap (radix t : Nat) (p : Port) : Port := (p.1 * radix + t, p.2)

def copiesAux (radix count : Nat) (C : SumCircuit) : SumCircuit :=
  match count with
  | 0 => .empty
  | t+1 => .overlay (copiesAux radix t C) (.relabel (copyPortMap radix t) (copyPortMap radix t) C)

def copiesDAG (n : Nat) (C : SumCircuit) : SumCircuit := copiesAux n n C

theorem copiesAux_wires (radix count : Nat) (C : SumCircuit) :
    (copiesAux radix count C).wires = count * C.wires := by
  induction count with
  | zero =>
    rw [Nat.zero_mul]
    rfl
  | succ t ih =>
    change (copiesAux radix t C).wires + C.wires = (t+1) * C.wires
    rw [ih]
    exact (Nat.succ_mul t C.wires).symm

theorem copiesDAG_wires (n : Nat) (C : SumCircuit) :
    (copiesDAG n C).wires = n * C.wires := by
  unfold copiesDAG
  exact copiesAux_wires n n C


-- Constructive cylinder cut lower bound.


abbrev PortFamily := Nat → Nat → Port → Nat

structure CutTile where
  x : Nat
  y : Nat
  row : Nat → Nat
  col : Nat → Nat

def CutTile.value (t : CutTile) (a b x y : Nat) : Nat :=
  if x = t.x ∧ y = t.y then t.row a * t.col b else 0

def tileSum : List CutTile → Nat → Nat → Nat → Nat → Nat
  | [], _, _, _, _ => 0
  | t::ts, a, b, x, y => t.value a b x y + tileSum ts a b x y

def Thin (m h : Nat) (v : Nat → Nat → Nat) : Prop :=
  ∃ k : Nat, ∀ (a : Fin m) (x : Fin h), x.val ≠ k → v a x = 0

theorem portDot_right_linear (xs : List Port) (f f' : Port → Nat) (z : Nat) :
    portDot xs (fun p => f p + f' p * z) =
      portDot xs f + portDot xs f' * z := by
  induction xs with
  | nil =>
    change 0 = 0 + 0 * z
    rw [Nat.zero_mul, Nat.add_zero]
  | cons x xs ih =>
    change (f x + f' x * z) + portDot xs (fun p => f p + f' p * z) =
      (f x + portDot xs f) + (f' x + portDot xs f') * z
    rw [ih]
    calc
      (f x + f' x * z) + (portDot xs f + portDot xs f' * z)
          = (f x + portDot xs f) + (f' x * z + portDot xs f' * z) :=
            addmix (f x) (f' x*z) (portDot xs f) (portDot xs f'*z)
      _ = (f x + portDot xs f) + (f' x + portDot xs f') * z :=
            congrArg (fun q => (f x + portDot xs f) + q)
              (mul_add_right_clean (f' x) (portDot xs f') z).symm

theorem portDot_left_linear (xs : List Port) (f f' : Port → Nat) (z : Nat) :
    portDot xs (fun p => f p + z * f' p) =
      portDot xs f + z * portDot xs f' := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (f x + z * f' x) + portDot xs (fun p => f p + z * f' p) =
      (f x + portDot xs f) + z * (f' x + portDot xs f')
    rw [ih]
    calc
      (f x + z * f' x) + (portDot xs f + z * portDot xs f')
          = (f x + portDot xs f) + (z * f' x + z * portDot xs f') :=
            addmix (f x) (z*f' x) (portDot xs f) (z*portDot xs f')
      _ = (f x + portDot xs f) + z * (f' x + portDot xs f') :=
            congrArg (fun q => (f x + portDot xs f) + q)
              (Nat.mul_add z (f' x) (portDot xs f')).symm

theorem SumCircuit.eval_right_linear (c : SumCircuit) (g f f' : Port → Nat) (z : Nat) :
    c.eval g (fun p => f p + f' p * z) =
      c.eval g f + c.eval g f' * z := by
  induction c generalizing g f f' z with
  | empty =>
    change 0 = 0 + 0 * z
    rw [Nat.zero_mul, Nat.add_zero]
  | wire o i =>
    calc
      g o * (f i + f' i * z)
          = g o * f i + g o * (f' i * z) := Nat.mul_add (g o) (f i) (f' i*z)
      _ = g o * f i + (g o * f' i) * z :=
            congrArg (fun q => g o*f i+q) (mul_assoc_clean (g o) (f' i) z).symm
  | overlay a b iha ihb =>
    change a.eval g (fun p => f p + f' p*z) + b.eval g (fun p => f p + f' p*z) =
      (a.eval g f + b.eval g f) + (a.eval g f' + b.eval g f')*z
    rw [iha g f f' z, ihb g f f' z]
    calc
      (a.eval g f + a.eval g f'*z) + (b.eval g f + b.eval g f'*z)
          = (a.eval g f + b.eval g f) + (a.eval g f'*z + b.eval g f'*z) :=
            addmix (a.eval g f) (a.eval g f'*z) (b.eval g f) (b.eval g f'*z)
      _ = (a.eval g f + b.eval g f) + (a.eval g f' + b.eval g f')*z :=
            congrArg (fun q => (a.eval g f+b.eval g f)+q)
              (mul_add_right_clean (a.eval g f') (b.eval g f') z).symm
  | relabel om im c ih =>
    exact ih (fun i => g (om i)) (fun j => f (im j)) (fun j => f' (im j)) z
  | gather k xs c ih =>
    let f0 := overridePort f k (portDot xs f)
    let f1 := overridePort f' k (portDot xs f')
    have hpoint : ∀ p,
        overridePort (fun q => f q + f' q*z) k (portDot xs (fun q => f q + f' q*z)) p =
        (fun q => f0 q + f1 q*z) p := by
      intro p
      unfold overridePort f0 f1
      by_cases hp : p = k
      · subst p
        rw [ite_eq_left rfl]
        change portDot xs (fun q => f q + f' q*z) =
          overridePort f k (portDot xs f) k + overridePort f' k (portDot xs f') k*z
        unfold overridePort
        rw [ite_eq_left rfl, ite_eq_left rfl, portDot_right_linear]
      · rw [ite_eq_right hp]
        change f p + f' p*z =
          overridePort f k (portDot xs f) p + overridePort f' k (portDot xs f') p*z
        unfold overridePort
        rw [ite_eq_right hp, ite_eq_right hp]
    change c.eval g (overridePort (fun q => f q + f' q*z) k (portDot xs (fun q => f q + f' q*z))) =
      c.eval g f0 + c.eval g f1*z
    calc
      c.eval g (overridePort (fun q => f q + f' q*z) k (portDot xs (fun q => f q + f' q*z)))
          = c.eval g (fun q => f0 q + f1 q*z) :=
            SumCircuit.eval_congr c g g _ _ (fun q => rfl) hpoint
      _ = c.eval g f0 + c.eval g f1*z := ih g f0 f1 z
  | scatter k xs c ih =>
    exact ih (overridePort g k (portDot xs g)) f f' z

theorem SumCircuit.eval_left_linear (c : SumCircuit) (g g' f : Port → Nat) (z : Nat) :
    c.eval (fun p => g p + z * g' p) f =
      c.eval g f + z * c.eval g' f := by
  induction c generalizing g g' f z with
  | empty =>
    change 0 = 0 + z * 0
    rw [Nat.mul_zero, Nat.add_zero]
  | wire o i =>
    calc
      (g o + z * g' o) * f i
          = g o * f i + (z * g' o) * f i := mul_add_right_clean (g o) (z*g' o) (f i)
      _ = g o * f i + z * (g' o * f i) :=
            congrArg (fun q => g o*f i+q) (mul_assoc_clean z (g' o) (f i))
  | overlay a b iha ihb =>
    change a.eval (fun p => g p + z*g' p) f + b.eval (fun p => g p + z*g' p) f =
      (a.eval g f + b.eval g f) + z * (a.eval g' f + b.eval g' f)
    rw [iha g g' f z, ihb g g' f z]
    calc
      (a.eval g f + z*a.eval g' f) + (b.eval g f + z*b.eval g' f)
          = (a.eval g f + b.eval g f) + (z*a.eval g' f + z*b.eval g' f) :=
            addmix (a.eval g f) (z*a.eval g' f) (b.eval g f) (z*b.eval g' f)
      _ = (a.eval g f + b.eval g f) + z*(a.eval g' f + b.eval g' f) :=
            congrArg (fun q => (a.eval g f+b.eval g f)+q)
              (Nat.mul_add z (a.eval g' f) (b.eval g' f)).symm
  | relabel om im c ih =>
    exact ih (fun i => g (om i)) (fun i => g' (om i)) (fun j => f (im j)) z
  | gather k xs c ih =>
    exact ih g g' (overridePort f k (portDot xs f)) z
  | scatter k xs c ih =>
    let g0 := overridePort g k (portDot xs g)
    let g1 := overridePort g' k (portDot xs g')
    have hpoint : ∀ p,
        overridePort (fun q => g q + z*g' q) k (portDot xs (fun q => g q + z*g' q)) p =
        (fun q => g0 q + z*g1 q) p := by
      intro p
      unfold overridePort g0 g1
      by_cases hp : p = k
      · subst p
        rw [ite_eq_left rfl]
        change portDot xs (fun q => g q + z*g' q) =
          overridePort g k (portDot xs g) k + z*overridePort g' k (portDot xs g') k
        unfold overridePort
        rw [ite_eq_left rfl, ite_eq_left rfl, portDot_left_linear]
      · rw [ite_eq_right hp]
        change g p + z*g' p =
          overridePort g k (portDot xs g) p + z*overridePort g' k (portDot xs g') p
        unfold overridePort
        rw [ite_eq_right hp, ite_eq_right hp]
    change c.eval (overridePort (fun q => g q + z*g' q) k (portDot xs (fun q => g q + z*g' q))) f =
      c.eval g0 f + z*c.eval g1 f
    calc
      c.eval (overridePort (fun q => g q + z*g' q) k (portDot xs (fun q => g q + z*g' q))) f
          = c.eval (fun q => g0 q + z*g1 q) f :=
            SumCircuit.eval_congr c _ _ f f hpoint (fun q => rfl)
      _ = c.eval g0 f + z*c.eval g1 f := ih g0 g1 f z

theorem overridePort_right_pointwise (f : Port → Nat) (k : Port) (z : Nat) :
    ∀ p, overridePort f k z p =
      overridePort f k 0 p + portDelta k p * z := by
  intro p
  unfold overridePort portDelta
  by_cases hp : p = k
  · subst p
    rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, Nat.one_mul, Nat.zero_add]
  · rw [ite_eq_right hp, ite_eq_right hp, ite_eq_right hp, Nat.zero_mul, Nat.add_zero]

theorem overridePort_left_pointwise (g : Port → Nat) (k : Port) (z : Nat) :
    ∀ p, overridePort g k z p =
      overridePort g k 0 p + z * portDelta k p := by
  intro p
  unfold overridePort portDelta
  by_cases hp : p = k
  · subst p
    rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, Nat.mul_one, Nat.zero_add]
  · rw [ite_eq_right hp, ite_eq_right hp, ite_eq_right hp, Nat.mul_zero, Nat.add_zero]

theorem SumCircuit.eval_override_input (c : SumCircuit) (g f : Port → Nat) (k : Port) (z : Nat) :
    c.eval g (overridePort f k z) =
      c.eval g (overridePort f k 0) + c.eval g (portDelta k) * z := by
  calc
    c.eval g (overridePort f k z)
        = c.eval g (fun p => overridePort f k 0 p + portDelta k p*z) :=
          SumCircuit.eval_congr c g g _ _ (fun p => rfl) (overridePort_right_pointwise f k z)
    _ = c.eval g (overridePort f k 0) + c.eval g (portDelta k) * z :=
          SumCircuit.eval_right_linear c g (overridePort f k 0) (portDelta k) z

theorem SumCircuit.eval_override_output (c : SumCircuit) (g f : Port → Nat) (k : Port) (z : Nat) :
    c.eval (overridePort g k z) f =
      c.eval (overridePort g k 0) f + z * c.eval (portDelta k) f := by
  calc
    c.eval (overridePort g k z) f
        = c.eval (fun p => overridePort g k 0 p + z*portDelta k p) f :=
          SumCircuit.eval_congr c _ _ f f (overridePort_left_pointwise g k z) (fun p => rfl)
    _ = c.eval (overridePort g k 0) f + z * c.eval (portDelta k) f :=
          SumCircuit.eval_left_linear c (overridePort g k 0) (portDelta k) f z

-- development additions below

theorem nat_add_one_shuffle (a b : Nat) : (a+b)+1 = (a+1)+b := by
  calc
    (a+b)+1 = a+(b+1) := Nat.add_assoc a b 1
    _ = a+(1+b) := congrArg (fun z => a+z) (Nat.add_comm b 1)
    _ = (a+1)+b := (Nat.add_assoc a 1 b).symm

theorem list_length_append_clean {α : Type} (as bs : List α) :
    (as ++ bs).length = as.length + bs.length := by
  induction as with
  | nil =>
      rw [List.nil_append]
      change bs.length = 0 + bs.length
      rw [Nat.zero_add]
  | cons a as ih =>
      rw [List.cons_append]
      change (as ++ bs).length + 1 = (as.length + 1) + bs.length
      rw [ih]
      exact nat_add_one_shuffle as.length bs.length

theorem tileSum_append (ts ss : List CutTile) (a b x y : Nat) :
    tileSum (ts ++ ss) a b x y = tileSum ts a b x y + tileSum ss a b x y := by
  induction ts with
  | nil =>
      rw [List.nil_append]
      change tileSum ss a b x y = 0 + tileSum ss a b x y
      rw [Nat.zero_add]
  | cons t ts ih =>
      rw [List.cons_append]
      change t.value a b x y + tileSum (ts ++ ss) a b x y =
        (t.value a b x y + tileSum ts a b x y) + tileSum ss a b x y
      rw [ih, Nat.add_assoc]

theorem thin_product_tile {m n h w : Nat} (U V : Nat → Nat → Nat)
    (hU : Thin m h U) (hV : Thin n w V) :
    ∃ t : CutTile, ∀ (a : Fin m) (b : Fin n) (x : Fin h) (y : Fin w),
      t.value a b x y = U a x * V b y := by
  rcases hU with ⟨xv,hxv⟩
  rcases hV with ⟨yv,hyv⟩
  exists { x := xv, y := yv, row := fun a => U a xv, col := fun b => V b yv }
  intro a b x y
  change (if x.val = xv ∧ y.val = yv then U a xv * V b yv else 0) = U a x * V b y
  by_cases hx : x.val = xv
  · by_cases hy : y.val = yv
    · rw [ite_eq_left ⟨hx,hy⟩]
      subst xv
      subst yv
      rfl
    · rw [ite_eq_right (fun hh => hy hh.right)]
      have hz := hyv b y hy
      rw [hz, Nat.mul_zero]
  · rw [ite_eq_right (fun hh => hx hh.left)]
    have hz := hxv a x hx
    rw [hz, Nat.zero_mul]

theorem lt_of_lt_succ_ne_clean {i n : Nat} (hi : i < n+1) (hne : i ≠ n) : i < n := by
  rcases Nat.lt_or_ge i n with hlt|hge
  · exact hlt
  · have hle : i ≤ n := Nat.le_of_lt_succ hi
    have heq : i = n := Nat.le_antisymm hle hge
    exact False.elim (hne heq)

theorem scan_column_positive (m : Nat) (v : Nat → Nat → Nat) (x : Nat) :
    (∃ a : Fin m, 0 < v a x) ∨ (∀ a : Fin m, v a x = 0) := by
  induction m with
  | zero =>
      apply Or.inr
      intro a
      exact False.elim (Nat.not_lt_zero a.val a.isLt)
  | succ m ih =>
      rcases Nat.eq_zero_or_pos (v m x) with hz|hp
      · rcases ih with hpos|hzero
        · apply Or.inl
          rcases hpos with ⟨a,ha⟩
          exact ⟨⟨a.val, Nat.lt_trans a.isLt (Nat.lt_succ_self m)⟩, ha⟩
        · apply Or.inr
          intro a
          by_cases ha : a.val = m
          · rw [ha]
            exact hz
          · exact hzero ⟨a.val, lt_of_lt_succ_ne_clean a.isLt ha⟩
      · apply Or.inl
        exact ⟨⟨m, Nat.lt_succ_self m⟩, hp⟩

def NoSupportScan (m q : Nat) (v : Nat → Nat → Nat) : Prop :=
  ∀ (a : Fin m) (x : Fin q), v a x = 0

def OneSupportScan (m q : Nat) (v : Nat → Nat → Nat) (x0 : Nat) : Prop :=
  (∀ (a : Fin m) (x : Fin q), x.val ≠ x0 → v a x = 0) ∧
    ∃ a : Fin m, 0 < v a x0

def ThickScan (m q : Nat) (v : Nat → Nat → Nat) : Prop :=
  ∃ (a1 a2 : Fin m) (x1 x2 : Fin q),
    x1.val ≠ x2.val ∧ 0 < v a1 x1 ∧ 0 < v a2 x2

theorem scan_inner_classify (m q : Nat) (v : Nat → Nat → Nat) :
    NoSupportScan m q v ∨
      (∃ x0, x0 < q ∧ OneSupportScan m q v x0) ∨
      ThickScan m q v := by
  induction q with
  | zero =>
      apply Or.inl
      intro a x
      exact False.elim (Nat.not_lt_zero x.val x.isLt)
  | succ q ih =>
      rcases scan_column_positive m v q with hnew|hnoNew
      · rcases hnew with ⟨an,hpn⟩
        rcases ih with hnone|hone|hthick
        · apply Or.inr
          apply Or.inl
          exists q
          constructor
          · exact Nat.lt_succ_self q
          · constructor
            · intro a x hxne
              have hxlt : x.val < q := lt_of_lt_succ_ne_clean x.isLt hxne
              exact hnone a ⟨x.val,hxlt⟩
            · exact ⟨an,hpn⟩
        · apply Or.inr
          apply Or.inr
          rcases hone with ⟨x0,hx0lt,hoff,ha0pos⟩
          rcases ha0pos with ⟨a0,hp0⟩
          exists a0, an, ⟨x0, Nat.lt_trans hx0lt (Nat.lt_succ_self q)⟩, ⟨q, Nat.lt_succ_self q⟩
          constructor
          · exact Nat.ne_of_lt hx0lt
          · exact ⟨hp0,hpn⟩
        · apply Or.inr
          apply Or.inr
          rcases hthick with ⟨a1,a2,x1,x2,hxne,h1,h2⟩
          exact ⟨a1,a2,⟨x1.val,Nat.lt_trans x1.isLt (Nat.lt_succ_self q)⟩,
            ⟨x2.val,Nat.lt_trans x2.isLt (Nat.lt_succ_self q)⟩,hxne,h1,h2⟩
      · rcases ih with hnone|hone|hthick
        · apply Or.inl
          intro a x
          by_cases hxq : x.val = q
          · rw [hxq]
            exact hnoNew a
          · have hxlt : x.val < q := lt_of_lt_succ_ne_clean x.isLt hxq
            exact hnone a ⟨x.val,hxlt⟩
        · apply Or.inr
          apply Or.inl
          rcases hone with ⟨x0,hx0lt,hoff,hpos⟩
          exists x0
          constructor
          · exact Nat.lt_trans hx0lt (Nat.lt_succ_self q)
          · constructor
            · intro a x hxne
              by_cases hxq : x.val = q
              · rw [hxq]
                exact hnoNew a
              · have hxlt : x.val < q := lt_of_lt_succ_ne_clean x.isLt hxq
                exact hoff a ⟨x.val,hxlt⟩ hxne
            · exact hpos
        · apply Or.inr
          apply Or.inr
          rcases hthick with ⟨a1,a2,x1,x2,hxne,h1,h2⟩
          exact ⟨a1,a2,⟨x1.val,Nat.lt_trans x1.isLt (Nat.lt_succ_self q)⟩,
            ⟨x2.val,Nat.lt_trans x2.isLt (Nat.lt_succ_self q)⟩,hxne,h1,h2⟩

theorem thin_or_two_positive (m h : Nat) (v : Nat → Nat → Nat) :
    Thin m h v ∨
      ∃ (a1 a2 : Fin m) (x1 x2 : Fin h),
        x1 ≠ x2 ∧ 0 < v a1 x1 ∧ 0 < v a2 x2 := by
  rcases scan_inner_classify m h v with hnone|hone|hthick
  · apply Or.inl
    exact ⟨0, fun a x hx => hnone a x⟩
  · apply Or.inl
    rcases hone with ⟨x0,hx0,hoff,hpos⟩
    exact ⟨x0,hoff⟩
  · apply Or.inr
    rcases hthick with ⟨a1,a2,x1,x2,hxne,h1,h2⟩
    exists a1,a2,x1,x2
    constructor
    · intro heq
      apply hxne
      rw [heq]
    · exact ⟨h1,h2⟩

theorem thin_override_input_zero {n w : Nat} (f : PortFamily)
    (hf : ∀ p, Thin n w (fun b y => f b y p)) (k : Port) :
    ∀ p, Thin n w (fun b y => overridePort (f b y) k 0 p) := by
  intro p
  unfold overridePort
  by_cases hp : p = k
  · subst p
    exists 0
    intro b y hy
    change (if k = k then 0 else f b y k) = 0
    rw [ite_eq_left rfl]
  · rcases hf p with ⟨q,hq⟩
    exists q
    intro b y hy
    change (if p = k then 0 else f b y p) = 0
    rw [ite_eq_right hp]
    exact hq b y hy

theorem thin_override_output_zero {m h : Nat} (g : PortFamily)
    (hg : ∀ p, Thin m h (fun a x => g a x p)) (k : Port) :
    ∀ p, Thin m h (fun a x => overridePort (g a x) k 0 p) := by
  intro p
  unfold overridePort
  by_cases hp : p = k
  · subst p
    exists 0
    intro a x hx
    change (if k = k then 0 else g a x k) = 0
    rw [ite_eq_left rfl]
  · rcases hg p with ⟨q,hq⟩
    exists q
    intro a x hx
    change (if p = k then 0 else g a x p) = 0
    rw [ite_eq_right hp]
    exact hq a x hx

theorem thin_override_input_value {n w : Nat} (f : PortFamily)
    (hf : ∀ p, Thin n w (fun b y => f b y p)) (k : Port)
    (V : Nat → Nat → Nat) (hV : Thin n w V) :
    ∀ p, Thin n w (fun b y => overridePort (f b y) k (V b y) p) := by
  intro p
  unfold overridePort
  by_cases hp : p = k
  · subst p
    rcases hV with ⟨q,hq⟩
    exists q
    intro b y hy
    change (if k = k then V b y else f b y k) = 0
    rw [ite_eq_left rfl]
    exact hq b y hy
  · rcases hf p with ⟨q,hq⟩
    exists q
    intro b y hy
    change (if p = k then V b y else f b y p) = 0
    rw [ite_eq_right hp]
    exact hq b y hy

theorem thin_override_output_value {m h : Nat} (g : PortFamily)
    (hg : ∀ p, Thin m h (fun a x => g a x p)) (k : Port)
    (U : Nat → Nat → Nat) (hU : Thin m h U) :
    ∀ p, Thin m h (fun a x => overridePort (g a x) k (U a x) p) := by
  intro p
  unfold overridePort
  by_cases hp : p = k
  · subst p
    rcases hU with ⟨q,hq⟩
    exists q
    intro a x hx
    change (if k = k then U a x else g a x k) = 0
    rw [ite_eq_left rfl]
    exact hq a x hx
  · rcases hg p with ⟨q,hq⟩
    exists q
    intro a x hx
    change (if p = k then U a x else g a x p) = 0
    rw [ite_eq_right hp]
    exact hq a x hx

theorem gather_product_tiles {m n h w : Nat} (U : Nat → Nat → Nat) (f : PortFamily)
    (hU : Thin m h U) (hf : ∀ p, Thin n w (fun b y => f b y p)) :
    ∀ xs : List Port, ∃ ts : List CutTile, ts.length = xs.length ∧
      ∀ (a : Fin m) (b : Fin n) (x : Fin h) (y : Fin w),
        tileSum ts a b x y = U a x * portDot xs (f b y) := by
  intro xs
  induction xs with
  | nil =>
      exists []
      constructor
      · rfl
      · intro a b x y
        change 0 = U a x * 0
        rw [Nat.mul_zero]
  | cons p ps ih =>
      rcases thin_product_tile U (fun b y => f b y p) hU (hf p) with ⟨t,ht⟩
      rcases ih with ⟨ts,hlen,hts⟩
      exists t :: ts
      constructor
      · change ts.length + 1 = ps.length + 1
        rw [hlen]
      · intro a b x y
        change t.value a b x y + tileSum ts a b x y = U a x * (f b y p + portDot ps (f b y))
        rw [ht a b x y, hts a b x y, Nat.mul_add]

theorem scatter_product_tiles {m n h w : Nat} (g : PortFamily) (T : Nat → Nat → Nat)
    (hg : ∀ p, Thin m h (fun a x => g a x p)) (hT : Thin n w T) :
    ∀ xs : List Port, ∃ ts : List CutTile, ts.length = xs.length ∧
      ∀ (a : Fin m) (b : Fin n) (x : Fin h) (y : Fin w),
        tileSum ts a b x y = portDot xs (g a x) * T b y := by
  intro xs
  induction xs with
  | nil =>
      exists []
      constructor
      · rfl
      · intro a b x y
        change 0 = 0 * T b y
        rw [Nat.zero_mul]
  | cons p ps ih =>
      rcases thin_product_tile (fun a x => g a x p) T (hg p) hT with ⟨t,ht⟩
      rcases ih with ⟨ts,hlen,hts⟩
      exists t :: ts
      constructor
      · change ts.length + 1 = ps.length + 1
        rw [hlen]
      · intro a b x y
        change t.value a b x y + tileSum ts a b x y = (g a x p + portDot ps (g a x)) * T b y
        rw [ht a b x y, hts a b x y, mul_add_right_clean]

theorem bool_true_of_toNat_pos {b : Bool} (h : 0 < b.toNat) : b = true := by
  cases b
  · change 0 < 0 at h
    exact False.elim (Nat.lt_irrefl 0 h)
  · rfl

theorem circuit_cut_tiles {m n h w : Nat} {H : Matrix} (hk : IsK22Free h w H)
    (c : SumCircuit) (g f : PortFamily)
    (hg : ∀ p, Thin m h (fun a x => g a x p)) (hf : ∀ p, Thin n w (fun b y => f b y p))
    (hb : ∀ (a : Fin m) (b : Fin n) (x : Fin h) (y : Fin w),
      c.eval (g a x) (f b y) ≤ (H x y).toNat) :
    ∃ ts : List CutTile, ts.length ≤ c.wires ∧ ∀ (a : Fin m) (b : Fin n) (x : Fin h) (y : Fin w),
      tileSum ts a b x y = c.eval (g a x) (f b y) := by
  induction c generalizing g f with
  | empty =>
      exists []
      constructor
      · exact Nat.zero_le 0
      · intro a b x y
        rfl
  | wire o i =>
      rcases thin_product_tile (fun a x => g a x o) (fun b y => f b y i) (hg o) (hf i) with ⟨t,ht⟩
      exists [t]
      constructor
      · exact Nat.le_refl 1
      · intro a b x y
        change t.value a b x y + 0 = g a x o * f b y i
        rw [Nat.add_zero]
        exact ht a b x y
  | overlay c1 c2 ih1 ih2 =>
      rcases ih1 g f hg hf (fun a b x y => by
        have hle := hb a b x y
        exact Nat.le_trans (Nat.le_add_right (c1.eval (g a x) (f b y)) (c2.eval (g a x) (f b y))) hle) with ⟨ts1,hlen1,hts1⟩
      rcases ih2 g f hg hf (fun a b x y => by
        have hle := hb a b x y
        exact Nat.le_trans (Nat.le_add_left (c2.eval (g a x) (f b y)) (c1.eval (g a x) (f b y))) hle) with ⟨ts2,hlen2,hts2⟩
      exists ts1 ++ ts2
      constructor
      · rw [list_length_append_clean _ _]
        exact Nat.add_le_add hlen1 hlen2
      · intro a b x y
        rw [tileSum_append, hts1 a b x y, hts2 a b x y]
        rfl
  | relabel om im c0 ih =>
      let gg : PortFamily := fun a x p => g a x (om p)
      let ff : PortFamily := fun b y p => f b y (im p)
      have hgg : ∀ p, Thin m h (fun a x => gg a x p) := by
        intro p
        rcases hg (om p) with ⟨q,hq⟩
        exact ⟨q,hq⟩
      have hff : ∀ p, Thin n w (fun b y => ff b y p) := by
        intro p
        rcases hf (im p) with ⟨q,hq⟩
        exact ⟨q,hq⟩
      have hbb : ∀ (a : Fin m) (b : Fin n) (x : Fin h) (y : Fin w),
          c0.eval (gg a x) (ff b y) ≤ (H x y).toNat := by
        intro a b x y
        exact hb a b x y
      rcases ih gg ff hgg hff hbb with ⟨ts,hlen,hts⟩
      exact ⟨ts,hlen,hts⟩
  | gather k xs c0 ih =>
      let Vf : Nat → Nat → Nat := fun b y => portDot xs (f b y)
      rcases thin_or_two_positive n w Vf with hV|hVthick
      · let fov : PortFamily := fun b y => overridePort (f b y) k (Vf b y)
        have hfov : ∀ p, Thin n w (fun b y => fov b y p) :=
          thin_override_input_value f hf k Vf hV
        have hbov : ∀ (a : Fin m) (b : Fin n) (x : Fin h) (y : Fin w),
            c0.eval (g a x) (fov b y) ≤ (H x y).toNat := by
          intro a b x y
          exact hb a b x y
        rcases ih g fov hg hfov hbov with ⟨ts,hlen,hts⟩
        exists ts
        constructor
        · exact Nat.le_trans hlen (Nat.le_add_left c0.wires xs.length)
        · exact hts
      · let Uf : Nat → Nat → Nat := fun a x => c0.eval (g a x) (portDelta k)
        rcases thin_or_two_positive m h Uf with hU|hUthick
        · let f0 : PortFamily := fun b y => overridePort (f b y) k 0
          have hf0 : ∀ p, Thin n w (fun b y => f0 b y p) :=
            thin_override_input_zero f hf k
          have hb0 : ∀ (a : Fin m) (b : Fin n) (x : Fin h) (y : Fin w),
              c0.eval (g a x) (f0 b y) ≤ (H x y).toNat := by
            intro a b x y
            have hsplit := SumCircuit.eval_override_input c0 (g a x) (f b y) k (Vf b y)
            have hlefull : c0.eval (g a x) (f0 b y) ≤
                c0.eval (g a x) (overridePort (f b y) k (Vf b y)) := by
              rw [hsplit]
              exact Nat.le_add_right _ _
            exact Nat.le_trans hlefull (hb a b x y)
          rcases ih g f0 hg hf0 hb0 with ⟨ts0,hlen0,hts0⟩
          rcases gather_product_tiles Uf f hU hf xs with ⟨tsp,hlenp,htsp⟩
          exists ts0 ++ tsp
          constructor
          · rw [list_length_append_clean _ _, hlenp]
            have hcount : ts0.length + xs.length ≤ c0.wires + xs.length :=
              Nat.add_le_add hlen0 (Nat.le_refl xs.length)
            rw [Nat.add_comm c0.wires xs.length] at hcount
            exact hcount
          · intro a b x y
            rw [tileSum_append, hts0 a b x y, htsp a b x y]
            exact (SumCircuit.eval_override_input c0 (g a x) (f b y) k (Vf b y)).symm
        · rcases hUthick with ⟨a1,a2,x1,x2,hxne,hu1,hu2⟩
          rcases hVthick with ⟨b1,b2,y1,y2,hyne,hv1,hv2⟩
          have hcell : ∀ (aa : Fin m) (bb : Fin n) (xx : Fin h) (yy : Fin w),
              0 < Uf aa xx → 0 < Vf bb yy → H xx yy = true := by
            intro aa bb xx yy hu hv
            have hprod : 0 < Uf aa xx * Vf bb yy := Nat.mul_pos hu hv
            have hsplit := SumCircuit.eval_override_input c0 (g aa xx) (f bb yy) k (Vf bb yy)
            have hsumpos : 0 < c0.eval (g aa xx) (overridePort (f bb yy) k 0) +
                Uf aa xx * Vf bb yy :=
              Nat.lt_of_lt_of_le hprod (Nat.le_add_left _ _)
            have hfullpos : 0 < c0.eval (g aa xx) (overridePort (f bb yy) k (Vf bb yy)) := by
              rw [hsplit]
              exact hsumpos
            have hle := hb aa bb xx yy
            have htpos : 0 < (H xx yy).toNat := Nat.lt_of_lt_of_le hfullpos hle
            exact bool_true_of_toNat_pos htpos
          have h11 := hcell a1 b1 x1 y1 hu1 hv1
          have h12 := hcell a1 b2 x1 y2 hu1 hv2
          have h21 := hcell a2 b1 x2 y1 hu2 hv1
          have h22 := hcell a2 b2 x2 y2 hu2 hv2
          exact False.elim (hk x1 x2 y1 y2 ⟨hxne,hyne,h11,h12,h21,h22⟩)
  | scatter k xs c0 ih =>
      let Sf : Nat → Nat → Nat := fun a x => portDot xs (g a x)
      rcases thin_or_two_positive m h Sf with hS|hSthick
      · let gov : PortFamily := fun a x => overridePort (g a x) k (Sf a x)
        have hgov : ∀ p, Thin m h (fun a x => gov a x p) :=
          thin_override_output_value g hg k Sf hS
        have hbov : ∀ (a : Fin m) (b : Fin n) (x : Fin h) (y : Fin w),
            c0.eval (gov a x) (f b y) ≤ (H x y).toNat := by
          intro a b x y
          exact hb a b x y
        rcases ih gov f hgov hf hbov with ⟨ts,hlen,hts⟩
        exists ts
        constructor
        · exact Nat.le_trans hlen (Nat.le_add_left c0.wires xs.length)
        · exact hts
      · let Tf : Nat → Nat → Nat := fun b y => c0.eval (portDelta k) (f b y)
        rcases thin_or_two_positive n w Tf with hT|hTthick
        · let g0 : PortFamily := fun a x => overridePort (g a x) k 0
          have hg0 : ∀ p, Thin m h (fun a x => g0 a x p) :=
            thin_override_output_zero g hg k
          have hb0 : ∀ (a : Fin m) (b : Fin n) (x : Fin h) (y : Fin w),
              c0.eval (g0 a x) (f b y) ≤ (H x y).toNat := by
            intro a b x y
            have hsplit := SumCircuit.eval_override_output c0 (g a x) (f b y) k (Sf a x)
            have hlefull : c0.eval (g0 a x) (f b y) ≤
                c0.eval (overridePort (g a x) k (Sf a x)) (f b y) := by
              rw [hsplit]
              exact Nat.le_add_right _ _
            exact Nat.le_trans hlefull (hb a b x y)
          rcases ih g0 f hg0 hf hb0 with ⟨ts0,hlen0,hts0⟩
          rcases scatter_product_tiles g Tf hg hT xs with ⟨tsp,hlenp,htsp⟩
          exists ts0 ++ tsp
          constructor
          · rw [list_length_append_clean _ _, hlenp]
            have hcount : ts0.length + xs.length ≤ c0.wires + xs.length :=
              Nat.add_le_add hlen0 (Nat.le_refl xs.length)
            rw [Nat.add_comm c0.wires xs.length] at hcount
            exact hcount
          · intro a b x y
            rw [tileSum_append, hts0 a b x y, htsp a b x y]
            exact (SumCircuit.eval_override_output c0 (g a x) (f b y) k (Sf a x)).symm
        · rcases hSthick with ⟨a1,a2,x1,x2,hxne,hs1,hs2⟩
          rcases hTthick with ⟨b1,b2,y1,y2,hyne,ht1,ht2⟩
          have hcell : ∀ (aa : Fin m) (bb : Fin n) (xx : Fin h) (yy : Fin w),
              0 < Sf aa xx → 0 < Tf bb yy → H xx yy = true := by
            intro aa bb xx yy hs ht
            have hprod : 0 < Sf aa xx * Tf bb yy := Nat.mul_pos hs ht
            have hsplit := SumCircuit.eval_override_output c0 (g aa xx) (f bb yy) k (Sf aa xx)
            have hsumpos : 0 < c0.eval (overridePort (g aa xx) k 0) (f bb yy) +
                Sf aa xx * Tf bb yy :=
              Nat.lt_of_lt_of_le hprod (Nat.le_add_left _ _)
            have hfullpos : 0 < c0.eval (overridePort (g aa xx) k (Sf aa xx)) (f bb yy) := by
              rw [hsplit]
              exact hsumpos
            have hle := hb aa bb xx yy
            have htpos : 0 < (H xx yy).toNat := Nat.lt_of_lt_of_le hfullpos hle
            exact bool_true_of_toNat_pos htpos
          have h11 := hcell a1 b1 x1 y1 hs1 ht1
          have h12 := hcell a1 b2 x1 y2 hs1 ht2
          have h21 := hcell a2 b1 x2 y1 hs2 ht1
          have h22 := hcell a2 b2 x2 y2 hs2 ht2
          exact False.elim (hk x1 x2 y1 y2 ⟨hxne,hyne,h11,h12,h21,h22⟩)

theorem nat_beq_self_clean (n : Nat) : (n == n) = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change (Nat.beq (n+1) (n+1)) = true
      rw [Nat.beq.eq_def]
      exact ih

theorem contains_cons_clean (x i : Nat) (xs : List Nat) :
    (x::xs).contains i = (i == x || xs.contains i) := by
  change List.elem i (x::xs) = _
  rw [List.elem_cons]
  cases hb : i == x
  · rfl
  · rfl

def supportList : Nat → (Nat → Nat) → List Nat
  | 0, _ => []
  | n+1, v => if v n = 0 then supportList n v else n :: supportList n v

theorem supportList_not_contains_ge (n : Nat) (v : Nat → Nat) (i : Nat) (hge : n ≤ i) :
    (supportList n v).contains i = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change (if v n = 0 then supportList n v else n :: supportList n v).contains i = false
      by_cases hz : v n = 0
      · rw [ite_eq_left hz]
        exact ih (Nat.le_of_succ_le hge)
      · rw [ite_eq_right hz]
        rw [contains_cons_clean]
        have hni : i ≠ n := by
          intro heq
          rw [heq] at hge
          exact Nat.not_succ_le_self n hge
        have hb : (i == n) = false := by
          cases hc : i == n
          · rfl
          · exact False.elim (hni (nat_beq_true_eq_clean i n hc))
        rw [hb]
        exact ih (Nat.le_of_succ_le hge)

theorem supportList_contains_iff (n : Nat) (v : Nat → Nat) (i : Nat) (hi : i < n) :
    (supportList n v).contains i = true ↔ v i ≠ 0 := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero i hi)
  | succ n ih =>
      change (if v n = 0 then supportList n v else n :: supportList n v).contains i = true ↔ v i ≠ 0
      by_cases heq : i = n
      · subst i
        by_cases hz : v n = 0
        · rw [ite_eq_left hz]
          have hf := supportList_not_contains_ge n v n (Nat.le_refl n)
          constructor
          · intro h
            rw [hf] at h
            contradiction
          · intro hne
            exact False.elim (hne hz)
        · rw [ite_eq_right hz]
          rw [contains_cons_clean]
          have hb : (n == n) = true := nat_beq_self_clean n
          rw [hb]
          constructor
          · intro h
            exact hz
          · intro hne
            rfl
      · have hilt : i < n := lt_of_lt_succ_ne_clean hi heq
        by_cases hz : v n = 0
        · rw [ite_eq_left hz]
          exact ih hilt
        · rw [ite_eq_right hz]
          rw [contains_cons_clean]
          have hb : (i == n) = false := by
            cases hc : i == n
            · rfl
            · exact False.elim (heq (nat_beq_true_eq_clean i n hc))
          rw [hb]
          exact ih hilt

theorem supportList_contains (n : Nat) (v : Nat → Nat) (i : Fin n) :
    (supportList n v).contains i.val = true ↔ v i ≠ 0 :=
  supportList_contains_iff n v i.val i.isLt

def tileRect (m n : Nat) (t : CutTile) : Rect :=
  { rows := supportList m t.row, cols := supportList n t.col }

theorem tile_rect_cover_eq_product {m n : Nat} (t : CutTile)
    (a : Fin m) (b : Fin n)
    (hbnd : t.row a * t.col b ≤ 1) :
    t.row a * t.col b = rectCover (tileRect m n t) a b := by
  rcases Nat.eq_zero_or_pos (t.row a) with hzr|hpr
  · rw [hzr, Nat.zero_mul]
    have hcf : (supportList m t.row).contains a.val = false := by
      cases hc : (supportList m t.row).contains a.val
      · rfl
      · exact False.elim (((supportList_contains m t.row a).mp hc) hzr)
    change 0 = ((supportList m t.row).contains a.val && (supportList n t.col).contains b.val).toNat
    rw [hcf]
    rfl
  · rcases Nat.eq_zero_or_pos (t.col b) with hzc|hpc
    · rw [hzc, Nat.mul_zero]
      have hcf : (supportList n t.col).contains b.val = false := by
        cases hc : (supportList n t.col).contains b.val
        · rfl
        · exact False.elim (((supportList_contains n t.col b).mp hc) hzc)
      change 0 = ((supportList m t.row).contains a.val && (supportList n t.col).contains b.val).toNat
      rw [hcf, Bool.and_false]
      rfl
    · have hcr : (supportList m t.row).contains a.val = true :=
        (supportList_contains m t.row a).mpr (Nat.pos_iff_ne_zero.mp hpr)
      have hcc : (supportList n t.col).contains b.val = true :=
        (supportList_contains n t.col b).mpr (Nat.pos_iff_ne_zero.mp hpc)
      change t.row a * t.col b = ((supportList m t.row).contains a.val && (supportList n t.col).contains b.val).toNat
      rw [hcr,hcc]
      have hpos : 0 < t.row a * t.col b := Nat.mul_pos hpr hpc
      exact Nat.le_antisymm hbnd (Nat.succ_le_of_lt hpos)

theorem tile_value_le_tileSum (t : CutTile) (ts : List CutTile) (hmem : t ∈ ts) (a b x y : Nat) :
    t.value a b x y ≤ tileSum ts a b x y := by
  induction ts with
  | nil => exact False.elim ((List.not_mem_nil) hmem)
  | cons u us ih =>
      cases hmem with
      | head =>
          exact Nat.le_add_right _ _
      | tail u htail =>
          exact Nat.le_trans (ih htail) (Nat.le_add_left _ _)

def tilesAtXY : List CutTile → Nat → Nat → List CutTile
  | [], _, _ => []
  | t::ts, x, y =>
    if t.x = x ∧ t.y = y then t :: tilesAtXY ts x y else tilesAtXY ts x y

theorem tilesAtXY_match (ts : List CutTile) (x y : Nat) (t : CutTile)
    (hmem : t ∈ tilesAtXY ts x y) : t.x = x ∧ t.y = y := by
  induction ts with
  | nil => exact False.elim ((List.not_mem_nil) hmem)
  | cons u us ih =>
      change t ∈ (if u.x = x ∧ u.y = y then u :: tilesAtXY us x y else tilesAtXY us x y) at hmem
      by_cases hm : u.x = x ∧ u.y = y
      · rw [ite_eq_left hm] at hmem
        cases hmem with
        | head =>
            exact hm
        | tail u htail =>
            exact ih htail
      · rw [ite_eq_right hm] at hmem
        exact ih hmem

theorem cover_tile_rects_eq_tileSum {m n : Nat} (ts : List CutTile) (x y : Nat)
    (a : Fin m) (b : Fin n)
    (hmatch : ∀ t, t ∈ ts → t.x = x ∧ t.y = y)
    (hbnd : ∀ t, t ∈ ts → t.row a * t.col b ≤ 1) :
    cover (ts.map (tileRect m n)) a b = tileSum ts a b x y := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
      rw [List.map]
      change rectCover (tileRect m n t) a b + cover (ts.map (tileRect m n)) a b =
        t.value a b x y + tileSum ts a b x y
      have hm := hmatch t (List.Mem.head ts)
      have hv : t.value a b x y = t.row a * t.col b := by
        unfold CutTile.value
        rw [ite_eq_left ⟨hm.left.symm, hm.right.symm⟩]
      have hprod := tile_rect_cover_eq_product t a b (hbnd t (List.Mem.head ts))
      rw [hv, ← hprod]
      exact congrArg (fun z => t.row a * t.col b + z)
        (ih (fun u hu => hmatch u (List.Mem.tail t hu)) (fun u hu => hbnd u (List.Mem.tail t hu)))

theorem tilesAtXY_mem_original (ts : List CutTile) (x y : Nat) (t : CutTile)
    (hmem : t ∈ tilesAtXY ts x y) : t ∈ ts := by
  induction ts with
  | nil => exact False.elim ((List.not_mem_nil) hmem)
  | cons u us ih =>
      change t ∈ (if u.x = x ∧ u.y = y then u :: tilesAtXY us x y else tilesAtXY us x y) at hmem
      by_cases hm : u.x = x ∧ u.y = y
      · rw [ite_eq_left hm] at hmem
        cases hmem with
        | head =>
            exact List.Mem.head us
        | tail u htail =>
            exact List.Mem.tail u (ih htail)
      · rw [ite_eq_right hm] at hmem
        exact List.Mem.tail u (ih hmem)

theorem tileSum_tilesAtXY (ts : List CutTile) (a b x y : Nat) :
    tileSum (tilesAtXY ts x y) a b x y = tileSum ts a b x y := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
      change tileSum (if t.x = x ∧ t.y = y then t :: tilesAtXY ts x y else tilesAtXY ts x y) a b x y =
        tileSum (t :: ts) a b x y
      by_cases hm : t.x = x ∧ t.y = y
      · rw [ite_eq_left hm]
        change t.value a b x y + tileSum (tilesAtXY ts x y) a b x y =
          t.value a b x y + tileSum ts a b x y
        exact congrArg (fun z => t.value a b x y + z) ih
      · rw [ite_eq_right hm]
        change tileSum (tilesAtXY ts x y) a b x y =
          t.value a b x y + tileSum ts a b x y
        rw [ih]
        have hm' : ¬(x = t.x ∧ y = t.y) := fun hh => hm ⟨hh.left.symm, hh.right.symm⟩
        unfold CutTile.value
        rw [ite_eq_right hm']
        exact (Nat.zero_add _).symm

theorem tiles_rank_at_cell {m n h w : Nat} {B : Matrix} (ts : List CutTile)
    (x : Fin h) (y : Fin w)
    (hts : ∀ (a : Fin m) (b : Fin n), tileSum ts a b x y = (B a b).toNat) :
    HasSumRankLe m n B ((tilesAtXY ts x.val y.val).map (tileRect m n)).length := by
  exists (tilesAtXY ts x.val y.val).map (tileRect m n)
  constructor
  · exact Nat.le_refl _
  · intro a b
    have hbnd : ∀ t, t ∈ tilesAtXY ts x.val y.val → t.row a * t.col b ≤ 1 := by
      intro t hmem
      have horig := tilesAtXY_mem_original ts x.val y.val t hmem
      have hm := tilesAtXY_match ts x.val y.val t hmem
      have hv : t.value a b x y = t.row a * t.col b := by
        unfold CutTile.value
        rw [ite_eq_left ⟨hm.left.symm, hm.right.symm⟩]
      have hlevalue : t.value a b x y ≤ tileSum ts a b x y :=
        tile_value_le_tileSum t ts horig a b x y
      have hle1 : tileSum ts a b x y ≤ 1 := by
        rw [hts a b]
        cases B a b
        · exact Nat.zero_le 1
        · exact Nat.le_refl 1
      have hvle : t.value a b x y ≤ 1 := Nat.le_trans hlevalue hle1
      rw [hv] at hvle
      exact hvle
    have hcover := cover_tile_rects_eq_tileSum (tilesAtXY ts x.val y.val) x.val y.val a b
      (fun t hmem => tilesAtXY_match ts x.val y.val t hmem) hbnd
    calc
      cover ((tilesAtXY ts x.val y.val).map (tileRect m n)) a b
          = tileSum (tilesAtXY ts x.val y.val) a b x y := hcover
      _ = tileSum ts a b x y := tileSum_tilesAtXY ts a b x y
      _ = (B a b).toNat := hts a b

def tagInd (t : CutTile) (x y : Nat) : Nat :=
  if t.x = x ∧ t.y = y then 1 else 0

def tagCount : List CutTile → Nat → Nat → Nat
  | [], _, _ => 0
  | t::ts, x, y => tagInd t x y + tagCount ts x y

theorem tilesAtXY_length (ts : List CutTile) (x y : Nat) :
    (tilesAtXY ts x y).length = tagCount ts x y := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
      change (if t.x = x ∧ t.y = y then t :: tilesAtXY ts x y else tilesAtXY ts x y).length =
        tagInd t x y + tagCount ts x y
      by_cases hm : t.x = x ∧ t.y = y
      · rw [ite_eq_left hm]
        change (tilesAtXY ts x y).length + 1 = tagInd t x y + tagCount ts x y
        unfold tagInd
        rw [ite_eq_left hm, ih, Nat.add_comm]
      · rw [ite_eq_right hm]
        unfold tagInd
        rw [ite_eq_right hm, Nat.zero_add]
        exact ih

theorem tagInd_pos_spec (t : CutTile) (x y : Nat) (h : 0 < tagInd t x y) :
    t.x = x ∧ t.y = y := by
  unfold tagInd at h
  by_cases hm : t.x = x ∧ t.y = y
  · exact hm
  · rw [ite_eq_right hm] at h
    exact False.elim (Nat.lt_irrefl 0 h)

theorem tagInd_le_one (t : CutTile) (x y : Nat) : tagInd t x y ≤ 1 := by
  unfold tagInd
  by_cases hm : t.x = x ∧ t.y = y
  · rw [ite_eq_left hm]
    exact Nat.le_refl 1
  · rw [ite_eq_right hm]
    exact Nat.zero_le 1

theorem sumN_pos_exists (n : Nat) (f : Nat → Nat) :
    0 < sumN n f → ∃ i, i < n ∧ 0 < f i := by
  induction n with
  | zero =>
      intro h
      exact False.elim (Nat.lt_irrefl 0 h)
  | succ n ih =>
      intro h
      change 0 < sumN n f + f n at h
      rcases Nat.eq_zero_or_pos (f n) with hz|hp
      · rw [hz, Nat.add_zero] at h
        rcases ih h with ⟨i,hi,hpi⟩
        exact ⟨i, Nat.lt_trans hi (Nat.lt_succ_self n), hpi⟩
      · exact ⟨n, Nat.lt_succ_self n, hp⟩

theorem sumN_le_one_of_unique (n : Nat) (f : Nat → Nat)
    (hle : ∀ i, i < n → f i ≤ 1)
    (hunique : ∀ i j, i < n → j < n → 0 < f i → 0 < f j → i = j) :
    sumN n f ≤ 1 := by
  induction n with
  | zero => exact Nat.zero_le 1
  | succ n ih =>
      change sumN n f + f n ≤ 1
      rcases Nat.eq_zero_or_pos (f n) with hz|hp
      · rw [hz, Nat.add_zero]
        apply ih
        · intro i hi
          exact hle i (Nat.lt_trans hi (Nat.lt_succ_self n))
        · intro i j hi hj hpi hpj
          exact hunique i j (Nat.lt_trans hi (Nat.lt_succ_self n)) (Nat.lt_trans hj (Nat.lt_succ_self n)) hpi hpj
      · have hfn1 : f n = 1 := Nat.le_antisymm (hle n (Nat.lt_succ_self n)) (Nat.succ_le_of_lt hp)
        have hprefix0 : sumN n f = 0 := by
          apply sumN_zero_of_eq_zero
          intro i hi
          rcases Nat.eq_zero_or_pos (f i) with hzi|hpi
          · exact hzi
          · have heq : i = n := hunique i n (Nat.lt_trans hi (Nat.lt_succ_self n)) (Nat.lt_succ_self n) hpi hp
            exact False.elim ((Nat.ne_of_lt hi) heq)
        rw [hprefix0, hfn1]
        exact Nat.le_refl 1

theorem tagInd_double_sum_le_one (h w : Nat) (t : CutTile) :
    sumN h (fun x => sumN w (fun y => tagInd t x y)) ≤ 1 := by
  apply sumN_le_one_of_unique
  · intro x hx
    apply sumN_le_one_of_unique
    · intro y hy
      exact tagInd_le_one t x y
    · intro y1 y2 hy1 hy2 hp1 hp2
      have hm1 := tagInd_pos_spec t x y1 hp1
      have hm2 := tagInd_pos_spec t x y2 hp2
      calc
        y1 = t.y := hm1.right.symm
        _ = y2 := hm2.right
  · intro x1 x2 hx1 hx2 hp1 hp2
    rcases sumN_pos_exists w (fun y => tagInd t x1 y) hp1 with ⟨y1,hy1,hpy1⟩
    rcases sumN_pos_exists w (fun y => tagInd t x2 y) hp2 with ⟨y2,hy2,hpy2⟩
    have hm1 := tagInd_pos_spec t x1 y1 hpy1
    have hm2 := tagInd_pos_spec t x2 y2 hpy2
    calc
      x1 = t.x := hm1.left.symm
      _ = x2 := hm2.left

theorem tagCount_double_sum_le_length (h w : Nat) (ts : List CutTile) :
    sumN h (fun x => sumN w (fun y => tagCount ts x y)) ≤ ts.length := by
  induction ts with
  | nil =>
      have hz : sumN h (fun x => sumN w (fun y => tagCount [] x y)) = 0 := by
        apply sumN_zero_of_eq_zero
        intro x hx
        apply sumN_zero_of_eq_zero
        intro y hy
        rfl
      rw [hz]
      exact Nat.le_refl 0
  | cons t ts ih =>
      change sumN h (fun x => sumN w (fun y => tagInd t x y + tagCount ts x y)) ≤ ts.length + 1
      have hdist :
          sumN h (fun x => sumN w (fun y => tagInd t x y + tagCount ts x y)) =
            sumN h (fun x => sumN w (fun y => tagInd t x y)) +
            sumN h (fun x => sumN w (fun y => tagCount ts x y)) := by
        calc
          sumN h (fun x => sumN w (fun y => tagInd t x y + tagCount ts x y))
              = sumN h (fun x =>
                  sumN w (fun y => tagInd t x y) + sumN w (fun y => tagCount ts x y)) := by
                apply sumN_congr
                intro x hx
                exact sumN_add w (fun y => tagInd t x y) (fun y => tagCount ts x y)
          _ = sumN h (fun x => sumN w (fun y => tagInd t x y)) +
              sumN h (fun x => sumN w (fun y => tagCount ts x y)) :=
              sumN_add h (fun x => sumN w (fun y => tagInd t x y))
                (fun x => sumN w (fun y => tagCount ts x y))
      rw [hdist]
      have hle : sumN h (fun x => sumN w (fun y => tagInd t x y)) +
          sumN h (fun x => sumN w (fun y => tagCount ts x y)) ≤ 1 + ts.length :=
        Nat.add_le_add (tagInd_double_sum_le_one h w t) ih
      rw [Nat.add_comm 1 ts.length] at hle
      exact hle

theorem sumN_le_of_pointwise (n : Nat) (f g : Nat → Nat)
    (h : ∀ i, i < n → f i ≤ g i) : sumN n f ≤ sumN n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
      change sumN n f + f n ≤ sumN n g + g n
      exact Nat.add_le_add
        (ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self n))))
        (h n (Nat.lt_succ_self n))

theorem bool_toNat_mul_le (b : Bool) (c : Nat) : b.toNat * c ≤ c := by
  cases b
  · change 0 * c ≤ c
    rw [Nat.zero_mul]
    exact Nat.zero_le c
  · change 1 * c ≤ c
    rw [Nat.one_mul]
    exact Nat.le_refl c

theorem weighted_tagCount_double_sum_le_length (h w : Nat) (H : Matrix) (ts : List CutTile) :
    sumN h (fun x => sumN w (fun y => (H x y).toNat * tagCount ts x y)) ≤ ts.length := by
  have hpoint : ∀ x, x < h →
      sumN w (fun y => (H x y).toNat * tagCount ts x y) ≤
        sumN w (fun y => tagCount ts x y) := by
    intro x hx
    apply sumN_le_of_pointwise
    intro y hy
    exact bool_toNat_mul_le (H x y) (tagCount ts x y)
  exact Nat.le_trans
    (sumN_le_of_pointwise h
      (fun x => sumN w (fun y => (H x y).toNat * tagCount ts x y))
      (fun x => sumN w (fun y => tagCount ts x y)) hpoint)
    (tagCount_double_sum_le_length h w ts)

theorem sumN_mul_const_right (n : Nat) (f : Nat → Nat) (r : Nat) :
    sumN n (fun i => f i * r) = sumN n f * r := by
  induction n with
  | zero =>
      change 0 = 0 * r
      rw [Nat.zero_mul]
  | succ n ih =>
      change sumN n (fun i => f i * r) + f n * r =
        (sumN n f + f n) * r
      rw [ih, nat_add_mul_clean]

theorem weighted_rank_sum_eq (h w r : Nat) (H : Matrix) :
    sumN h (fun x => sumN w (fun y => (H x y).toNat * r)) =
      r * matWeight h w H := by
  calc
    sumN h (fun x => sumN w (fun y => (H x y).toNat * r))
        = sumN h (fun x => (sumN w (fun y => (H x y).toNat)) * r) := by
          apply sumN_congr
          intro x hx
          exact sumN_mul_const_right w (fun y => (H x y).toNat) r
    _ = (sumN h (fun x => sumN w (fun y => (H x y).toNat))) * r :=
          sumN_mul_const_right h (fun x => sumN w (fun y => (H x y).toNat)) r
    _ = r * matWeight h w H := Nat.mul_comm _ _

theorem thin_portDelta_output (m h : Nat) (p : Port) :
    Thin m h (fun a x => portDelta (a,x) p) := by
  exists p.2
  intro a x hx
  unfold portDelta
  change (if p = (a.val, x.val) then 1 else 0) = 0
  rw [ite_eq_right]
  intro hpq
  apply hx
  exact (congrArg Prod.snd hpq).symm

theorem thin_portDelta_input (n w : Nat) (p : Port) :
    Thin n w (fun b y => portDelta (b,y) p) := by
  exists p.2
  intro b y hy
  unfold portDelta
  change (if p = (b.val, y.val) then 1 else 0) = 0
  rw [ite_eq_right]
  intro hpq
  apply hy
  exact (congrArg Prod.snd hpq).symm

theorem computes_eval_le_H {m n h w : Nat} {B H : Matrix} (C : SumCircuit)
    (hc : ComputesSum C m n h w B H)
    (a : Fin m) (b : Fin n) (x : Fin h) (y : Fin w) :
    C.eval (portDelta (a.val,x.val)) (portDelta (b.val,y.val)) ≤ (H x y).toNat := by
  change C.pathCount (a.val,x.val) (b.val,y.val) ≤ (H x y).toNat
  rw [hc a b x y]
  cases B a b <;> cases H x y
  · exact Nat.le_refl 0
  · exact Nat.zero_le 1
  · exact Nat.le_refl 0
  · exact Nat.le_refl 1

theorem cylinder_cut_lower_bound {m n h w r : Nat} {B H : Matrix} (C : SumCircuit)
    (hr : ∀ k, k < r → ¬ HasSumRankLe m n B k) (hk : IsK22Free h w H)
    (hc : ComputesSum C m n h w B H) : r * matWeight h w H ≤ C.wires := by
  let g : PortFamily := fun a x p => portDelta (a,x) p
  let f : PortFamily := fun b y p => portDelta (b,y) p
  have hg : ∀ p, Thin m h (fun a x => g a x p) := by
    intro p
    exact thin_portDelta_output m h p
  have hf : ∀ p, Thin n w (fun b y => f b y p) := by
    intro p
    exact thin_portDelta_input n w p
  have hb : ∀ (a : Fin m) (b : Fin n) (x : Fin h) (y : Fin w),
      C.eval (g a x) (f b y) ≤ (H x y).toNat := by
    intro a b x y
    exact computes_eval_le_H C hc a b x y
  rcases circuit_cut_tiles hk C g f hg hf hb with ⟨ts,hlen,hts⟩
  have hcellsum : ∀ (x : Fin h) (y : Fin w), H x y = true →
      ∀ (a : Fin m) (b : Fin n), tileSum ts a b x y = (B a b).toNat := by
    intro x y hxy a b
    calc
      tileSum ts a b x y = C.eval (g a x) (f b y) := hts a b x y
      _ = C.pathCount (a.val,x.val) (b.val,y.val) := rfl
      _ = ((B a b && H x y).toNat) := hc a b x y
      _ = (B a b).toNat := by
        rw [hxy, Bool.and_true]
  have count_ge_r : ∀ (x : Fin h) (y : Fin w), H x y = true →
      r ≤ tagCount ts x.val y.val := by
    intro x y hxy
    have hrank := tiles_rank_at_cell ts x y (hcellsum x y hxy)
    have hlenmap : ((tilesAtXY ts x.val y.val).map (tileRect m n)).length =
        tagCount ts x.val y.val := by
      rw [list_length_map_clean (tileRect m n), tilesAtXY_length]
    rw [hlenmap] at hrank
    rcases Nat.lt_or_ge (tagCount ts x.val y.val) r with hlt|hge
    · exact False.elim ((hr (tagCount ts x.val y.val) hlt) hrank)
    · exact hge
  have hpoint : ∀ x, x < h →
      sumN w (fun y => (H x y).toNat * r) ≤
        sumN w (fun y => (H x y).toNat * tagCount ts x y) := by
    intro x hx
    apply sumN_le_of_pointwise
    intro y hy
    cases hh : H x y
    · change 0 * r ≤ 0 * tagCount ts x y
      rw [Nat.zero_mul, Nat.zero_mul]
      exact Nat.le_refl 0
    · change 1 * r ≤ 1 * tagCount ts x y
      rw [Nat.one_mul, Nat.one_mul]
      exact count_ge_r ⟨x,hx⟩ ⟨y,hy⟩ hh
  have hsum_le_count :
      sumN h (fun x => sumN w (fun y => (H x y).toNat * r)) ≤
        sumN h (fun x => sumN w (fun y => (H x y).toNat * tagCount ts x y)) :=
    sumN_le_of_pointwise h
      (fun x => sumN w (fun y => (H x y).toNat * r))
      (fun x => sumN w (fun y => (H x y).toNat * tagCount ts x y)) hpoint
  have hcount_le_len := weighted_tagCount_double_sum_le_length h w H ts
  have hfinal : sumN h (fun x => sumN w (fun y => (H x y).toNat * r)) ≤ C.wires :=
    Nat.le_trans hsum_le_count (Nat.le_trans hcount_le_len hlen)
  rw [weighted_rank_sum_eq h w r H] at hfinal
  exact hfinal

-- Universal q >= 148 Find et al. Q1 disproofs and certified q = 149 / q = 157 circuit bounds.

theorem watsonB_rank_sum_ge_5 (k : Nat) (hk : k < 5) : ¬ HasSumRankLe 5 5 watsonB k := by
  intro h
  rcases h with ⟨rs, hlen, hpart⟩
  exact watsonB_no_4_partition ⟨rs, Nat.le_trans hlen (Nat.le_of_lt_succ hk), hpart⟩

theorem pg2Size_pos (q : Nat) : 0 < pg2Size q := by
  unfold pg2Size
  exact Nat.zero_lt_succ (q * q + q)

theorem nat_mul_assoc_clean2 (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ, Nat.mul_succ, ih, Nat.mul_add]

theorem nat_add_right_cancel_clean2 {a b c : Nat} (h : a + c = b + c) : a = b := by
  induction c with
  | zero => exact h
  | succ k ih => exact ih (Nat.succ.inj h)

theorem nat_add_left_cancel_clean2 {a b c : Nat} (h : c + a = c + b) : a = b := by
  rw [Nat.add_comm c a, Nat.add_comm c b] at h
  exact nat_add_right_cancel_clean2 h

theorem nat_sub_add_cancel_clean2 {a b : Nat} (h : b ≤ a) : (a - b) + b = a := by
  induction h with
  | refl =>
    have hz : ∀ n : Nat, n - n = 0 := by
      intro n
      induction n with
      | zero => rfl
      | succ k ih =>
        rw [Nat.succ_sub_succ]
        exact ih
    rw [hz b, Nat.zero_add]
  | step hle ih =>
    rename_i m
    have hsucc : Nat.succ m - b = Nat.succ (m - b) := by
      have rec_step : ∀ x y : Nat, y ≤ x → Nat.succ x - y = Nat.succ (x - y) := by
        intro x y hyx
        induction y generalizing x with
        | zero => rfl
        | succ k ihk =>
          cases x with
          | zero => exact False.elim (Nat.not_succ_le_zero k hyx)
          | succ x' =>
            rw [Nat.succ_sub_succ, Nat.succ_sub_succ]
            exact ihk x' (Nat.le_of_succ_le_succ hyx)
      exact rec_step m b hle
    rw [hsucc, Nat.succ_add]
    exact congrArg Nat.succ ih

theorem nat_sub_pos_of_lt_clean2 {a b : Nat} (h : a < b) : 0 < b - a := by
  have hle : a + 1 ≤ b := h
  have hcancel : (b - (a + 1)) + (a + 1) = b := nat_sub_add_cancel_clean2 hle
  have hrec : ∀ x y : Nat, y < x → 0 < x - y := by
    intro x y hyx
    induction y generalizing x with
    | zero => exact hyx
    | succ k ihk =>
      cases x with
      | zero => exact False.elim (Nat.not_lt_zero (Nat.succ k) hyx)
      | succ x' =>
        rw [Nat.succ_sub_succ]
        exact ihk x' (Nat.lt_of_succ_lt_succ hyx)
  exact hrec b a h

theorem find_q1_148_lower_bound (q : Nat) (hq : NatPrime q) (C_A : SumCircuit)
    (hCA : ComputesSum C_A 5 5 (pg2Size q) (pg2Size q) watsonB (pg2Mat q)) :
    25 * (q + 1) * pg2Size q ≤ 5 * C_A.wires := by
  have hlb : 5 * matWeight (pg2Size q) (pg2Size q) (pg2Mat q) ≤ C_A.wires :=
    cylinder_cut_lower_bound C_A watsonB_rank_sum_ge_5 (pg2Mat_k22_free q hq) hCA
  rw [pg2Mat_weight q hq] at hlb
  have h5 : 5 * (5 * ((q + 1) * pg2Size q)) ≤ 5 * C_A.wires := Nat.mul_le_mul_left 5 hlb
  have heq : 25 * (q + 1) * pg2Size q = 5 * (5 * ((q + 1) * pg2Size q)) := by
    rw [← nat_mul_assoc_clean2 5 5 ((q + 1) * pg2Size q), nat_mul_assoc_clean2 25 (q + 1) (pg2Size q)]
  rw [heq]
  exact h5

theorem coeff_gap_148 (q : Nat) (hq148 : 148 ≤ q) :
    (24 * (q + 1) + 148) + (q - 147) = 25 * (q + 1) := by
  have hq147 : 147 ≤ q := Nat.le_trans (Nat.le_succ 147) hq148
  have hsub : (q - 147) + 147 = q := nat_sub_add_cancel_clean2 hq147
  calc
    (24 * (q + 1) + 148) + (q - 147)
        = 24 * (q + 1) + (148 + (q - 147)) := Nat.add_assoc (24 * (q + 1)) 148 (q - 147)
    _ = 24 * (q + 1) + ((q - 147) + (147 + 1)) := by
          rw [Nat.add_comm 148 (q - 147)]
    _ = 24 * (q + 1) + (((q - 147) + 147) + 1) := by
          rw [← Nat.add_assoc (q - 147) 147 1]
    _ = 24 * (q + 1) + (q + 1) := by
          rw [hsub]
    _ = 25 * (q + 1) := by
          rw [Nat.succ_mul 24 (q + 1)]

theorem find_q1_148_unequal_disproof (q : Nat) (hq : NatPrime q) (hq148 : 148 ≤ q) :
    ∃ C_BA : SumCircuit,
      ComputesSum C_BA 25 25 (pg2Size q) (pg2Size q) watsonBB (pg2Mat q) ∧
      C_BA.wires = (24 * (q + 1) + 148) * pg2Size q ∧
      ∀ C_A : SumCircuit,
        ComputesSum C_A 5 5 (pg2Size q) (pg2Size q) watsonB (pg2Mat q) →
          C_BA.wires + (q - 147) * pg2Size q ≤ 5 * C_A.wires ∧
          C_BA.wires < 5 * C_A.wires := by
  refine ⟨threeLayerDAG (pg2Size q) (pg2Mat q), threeLayerDAG_computes (pg2Size q) (pg2Mat q), ?_, ?_⟩
  · rw [threeLayerDAG_wires (pg2Size q) (pg2Mat q), pg2Mat_weight q hq,
        ← nat_mul_assoc_clean2 24 (q + 1) (pg2Size q), ← nat_add_mul_clean (24 * (q + 1)) 148 (pg2Size q)]
  · intro C_A hCA
    have hlb := find_q1_148_lower_bound q hq C_A hCA
    have hw : (threeLayerDAG (pg2Size q) (pg2Mat q)).wires = (24 * (q + 1) + 148) * pg2Size q := by
      rw [threeLayerDAG_wires (pg2Size q) (pg2Mat q), pg2Mat_weight q hq,
          ← nat_mul_assoc_clean2 24 (q + 1) (pg2Size q), ← nat_add_mul_clean (24 * (q + 1)) 148 (pg2Size q)]
    have hsum : (threeLayerDAG (pg2Size q) (pg2Mat q)).wires + (q - 147) * pg2Size q =
        25 * (q + 1) * pg2Size q := by
      rw [hw, ← nat_add_mul_clean (24 * (q + 1) + 148) (q - 147) (pg2Size q), coeff_gap_148 q hq148]
    have hle : (threeLayerDAG (pg2Size q) (pg2Mat q)).wires + (q - 147) * pg2Size q ≤ 5 * C_A.wires := by
      rw [hsum]
      exact hlb
    have hqpos : 0 < q - 147 := nat_sub_pos_of_lt_clean2 (Nat.lt_of_lt_of_le (Nat.lt_succ_self 147) hq148)
    have hgappos : 0 < (q - 147) * pg2Size q := Nat.mul_pos hqpos (pg2Size_pos q)
    have hlt : (threeLayerDAG (pg2Size q) (pg2Mat q)).wires < 5 * C_A.wires :=
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hgappos) hle
    exact ⟨hle, hlt⟩

theorem div_mod_lt_contra (radix a1 t1 a2 t2 : Nat) (ht1 : t1 < radix) (hlt : a1 < a2)
    (h : a1 * radix + t1 = a2 * radix + t2) : False := by
  have h1 : a1 * radix + t1 < a1 * radix + radix := Nat.add_lt_add_left ht1 (a1 * radix)
  have h2 : a1 * radix + radix = (a1 + 1) * radix := (Nat.succ_mul a1 radix).symm
  have h3 : (a1 + 1) * radix ≤ a2 * radix := Nat.mul_le_mul_right radix hlt
  have h4 : a2 * radix ≤ a2 * radix + t2 := Nat.le_add_right (a2 * radix) t2
  rw [h2] at h1
  have hlt2 : a1 * radix + t1 < a2 * radix + t2 := Nat.lt_of_lt_of_le h1 (Nat.le_trans h3 h4)
  rw [h] at hlt2
  exact Nat.lt_irrefl (a2 * radix + t2) hlt2

theorem div_mod_unique_clean (radix a1 t1 a2 t2 : Nat) (ht1 : t1 < radix) (ht2 : t2 < radix)
    (h : a1 * radix + t1 = a2 * radix + t2) : a1 = a2 ∧ t1 = t2 := by
  rcases Nat.lt_trichotomy a1 a2 with hlt | heq | hgt
  · exact False.elim (div_mod_lt_contra radix a1 t1 a2 t2 ht1 hlt h)
  · rw [heq] at h
    exact ⟨heq, nat_add_left_cancel_clean2 h⟩
  · exact False.elim (div_mod_lt_contra radix a2 t2 a1 t1 ht2 hgt h.symm)

theorem portDelta_copyPortMap_eq (radix a t x : Nat) (ht : t < radix) (p : Port) :
    portDelta (a * radix + t, x) (copyPortMap radix t p) = portDelta (a, x) p := by
  unfold portDelta copyPortMap
  cases p with
  | mk p1 p2 =>
    cases h1 : Decidable.decide ((p1, p2) = (a, x)) with
    | true =>
      have heq : (p1, p2) = (a, x) := of_decide_eq_true h1
      have ha : p1 = a := congrArg Prod.fst heq
      have hx : p2 = x := congrArg Prod.snd heq
      have heq2 : (p1 * radix + t, p2) = (a * radix + t, x) := by rw [ha, hx]
      rw [ite_eq_left heq, ite_eq_left heq2]
    | false =>
      have hne : ¬ ((p1, p2) = (a, x)) := of_decide_eq_false h1
      have hne2 : ¬ ((p1 * radix + t, p2) = (a * radix + t, x)) := by
        intro heq2
        have hfst : p1 * radix + t = a * radix + t := congrArg Prod.fst heq2
        have hsnd : p2 = x := congrArg Prod.snd heq2
        have ha : p1 = a := (div_mod_unique_clean radix p1 t a t ht ht hfst).1
        apply hne
        rw [ha, hsnd]
      rw [ite_eq_right hne, ite_eq_right hne2]

theorem portDelta_copyPortMap_ne (radix a t1 t2 x : Nat) (ht1 : t1 < radix) (ht2 : t2 < radix)
    (hne : t1 ≠ t2) (p : Port) :
    portDelta (a * radix + t1, x) (copyPortMap radix t2 p) = 0 := by
  unfold portDelta copyPortMap
  cases p with
  | mk p1 p2 =>
    have hne2 : ¬ ((p1 * radix + t2, p2) = (a * radix + t1, x)) := by
      intro heq
      have hfst : p1 * radix + t2 = a * radix + t1 := congrArg Prod.fst heq
      have ht : t2 = t1 := (div_mod_unique_clean radix p1 t2 a t1 ht2 ht1 hfst).2
      exact hne ht.symm
    exact ite_eq_right hne2

theorem eval_zero_left (c : SumCircuit) (f : Port → Nat) : c.eval (fun _ => 0) f = 0 := by
  induction c generalizing f with
  | empty => rfl
  | wire o i =>
    change 0 * f i = 0
    exact Nat.zero_mul (f i)
  | overlay a b iha ihb =>
    change a.eval (fun _ => 0) f + b.eval (fun _ => 0) f = 0
    rw [iha f, ihb f]
  | relabel om im c ih =>
    exact ih (fun j => f (im j))
  | gather k xs c ih =>
    exact ih (overridePort f k (portDot xs f))
  | scatter k xs c ih =>
    have hdot : portDot xs (fun _ => 0) = 0 := by
      induction xs with
      | nil => rfl
      | cons x xs ihxs =>
        change 0 + portDot xs (fun _ => 0) = 0
        rw [ihxs]
    have hcongr := SumCircuit.eval_congr c (overridePort (fun _ => 0) k (portDot xs (fun _ => 0)))
      (fun _ => 0) f f (fun p => by
        unfold overridePort
        rw [hdot]
        cases hp : Decidable.decide (p = k) with
        | true => exact ite_eq_left (of_decide_eq_true hp)
        | false => exact ite_eq_right (of_decide_eq_false hp)) (fun _ => rfl)
    change c.eval (overridePort (fun _ => 0) k (portDot xs (fun _ => 0))) f = 0
    rw [hcongr]
    exact ih f

theorem eval_zero_right (c : SumCircuit) (g : Port → Nat) : c.eval g (fun _ => 0) = 0 := by
  induction c generalizing g with
  | empty => rfl
  | wire o i =>
    change g o * 0 = 0
    exact Nat.mul_zero (g o)
  | overlay a b iha ihb =>
    change a.eval g (fun _ => 0) + b.eval g (fun _ => 0) = 0
    rw [iha g, ihb g]
  | relabel om im c ih =>
    exact ih (fun i => g (om i))
  | gather k xs c ih =>
    have hdot : portDot xs (fun _ => 0) = 0 := by
      induction xs with
      | nil => rfl
      | cons x xs ihxs =>
        change 0 + portDot xs (fun _ => 0) = 0
        rw [ihxs]
    have hcongr := SumCircuit.eval_congr c g g (overridePort (fun _ => 0) k (portDot xs (fun _ => 0)))
      (fun _ => 0) (fun _ => rfl) (fun p => by
        unfold overridePort
        rw [hdot]
        cases hp : Decidable.decide (p = k) with
        | true => exact ite_eq_left (of_decide_eq_true hp)
        | false => exact ite_eq_right (of_decide_eq_false hp))
    change c.eval g (overridePort (fun _ => 0) k (portDot xs (fun _ => 0))) = 0
    rw [hcongr]
    exact ih g
  | scatter k xs c ih =>
    exact ih (overridePort g k (portDot xs g))

theorem copiesAux_pathCount (radix count a b t1 t2 x y : Nat) (C : SumCircuit)
    (hcr : count ≤ radix) (ht1 : t1 < radix) (ht2 : t2 < radix) :
    (copiesAux radix count C).pathCount (a * radix + t1, x) (b * radix + t2, y) =
      if t1 = t2 ∧ t1 < count then C.pathCount (a, x) (b, y) else 0 := by
  induction count with
  | zero =>
    have hnf : ¬ (t1 = t2 ∧ t1 < 0) := fun h => Nat.not_lt_zero t1 h.2
    rw [ite_eq_right hnf]
    rfl
  | succ k ih =>
    have hkr : k ≤ radix := Nat.le_trans (Nat.le_succ k) hcr
    have hklt : k < radix := hcr
    change (copiesAux radix k C).pathCount (a * radix + t1, x) (b * radix + t2, y) +
        C.eval (fun p => portDelta (a * radix + t1, x) (copyPortMap radix k p))
               (fun p => portDelta (b * radix + t2, y) (copyPortMap radix k p)) = _
    rw [ih hkr]
    cases heq1 : Decidable.decide (t1 = k) with
    | true =>
      have ht1k : t1 = k := of_decide_eq_true heq1
      have hleft0 : ¬ (t1 = t2 ∧ t1 < k) := by
        intro h
        rw [ht1k] at h
        exact Nat.lt_irrefl k h.2
      rw [ite_eq_right hleft0, Nat.zero_add]
      cases heq2 : Decidable.decide (t2 = k) with
      | true =>
        have ht2k : t2 = k := of_decide_eq_true heq2
        have hcond : t1 = t2 ∧ t1 < k + 1 := ⟨ht1k.trans ht2k.symm, by rw [ht1k]; exact Nat.lt_succ_self k⟩
        rw [ite_eq_left hcond]
        rw [ht1k, ht2k]
        exact SumCircuit.eval_congr C _ _ _ _
          (fun p => portDelta_copyPortMap_eq radix a k x hklt p)
          (fun p => portDelta_copyPortMap_eq radix b k y hklt p)
      | false =>
        have ht2ne : t2 ≠ k := of_decide_eq_false heq2
        have hcond : ¬ (t1 = t2 ∧ t1 < k + 1) := by
          intro h
          apply ht2ne
          exact h.1.symm.trans ht1k
        rw [ite_eq_right hcond]
        have hcongr := SumCircuit.eval_congr C
          (fun p => portDelta (a * radix + t1, x) (copyPortMap radix k p))
          (fun p => portDelta (a * radix + t1, x) (copyPortMap radix k p))
          (fun p => portDelta (b * radix + t2, y) (copyPortMap radix k p))
          (fun _ => 0)
          (fun _ => rfl)
          (fun p => portDelta_copyPortMap_ne radix b t2 k y ht2 hklt ht2ne p)
        rw [hcongr]
        exact eval_zero_right C _
    | false =>
      have ht1ne : t1 ≠ k := of_decide_eq_false heq1
      have hright0 : C.eval (fun p => portDelta (a * radix + t1, x) (copyPortMap radix k p))
                            (fun p => portDelta (b * radix + t2, y) (copyPortMap radix k p)) = 0 := by
        have hcongr := SumCircuit.eval_congr C
          (fun p => portDelta (a * radix + t1, x) (copyPortMap radix k p))
          (fun _ => 0)
          (fun p => portDelta (b * radix + t2, y) (copyPortMap radix k p))
          (fun p => portDelta (b * radix + t2, y) (copyPortMap radix k p))
          (fun p => portDelta_copyPortMap_ne radix a t1 k x ht1 hklt ht1ne p)
          (fun _ => rfl)
        rw [hcongr]
        exact eval_zero_left C _
      rw [hright0, Nat.add_zero]
      cases hc1 : Decidable.decide (t1 = t2 ∧ t1 < k) with
      | true =>
        have h1 : t1 = t2 ∧ t1 < k := of_decide_eq_true hc1
        have h2 : t1 = t2 ∧ t1 < k + 1 := ⟨h1.1, Nat.lt_trans h1.2 (Nat.lt_succ_self k)⟩
        rw [ite_eq_left h1, ite_eq_left h2]
      | false =>
        have hn1 : ¬ (t1 = t2 ∧ t1 < k) := of_decide_eq_false hc1
        have hn2 : ¬ (t1 = t2 ∧ t1 < k + 1) := by
          intro h2
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h2.2) with hlt|heq
          · exact hn1 ⟨h2.1, hlt⟩
          · exact ht1ne heq
        rw [ite_eq_right hn1, ite_eq_right hn2]

theorem copiesDAG_computes_diag (N : Nat) (H : Matrix)
    (a b : Fin 25) (t1 t2 : Fin N) (x y : Fin N) :
    (copiesDAG N (threeLayerDAG N H)).pathCount (a.val * N + t1.val, x.val) (b.val * N + t2.val, y.val) =
      if t1.val = t2.val then ((watsonBB a b && H x y).toNat) else 0 := by
  unfold copiesDAG
  rw [copiesAux_pathCount N N a.val b.val t1.val t2.val x.val y.val (threeLayerDAG N H)
        (Nat.le_refl N) t1.isLt t2.isLt]
  cases heq : Decidable.decide (t1.val = t2.val) with
  | true =>
    have ht : t1.val = t2.val := of_decide_eq_true heq
    have hboth : t1.val = t2.val ∧ t1.val < N := ⟨ht, t1.isLt⟩
    rw [ite_eq_left hboth, ite_eq_left ht]
    exact threeLayerDAG_computes N H a b x y
  | false =>
    have hne : t1.val ≠ t2.val := of_decide_eq_false heq
    have hnboth : ¬ (t1.val = t2.val ∧ t1.val < N) := fun h => hne h.1
    rw [ite_eq_right hnboth, ite_eq_right hne]

theorem find_q1_148_equal_disproof (q : Nat) (hq : NatPrime q) (hq148 : 148 ≤ q) :
    ∃ C_eq : SumCircuit,
      (∀ (a b : Fin 25) (t1 t2 x y : Fin (pg2Size q)),
        C_eq.pathCount (a.val * pg2Size q + t1.val, x.val) (b.val * pg2Size q + t2.val, y.val) =
          if t1.val = t2.val then ((watsonBB a b && pg2Mat q x y).toNat) else 0) ∧
      C_eq.wires = (24 * (q + 1) + 148) * pg2Size q * pg2Size q ∧
      ∀ C_A : SumCircuit,
        ComputesSum C_A 5 5 (pg2Size q) (pg2Size q) watsonB (pg2Mat q) →
          C_eq.wires + (q - 147) * pg2Size q * pg2Size q ≤ (5 * pg2Size q) * C_A.wires ∧
          C_eq.wires < (5 * pg2Size q) * C_A.wires := by
  rcases find_q1_148_unequal_disproof q hq hq148 with ⟨C_BA, _, hBA_wires, hBA_sep⟩
  have hCeq_wires : (copiesDAG (pg2Size q) (threeLayerDAG (pg2Size q) (pg2Mat q))).wires =
      (24 * (q + 1) + 148) * pg2Size q * pg2Size q := by
    rw [copiesDAG_wires, threeLayerDAG_wires, pg2Mat_weight q hq,
        ← nat_mul_assoc_clean2 24 (q + 1) (pg2Size q), ← nat_add_mul_clean (24 * (q + 1)) 148 (pg2Size q),
        Nat.mul_comm (pg2Size q) ((24 * (q + 1) + 148) * pg2Size q)]
  refine ⟨copiesDAG (pg2Size q) (threeLayerDAG (pg2Size q) (pg2Mat q)),
          copiesDAG_computes_diag (pg2Size q) (pg2Mat q), hCeq_wires, ?_⟩
  intro C_A hCA
  have hlb := find_q1_148_lower_bound q hq C_A hCA
  have hlbN : (25 * (q + 1) * pg2Size q) * pg2Size q ≤ (5 * C_A.wires) * pg2Size q :=
    Nat.mul_le_mul_right (pg2Size q) hlb
  have hrhs : (5 * C_A.wires) * pg2Size q = (5 * pg2Size q) * C_A.wires := by
    rw [nat_mul_assoc_clean2 5 C_A.wires (pg2Size q), Nat.mul_comm C_A.wires (pg2Size q),
        ← nat_mul_assoc_clean2 5 (pg2Size q) C_A.wires]
  have hsum : (24 * (q + 1) + 148) * pg2Size q * pg2Size q + (q - 147) * pg2Size q * pg2Size q =
      (25 * (q + 1) * pg2Size q) * pg2Size q := by
    rw [← nat_add_mul_clean ((24 * (q + 1) + 148) * pg2Size q) ((q - 147) * pg2Size q) (pg2Size q),
        ← nat_add_mul_clean (24 * (q + 1) + 148) (q - 147) (pg2Size q), coeff_gap_148 q hq148]
  have hle : (copiesDAG (pg2Size q) (threeLayerDAG (pg2Size q) (pg2Mat q))).wires +
      (q - 147) * pg2Size q * pg2Size q ≤ (5 * pg2Size q) * C_A.wires := by
    rw [hCeq_wires, hsum, ← hrhs]
    exact hlbN
  have hqpos : 0 < q - 147 := nat_sub_pos_of_lt_clean2 (Nat.lt_of_lt_of_le (Nat.lt_succ_self 147) hq148)
  have hNpos : 0 < pg2Size q := pg2Size_pos q
  have hgappos : 0 < (q - 147) * pg2Size q * pg2Size q :=
    Nat.mul_pos (Nat.mul_pos hqpos hNpos) hNpos
  have hlt : (copiesDAG (pg2Size q) (threeLayerDAG (pg2Size q) (pg2Mat q))).wires <
      (5 * pg2Size q) * C_A.wires :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hgappos) hle
  exact ⟨hle, hlt⟩

theorem find_q1_q149_unequal_certified :
    ∃ C_BA : SumCircuit,
      ComputesSum C_BA 25 25 22351 22351 watsonBB (pg2Mat 149) ∧
      C_BA.wires = 83771548 ∧
      ∀ C_A : SumCircuit,
        ComputesSum C_A 5 5 22351 22351 watsonB (pg2Mat 149) →
          83816250 ≤ 5 * C_A.wires ∧ C_BA.wires + 44702 ≤ 5 * C_A.wires ∧ C_BA.wires < 5 * C_A.wires := by
  rcases find_q1_148_unequal_disproof 149 prime_149 (Nat.le_succ 148) with ⟨C_BA, hcomp, hw, hsep⟩
  refine ⟨C_BA, hcomp, hw, ?_⟩
  intro C_A hCA
  have hlb := find_q1_148_lower_bound 149 prime_149 C_A hCA
  have hs := hsep C_A hCA
  exact ⟨hlb, hs.1, hs.2⟩

theorem find_q1_q149_equal_certified :
    ∃ C_eq : SumCircuit,
      C_eq.wires = 1872377869348 ∧
      ∀ C_A : SumCircuit,
        ComputesSum C_A 5 5 22351 22351 watsonB (pg2Mat 149) →
          1873377003750 ≤ 111755 * C_A.wires ∧
          C_eq.wires + 999134402 ≤ 111755 * C_A.wires ∧ C_eq.wires < 111755 * C_A.wires := by
  rcases find_q1_148_equal_disproof 149 prime_149 (Nat.le_succ 148) with ⟨C_eq, _, hw, hsep⟩
  refine ⟨C_eq, hw, ?_⟩
  intro C_A hCA
  have hs := hsep C_A hCA
  have hlb : 1873377003750 ≤ 111755 * C_A.wires := by
    have h1 := hs.1
    rw [hw] at h1
    exact h1
  exact ⟨hlb, hs.1, hs.2⟩

theorem find_q1_q157_unequal_certified :
    ∃ C_BA : SumCircuit,
      ComputesSum C_BA 25 25 24807 24807 watsonBB (pg2Mat 157) ∧
      C_BA.wires = 97739580 ∧
      ∀ C_A : SumCircuit,
        ComputesSum C_A 5 5 24807 24807 watsonB (pg2Mat 157) →
          97987650 ≤ 5 * C_A.wires ∧ C_BA.wires + 248070 ≤ 5 * C_A.wires ∧ C_BA.wires < 5 * C_A.wires := by
  rcases find_q1_148_unequal_disproof 157 prime_157 (Nat.le_add_right 148 9) with ⟨C_BA, hcomp, hw, hsep⟩
  refine ⟨C_BA, hcomp, hw, ?_⟩
  intro C_A hCA
  have hlb := find_q1_148_lower_bound 157 prime_157 C_A hCA
  have hs := hsep C_A hCA
  exact ⟨hlb, hs.1, hs.2⟩

theorem find_q1_q157_equal_certified :
    ∃ C_eq : SumCircuit,
      C_eq.wires = 2424625761060 ∧
      ∀ C_A : SumCircuit,
        ComputesSum C_A 5 5 24807 24807 watsonB (pg2Mat 157) →
          2430779633550 ≤ 124035 * C_A.wires ∧
          C_eq.wires + 6153872490 ≤ 124035 * C_A.wires ∧ C_eq.wires < 124035 * C_A.wires := by
  rcases find_q1_148_equal_disproof 157 prime_157 (Nat.le_add_right 148 9) with ⟨C_eq, _, hw, hsep⟩
  refine ⟨C_eq, hw, ?_⟩
  intro C_A hCA
  have hs := hsep C_A hCA
  have hlb : 2430779633550 ≤ 124035 * C_A.wires := by
    have h1 := hs.1
    rw [hw] at h1
    exact h1
  exact ⟨hlb, hs.1, hs.2⟩
