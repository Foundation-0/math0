import Init


def memCyc : Nat → Nat → Nat → Bool
  | 1, 2, 3 | 2, 3, 1 | 3, 1, 2 => true
  | 1, 4, 5 | 4, 5, 1 | 5, 1, 4 => true
  | 1, 7, 6 | 7, 6, 1 | 6, 1, 7 => true
  | 2, 4, 6 | 4, 6, 2 | 6, 2, 4 => true
  | 2, 5, 7 | 5, 7, 2 | 7, 2, 5 => true
  | 3, 4, 7 | 4, 7, 3 | 7, 3, 4 => true
  | 3, 6, 5 | 6, 5, 3 | 5, 3, 6 => true
  | _, _, _ => false

def struct : Nat → Nat → Nat → Int
  | 0, i, j =>
      if i = 0 ∧ j = 0 then 1
      else if i = j ∧ 0 < i ∧ i < 8 then -1
      else 0
  | k, i, j =>
      if k < 8 ∧ i < 8 ∧ j < 8 then
        if i = 0 ∧ j = k then 1
        else if j = 0 ∧ i = k then 1
        else if memCyc i j k then 1
        else if memCyc j i k then -1
        else 0
      else 0

structure Oct where
  r : Int
  e1 : Int
  e2 : Int
  e3 : Int
  e4 : Int
  e5 : Int
  e6 : Int
  e7 : Int
  deriving DecidableEq

def coord (x : Oct) : Nat → Int
  | 0 => x.r | 1 => x.e1 | 2 => x.e2 | 3 => x.e3
  | 4 => x.e4 | 5 => x.e5 | 6 => x.e6 | 7 => x.e7 | _ => 0

def sum8 (f : Nat → Int) : Int :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7

theorem sum8_congr (f g : Nat → Int) (h : ∀ i, i < 8 → f i = g i) : sum8 f = sum8 g := by
  unfold sum8
  simp [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide),
        h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)]

theorem sum8_mul_left (s : Int) (f : Nat → Int) :
    sum8 (fun i => s * f i) = s * sum8 f := by
  unfold sum8
  grind

def mulCoord (x y : Oct) (k : Nat) : Int :=
  sum8 fun i => sum8 fun j => struct k i j * coord x i * coord y j

def so3Pre : Nat → Nat
  | 0 => 0 | 1 => 3 | 2 => 1 | 3 => 2 | 4 => 4 | 5 => 7 | 6 => 5 | 7 => 6 | _ => 0
def so3Inv : Nat → Nat
  | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 1 | 4 => 4 | 5 => 6 | 6 => 7 | 7 => 5 | _ => 0
def so3Sgn : Nat → Int
  | _ => 1

def so3 (x : Oct) : Oct where
  r := x.r; e1 := x.e3; e2 := x.e1; e3 := x.e2; e4 := x.e4
  e5 := x.e7; e6 := x.e5; e7 := x.e6

theorem so3_coord (x : Oct) (i : Nat) (hi : i < 8) :
    coord (so3 x) i = so3Sgn i * coord x (so3Pre i) := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp [coord, so3, so3Sgn, so3Pre, Int.one_mul]
  | n + 8 => omega

theorem so3_inv_pre (i : Nat) (hi : i < 8) : so3Inv (so3Pre i) = i := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
  | n + 8 => omega

theorem so3_pre_inv (i : Nat) (hi : i < 8) : so3Pre (so3Inv i) = i := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
  | n + 8 => omega

theorem so3_reindex (f : Nat → Int) : sum8 (fun a => f (so3Pre a)) = sum8 f := by
  unfold sum8 so3Pre
  grind

theorem so3_pre_lt (i : Nat) (hi : i < 8) : so3Pre i < 8 := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
  | n + 8 => omega

def bit (k i j : Nat) : Bool :=
  decide (so3Sgn k * struct (so3Pre k) i j =
    struct k (so3Inv i) (so3Inv j) * so3Sgn (so3Inv i) * so3Sgn (so3Inv j))

def allAt : Nat → Nat → Bool
  | _, 0 => true
  | k, n + 1 => bit k (n / 8) (n % 8) && allAt k n

theorem allAt0 : allAt 0 64 = true := by decide
theorem allAt1 : allAt 1 64 = true := by decide
theorem allAt2 : allAt 2 64 = true := by decide
theorem allAt3 : allAt 3 64 = true := by decide
theorem allAt4 : allAt 4 64 = true := by decide
theorem allAt5 : allAt 5 64 = true := by decide
theorem allAt6 : allAt 6 64 = true := by decide
theorem allAt7 : allAt 7 64 = true := by decide

theorem allAt_spec (k n m : Nat) (h : allAt k n = true) (hm : m < n) :
    bit k (m / 8) (m % 8) = true := by
  induction n generalizing m with
  | zero => omega
  | succ n ih =>
    simp [allAt] at h
    cases hbit : bit k (n / 8) (n % 8) with
    | false => simp [hbit] at h
    | true =>
      cases hall : allAt k n with
      | false => simp [hbit, hall] at h
      | true =>
        by_cases hmn : m = n
        · subst hmn
          exact hbit
        · exact ih m hall (by omega)

theorem bit_true (k i j : Nat) (hk : k < 8) (hi : i < 8) (hj : j < 8) :
    bit k i j = true := by
  have hlt : i * 8 + j < 64 := by omega
  have hdiv : (i * 8 + j) / 8 = i ∧ (i * 8 + j) % 8 = j := by omega
  have hall : allAt k 64 = true := by
    match k with
    | 0 => exact allAt0
    | 1 => exact allAt1
    | 2 => exact allAt2
    | 3 => exact allAt3
    | 4 => exact allAt4
    | 5 => exact allAt5
    | 6 => exact allAt6
    | 7 => exact allAt7
    | n + 8 => omega
  have hb := allAt_spec k 64 (i * 8 + j) hall hlt
  simpa [hdiv] using hb

theorem coeff_ok (k i j : Nat) (hk : k < 8) (hi : i < 8) (hj : j < 8) :
    so3Sgn k * struct (so3Pre k) i j =
      struct k (so3Inv i) (so3Inv j) * so3Sgn (so3Inv i) * so3Sgn (so3Inv j) := by
  simpa [bit] using of_decide_eq_true (bit_true k i j hk hi hj)



theorem preserves_coord
    (pre inv : Nat → Nat) (sgn : Nat → Int) (T : Oct → Oct)
    (hcoord : ∀ x i, i < 8 → coord (T x) i = sgn i * coord x (pre i))
    (hinvpre : ∀ i, i < 8 → inv (pre i) = i)
    (hreindex : ∀ f : Nat → Int, sum8 (fun a => f (pre a)) = sum8 f)
    (hcoeff : ∀ k i j, k < 8 → i < 8 → j < 8 →
      sgn k * struct (pre k) i j =
        struct k (inv i) (inv j) * sgn (inv i) * sgn (inv j))
    (x y : Oct) (k : Nat) (hk : k < 8) :
    sgn k * mulCoord x y (pre k) = mulCoord (T x) (T y) k := by
  unfold mulCoord
  have hR : (sum8 fun a => sum8 fun b => struct k a b * coord (T x) a * coord (T y) b) =
      (sum8 fun a => sum8 fun b =>
        struct k a b * (sgn a * coord x (pre a)) * (sgn b * coord y (pre b))) := by
    apply sum8_congr
    intro a ha
    apply sum8_congr
    intro b hb
    rw [hcoord x a ha, hcoord y b hb]
  have hInner : ∀ a, (sum8 fun b =>
        struct k a b * (sgn a * coord x (pre a)) * (sgn b * coord y (pre b))) =
      (sum8 fun j =>
        struct k a (inv j) * (sgn a * coord x (pre a)) *
          (sgn (inv j) * coord y j)) := by
    intro a
    let f : Nat → Int := fun j =>
      struct k a (inv j) * (sgn a * coord x (pre a)) *
        (sgn (inv j) * coord y j)
    have hsum := hreindex f
    have hpre : sum8 (fun b => f (pre b)) = sum8 (fun b =>
        struct k a b * (sgn a * coord x (pre a)) * (sgn b * coord y (pre b))) := by
      apply sum8_congr
      intro b hb
      show f (pre b) =
        struct k a b * (sgn a * coord x (pre a)) * (sgn b * coord y (pre b))
      simp [f, hinvpre b hb]
    exact hpre.symm.trans hsum
  have hR3 :
      (sum8 fun a => sum8 fun b =>
        struct k a b * (sgn a * coord x (pre a)) * (sgn b * coord y (pre b))) =
      (sum8 fun i => sum8 fun j =>
        struct k (inv i) (inv j) * (sgn (inv i) * coord x i) *
          (sgn (inv j) * coord y j)) := by
    have hstep :
        (sum8 fun a => sum8 fun b =>
          struct k a b * (sgn a * coord x (pre a)) * (sgn b * coord y (pre b))) =
        (sum8 fun a => sum8 fun j =>
          struct k a (inv j) * (sgn a * coord x (pre a)) *
            (sgn (inv j) * coord y j)) := by
      apply sum8_congr
      intro a ha
      exact hInner a
    refine hstep.trans ?_
    let f : Nat → Int := fun i =>
      sum8 fun j =>
        struct k (inv i) (inv j) * (sgn (inv i) * coord x i) *
          (sgn (inv j) * coord y j)
    have hsum := hreindex f
    have hpre : sum8 (fun a => f (pre a)) =
        sum8 (fun a => sum8 fun j =>
          struct k a (inv j) * (sgn a * coord x (pre a)) *
            (sgn (inv j) * coord y j)) := by
      apply sum8_congr
      intro a ha
      show f (pre a) = sum8 fun j =>
        struct k a (inv j) * (sgn a * coord x (pre a)) *
          (sgn (inv j) * coord y j)
      simp [f, hinvpre a ha]
    exact hpre.symm.trans hsum
  have hC :
      (sum8 fun i => sum8 fun j =>
        struct k (inv i) (inv j) * (sgn (inv i) * coord x i) *
          (sgn (inv j) * coord y j)) =
      (sum8 fun i => sum8 fun j =>
        (sgn k * struct (pre k) i j) * coord x i * coord y j) := by
    apply sum8_congr
    intro i hi
    apply sum8_congr
    intro j hj
    have hc := hcoeff k i j hk hi hj
    grind
  have hL :
      sgn k * (sum8 fun i => sum8 fun j => struct (pre k) i j * coord x i * coord y j) =
      (sum8 fun i => sum8 fun j => (sgn k * struct (pre k) i j) * coord x i * coord y j) := by
    have hpull : ∀ i, sgn k * sum8 (fun j => struct (pre k) i j * coord x i * coord y j) =
        sum8 (fun j => sgn k * (struct (pre k) i j * coord x i * coord y j)) := by
      intro i
      exact (sum8_mul_left (sgn k) (fun j => struct (pre k) i j * coord x i * coord y j)).symm
    have houter : sum8 (fun i => sgn k * sum8 (fun j => struct (pre k) i j * coord x i * coord y j)) =
        sgn k * sum8 (fun i => sum8 (fun j => struct (pre k) i j * coord x i * coord y j)) :=
      sum8_mul_left (sgn k) (fun i => sum8 (fun j => struct (pre k) i j * coord x i * coord y j))
    have hassoc : sum8 (fun i => sum8 (fun j => sgn k * (struct (pre k) i j * coord x i * coord y j))) =
        sum8 (fun i => sum8 (fun j => (sgn k * struct (pre k) i j) * coord x i * coord y j)) := by
      apply sum8_congr
      intro i hi
      apply sum8_congr
      intro j hj
      grind
    have hmid : sum8 (fun i => sgn k * sum8 (fun j => struct (pre k) i j * coord x i * coord y j)) =
        sum8 (fun i => sum8 (fun j => sgn k * (struct (pre k) i j * coord x i * coord y j))) := by
      apply sum8_congr
      intro i hi
      exact hpull i
    exact (houter.symm.trans hmid).trans hassoc
  calc
    sgn k * (sum8 fun i => sum8 fun j => struct (pre k) i j * coord x i * coord y j)
        = (sum8 fun i => sum8 fun j => (sgn k * struct (pre k) i j) * coord x i * coord y j) := hL
    _ = (sum8 fun i => sum8 fun j =>
          struct k (inv i) (inv j) * (sgn (inv i) * coord x i) *
            (sgn (inv j) * coord y j)) := hC.symm
    _ = (sum8 fun a => sum8 fun b =>
          struct k a b * (sgn a * coord x (pre a)) * (sgn b * coord y (pre b))) := hR3.symm
    _ = (sum8 fun a => sum8 fun b => struct k a b * coord (T x) a * coord (T y) b) := hR.symm


def mul (x y : Oct) : Oct where
  r := mulCoord x y 0
  e1 := mulCoord x y 1
  e2 := mulCoord x y 2
  e3 := mulCoord x y 3
  e4 := mulCoord x y 4
  e5 := mulCoord x y 5
  e6 := mulCoord x y 6
  e7 := mulCoord x y 7

def e (i : Nat) : Oct :=
  match i with
  | 0 => { r := 1, e1 := 0, e2 := 0, e3 := 0, e4 := 0, e5 := 0, e6 := 0, e7 := 0 }
  | 1 => { r := 0, e1 := 1, e2 := 0, e3 := 0, e4 := 0, e5 := 0, e6 := 0, e7 := 0 }
  | 2 => { r := 0, e1 := 0, e2 := 1, e3 := 0, e4 := 0, e5 := 0, e6 := 0, e7 := 0 }
  | 3 => { r := 0, e1 := 0, e2 := 0, e3 := 1, e4 := 0, e5 := 0, e6 := 0, e7 := 0 }
  | 4 => { r := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 1, e5 := 0, e6 := 0, e7 := 0 }
  | 5 => { r := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, e5 := 1, e6 := 0, e7 := 0 }
  | 6 => { r := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, e5 := 0, e6 := 1, e7 := 0 }
  | 7 => { r := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, e5 := 0, e6 := 0, e7 := 1 }
  | _ => { r := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, e5 := 0, e6 := 0, e7 := 0 }

def negReal : Oct := { r := -1, e1 := 0, e2 := 0, e3 := 0, e4 := 0, e5 := 0, e6 := 0, e7 := 0 }

def octFrom (i j : Nat) : Oct where
  r := struct 0 i j
  e1 := struct 1 i j
  e2 := struct 2 i j
  e3 := struct 3 i j
  e4 := struct 4 i j
  e5 := struct 5 i j
  e6 := struct 6 i j
  e7 := struct 7 i j

def mulMatches (n : Nat) : Bool :=
  decide (mul (e (n / 8)) (e (n % 8)) = octFrom (n / 8) (n % 8))

def allMul : Nat → Bool
  | 0 => true
  | n + 1 => mulMatches n && allMul n

theorem allMul64 : allMul 64 = true := by decide

theorem allMul_spec (n m : Nat) (h : allMul n = true) (hm : m < n) :
    mulMatches m = true := by
  induction n generalizing m with
  | zero => omega
  | succ n ih =>
    simp [allMul] at h
    cases hbit : mulMatches n with
    | false => simp [hbit] at h
    | true =>
      cases hall : allMul n with
      | false => simp [hbit, hall] at h
      | true =>
        by_cases hmn : m = n
        · subst hmn
          exact hbit
        · exact ih m hall (by omega)

theorem fano_pair (i j : Nat) (hi : i < 8) (hj : j < 8) :
    mul (e i) (e j) = octFrom i j := by
  have hlt : i * 8 + j < 64 := by omega
  have hdiv : (i * 8 + j) / 8 = i ∧ (i * 8 + j) % 8 = j := by omega
  have hb := allMul_spec 64 (i * 8 + j) allMul64 hlt
  unfold mulMatches at hb
  have heq := of_decide_eq_true hb
  rw [hdiv.1, hdiv.2] at heq
  exact heq

theorem fano_multiplication_table :
    mul (e 1) (e 2) = e 3 ∧ mul (e 2) (e 3) = e 1 ∧ mul (e 3) (e 1) = e 2 ∧
    mul (e 1) (e 4) = e 5 ∧ mul (e 1) (e 7) = e 6 ∧ mul (e 2) (e 4) = e 6 ∧
    mul (e 2) (e 5) = e 7 ∧ mul (e 3) (e 4) = e 7 ∧ mul (e 3) (e 6) = e 5 ∧
    mul (e 1) (e 1) = negReal ∧ mul (e 0) (e 1) = e 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := fano_pair 1 2 (by decide) (by decide); simpa [octFrom, struct, memCyc, e] using h
  · have h := fano_pair 2 3 (by decide) (by decide); simpa [octFrom, struct, memCyc, e] using h
  · have h := fano_pair 3 1 (by decide) (by decide); simpa [octFrom, struct, memCyc, e] using h
  · have h := fano_pair 1 4 (by decide) (by decide); simpa [octFrom, struct, memCyc, e] using h
  · have h := fano_pair 1 7 (by decide) (by decide); simpa [octFrom, struct, memCyc, e] using h
  · have h := fano_pair 2 4 (by decide) (by decide); simpa [octFrom, struct, memCyc, e] using h
  · have h := fano_pair 2 5 (by decide) (by decide); simpa [octFrom, struct, memCyc, e] using h
  · have h := fano_pair 3 4 (by decide) (by decide); simpa [octFrom, struct, memCyc, e] using h
  · have h := fano_pair 3 6 (by decide) (by decide); simpa [octFrom, struct, memCyc, e] using h
  · have h := fano_pair 1 1 (by decide) (by decide); simpa [octFrom, struct, memCyc, e, negReal] using h
  · have h := fano_pair 0 1 (by decide) (by decide); simpa [octFrom, struct, memCyc, e] using h

theorem octonion_nonassociative :
    mul (mul (e 1) (e 2)) (e 4) ≠ mul (e 1) (mul (e 2) (e 4)) := by
  decide

def dot (x y : Oct) : Int :=
  x.r * y.r + x.e1 * y.e1 + x.e2 * y.e2 + x.e3 * y.e3 +
    x.e4 * y.e4 + x.e5 * y.e5 + x.e6 * y.e6 + x.e7 * y.e7

def imDot (x y : Oct) : Int :=
  x.e1 * y.e1 + x.e2 * y.e2 + x.e3 * y.e3 + x.e4 * y.e4 +
    x.e5 * y.e5 + x.e6 * y.e6 + x.e7 * y.e7

def normSq (x : Oct) : Int := dot x x

def pureIm (x : Oct) : Oct where
  r := 0
  e1 := x.e1
  e2 := x.e2
  e3 := x.e3
  e4 := x.e4
  e5 := x.e5
  e6 := x.e6
  e7 := x.e7

def phi (u v w : Oct) : Int := imDot (mul (pureIm u) (pureIm v)) (pureIm w)

theorem dot_split (x y : Oct) : dot x y = x.r * y.r + imDot x y := by
  unfold dot imDot
  grind

theorem norm_split (x : Oct) : normSq x = x.r * x.r + imDot x x := by
  unfold normSq
  exact dot_split x x

theorem unit_imag_norm_determined_by_re (x : Oct) (h : normSq x = 1) :
    imDot x x = 1 - x.r * x.r := by
  have hs : x.r * x.r + imDot x x = 1 := by simpa [norm_split x] using h
  omega

def axis (k : Nat) (a : Int) : Oct :=
  match k with
  | 0 => { r := a, e1 := 0, e2 := 0, e3 := 0, e4 := 0, e5 := 0, e6 := 0, e7 := 0 }
  | 1 => { r := 0, e1 := a, e2 := 0, e3 := 0, e4 := 0, e5 := 0, e6 := 0, e7 := 0 }
  | 2 => { r := 0, e1 := 0, e2 := a, e3 := 0, e4 := 0, e5 := 0, e6 := 0, e7 := 0 }
  | 3 => { r := 0, e1 := 0, e2 := 0, e3 := a, e4 := 0, e5 := 0, e6 := 0, e7 := 0 }
  | 4 => { r := 0, e1 := 0, e2 := 0, e3 := 0, e4 := a, e5 := 0, e6 := 0, e7 := 0 }
  | 5 => { r := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, e5 := a, e6 := 0, e7 := 0 }
  | 6 => { r := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, e5 := 0, e6 := a, e7 := 0 }
  | 7 => { r := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, e5 := 0, e6 := 0, e7 := a }
  | _ => { r := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, e5 := 0, e6 := 0, e7 := 0 }

theorem phi_frame (a b c : Int) :
    phi (axis 1 a) (axis 2 b) (axis 3 c) = a * b * c := by
  unfold phi imDot mul mulCoord sum8 pureIm axis coord struct memCyc
  grind

theorem phi_zero_frame (a b c : Int) :
    phi (axis 1 a) (axis 2 b) (axis 4 c) = 0 := by
  unfold phi imDot mul mulCoord sum8 pureIm axis coord struct memCyc
  grind

theorem phi_orient (a b c : Int) :
    phi (axis 1 a) (axis 2 b) (axis 3 (-c)) = -(a * b * c) := by
  unfold phi imDot mul mulCoord sum8 pureIm axis coord struct memCyc
  grind

theorem dots_invisible (a b c : Int) :
    dot (axis 1 a) (axis 2 b) = 0 ∧ dot (axis 1 a) (axis 3 c) = 0 ∧
    dot (axis 2 b) (axis 3 c) = 0 ∧ dot (axis 1 a) (axis 4 c) = 0 ∧
    dot (axis 2 b) (axis 4 c) = 0 ∧ dot (axis 3 c) (axis 4 c) = 0 ∧
    dot (axis 1 a) (axis 3 (-c)) = 0 ∧ dot (axis 2 b) (axis 3 (-c)) = 0 := by
  unfold dot axis
  grind

theorem two_c (c : Int) (h : c = -c) : c = 0 := by
  have h2 : (2 : Int) * c = 0 := by grind
  rcases Int.mul_eq_zero.mp h2 with htwo | hc
  · omega
  · exact hc

theorem neg_ne_self (t : Int) (ht : t ≠ 0) : -t ≠ t := by
  intro h
  exact ht (two_c t h.symm)

theorem prod3_ne_zero (a b c : Int) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    a * b * c ≠ 0 := by
  intro h
  rcases Int.mul_eq_zero.mp h with hab | hc'
  · rcases Int.mul_eq_zero.mp hab with ha' | hb'
    · exact ha ha'
    · exact hb hb'
  · exact hc hc'

theorem triple_orientation_repair (a b c : Int) :
    dot (axis 1 a) (axis 2 b) = 0 ∧
    dot (axis 1 a) (axis 3 c) = 0 ∧
    dot (axis 2 b) (axis 3 c) = 0 ∧
    phi (axis 1 a) (axis 2 b) (axis 3 c) = a * b * c ∧
    phi (axis 1 a) (axis 2 b) (axis 4 c) = 0 ∧
    phi (axis 1 a) (axis 2 b) (axis 3 (-c)) = -(a * b * c) ∧
    dot (axis 1 a) (axis 3 (-c)) = 0 ∧
    dot (axis 2 b) (axis 3 (-c)) = 0 ∧
    (a ≠ 0 → b ≠ 0 → c ≠ 0 →
      phi (axis 1 a) (axis 2 b) (axis 3 c) ≠ phi (axis 1 a) (axis 2 b) (axis 4 c) ∧
      phi (axis 1 a) (axis 2 b) (axis 3 c) ≠ phi (axis 1 a) (axis 2 b) (axis 3 (-c))) := by
  have hd := dots_invisible a b c
  refine ⟨hd.1, hd.2.1, hd.2.2.1, phi_frame a b c, phi_zero_frame a b c, phi_orient a b c,
    hd.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2, ?_⟩
  intro ha hb hc
  have hp := prod3_ne_zero a b c ha hb hc
  refine ⟨?_, ?_⟩
  · rw [phi_frame a b c, phi_zero_frame a b c]
    exact hp
  · rw [phi_frame a b c, phi_orient a b c]
    exact (neg_ne_self (a * b * c) hp).symm

theorem coord_mul (x y : Oct) (k : Nat) (hk : k < 8) : coord (mul x y) k = mulCoord x y k := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
  | n + 8 => omega

theorem coord_ext (a b : Oct) (h : ∀ i, i < 8 → coord a i = coord b i) : a = b := by
  have hr : a.r = b.r := h 0 (by decide)
  have h1 : a.e1 = b.e1 := h 1 (by decide)
  have h2 : a.e2 = b.e2 := h 2 (by decide)
  have h3 : a.e3 = b.e3 := h 3 (by decide)
  have h4 : a.e4 = b.e4 := h 4 (by decide)
  have h5 : a.e5 = b.e5 := h 5 (by decide)
  have h6 : a.e6 = b.e6 := h 6 (by decide)
  have h7 : a.e7 = b.e7 := h 7 (by decide)
  cases a
  cases b
  subst hr
  subst h1
  subst h2
  subst h3
  subst h4
  subst h5
  subst h6
  subst h7
  rfl

theorem mul_hom
    (T : Oct → Oct) (pre : Nat → Nat) (sgn : Nat → Int)
    (hcoord : ∀ z i, i < 8 → coord (T z) i = sgn i * coord z (pre i))
    (hpre_lt : ∀ i, i < 8 → pre i < 8)
    (hpres : ∀ x y k, k < 8 → sgn k * mulCoord x y (pre k) = mulCoord (T x) (T y) k)
    (x y : Oct) : T (mul x y) = mul (T x) (T y) := by
  apply coord_ext
  intro k hk
  rw [hcoord (mul x y) k hk]
  rw [coord_mul x y (pre k) (hpre_lt k hk)]
  rw [coord_mul (T x) (T y) k hk]
  exact hpres x y k hk

theorem phi_hom (T : Oct → Oct)
    (hpure : ∀ u, pureIm (T u) = T (pureIm u))
    (hmul : ∀ x y, T (mul x y) = mul (T x) (T y))
    (him : ∀ x y, imDot (T x) (T y) = imDot x y)
    (u v w : Oct) : phi (T u) (T v) (T w) = phi u v w := by
  unfold phi
  rw [hpure u, hpure v, hpure w]
  rw [← hmul (pureIm u) (pureIm v)]
  rw [him]

def bitOf (pre inv : Nat → Nat) (sgn : Nat → Int) (k i j : Nat) : Bool :=
  decide (sgn k * struct (pre k) i j =
    struct k (inv i) (inv j) * sgn (inv i) * sgn (inv j))

def allAtOf (pre inv : Nat → Nat) (sgn : Nat → Int) : Nat → Nat → Bool
  | _, 0 => true
  | k, n + 1 => bitOf pre inv sgn k (n / 8) (n % 8) && allAtOf pre inv sgn k n

theorem allAtOf_spec
    (pre inv : Nat → Nat) (sgn : Nat → Int)
    (k n m : Nat) (h : allAtOf pre inv sgn k n = true) (hm : m < n) :
    bitOf pre inv sgn k (m / 8) (m % 8) = true := by
  induction n generalizing m with
  | zero => omega
  | succ n ih =>
    simp [allAtOf] at h
    cases hbit : bitOf pre inv sgn k (n / 8) (n % 8) with
    | false => simp [hbit] at h
    | true =>
      cases hall : allAtOf pre inv sgn k n with
      | false => simp [hbit, hall] at h
      | true =>
        by_cases hmn : m = n
        · subst hmn
          exact hbit
        · exact ih m hall (by omega)

theorem coeff_of_checks
    (pre inv : Nat → Nat) (sgn : Nat → Int)
    (h0 : allAtOf pre inv sgn 0 64 = true)
    (h1 : allAtOf pre inv sgn 1 64 = true)
    (h2 : allAtOf pre inv sgn 2 64 = true)
    (h3 : allAtOf pre inv sgn 3 64 = true)
    (h4 : allAtOf pre inv sgn 4 64 = true)
    (h5 : allAtOf pre inv sgn 5 64 = true)
    (h6 : allAtOf pre inv sgn 6 64 = true)
    (h7 : allAtOf pre inv sgn 7 64 = true)
    (k i j : Nat) (hk : k < 8) (hi : i < 8) (hj : j < 8) :
    sgn k * struct (pre k) i j =
      struct k (inv i) (inv j) * sgn (inv i) * sgn (inv j) := by
  have hall : allAtOf pre inv sgn k 64 = true := by
    match k with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
    | 3 => exact h3
    | 4 => exact h4
    | 5 => exact h5
    | 6 => exact h6
    | 7 => exact h7
    | n + 8 => omega
  have hlt : i * 8 + j < 64 := by omega
  have hdiv : (i * 8 + j) / 8 = i ∧ (i * 8 + j) % 8 = j := by omega
  have hb := allAtOf_spec pre inv sgn k 64 (i * 8 + j) hall hlt
  have hbit : bitOf pre inv sgn k i j = true := by simpa [hdiv] using hb
  simpa [bitOf] using of_decide_eq_true hbit

theorem sq_nonneg (a : Int) : 0 ≤ a * a := by
  cases a with
  | ofNat n =>
    simpa [Int.natCast_mul] using Int.natCast_nonneg (n * n)
  | negSucc n =>
    simpa [Int.negSucc_eq, Int.neg_mul_neg, Int.natCast_mul] using
      Int.natCast_nonneg ((n + 1) * (n + 1))

theorem sq_le_one_nat (n : Nat) (h : n * n ≤ 1) : n = 0 ∨ n = 1 := by
  match n with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr rfl
  | k + 2 =>
    have h2 : 2 ≤ k + 2 := by omega
    have hmul : 2 * (k + 2) ≤ (k + 2) * (k + 2) := Nat.mul_le_mul_right (k + 2) h2
    have h4 : 4 ≤ 2 * (k + 2) := by omega
    have hbig : 4 ≤ (k + 2) * (k + 2) := Nat.le_trans h4 hmul
    omega

theorem int_sq_trichotomy (a : Int) (h : a * a ≤ 1) : a = -1 ∨ a = 0 ∨ a = 1 := by
  cases a with
  | ofNat n =>
    have hcast : ((n * n : Nat) : Int) ≤ 1 := by simpa [Int.natCast_mul] using h
    have hn : n * n ≤ 1 := Int.ofNat_le.mp hcast
    rcases sq_le_one_nat n hn with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  | negSucc n =>
    have hcast : (((n + 1) * (n + 1) : Nat) : Int) ≤ 1 := by
      simpa [Int.negSucc_eq, Int.neg_mul_neg, Int.natCast_mul] using h
    have hn : (n + 1) * (n + 1) ≤ 1 := Int.ofNat_le.mp hcast
    rcases sq_le_one_nat (n + 1) hn with h0 | h1
    · omega
    · have : n = 0 := by omega
      subst this
      exact Or.inl rfl

theorem sq_shape (a : Int) (h : a = -1 ∨ a = 0 ∨ a = 1) :
    (a * a = 0 ∧ a = 0) ∨ (a * a = 1 ∧ (a = -1 ∨ a = 1)) := by
  rcases h with rfl | rfl | rfl
  · exact Or.inr ⟨by decide, Or.inl rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨by decide, Or.inr rfl⟩

theorem coord_zero_of_sq_zero (a : Int) (h : a = -1 ∨ a = 0 ∨ a = 1) (hs : a * a = 0) : a = 0 := by
  rcases sq_shape a h with ⟨_, hz⟩ | ⟨hs1, _⟩
  · exact hz
  · omega

theorem pm_of_sq_one (a : Int) (h : a * a = 1) : a = -1 ∨ a = 1 := by
  have hle : a * a ≤ 1 := by omega
  rcases int_sq_trichotomy a hle with hm | h0 | hp
  · exact Or.inl hm
  · subst h0
    exact absurd h (by decide : (0 : Int) * 0 ≠ 1)
  · exact Or.inr hp

theorem unit_square_sum (x : Oct) (h : normSq x = 1) :
    x.r * x.r + x.e1 * x.e1 + x.e2 * x.e2 + x.e3 * x.e3 +
      x.e4 * x.e4 + x.e5 * x.e5 + x.e6 * x.e6 + x.e7 * x.e7 = 1 := by
  simpa [normSq, dot] using h

theorem coord_sq_le (x : Oct) (h : normSq x = 1) :
    x.r * x.r ≤ 1 ∧ x.e1 * x.e1 ≤ 1 ∧ x.e2 * x.e2 ≤ 1 ∧ x.e3 * x.e3 ≤ 1 ∧
    x.e4 * x.e4 ≤ 1 ∧ x.e5 * x.e5 ≤ 1 ∧ x.e6 * x.e6 ≤ 1 ∧ x.e7 * x.e7 ≤ 1 := by
  have hs := unit_square_sum x h
  have h0 := sq_nonneg x.r
  have h1 := sq_nonneg x.e1
  have h2 := sq_nonneg x.e2
  have h3 := sq_nonneg x.e3
  have h4 := sq_nonneg x.e4
  have h5 := sq_nonneg x.e5
  have h6 := sq_nonneg x.e6
  have h7 := sq_nonneg x.e7
  omega

theorem coord_trichotomy (x : Oct) (h : normSq x = 1) :
    (x.r = -1 ∨ x.r = 0 ∨ x.r = 1) ∧
    (x.e1 = -1 ∨ x.e1 = 0 ∨ x.e1 = 1) ∧
    (x.e2 = -1 ∨ x.e2 = 0 ∨ x.e2 = 1) ∧
    (x.e3 = -1 ∨ x.e3 = 0 ∨ x.e3 = 1) ∧
    (x.e4 = -1 ∨ x.e4 = 0 ∨ x.e4 = 1) ∧
    (x.e5 = -1 ∨ x.e5 = 0 ∨ x.e5 = 1) ∧
    (x.e6 = -1 ∨ x.e6 = 0 ∨ x.e6 = 1) ∧
    (x.e7 = -1 ∨ x.e7 = 0 ∨ x.e7 = 1) := by
  have hb := coord_sq_le x h
  exact ⟨int_sq_trichotomy x.r hb.1, int_sq_trichotomy x.e1 hb.2.1,
    int_sq_trichotomy x.e2 hb.2.2.1, int_sq_trichotomy x.e3 hb.2.2.2.1,
    int_sq_trichotomy x.e4 hb.2.2.2.2.1, int_sq_trichotomy x.e5 hb.2.2.2.2.2.1,
    int_sq_trichotomy x.e6 hb.2.2.2.2.2.2.1, int_sq_trichotomy x.e7 hb.2.2.2.2.2.2.2⟩

theorem axis_norm_sq (k : Nat) (a : Int) (hk : k < 8) : normSq (axis k a) = a * a := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
    unfold normSq dot axis
    grind
  | n + 8 => omega

theorem sum_zero_2 (a : Int) (b : Int)
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (hs : a + b = 0) :
    a = 0 ∧ b = 0 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> omega

theorem sum_zero_3 (a : Int) (b : Int) (c : Int)
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1)
    (hs : a + b + c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> omega

theorem sum_zero_4 (a : Int) (b : Int) (c : Int) (d : Int)
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1) (hd : d = 0 ∨ d = 1)
    (hs : a + b + c + d = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> omega

theorem sum_zero_5 (a : Int) (b : Int) (c : Int) (d : Int) (e : Int)
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1) (hd : d = 0 ∨ d = 1) (he : e = 0 ∨ e = 1)
    (hs : a + b + c + d + e = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> rcases he with rfl | rfl <;> omega

theorem sum_zero_6 (a : Int) (b : Int) (c : Int) (d : Int) (e : Int) (f : Int)
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1) (hd : d = 0 ∨ d = 1) (he : e = 0 ∨ e = 1) (hf : f = 0 ∨ f = 1)
    (hs : a + b + c + d + e + f = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> rcases he with rfl | rfl <;> rcases hf with rfl | rfl <;> omega

theorem sum_zero_7 (a : Int) (b : Int) (c : Int) (d : Int) (e : Int) (f : Int) (g : Int)
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1) (hd : d = 0 ∨ d = 1) (he : e = 0 ∨ e = 1) (hf : f = 0 ∨ f = 1) (hg : g = 0 ∨ g = 1)
    (hs : a + b + c + d + e + f + g = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 ∧ g = 0 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> rcases he with rfl | rfl <;> rcases hf with rfl | rfl <;> rcases hg with rfl | rfl <;> omega


theorem one_hot8
    (a b c d e f g h : Int)
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1)
    (hd : d = 0 ∨ d = 1) (he : e = 0 ∨ e = 1) (hf : f = 0 ∨ f = 1)
    (hg : g = 0 ∨ g = 1) (hh : h = 0 ∨ h = 1)
    (hs : a + b + c + d + e + f + g + h = 1) :
    (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 ∧ g = 0 ∧ h = 0) ∨
    (a = 0 ∧ b = 1 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 ∧ g = 0 ∧ h = 0) ∨
    (a = 0 ∧ b = 0 ∧ c = 1 ∧ d = 0 ∧ e = 0 ∧ f = 0 ∧ g = 0 ∧ h = 0) ∨
    (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 1 ∧ e = 0 ∧ f = 0 ∧ g = 0 ∧ h = 0) ∨
    (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 1 ∧ f = 0 ∧ g = 0 ∧ h = 0) ∨
    (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 1 ∧ g = 0 ∧ h = 0) ∨
    (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 ∧ g = 1 ∧ h = 0) ∨
    (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 ∧ g = 0 ∧ h = 1) := by
  rcases ha with ha0 | ha1
  · rcases hb with hb0 | hb1
    · rcases hc with hc0 | hc1
      · rcases hd with hd0 | hd1
        · rcases he with he0 | he1
          · rcases hf with hf0 | hf1
            · rcases hg with hg0 | hg1
              · rcases hh with hh0 | hh1
                · omega
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ha0, hb0, hc0, hd0, he0, hf0, hg0, hh1⟩))))))
              · have hh0 : h = 0 := by omega
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha0, hb0, hc0, hd0, he0, hf0, hg1, hh0⟩))))))
            · have htail : g + h = 0 := by omega
              have hz := sum_zero_2 g h hg hh htail
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha0, hb0, hc0, hd0, he0, hf1, hz.1, hz.2⟩)))))
          · have htail : f + g + h = 0 := by omega
            have hz := sum_zero_3 f g h hf hg hh htail
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha0, hb0, hc0, hd0, he1, hz.1, hz.2.1, hz.2.2⟩))))
        · have htail : e + f + g + h = 0 := by omega
          have hz := sum_zero_4 e f g h he hf hg hh htail
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ha0, hb0, hc0, hd1, hz.1, hz.2.1, hz.2.2.1, hz.2.2.2⟩)))
      · have htail : d + e + f + g + h = 0 := by omega
        have hz := sum_zero_5 d e f g h hd he hf hg hh htail
        exact Or.inr (Or.inr (Or.inl ⟨ha0, hb0, hc1, hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2⟩))
    · have htail : c + d + e + f + g + h = 0 := by omega
      have hz := sum_zero_6 c d e f g h hc hd he hf hg hh htail
      exact Or.inr (Or.inl ⟨ha0, hb1, hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2.1, hz.2.2.2.2.2⟩)
  · have htail : b + c + d + e + f + g + h = 0 := by omega
    have hz := sum_zero_7 b c d e f g h hb hc hd he hf hg hh htail
    exact Or.inl ⟨ha1, hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2.1, hz.2.2.2.2.2.1, hz.2.2.2.2.2.2⟩

theorem eq_axis0 (x : Oct) (z1 : x.e1 = 0) (z2 : x.e2 = 0) (z3 : x.e3 = 0) (z4 : x.e4 = 0) (z5 : x.e5 = 0) (z6 : x.e6 = 0) (z7 : x.e7 = 0) : x = axis 0 x.r := by
  apply coord_ext
  intro i hi
  match i with
  | 0 => simp [coord, axis]
  | 1 => simp [coord, axis, z1]
  | 2 => simp [coord, axis, z2]
  | 3 => simp [coord, axis, z3]
  | 4 => simp [coord, axis, z4]
  | 5 => simp [coord, axis, z5]
  | 6 => simp [coord, axis, z6]
  | 7 => simp [coord, axis, z7]
  | n + 8 => omega

theorem eq_axis1 (x : Oct) (hr : x.r = 0) (z2 : x.e2 = 0) (z3 : x.e3 = 0) (z4 : x.e4 = 0) (z5 : x.e5 = 0) (z6 : x.e6 = 0) (z7 : x.e7 = 0) : x = axis 1 x.e1 := by
  apply coord_ext
  intro i hi
  match i with
  | 0 => simp [coord, axis, hr]
  | 1 => simp [coord, axis]
  | 2 => simp [coord, axis, z2]
  | 3 => simp [coord, axis, z3]
  | 4 => simp [coord, axis, z4]
  | 5 => simp [coord, axis, z5]
  | 6 => simp [coord, axis, z6]
  | 7 => simp [coord, axis, z7]
  | n + 8 => omega

theorem eq_axis2 (x : Oct) (hr : x.r = 0) (z1 : x.e1 = 0) (z3 : x.e3 = 0) (z4 : x.e4 = 0) (z5 : x.e5 = 0) (z6 : x.e6 = 0) (z7 : x.e7 = 0) : x = axis 2 x.e2 := by
  apply coord_ext
  intro i hi
  match i with
  | 0 => simp [coord, axis, hr]
  | 1 => simp [coord, axis, z1]
  | 2 => simp [coord, axis]
  | 3 => simp [coord, axis, z3]
  | 4 => simp [coord, axis, z4]
  | 5 => simp [coord, axis, z5]
  | 6 => simp [coord, axis, z6]
  | 7 => simp [coord, axis, z7]
  | n + 8 => omega

theorem eq_axis3 (x : Oct) (hr : x.r = 0) (z1 : x.e1 = 0) (z2 : x.e2 = 0) (z4 : x.e4 = 0) (z5 : x.e5 = 0) (z6 : x.e6 = 0) (z7 : x.e7 = 0) : x = axis 3 x.e3 := by
  apply coord_ext
  intro i hi
  match i with
  | 0 => simp [coord, axis, hr]
  | 1 => simp [coord, axis, z1]
  | 2 => simp [coord, axis, z2]
  | 3 => simp [coord, axis]
  | 4 => simp [coord, axis, z4]
  | 5 => simp [coord, axis, z5]
  | 6 => simp [coord, axis, z6]
  | 7 => simp [coord, axis, z7]
  | n + 8 => omega

theorem eq_axis4 (x : Oct) (hr : x.r = 0) (z1 : x.e1 = 0) (z2 : x.e2 = 0) (z3 : x.e3 = 0) (z5 : x.e5 = 0) (z6 : x.e6 = 0) (z7 : x.e7 = 0) : x = axis 4 x.e4 := by
  apply coord_ext
  intro i hi
  match i with
  | 0 => simp [coord, axis, hr]
  | 1 => simp [coord, axis, z1]
  | 2 => simp [coord, axis, z2]
  | 3 => simp [coord, axis, z3]
  | 4 => simp [coord, axis]
  | 5 => simp [coord, axis, z5]
  | 6 => simp [coord, axis, z6]
  | 7 => simp [coord, axis, z7]
  | n + 8 => omega

theorem eq_axis5 (x : Oct) (hr : x.r = 0) (z1 : x.e1 = 0) (z2 : x.e2 = 0) (z3 : x.e3 = 0) (z4 : x.e4 = 0) (z6 : x.e6 = 0) (z7 : x.e7 = 0) : x = axis 5 x.e5 := by
  apply coord_ext
  intro i hi
  match i with
  | 0 => simp [coord, axis, hr]
  | 1 => simp [coord, axis, z1]
  | 2 => simp [coord, axis, z2]
  | 3 => simp [coord, axis, z3]
  | 4 => simp [coord, axis, z4]
  | 5 => simp [coord, axis]
  | 6 => simp [coord, axis, z6]
  | 7 => simp [coord, axis, z7]
  | n + 8 => omega

theorem eq_axis6 (x : Oct) (hr : x.r = 0) (z1 : x.e1 = 0) (z2 : x.e2 = 0) (z3 : x.e3 = 0) (z4 : x.e4 = 0) (z5 : x.e5 = 0) (z7 : x.e7 = 0) : x = axis 6 x.e6 := by
  apply coord_ext
  intro i hi
  match i with
  | 0 => simp [coord, axis, hr]
  | 1 => simp [coord, axis, z1]
  | 2 => simp [coord, axis, z2]
  | 3 => simp [coord, axis, z3]
  | 4 => simp [coord, axis, z4]
  | 5 => simp [coord, axis, z5]
  | 6 => simp [coord, axis]
  | 7 => simp [coord, axis, z7]
  | n + 8 => omega

theorem eq_axis7 (x : Oct) (hr : x.r = 0) (z1 : x.e1 = 0) (z2 : x.e2 = 0) (z3 : x.e3 = 0) (z4 : x.e4 = 0) (z5 : x.e5 = 0) (z6 : x.e6 = 0) : x = axis 7 x.e7 := by
  apply coord_ext
  intro i hi
  match i with
  | 0 => simp [coord, axis, hr]
  | 1 => simp [coord, axis, z1]
  | 2 => simp [coord, axis, z2]
  | 3 => simp [coord, axis, z3]
  | 4 => simp [coord, axis, z4]
  | 5 => simp [coord, axis, z5]
  | 6 => simp [coord, axis, z6]
  | 7 => simp [coord, axis]
  | n + 8 => omega

theorem int_unit_is_axis (x : Oct) (h : normSq x = 1) :
    x = axis 0 x.r ∨ x = axis 1 x.e1 ∨ x = axis 2 x.e2 ∨
    x = axis 3 x.e3 ∨ x = axis 4 x.e4 ∨ x = axis 5 x.e5 ∨
    x = axis 6 x.e6 ∨ x = axis 7 x.e7 := by
  have tri := coord_trichotomy x h
  have hs := unit_square_sum x h
  have b0 : x.r * x.r = 0 ∨ x.r * x.r = 1 := by
    rcases sq_shape x.r tri.1 with ⟨s, _⟩ | ⟨s, _⟩
    · exact Or.inl s
    · exact Or.inr s
  have b1 : x.e1 * x.e1 = 0 ∨ x.e1 * x.e1 = 1 := by
    rcases sq_shape x.e1 tri.2.1 with ⟨s, _⟩ | ⟨s, _⟩
    · exact Or.inl s
    · exact Or.inr s
  have b2 : x.e2 * x.e2 = 0 ∨ x.e2 * x.e2 = 1 := by
    rcases sq_shape x.e2 tri.2.2.1 with ⟨s, _⟩ | ⟨s, _⟩
    · exact Or.inl s
    · exact Or.inr s
  have b3 : x.e3 * x.e3 = 0 ∨ x.e3 * x.e3 = 1 := by
    rcases sq_shape x.e3 tri.2.2.2.1 with ⟨s, _⟩ | ⟨s, _⟩
    · exact Or.inl s
    · exact Or.inr s
  have b4 : x.e4 * x.e4 = 0 ∨ x.e4 * x.e4 = 1 := by
    rcases sq_shape x.e4 tri.2.2.2.2.1 with ⟨s, _⟩ | ⟨s, _⟩
    · exact Or.inl s
    · exact Or.inr s
  have b5 : x.e5 * x.e5 = 0 ∨ x.e5 * x.e5 = 1 := by
    rcases sq_shape x.e5 tri.2.2.2.2.2.1 with ⟨s, _⟩ | ⟨s, _⟩
    · exact Or.inl s
    · exact Or.inr s
  have b6 : x.e6 * x.e6 = 0 ∨ x.e6 * x.e6 = 1 := by
    rcases sq_shape x.e6 tri.2.2.2.2.2.2.1 with ⟨s, _⟩ | ⟨s, _⟩
    · exact Or.inl s
    · exact Or.inr s
  have b7 : x.e7 * x.e7 = 0 ∨ x.e7 * x.e7 = 1 := by
    rcases sq_shape x.e7 tri.2.2.2.2.2.2.2 with ⟨s, _⟩ | ⟨s, _⟩
    · exact Or.inl s
    · exact Or.inr s
  have hot := one_hot8 (x.r * x.r) (x.e1 * x.e1) (x.e2 * x.e2) (x.e3 * x.e3)
    (x.e4 * x.e4) (x.e5 * x.e5) (x.e6 * x.e6) (x.e7 * x.e7)
    b0 b1 b2 b3 b4 b5 b6 b7 hs
  rcases hot with hz | hz | hz | hz | hz | hz | hz | hz
  · exact (Or.inl (eq_axis0 x (coord_zero_of_sq_zero x.e1 tri.2.1 hz.2.1) (coord_zero_of_sq_zero x.e2 tri.2.2.1 hz.2.2.1) (coord_zero_of_sq_zero x.e3 tri.2.2.2.1 hz.2.2.2.1) (coord_zero_of_sq_zero x.e4 tri.2.2.2.2.1 hz.2.2.2.2.1) (coord_zero_of_sq_zero x.e5 tri.2.2.2.2.2.1 hz.2.2.2.2.2.1) (coord_zero_of_sq_zero x.e6 tri.2.2.2.2.2.2.1 hz.2.2.2.2.2.2.1) (coord_zero_of_sq_zero x.e7 tri.2.2.2.2.2.2.2 hz.2.2.2.2.2.2.2)))
  · exact (Or.inr (Or.inl (eq_axis1 x (coord_zero_of_sq_zero x.r tri.1 hz.1) (coord_zero_of_sq_zero x.e2 tri.2.2.1 hz.2.2.1) (coord_zero_of_sq_zero x.e3 tri.2.2.2.1 hz.2.2.2.1) (coord_zero_of_sq_zero x.e4 tri.2.2.2.2.1 hz.2.2.2.2.1) (coord_zero_of_sq_zero x.e5 tri.2.2.2.2.2.1 hz.2.2.2.2.2.1) (coord_zero_of_sq_zero x.e6 tri.2.2.2.2.2.2.1 hz.2.2.2.2.2.2.1) (coord_zero_of_sq_zero x.e7 tri.2.2.2.2.2.2.2 hz.2.2.2.2.2.2.2))))
  · exact (Or.inr (Or.inr (Or.inl (eq_axis2 x (coord_zero_of_sq_zero x.r tri.1 hz.1) (coord_zero_of_sq_zero x.e1 tri.2.1 hz.2.1) (coord_zero_of_sq_zero x.e3 tri.2.2.2.1 hz.2.2.2.1) (coord_zero_of_sq_zero x.e4 tri.2.2.2.2.1 hz.2.2.2.2.1) (coord_zero_of_sq_zero x.e5 tri.2.2.2.2.2.1 hz.2.2.2.2.2.1) (coord_zero_of_sq_zero x.e6 tri.2.2.2.2.2.2.1 hz.2.2.2.2.2.2.1) (coord_zero_of_sq_zero x.e7 tri.2.2.2.2.2.2.2 hz.2.2.2.2.2.2.2)))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inl (eq_axis3 x (coord_zero_of_sq_zero x.r tri.1 hz.1) (coord_zero_of_sq_zero x.e1 tri.2.1 hz.2.1) (coord_zero_of_sq_zero x.e2 tri.2.2.1 hz.2.2.1) (coord_zero_of_sq_zero x.e4 tri.2.2.2.2.1 hz.2.2.2.2.1) (coord_zero_of_sq_zero x.e5 tri.2.2.2.2.2.1 hz.2.2.2.2.2.1) (coord_zero_of_sq_zero x.e6 tri.2.2.2.2.2.2.1 hz.2.2.2.2.2.2.1) (coord_zero_of_sq_zero x.e7 tri.2.2.2.2.2.2.2 hz.2.2.2.2.2.2.2))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (eq_axis4 x (coord_zero_of_sq_zero x.r tri.1 hz.1) (coord_zero_of_sq_zero x.e1 tri.2.1 hz.2.1) (coord_zero_of_sq_zero x.e2 tri.2.2.1 hz.2.2.1) (coord_zero_of_sq_zero x.e3 tri.2.2.2.1 hz.2.2.2.1) (coord_zero_of_sq_zero x.e5 tri.2.2.2.2.2.1 hz.2.2.2.2.2.1) (coord_zero_of_sq_zero x.e6 tri.2.2.2.2.2.2.1 hz.2.2.2.2.2.2.1) (coord_zero_of_sq_zero x.e7 tri.2.2.2.2.2.2.2 hz.2.2.2.2.2.2.2)))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (eq_axis5 x (coord_zero_of_sq_zero x.r tri.1 hz.1) (coord_zero_of_sq_zero x.e1 tri.2.1 hz.2.1) (coord_zero_of_sq_zero x.e2 tri.2.2.1 hz.2.2.1) (coord_zero_of_sq_zero x.e3 tri.2.2.2.1 hz.2.2.2.1) (coord_zero_of_sq_zero x.e4 tri.2.2.2.2.1 hz.2.2.2.2.1) (coord_zero_of_sq_zero x.e6 tri.2.2.2.2.2.2.1 hz.2.2.2.2.2.2.1) (coord_zero_of_sq_zero x.e7 tri.2.2.2.2.2.2.2 hz.2.2.2.2.2.2.2))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (eq_axis6 x (coord_zero_of_sq_zero x.r tri.1 hz.1) (coord_zero_of_sq_zero x.e1 tri.2.1 hz.2.1) (coord_zero_of_sq_zero x.e2 tri.2.2.1 hz.2.2.1) (coord_zero_of_sq_zero x.e3 tri.2.2.2.1 hz.2.2.2.1) (coord_zero_of_sq_zero x.e4 tri.2.2.2.2.1 hz.2.2.2.2.1) (coord_zero_of_sq_zero x.e5 tri.2.2.2.2.2.1 hz.2.2.2.2.2.1) (coord_zero_of_sq_zero x.e7 tri.2.2.2.2.2.2.2 hz.2.2.2.2.2.2.2)))))))))
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (eq_axis7 x (coord_zero_of_sq_zero x.r tri.1 hz.1) (coord_zero_of_sq_zero x.e1 tri.2.1 hz.2.1) (coord_zero_of_sq_zero x.e2 tri.2.2.1 hz.2.2.1) (coord_zero_of_sq_zero x.e3 tri.2.2.2.1 hz.2.2.2.1) (coord_zero_of_sq_zero x.e4 tri.2.2.2.2.1 hz.2.2.2.2.1) (coord_zero_of_sq_zero x.e5 tri.2.2.2.2.2.1 hz.2.2.2.2.2.1) (coord_zero_of_sq_zero x.e6 tri.2.2.2.2.2.2.1 hz.2.2.2.2.2.2.1)))))))))

theorem so3At0 : allAtOf so3Pre so3Inv so3Sgn 0 64 = true := by decide
theorem so3At1 : allAtOf so3Pre so3Inv so3Sgn 1 64 = true := by decide
theorem so3At2 : allAtOf so3Pre so3Inv so3Sgn 2 64 = true := by decide
theorem so3At3 : allAtOf so3Pre so3Inv so3Sgn 3 64 = true := by decide
theorem so3At4 : allAtOf so3Pre so3Inv so3Sgn 4 64 = true := by decide
theorem so3At5 : allAtOf so3Pre so3Inv so3Sgn 5 64 = true := by decide
theorem so3At6 : allAtOf so3Pre so3Inv so3Sgn 6 64 = true := by decide
theorem so3At7 : allAtOf so3Pre so3Inv so3Sgn 7 64 = true := by decide

theorem so3_preserves_coord (x y : Oct) (k : Nat) (hk : k < 8) :
    so3Sgn k * mulCoord x y (so3Pre k) = mulCoord (so3 x) (so3 y) k :=
  preserves_coord so3Pre so3Inv so3Sgn so3 so3_coord so3_inv_pre so3_reindex
    (coeff_of_checks so3Pre so3Inv so3Sgn so3At0 so3At1 so3At2 so3At3 so3At4 so3At5 so3At6 so3At7)
    x y k hk

theorem so3_mul (x y : Oct) : so3 (mul x y) = mul (so3 x) (so3 y) :=
  mul_hom so3 so3Pre so3Sgn so3_coord so3_pre_lt so3_preserves_coord x y

theorem so3_dot (x y : Oct) : dot (so3 x) (so3 y) = dot x y := by
  unfold so3 dot
  grind

theorem so3_im (x y : Oct) : imDot (so3 x) (so3 y) = imDot x y := by
  unfold so3 imDot
  grind

theorem so3_pure (u : Oct) : pureIm (so3 u) = so3 (pureIm u) := rfl

theorem so3_phi (u v w : Oct) : phi (so3 u) (so3 v) (so3 w) = phi u v w :=
  phi_hom so3 so3_pure so3_mul so3_im u v w

theorem so3_re (x : Oct) : (so3 x).r = x.r := rfl


def to4Pre : Nat → Nat
  | 0 => 0 | 1 => 3 | 2 => 6 | 3 => 5 | 4 => 1 | 5 => 2 | 6 => 7 | 7 => 4 | _ => 0

def to4Inv : Nat → Nat
  | 0 => 0 | 1 => 4 | 2 => 5 | 3 => 1 | 4 => 7 | 5 => 3 | 6 => 2 | 7 => 6 | _ => 0

def to4Sgn : Nat → Int
  | _ => 1

def to4 (x : Oct) : Oct where
  r := x.r
  e1 := x.e3
  e2 := x.e6
  e3 := x.e5
  e4 := x.e1
  e5 := x.e2
  e6 := x.e7
  e7 := x.e4

theorem to4_coord (x : Oct) (i : Nat) (hi : i < 8) :
    coord (to4 x) i = to4Sgn i * coord x (to4Pre i) := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
    simp [coord, to4, to4Sgn, to4Pre, Int.one_mul]
  | n + 8 => omega

theorem to4_inv_pre (i : Nat) (hi : i < 8) : to4Inv (to4Pre i) = i := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
  | n + 8 => omega

theorem to4_pre_lt (i : Nat) (hi : i < 8) : to4Pre i < 8 := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
  | n + 8 => omega

theorem to4_reindex (f : Nat → Int) : sum8 (fun a => f (to4Pre a)) = sum8 f := by
  unfold sum8 to4Pre
  grind

theorem to4At0 : allAtOf to4Pre to4Inv to4Sgn 0 64 = true := by decide
theorem to4At1 : allAtOf to4Pre to4Inv to4Sgn 1 64 = true := by decide
theorem to4At2 : allAtOf to4Pre to4Inv to4Sgn 2 64 = true := by decide
theorem to4At3 : allAtOf to4Pre to4Inv to4Sgn 3 64 = true := by decide
theorem to4At4 : allAtOf to4Pre to4Inv to4Sgn 4 64 = true := by decide
theorem to4At5 : allAtOf to4Pre to4Inv to4Sgn 5 64 = true := by decide
theorem to4At6 : allAtOf to4Pre to4Inv to4Sgn 6 64 = true := by decide
theorem to4At7 : allAtOf to4Pre to4Inv to4Sgn 7 64 = true := by decide

theorem to4_preserves_coord (x y : Oct) (k : Nat) (hk : k < 8) :
    to4Sgn k * mulCoord x y (to4Pre k) = mulCoord (to4 x) (to4 y) k :=
  preserves_coord to4Pre to4Inv to4Sgn to4 to4_coord to4_inv_pre to4_reindex
    (coeff_of_checks to4Pre to4Inv to4Sgn to4At0 to4At1 to4At2 to4At3 to4At4 to4At5 to4At6 to4At7)
    x y k hk

theorem to4_mul (x y : Oct) : to4 (mul x y) = mul (to4 x) (to4 y) :=
  mul_hom to4 to4Pre to4Sgn to4_coord to4_pre_lt to4_preserves_coord x y

theorem to4_dot (x y : Oct) : dot (to4 x) (to4 y) = dot x y := by
  unfold to4 dot
  grind

theorem to4_im (x y : Oct) : imDot (to4 x) (to4 y) = imDot x y := by
  unfold to4 imDot
  grind

theorem to4_pure (u : Oct) : pureIm (to4 u) = to4 (pureIm u) := rfl

theorem to4_phi (u v w : Oct) : phi (to4 u) (to4 v) (to4 w) = phi u v w :=
  phi_hom to4 to4_pure to4_mul to4_im u v w

theorem to4_re (x : Oct) : (to4 x).r = x.r := rfl


def to5Pre : Nat → Nat
  | 0 => 0 | 1 => 2 | 2 => 5 | 3 => 7 | 4 => 3 | 5 => 1 | 6 => 6 | 7 => 4 | _ => 0

def to5Inv : Nat → Nat
  | 0 => 0 | 1 => 5 | 2 => 1 | 3 => 4 | 4 => 7 | 5 => 2 | 6 => 6 | 7 => 3 | _ => 0

def to5Sgn : Nat → Int
  | _ => 1

def to5 (x : Oct) : Oct where
  r := x.r
  e1 := x.e2
  e2 := x.e5
  e3 := x.e7
  e4 := x.e3
  e5 := x.e1
  e6 := x.e6
  e7 := x.e4

theorem to5_coord (x : Oct) (i : Nat) (hi : i < 8) :
    coord (to5 x) i = to5Sgn i * coord x (to5Pre i) := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
    simp [coord, to5, to5Sgn, to5Pre, Int.one_mul]
  | n + 8 => omega

theorem to5_inv_pre (i : Nat) (hi : i < 8) : to5Inv (to5Pre i) = i := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
  | n + 8 => omega

theorem to5_pre_lt (i : Nat) (hi : i < 8) : to5Pre i < 8 := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
  | n + 8 => omega

theorem to5_reindex (f : Nat → Int) : sum8 (fun a => f (to5Pre a)) = sum8 f := by
  unfold sum8 to5Pre
  grind

theorem to5At0 : allAtOf to5Pre to5Inv to5Sgn 0 64 = true := by decide
theorem to5At1 : allAtOf to5Pre to5Inv to5Sgn 1 64 = true := by decide
theorem to5At2 : allAtOf to5Pre to5Inv to5Sgn 2 64 = true := by decide
theorem to5At3 : allAtOf to5Pre to5Inv to5Sgn 3 64 = true := by decide
theorem to5At4 : allAtOf to5Pre to5Inv to5Sgn 4 64 = true := by decide
theorem to5At5 : allAtOf to5Pre to5Inv to5Sgn 5 64 = true := by decide
theorem to5At6 : allAtOf to5Pre to5Inv to5Sgn 6 64 = true := by decide
theorem to5At7 : allAtOf to5Pre to5Inv to5Sgn 7 64 = true := by decide

theorem to5_preserves_coord (x y : Oct) (k : Nat) (hk : k < 8) :
    to5Sgn k * mulCoord x y (to5Pre k) = mulCoord (to5 x) (to5 y) k :=
  preserves_coord to5Pre to5Inv to5Sgn to5 to5_coord to5_inv_pre to5_reindex
    (coeff_of_checks to5Pre to5Inv to5Sgn to5At0 to5At1 to5At2 to5At3 to5At4 to5At5 to5At6 to5At7)
    x y k hk

theorem to5_mul (x y : Oct) : to5 (mul x y) = mul (to5 x) (to5 y) :=
  mul_hom to5 to5Pre to5Sgn to5_coord to5_pre_lt to5_preserves_coord x y

theorem to5_dot (x y : Oct) : dot (to5 x) (to5 y) = dot x y := by
  unfold to5 dot
  grind

theorem to5_im (x y : Oct) : imDot (to5 x) (to5 y) = imDot x y := by
  unfold to5 imDot
  grind

theorem to5_pure (u : Oct) : pureIm (to5 u) = to5 (pureIm u) := rfl

theorem to5_phi (u v w : Oct) : phi (to5 u) (to5 v) (to5 w) = phi u v w :=
  phi_hom to5 to5_pure to5_mul to5_im u v w

theorem to5_re (x : Oct) : (to5 x).r = x.r := rfl


def to6Pre : Nat → Nat
  | 0 => 0 | 1 => 2 | 2 => 4 | 3 => 6 | 4 => 5 | 5 => 7 | 6 => 1 | 7 => 3 | _ => 0

def to6Inv : Nat → Nat
  | 0 => 0 | 1 => 6 | 2 => 1 | 3 => 7 | 4 => 2 | 5 => 4 | 6 => 3 | 7 => 5 | _ => 0

def to6Sgn : Nat → Int
  | _ => 1

def to6 (x : Oct) : Oct where
  r := x.r
  e1 := x.e2
  e2 := x.e4
  e3 := x.e6
  e4 := x.e5
  e5 := x.e7
  e6 := x.e1
  e7 := x.e3

theorem to6_coord (x : Oct) (i : Nat) (hi : i < 8) :
    coord (to6 x) i = to6Sgn i * coord x (to6Pre i) := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
    simp [coord, to6, to6Sgn, to6Pre, Int.one_mul]
  | n + 8 => omega

theorem to6_inv_pre (i : Nat) (hi : i < 8) : to6Inv (to6Pre i) = i := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
  | n + 8 => omega

theorem to6_pre_lt (i : Nat) (hi : i < 8) : to6Pre i < 8 := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
  | n + 8 => omega

theorem to6_reindex (f : Nat → Int) : sum8 (fun a => f (to6Pre a)) = sum8 f := by
  unfold sum8 to6Pre
  grind

theorem to6At0 : allAtOf to6Pre to6Inv to6Sgn 0 64 = true := by decide
theorem to6At1 : allAtOf to6Pre to6Inv to6Sgn 1 64 = true := by decide
theorem to6At2 : allAtOf to6Pre to6Inv to6Sgn 2 64 = true := by decide
theorem to6At3 : allAtOf to6Pre to6Inv to6Sgn 3 64 = true := by decide
theorem to6At4 : allAtOf to6Pre to6Inv to6Sgn 4 64 = true := by decide
theorem to6At5 : allAtOf to6Pre to6Inv to6Sgn 5 64 = true := by decide
theorem to6At6 : allAtOf to6Pre to6Inv to6Sgn 6 64 = true := by decide
theorem to6At7 : allAtOf to6Pre to6Inv to6Sgn 7 64 = true := by decide

theorem to6_preserves_coord (x y : Oct) (k : Nat) (hk : k < 8) :
    to6Sgn k * mulCoord x y (to6Pre k) = mulCoord (to6 x) (to6 y) k :=
  preserves_coord to6Pre to6Inv to6Sgn to6 to6_coord to6_inv_pre to6_reindex
    (coeff_of_checks to6Pre to6Inv to6Sgn to6At0 to6At1 to6At2 to6At3 to6At4 to6At5 to6At6 to6At7)
    x y k hk

theorem to6_mul (x y : Oct) : to6 (mul x y) = mul (to6 x) (to6 y) :=
  mul_hom to6 to6Pre to6Sgn to6_coord to6_pre_lt to6_preserves_coord x y

theorem to6_dot (x y : Oct) : dot (to6 x) (to6 y) = dot x y := by
  unfold to6 dot
  grind

theorem to6_im (x y : Oct) : imDot (to6 x) (to6 y) = imDot x y := by
  unfold to6 imDot
  grind

theorem to6_pure (u : Oct) : pureIm (to6 u) = to6 (pureIm u) := rfl

theorem to6_phi (u v w : Oct) : phi (to6 u) (to6 v) (to6 w) = phi u v w :=
  phi_hom to6 to6_pure to6_mul to6_im u v w

theorem to6_re (x : Oct) : (to6 x).r = x.r := rfl


def to7Pre : Nat → Nat
  | 0 => 0 | 1 => 6 | 2 => 2 | 3 => 4 | 4 => 5 | 5 => 3 | 6 => 7 | 7 => 1 | _ => 0

def to7Inv : Nat → Nat
  | 0 => 0 | 1 => 7 | 2 => 2 | 3 => 5 | 4 => 3 | 5 => 4 | 6 => 1 | 7 => 6 | _ => 0

def to7Sgn : Nat → Int
  | _ => 1

def to7 (x : Oct) : Oct where
  r := x.r
  e1 := x.e6
  e2 := x.e2
  e3 := x.e4
  e4 := x.e5
  e5 := x.e3
  e6 := x.e7
  e7 := x.e1

theorem to7_coord (x : Oct) (i : Nat) (hi : i < 8) :
    coord (to7 x) i = to7Sgn i * coord x (to7Pre i) := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
    simp [coord, to7, to7Sgn, to7Pre, Int.one_mul]
  | n + 8 => omega

theorem to7_inv_pre (i : Nat) (hi : i < 8) : to7Inv (to7Pre i) = i := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
  | n + 8 => omega

theorem to7_pre_lt (i : Nat) (hi : i < 8) : to7Pre i < 8 := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
  | n + 8 => omega

theorem to7_reindex (f : Nat → Int) : sum8 (fun a => f (to7Pre a)) = sum8 f := by
  unfold sum8 to7Pre
  grind

theorem to7At0 : allAtOf to7Pre to7Inv to7Sgn 0 64 = true := by decide
theorem to7At1 : allAtOf to7Pre to7Inv to7Sgn 1 64 = true := by decide
theorem to7At2 : allAtOf to7Pre to7Inv to7Sgn 2 64 = true := by decide
theorem to7At3 : allAtOf to7Pre to7Inv to7Sgn 3 64 = true := by decide
theorem to7At4 : allAtOf to7Pre to7Inv to7Sgn 4 64 = true := by decide
theorem to7At5 : allAtOf to7Pre to7Inv to7Sgn 5 64 = true := by decide
theorem to7At6 : allAtOf to7Pre to7Inv to7Sgn 6 64 = true := by decide
theorem to7At7 : allAtOf to7Pre to7Inv to7Sgn 7 64 = true := by decide

theorem to7_preserves_coord (x y : Oct) (k : Nat) (hk : k < 8) :
    to7Sgn k * mulCoord x y (to7Pre k) = mulCoord (to7 x) (to7 y) k :=
  preserves_coord to7Pre to7Inv to7Sgn to7 to7_coord to7_inv_pre to7_reindex
    (coeff_of_checks to7Pre to7Inv to7Sgn to7At0 to7At1 to7At2 to7At3 to7At4 to7At5 to7At6 to7At7)
    x y k hk

theorem to7_mul (x y : Oct) : to7 (mul x y) = mul (to7 x) (to7 y) :=
  mul_hom to7 to7Pre to7Sgn to7_coord to7_pre_lt to7_preserves_coord x y

theorem to7_dot (x y : Oct) : dot (to7 x) (to7 y) = dot x y := by
  unfold to7 dot
  grind

theorem to7_im (x y : Oct) : imDot (to7 x) (to7 y) = imDot x y := by
  unfold to7 imDot
  grind

theorem to7_pure (u : Oct) : pureIm (to7 u) = to7 (pureIm u) := rfl

theorem to7_phi (u v w : Oct) : phi (to7 u) (to7 v) (to7 w) = phi u v w :=
  phi_hom to7 to7_pure to7_mul to7_im u v w

theorem to7_re (x : Oct) : (to7 x).r = x.r := rfl


def sign1Pre : Nat → Nat
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5 | 6 => 6 | 7 => 7 | _ => 0

def sign1Inv : Nat → Nat
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5 | 6 => 6 | 7 => 7 | _ => 0

def sign1Sgn : Nat → Int
  | 1 | 3 | 5 | 7 => -1
  | _ => 1

def sign1 (x : Oct) : Oct where
  r := x.r
  e1 := -x.e1
  e2 := x.e2
  e3 := -x.e3
  e4 := x.e4
  e5 := -x.e5
  e6 := x.e6
  e7 := -x.e7

theorem sign1_coord (x : Oct) (i : Nat) (hi : i < 8) :
    coord (sign1 x) i = sign1Sgn i * coord x (sign1Pre i) := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
    simp [coord, sign1, sign1Sgn, sign1Pre, Int.one_mul]
  | n + 8 => omega

theorem sign1_inv_pre (i : Nat) (hi : i < 8) : sign1Inv (sign1Pre i) = i := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
  | n + 8 => omega

theorem sign1_pre_lt (i : Nat) (hi : i < 8) : sign1Pre i < 8 := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
  | n + 8 => omega

theorem sign1_reindex (f : Nat → Int) : sum8 (fun a => f (sign1Pre a)) = sum8 f := by
  unfold sum8 sign1Pre
  grind

theorem sign1At0 : allAtOf sign1Pre sign1Inv sign1Sgn 0 64 = true := by decide
theorem sign1At1 : allAtOf sign1Pre sign1Inv sign1Sgn 1 64 = true := by decide
theorem sign1At2 : allAtOf sign1Pre sign1Inv sign1Sgn 2 64 = true := by decide
theorem sign1At3 : allAtOf sign1Pre sign1Inv sign1Sgn 3 64 = true := by decide
theorem sign1At4 : allAtOf sign1Pre sign1Inv sign1Sgn 4 64 = true := by decide
theorem sign1At5 : allAtOf sign1Pre sign1Inv sign1Sgn 5 64 = true := by decide
theorem sign1At6 : allAtOf sign1Pre sign1Inv sign1Sgn 6 64 = true := by decide
theorem sign1At7 : allAtOf sign1Pre sign1Inv sign1Sgn 7 64 = true := by decide

theorem sign1_preserves_coord (x y : Oct) (k : Nat) (hk : k < 8) :
    sign1Sgn k * mulCoord x y (sign1Pre k) = mulCoord (sign1 x) (sign1 y) k :=
  preserves_coord sign1Pre sign1Inv sign1Sgn sign1 sign1_coord sign1_inv_pre sign1_reindex
    (coeff_of_checks sign1Pre sign1Inv sign1Sgn sign1At0 sign1At1 sign1At2 sign1At3 sign1At4 sign1At5 sign1At6 sign1At7)
    x y k hk

theorem sign1_mul (x y : Oct) : sign1 (mul x y) = mul (sign1 x) (sign1 y) :=
  mul_hom sign1 sign1Pre sign1Sgn sign1_coord sign1_pre_lt sign1_preserves_coord x y

theorem sign1_dot (x y : Oct) : dot (sign1 x) (sign1 y) = dot x y := by
  unfold sign1 dot
  grind

theorem sign1_im (x y : Oct) : imDot (sign1 x) (sign1 y) = imDot x y := by
  unfold sign1 imDot
  grind

theorem sign1_pure (u : Oct) : pureIm (sign1 u) = sign1 (pureIm u) := rfl

theorem sign1_phi (u v w : Oct) : phi (sign1 u) (sign1 v) (sign1 w) = phi u v w :=
  phi_hom sign1 sign1_pure sign1_mul sign1_im u v w

theorem sign1_re (x : Oct) : (sign1 x).r = x.r := rfl


theorem so3_axis_12 (a : Int) : so3 (axis 1 a) = axis 2 a := rfl
theorem so3_axis_23 (a : Int) : so3 (axis 2 a) = axis 3 a := rfl
theorem to4_axis_14 (a : Int) : to4 (axis 1 a) = axis 4 a := rfl
theorem to5_axis_15 (a : Int) : to5 (axis 1 a) = axis 5 a := rfl
theorem to6_axis_16 (a : Int) : to6 (axis 1 a) = axis 6 a := rfl
theorem to7_axis_17 (a : Int) : to7 (axis 1 a) = axis 7 a := rfl
theorem sign1_axis_1 (a : Int) : sign1 (axis 1 a) = axis 1 (-a) := rfl

theorem g2_autos_fix_real (x : Oct) :
    (so3 x).r = x.r ∧ (to4 x).r = x.r ∧ (to5 x).r = x.r ∧
    (to6 x).r = x.r ∧ (to7 x).r = x.r ∧ (sign1 x).r = x.r := by
  exact ⟨so3_re x, to4_re x, to5_re x, to6_re x, to7_re x, sign1_re x⟩

theorem g2_autos_preserve_dot (x y : Oct) :
    dot (so3 x) (so3 y) = dot x y ∧ dot (to4 x) (to4 y) = dot x y ∧
    dot (to5 x) (to5 y) = dot x y ∧ dot (to6 x) (to6 y) = dot x y ∧
    dot (to7 x) (to7 y) = dot x y ∧ dot (sign1 x) (sign1 y) = dot x y := by
  exact ⟨so3_dot x y, to4_dot x y, to5_dot x y, to6_dot x y, to7_dot x y, sign1_dot x y⟩

theorem g2_autos_preserve_mul (x y : Oct) :
    so3 (mul x y) = mul (so3 x) (so3 y) ∧
    to4 (mul x y) = mul (to4 x) (to4 y) ∧
    to5 (mul x y) = mul (to5 x) (to5 y) ∧
    to6 (mul x y) = mul (to6 x) (to6 y) ∧
    to7 (mul x y) = mul (to7 x) (to7 y) ∧
    sign1 (mul x y) = mul (sign1 x) (sign1 y) := by
  exact ⟨so3_mul x y, to4_mul x y, to5_mul x y, to6_mul x y, to7_mul x y, sign1_mul x y⟩

theorem g2_autos_preserve_phi (u v w : Oct) :
    phi (so3 u) (so3 v) (so3 w) = phi u v w ∧
    phi (to4 u) (to4 v) (to4 w) = phi u v w ∧
    phi (to5 u) (to5 v) (to5 w) = phi u v w ∧
    phi (to6 u) (to6 v) (to6 w) = phi u v w ∧
    phi (to7 u) (to7 v) (to7 w) = phi u v w ∧
    phi (sign1 u) (sign1 v) (sign1 w) = phi u v w := by
  exact ⟨so3_phi u v w, to4_phi u v w, to5_phi u v w, to6_phi u v w, to7_phi u v w, sign1_phi u v w⟩

theorem g2_router_blind_to_direction
    (f : Oct → Int)
    (hso3 : ∀ x, f (so3 x) = f x)
    (hto4 : ∀ x, f (to4 x) = f x)
    (hto5 : ∀ x, f (to5 x) = f x)
    (hto6 : ∀ x, f (to6 x) = f x)
    (hto7 : ∀ x, f (to7 x) = f x)
    (hsign : ∀ x, f (sign1 x) = f x)
    (a : Int) :
    f (axis 2 a) = f (axis 1 a) ∧ f (axis 3 a) = f (axis 1 a) ∧
    f (axis 4 a) = f (axis 1 a) ∧ f (axis 5 a) = f (axis 1 a) ∧
    f (axis 6 a) = f (axis 1 a) ∧ f (axis 7 a) = f (axis 1 a) ∧
    f (axis 1 (-a)) = f (axis 1 a) := by
  have h12 : f (axis 2 a) = f (axis 1 a) := by
    have h := hso3 (axis 1 a)
    rw [so3_axis_12] at h
    exact h
  have h23 : f (axis 3 a) = f (axis 2 a) := by
    have h := hso3 (axis 2 a)
    rw [so3_axis_23] at h
    exact h
  have h14 : f (axis 4 a) = f (axis 1 a) := by
    have h := hto4 (axis 1 a)
    rw [to4_axis_14] at h
    exact h
  have h15 : f (axis 5 a) = f (axis 1 a) := by
    have h := hto5 (axis 1 a)
    rw [to5_axis_15] at h
    exact h
  have h16 : f (axis 6 a) = f (axis 1 a) := by
    have h := hto6 (axis 1 a)
    rw [to6_axis_16] at h
    exact h
  have h17 : f (axis 7 a) = f (axis 1 a) := by
    have h := hto7 (axis 1 a)
    rw [to7_axis_17] at h
    exact h
  have hsg : f (axis 1 (-a)) = f (axis 1 a) := by
    have h := hsign (axis 1 a)
    rw [sign1_axis_1] at h
    exact h
  exact ⟨h12, h23.trans h12, h14, h15, h16, h17, hsg⟩

theorem f_axis_to_canonical
    (f : Oct → Int)
    (hso3 : ∀ x, f (so3 x) = f x)
    (hto4 : ∀ x, f (to4 x) = f x)
    (hto5 : ∀ x, f (to5 x) = f x)
    (hto6 : ∀ x, f (to6 x) = f x)
    (hto7 : ∀ x, f (to7 x) = f x)
    (hsign : ∀ x, f (sign1 x) = f x)
    (k : Nat) (hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7)
    (a : Int) (ha : a = -1 ∨ a = 1) :
    f (axis k a) = f (axis 1 1) := by
  have hsg : f (axis 1 (-1)) = f (axis 1 1) := by
    have h := hsign (axis 1 1)
    rw [sign1_axis_1] at h
    exact h
  have hmove : f (axis k a) = f (axis 1 a) := by
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · have h := hso3 (axis 1 a); rw [so3_axis_12] at h; exact h
    · have h12 := hso3 (axis 1 a); rw [so3_axis_12] at h12
      have h23 := hso3 (axis 2 a); rw [so3_axis_23] at h23
      exact h23.trans h12
    · have h := hto4 (axis 1 a); rw [to4_axis_14] at h; exact h
    · have h := hto5 (axis 1 a); rw [to5_axis_15] at h; exact h
    · have h := hto6 (axis 1 a); rw [to6_axis_16] at h; exact h
    · have h := hto7 (axis 1 a); rw [to7_axis_17] at h; exact h
  rcases ha with rfl | rfl
  · exact hmove.trans hsg
  · exact hmove

theorem unit_real_or_imag_orbit
    (f : Oct → Int)
    (hso3 : ∀ x, f (so3 x) = f x)
    (hto4 : ∀ x, f (to4 x) = f x)
    (hto5 : ∀ x, f (to5 x) = f x)
    (hto6 : ∀ x, f (to6 x) = f x)
    (hto7 : ∀ x, f (to7 x) = f x)
    (hsign : ∀ x, f (sign1 x) = f x)
    (x : Oct) (hx : normSq x = 1) :
    ((x.r = -1 ∨ x.r = 1) ∧ x = axis 0 x.r) ∨ (x.r = 0 ∧ f x = f (axis 1 1)) := by
  have form := int_unit_is_axis x hx
  rcases form with h0 | himag
  · have hn : x.r * x.r = 1 := by
      have hax : normSq (axis 0 x.r) = x.r * x.r := axis_norm_sq 0 x.r (by decide)
      rw [h0] at hx
      exact hax.symm.trans hx
    exact Or.inl ⟨pm_of_sq_one x.r hn, h0⟩
  · have pack : x.r = 0 ∧ f x = f (axis 1 1) := by
      rcases himag with h1 | h2 | h3 | h4 | h5 | h6 | h7
      · have hp : x.e1 = -1 ∨ x.e1 = 1 := by
          have hn : x.e1 * x.e1 = 1 := by
            have hax := axis_norm_sq 1 x.e1 (by decide)
            rw [h1] at hx
            exact hax.symm.trans hx
          exact pm_of_sq_one x.e1 hn
        have hf := f_axis_to_canonical f hso3 hto4 hto5 hto6 hto7 hsign 1 (Or.inl rfl) x.e1 hp
        refine ⟨?_, ?_⟩
        · rw [h1]; rfl
        · rw [h1]; exact hf
      · have hp : x.e2 = -1 ∨ x.e2 = 1 := by
          have hn : x.e2 * x.e2 = 1 := by
            have hax := axis_norm_sq 2 x.e2 (by decide)
            rw [h2] at hx
            exact hax.symm.trans hx
          exact pm_of_sq_one x.e2 hn
        have hf := f_axis_to_canonical f hso3 hto4 hto5 hto6 hto7 hsign 2 (Or.inr (Or.inl rfl)) x.e2 hp
        refine ⟨?_, ?_⟩
        · rw [h2]; rfl
        · rw [h2]; exact hf
      · have hp : x.e3 = -1 ∨ x.e3 = 1 := by
          have hn : x.e3 * x.e3 = 1 := by
            have hax := axis_norm_sq 3 x.e3 (by decide)
            rw [h3] at hx
            exact hax.symm.trans hx
          exact pm_of_sq_one x.e3 hn
        have hf := f_axis_to_canonical f hso3 hto4 hto5 hto6 hto7 hsign 3 (Or.inr (Or.inr (Or.inl rfl))) x.e3 hp
        refine ⟨?_, ?_⟩
        · rw [h3]; rfl
        · rw [h3]; exact hf
      · have hp : x.e4 = -1 ∨ x.e4 = 1 := by
          have hn : x.e4 * x.e4 = 1 := by
            have hax := axis_norm_sq 4 x.e4 (by decide)
            rw [h4] at hx
            exact hax.symm.trans hx
          exact pm_of_sq_one x.e4 hn
        have hf := f_axis_to_canonical f hso3 hto4 hto5 hto6 hto7 hsign 4
          (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) x.e4 hp
        refine ⟨?_, ?_⟩
        · rw [h4]; rfl
        · rw [h4]; exact hf
      · have hp : x.e5 = -1 ∨ x.e5 = 1 := by
          have hn : x.e5 * x.e5 = 1 := by
            have hax := axis_norm_sq 5 x.e5 (by decide)
            rw [h5] at hx
            exact hax.symm.trans hx
          exact pm_of_sq_one x.e5 hn
        have hf := f_axis_to_canonical f hso3 hto4 hto5 hto6 hto7 hsign 5
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) x.e5 hp
        refine ⟨?_, ?_⟩
        · rw [h5]; rfl
        · rw [h5]; exact hf
      · have hp : x.e6 = -1 ∨ x.e6 = 1 := by
          have hn : x.e6 * x.e6 = 1 := by
            have hax := axis_norm_sq 6 x.e6 (by decide)
            rw [h6] at hx
            exact hax.symm.trans hx
          exact pm_of_sq_one x.e6 hn
        have hf := f_axis_to_canonical f hso3 hto4 hto5 hto6 hto7 hsign 6
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) x.e6 hp
        refine ⟨?_, ?_⟩
        · rw [h6]; rfl
        · rw [h6]; exact hf
      · have hp : x.e7 = -1 ∨ x.e7 = 1 := by
          have hn : x.e7 * x.e7 = 1 := by
            have hax := axis_norm_sq 7 x.e7 (by decide)
            rw [h7] at hx
            exact hax.symm.trans hx
          exact pm_of_sq_one x.e7 hn
        have hf := f_axis_to_canonical f hso3 hto4 hto5 hto6 hto7 hsign 7
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))) x.e7 hp
        refine ⟨?_, ?_⟩
        · rw [h7]; rfl
        · rw [h7]; exact hf
    exact Or.inr pack

theorem g2_integer_unit_factored_by_real
    (f : Oct → Int)
    (hso3 : ∀ x, f (so3 x) = f x)
    (hto4 : ∀ x, f (to4 x) = f x)
    (hto5 : ∀ x, f (to5 x) = f x)
    (hto6 : ∀ x, f (to6 x) = f x)
    (hto7 : ∀ x, f (to7 x) = f x)
    (hsign : ∀ x, f (sign1 x) = f x)
    (x y : Oct) (hx : normSq x = 1) (hy : normSq y = 1) (hre : x.r = y.r) :
    f x = f y := by
  have hxC := unit_real_or_imag_orbit f hso3 hto4 hto5 hto6 hto7 hsign x hx
  have hyC := unit_real_or_imag_orbit f hso3 hto4 hto5 hto6 hto7 hsign y hy
  rcases hxC with hxR | hxI
  · rcases hyC with hyR | hyI
    · rcases hxR with ⟨_, hxax⟩
      rcases hyR with ⟨_, hyax⟩
      have : x = y := by rw [hxax, hyax, hre]
      rw [this]
    · rcases hxR with ⟨hp, _⟩
      rcases hyI with ⟨hy0, _⟩
      have hxr : x.r = 0 := by rw [hre]; exact hy0
      rcases hp with hp | hp
      · exact absurd (hp.symm.trans hxr) (by decide : (-1 : Int) ≠ 0)
      · exact absurd (hp.symm.trans hxr) (by decide : (1 : Int) ≠ 0)
  · rcases hyC with hyR | hyI
    · rcases hyR with ⟨hp, _⟩
      rcases hxI with ⟨hx0, _⟩
      have hyr : y.r = 0 := by rw [← hre]; exact hx0
      rcases hp with hp | hp
      · exact absurd (hp.symm.trans hyr) (by decide : (-1 : Int) ≠ 0)
      · exact absurd (hp.symm.trans hyr) (by decide : (1 : Int) ≠ 0)
    · rcases hxI with ⟨_, hfx⟩
      rcases hyI with ⟨_, hfy⟩
      exact hfx.trans hfy.symm

theorem g2_pair_dot_not_norm (a : Int) (ha : a ≠ 0) :
    dot (axis 1 a) (axis 1 a) = a * a ∧ dot (axis 1 a) (axis 2 a) = 0 ∧
    dot (axis 1 a) (axis 1 a) ≠ dot (axis 1 a) (axis 2 a) := by
  have hd : dot (axis 1 a) (axis 1 a) = a * a ∧ dot (axis 1 a) (axis 2 a) = 0 := by
    unfold dot axis
    grind
  refine ⟨hd.1, hd.2, ?_⟩
  intro h
  have hz : a * a = 0 := (hd.1.symm.trans h).trans hd.2
  rcases Int.mul_eq_zero.mp hz with h1 | h2
  · exact ha h1
  · exact ha h2

def dimG2 : Nat := 14
def dimSU3 : Nat := 8
def dimS6 : Nat := 6
def dimS7 : Nat := 7
def dimSpin6 : Nat := 15
def dimSU4 : Nat := 15
def dimQuotientS7G2 : Nat := 1
def dimQuotientS7Spin6 : Nat := 0

theorem dim_g2_orbit :
    dimG2 - dimSU3 = dimS6 ∧ dimS7 - dimS6 = dimQuotientS7G2 ∧
    dimG2 = 14 ∧ dimSU3 = 8 ∧ dimS6 = 6 ∧ dimQuotientS7G2 = 1 := by
  decide

theorem dim_spin6_orbit :
    dimSpin6 = dimSU4 ∧ dimSpin6 - dimSU3 = dimS7 ∧
    dimS7 - (dimSpin6 - dimSU3) = dimQuotientS7Spin6 ∧
    dimSpin6 = 15 ∧ dimS7 = 7 ∧ dimQuotientS7Spin6 = 0 := by
  decide

structure Gauss where
  re : Int
  im : Int
  deriving DecidableEq

structure C4 where
  z0 : Gauss
  z1 : Gauss
  z2 : Gauss
  z3 : Gauss
  deriving DecidableEq

def gNorm (z : Gauss) : Int := z.re * z.re + z.im * z.im

def herm (x : C4) : Int := gNorm x.z0 + gNorm x.z1 + gNorm x.z2 + gNorm x.z3

def hermRe (x y : C4) : Int :=
  x.z0.re * y.z0.re + x.z0.im * y.z0.im +
  x.z1.re * y.z1.re + x.z1.im * y.z1.im +
  x.z2.re * y.z2.re + x.z2.im * y.z2.im +
  x.z3.re * y.z3.re + x.z3.im * y.z3.im

def cAxis (k : Nat) (a b : Int) : C4 :=
  match k with
  | 0 => ⟨⟨a, b⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩
  | 1 => ⟨⟨0, 0⟩, ⟨a, b⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩
  | 2 => ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨a, b⟩, ⟨0, 0⟩⟩
  | 3 => ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨a, b⟩⟩
  | _ => ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩

theorem Gauss.ext_eq (z w : Gauss) (hre : z.re = w.re) (him : z.im = w.im) : z = w := by
  cases z
  cases w
  subst hre
  subst him
  rfl

theorem C4.ext_eq (x y : C4) (h0 : x.z0 = y.z0) (h1 : x.z1 = y.z1)
    (h2 : x.z2 = y.z2) (h3 : x.z3 = y.z3) : x = y := by
  cases x
  cases y
  subst h0
  subst h1
  subst h2
  subst h3
  rfl

theorem mul_pull (k m a : Int) : k * (m * a) = (k * m) * a :=
  (Int.mul_assoc k m a).symm

def phaseI (x : C4) : C4 where
  z0 := { re := -x.z0.im, im := x.z0.re }
  z1 := { re := x.z1.im, im := -x.z1.re }
  z2 := x.z2
  z3 := x.z3

def rot90 (x : C4) : C4 where
  z0 := { re := -x.z1.re, im := -x.z1.im }
  z1 := x.z0
  z2 := x.z2
  z3 := x.z3

def cycle012 (x : C4) : C4 where
  z0 := x.z2
  z1 := x.z0
  z2 := x.z1
  z3 := x.z3

def swap03 (x : C4) : C4 where
  z0 := x.z3
  z1 := x.z1
  z2 := x.z2
  z3 := { re := -x.z0.re, im := -x.z0.im }

def pyth5 (x : C4) : C4 where
  z0 := { re := 3 * x.z0.re + 4 * x.z1.re, im := 3 * x.z0.im + 4 * x.z1.im }
  z1 := { re := -4 * x.z0.re + 3 * x.z1.re, im := -4 * x.z0.im + 3 * x.z1.im }
  z2 := { re := 5 * x.z2.re, im := 5 * x.z2.im }
  z3 := { re := 5 * x.z3.re, im := 5 * x.z3.im }

def v345 (a : Int) : C4 where
  z0 := { re := 3 * a, im := 0 }
  z1 := { re := 4 * a, im := 0 }
  z2 := { re := 0, im := 0 }
  z3 := { re := 0, im := 0 }

theorem phaseI_herm (x : C4) : herm (phaseI x) = herm x := by
  unfold herm phaseI gNorm
  grind

theorem rot90_herm (x : C4) : herm (rot90 x) = herm x := by
  unfold herm rot90 gNorm
  grind

theorem cycle012_herm (x : C4) : herm (cycle012 x) = herm x := by
  unfold herm cycle012 gNorm
  grind

theorem swap03_herm (x : C4) : herm (swap03 x) = herm x := by
  unfold herm swap03 gNorm
  grind

theorem pyth5_herm (x : C4) : herm (pyth5 x) = 25 * herm x := by
  unfold herm pyth5 gNorm
  grind

theorem spin6_generators_preserve_herm (x : C4) :
    herm (phaseI x) = herm x ∧ herm (rot90 x) = herm x ∧
    herm (cycle012 x) = herm x ∧ herm (swap03 x) = herm x := by
  exact ⟨phaseI_herm x, rot90_herm x, cycle012_herm x, swap03_herm x⟩

theorem spin6_pyth_scales_herm (x : C4) : herm (pyth5 x) = 25 * herm x :=
  pyth5_herm x

theorem spin6_345_aligns_to_axis (a : Int) : pyth5 (v345 a) = cAxis 0 (25 * a) 0 := by
  have hre : 3 * (3 * a) + 4 * (4 * a) = 25 * a := by
    rw [mul_pull 3 3 a, mul_pull 4 4 a]
    rw [show (3 : Int) * 3 = 9 by decide, show (4 : Int) * 4 = 16 by decide]
    rw [← Int.add_mul]
    exact congrArg (fun n : Int => n * a) (by decide : (9 : Int) + 16 = 25)
  have hz1 : -4 * (3 * a) + 3 * (4 * a) = 0 := by
    rw [mul_pull (-4) 3 a, mul_pull 3 4 a]
    rw [show (-4 : Int) * 3 = -12 by decide, show (3 : Int) * 4 = 12 by decide]
    rw [← Int.add_mul]
    rw [show (-12 : Int) + 12 = 0 by decide]
    exact Int.zero_mul a
  unfold pyth5 v345 cAxis
  simp only [hre, hz1, Int.mul_zero, Int.add_zero]

theorem v345_z1 (a : Int) : gNorm (v345 a).z1 = 16 * (a * a) := by
  unfold gNorm v345
  grind

theorem v345_herm (a : Int) : herm (v345 a) = 25 * (a * a) := by
  unfold herm gNorm v345
  grind

theorem pyth_v345_herm (a : Int) : herm (pyth5 (v345 a)) = 625 * (a * a) := by
  unfold herm gNorm pyth5 v345
  grind

theorem pyth_v345_z0 (a : Int) : gNorm (pyth5 (v345 a)).z0 = 625 * (a * a) := by
  unfold gNorm pyth5 v345
  grind

theorem mul_assoc4 (a : Int) : 16 * (a * a) * (625 * (a * a)) = 10000 * (a * a * (a * a)) := by
  grind

theorem mul_assoc4b (a : Int) : 25 * (a * a) * (625 * (a * a)) = 15625 * (a * a * (a * a)) := by
  grind

theorem pow4_ne_zero (a : Int) (ha : a ≠ 0) : a * a * (a * a) ≠ 0 := by
  intro h
  rcases Int.mul_eq_zero.mp h with h1 | h2
  · rcases Int.mul_eq_zero.mp h1 with h3 | h4
    · exact ha h3
    · exact ha h4
  · rcases Int.mul_eq_zero.mp h2 with h3 | h4
    · exact ha h3
    · exact ha h4

theorem spin6_profile_ratio_not_invariant (a : Int) (ha : a ≠ 0) :
    gNorm (v345 a).z1 * herm (pyth5 (v345 a)) ≠ herm (v345 a) * gNorm (pyth5 (v345 a)).z0 := by
  intro h
  rw [v345_z1, pyth_v345_herm, v345_herm, pyth_v345_z0] at h
  rw [mul_assoc4, mul_assoc4b] at h
  have hdiff : (15625 - 10000) * (a * a * (a * a)) = 0 := by
    grind
  have hcoef : (15625 - 10000) ≠ (0 : Int) := by decide
  rcases Int.mul_eq_zero.mp hdiff with hc | hz
  · exact hcoef hc
  · exact pow4_ne_zero a ha hz

def qdiag (c0 c1 c2 c3 : Int) (x : C4) : Int :=
  c0 * gNorm x.z0 + c1 * gNorm x.z1 + c2 * gNorm x.z2 + c3 * gNorm x.z3

theorem q_axis (c0 c1 c2 c3 a b : Int) :
    qdiag c0 c1 c2 c3 (cAxis 0 a b) = c0 * (a * a + b * b) ∧
    qdiag c0 c1 c2 c3 (cAxis 1 a b) = c1 * (a * a + b * b) ∧
    qdiag c0 c1 c2 c3 (cAxis 2 a b) = c2 * (a * a + b * b) ∧
    qdiag c0 c1 c2 c3 (cAxis 3 a b) = c3 * (a * a + b * b) := by
  unfold qdiag cAxis gNorm
  grind

theorem cyc_0 (a b : Int) : cycle012 (cAxis 0 a b) = cAxis 1 a b := by
  unfold cycle012 cAxis
  rfl

theorem cyc_1 (a b : Int) : cycle012 (cAxis 1 a b) = cAxis 2 a b := by
  unfold cycle012 cAxis
  rfl

theorem swap_0 (a b : Int) : swap03 (cAxis 0 a b) = cAxis 3 (-a) (-b) := by
  unfold swap03 cAxis
  grind

theorem spin6_diagonal_quadratic_is_norm
    (c0 c1 c2 c3 : Int)
    (hcyc : ∀ x, qdiag c0 c1 c2 c3 (cycle012 x) = qdiag c0 c1 c2 c3 x)
    (hswap : ∀ x, qdiag c0 c1 c2 c3 (swap03 x) = qdiag c0 c1 c2 c3 x) :
    c0 = c1 ∧ c1 = c2 ∧ c2 = c3 := by
  have h01 := hcyc (cAxis 0 1 0)
  have h12 := hcyc (cAxis 1 1 0)
  have h03 := hswap (cAxis 0 1 0)
  rw [cyc_0, (q_axis c0 c1 c2 c3 1 0).2.1, (q_axis c0 c1 c2 c3 1 0).1] at h01
  rw [cyc_1, (q_axis c0 c1 c2 c3 1 0).2.2.1, (q_axis c0 c1 c2 c3 1 0).2.1] at h12
  rw [swap_0] at h03
  simp only [Int.neg_zero] at h03
  rw [(q_axis c0 c1 c2 c3 (-1) 0).2.2.2, (q_axis c0 c1 c2 c3 1 0).1] at h03
  have hc01 : c0 = c1 := by grind
  have hc12 : c1 = c2 := by grind
  have hc03 : c3 = c0 := by grind
  exact ⟨hc01, hc12, Eq.trans hc12.symm (Eq.trans hc01.symm hc03.symm)⟩

theorem qdiag_eq_scale (c0 c1 c2 c3 : Int) (hc1 : c1 = c0) (hc2 : c2 = c0) (hc3 : c3 = c0)
    (x : C4) : qdiag c0 c1 c2 c3 x = c0 * herm x := by
  unfold qdiag herm
  rw [hc1, hc2, hc3]
  grind

theorem spin6_quadratic_constant_on_sphere
    (c0 c1 c2 c3 : Int)
    (hcyc : ∀ x, qdiag c0 c1 c2 c3 (cycle012 x) = qdiag c0 c1 c2 c3 x)
    (hswap : ∀ x, qdiag c0 c1 c2 c3 (swap03 x) = qdiag c0 c1 c2 c3 x)
    (x y : C4) (hx : herm x = 1) (hy : herm y = 1) :
    qdiag c0 c1 c2 c3 x = qdiag c0 c1 c2 c3 y := by
  have hcoef := spin6_diagonal_quadratic_is_norm c0 c1 c2 c3 hcyc hswap
  have hc1 : c1 = c0 := hcoef.1.symm
  have hc2 : c2 = c0 := Eq.trans hcoef.2.1.symm hc1
  have hc3 : c3 = c0 := Eq.trans hcoef.2.2.symm hc2
  have hxq := qdiag_eq_scale c0 c1 c2 c3 hc1 hc2 hc3 x
  have hyq := qdiag_eq_scale c0 c1 c2 c3 hc1 hc2 hc3 y
  rw [hxq, hyq, hx, hy]

def qPlane (p q cross : Int) (x : C4) : Int :=
  p * gNorm x.z0 + q * gNorm x.z1 + cross * (x.z0.re * x.z1.re + x.z0.im * x.z1.im)

def planeVec (a b c d : Int) : C4 where
  z0 := { re := a, im := b }
  z1 := { re := c, im := d }
  z2 := { re := 0, im := 0 }
  z3 := { re := 0, im := 0 }

theorem q_10 (p q c : Int) : qPlane p q c (planeVec 1 0 0 0) = p := by
  unfold qPlane planeVec gNorm
  grind

theorem q_01 (p q c : Int) : qPlane p q c (planeVec 0 0 1 0) = q := by
  unfold qPlane planeVec gNorm
  grind

theorem q_11 (p q c : Int) : qPlane p q c (planeVec 1 0 1 0) = p + q + c := by
  unfold qPlane planeVec gNorm
  grind

theorem q_m11 (p q c : Int) : qPlane p q c (planeVec (-1) 0 1 0) = p + q + (-c) := by
  unfold qPlane planeVec gNorm
  grind

theorem rot_10 : rot90 (planeVec 1 0 0 0) = planeVec 0 0 1 0 := by
  unfold rot90 planeVec
  grind

theorem rot_11 : rot90 (planeVec 1 0 1 0) = planeVec (-1) 0 1 0 := by
  unfold rot90 planeVec
  grind

theorem spin6_plane_cross_term_vanishes
    (p q c : Int) (h : ∀ x, qPlane p q c (rot90 x) = qPlane p q c x) :
    p = q ∧ c = 0 := by
  have h1 := h (planeVec 1 0 0 0)
  rw [rot_10, q_01, q_10] at h1
  have h2 := h (planeVec 1 0 1 0)
  rw [rot_11, q_m11, q_11] at h2
  have hc : c = 0 := by
    have : c = -c := by grind
    exact two_c c this
  exact ⟨h1.symm, hc⟩

def lin8 (c0 d0 c1 d1 c2 d2 c3 d3 : Int) (x : C4) : Int :=
  c0 * x.z0.re + d0 * x.z0.im + c1 * x.z1.re + d1 * x.z1.im +
  c2 * x.z2.re + d2 * x.z2.im + c3 * x.z3.re + d3 * x.z3.im

theorem lin_eval (c0 d0 c1 d1 c2 d2 c3 d3 a b : Int) :
    lin8 c0 d0 c1 d1 c2 d2 c3 d3 (cAxis 0 a b) = c0 * a + d0 * b ∧
    lin8 c0 d0 c1 d1 c2 d2 c3 d3 (cAxis 1 a b) = c1 * a + d1 * b ∧
    lin8 c0 d0 c1 d1 c2 d2 c3 d3 (cAxis 2 a b) = c2 * a + d2 * b ∧
    lin8 c0 d0 c1 d1 c2 d2 c3 d3 (cAxis 3 a b) = c3 * a + d3 * b := by
  unfold lin8 cAxis
  grind

theorem phase_re0 (a : Int) : phaseI (cAxis 0 a 0) = cAxis 0 0 a := by
  unfold phaseI cAxis
  grind

theorem phase_im0 (a : Int) : phaseI (cAxis 0 0 a) = cAxis 0 (-a) 0 := by
  unfold phaseI cAxis
  grind

theorem phase_re1 (a : Int) : phaseI (cAxis 1 a 0) = cAxis 1 0 (-a) := by
  unfold phaseI cAxis
  grind

theorem phase_im1 (a : Int) : phaseI (cAxis 1 0 a) = cAxis 1 a 0 := by
  unfold phaseI cAxis
  grind

theorem cyc_re2 (a : Int) : cycle012 (cAxis 2 a 0) = cAxis 0 a 0 := by
  unfold cycle012 cAxis
  rfl

theorem cyc_im2 (a : Int) : cycle012 (cAxis 2 0 a) = cAxis 0 0 a := by
  unfold cycle012 cAxis
  rfl

theorem swap_re3 (a : Int) : swap03 (cAxis 3 a 0) = cAxis 0 a 0 := by
  unfold swap03 cAxis
  grind

theorem swap_im3 (a : Int) : swap03 (cAxis 3 0 a) = cAxis 0 0 a := by
  unfold swap03 cAxis
  grind

theorem spin6_no_linear_invariant
    (c0 d0 c1 d1 c2 d2 c3 d3 : Int)
    (hphase : ∀ x, lin8 c0 d0 c1 d1 c2 d2 c3 d3 (phaseI x) =
      lin8 c0 d0 c1 d1 c2 d2 c3 d3 x)
    (hcyc : ∀ x, lin8 c0 d0 c1 d1 c2 d2 c3 d3 (cycle012 x) =
      lin8 c0 d0 c1 d1 c2 d2 c3 d3 x)
    (hswap : ∀ x, lin8 c0 d0 c1 d1 c2 d2 c3 d3 (swap03 x) =
      lin8 c0 d0 c1 d1 c2 d2 c3 d3 x) :
    c0 = 0 ∧ d0 = 0 ∧ c1 = 0 ∧ d1 = 0 ∧ c2 = 0 ∧ d2 = 0 ∧ c3 = 0 ∧ d3 = 0 := by
  have p0 := hphase (cAxis 0 1 0)
  rw [phase_re0, (lin_eval c0 d0 c1 d1 c2 d2 c3 d3 0 1).1,
    (lin_eval c0 d0 c1 d1 c2 d2 c3 d3 1 0).1] at p0
  have p1 := hphase (cAxis 0 0 1)
  rw [phase_im0, (lin_eval c0 d0 c1 d1 c2 d2 c3 d3 (-1) 0).1,
    (lin_eval c0 d0 c1 d1 c2 d2 c3 d3 0 1).1] at p1
  have hz0 : c0 = 0 ∧ d0 = 0 := by grind
  have r1 := hphase (cAxis 1 1 0)
  rw [phase_re1, (lin_eval c0 d0 c1 d1 c2 d2 c3 d3 0 (-1)).2.1,
    (lin_eval c0 d0 c1 d1 c2 d2 c3 d3 1 0).2.1] at r1
  have i1 := hphase (cAxis 1 0 1)
  rw [phase_im1, (lin_eval c0 d0 c1 d1 c2 d2 c3 d3 1 0).2.1,
    (lin_eval c0 d0 c1 d1 c2 d2 c3 d3 0 1).2.1] at i1
  have hz1 : c1 = 0 ∧ d1 = 0 := by grind
  have c2r := hcyc (cAxis 2 1 0)
  rw [cyc_re2, (lin_eval c0 d0 c1 d1 c2 d2 c3 d3 1 0).1,
    (lin_eval c0 d0 c1 d1 c2 d2 c3 d3 1 0).2.2.1] at c2r
  have c2i := hcyc (cAxis 2 0 1)
  rw [cyc_im2, (lin_eval c0 d0 c1 d1 c2 d2 c3 d3 0 1).1,
    (lin_eval c0 d0 c1 d1 c2 d2 c3 d3 0 1).2.2.1] at c2i
  have hz2 : c2 = 0 ∧ d2 = 0 := by grind
  have s3r := hswap (cAxis 3 1 0)
  rw [swap_re3, (lin_eval c0 d0 c1 d1 c2 d2 c3 d3 1 0).1,
    (lin_eval c0 d0 c1 d1 c2 d2 c3 d3 1 0).2.2.2] at s3r
  have s3i := hswap (cAxis 3 0 1)
  rw [swap_im3, (lin_eval c0 d0 c1 d1 c2 d2 c3 d3 0 1).1,
    (lin_eval c0 d0 c1 d1 c2 d2 c3 d3 0 1).2.2.2] at s3i
  have hz3 : c3 = 0 ∧ d3 = 0 := by grind
  exact ⟨hz0.1, hz0.2, hz1.1, hz1.2, hz2.1, hz2.2, hz3.1, hz3.2⟩

theorem rot90_axis0 (a : Int) : rot90 (cAxis 0 a 0) = cAxis 1 a 0 := by
  simp [rot90, cAxis, Int.neg_zero]

theorem spin6_router_blind_on_axes
    (f : C4 → Int)
    (hphase : ∀ x, f (phaseI x) = f x)
    (hrot : ∀ x, f (rot90 x) = f x)
    (hcyc : ∀ x, f (cycle012 x) = f x)
    (hswap : ∀ x, f (swap03 x) = f x)
    (a : Int) :
    f (cAxis 0 a 0) = f (cAxis 0 0 a) ∧
    f (cAxis 0 a 0) = f (cAxis 0 (-a) 0) ∧
    f (cAxis 0 a 0) = f (cAxis 1 a 0) ∧
    f (cAxis 0 a 0) = f (cAxis 2 a 0) ∧
    f (cAxis 0 a 0) = f (cAxis 3 a 0) ∧
    f (cAxis 0 a 0) = f (cAxis 3 (-a) 0) := by
  have him : f (cAxis 0 0 a) = f (cAxis 0 a 0) := by
    have h := hphase (cAxis 0 a 0)
    rw [phase_re0] at h
    exact h
  have hneg : f (cAxis 0 (-a) 0) = f (cAxis 0 0 a) := by
    have h := hphase (cAxis 0 0 a)
    rw [phase_im0] at h
    exact h
  have h1 : f (cAxis 1 a 0) = f (cAxis 0 a 0) := by
    have h := hrot (cAxis 0 a 0)
    rw [rot90_axis0] at h
    exact h
  have h2 : f (cAxis 2 a 0) = f (cAxis 1 a 0) := by
    have h := hcyc (cAxis 1 a 0)
    rw [cyc_1] at h
    exact h
  have h3n : f (cAxis 3 (-a) 0) = f (cAxis 0 a 0) := by
    have h := hswap (cAxis 0 a 0)
    have hs : swap03 (cAxis 0 a 0) = cAxis 3 (-a) 0 := by
      simpa using swap_0 a 0
    rw [hs] at h
    exact h
  have h3 : f (cAxis 3 a 0) = f (cAxis 0 a 0) := by
    have h := hswap (cAxis 3 a 0)
    rw [swap_re3] at h
    exact h.symm
  exact ⟨him.symm, (hneg.trans him).symm, h1.symm, (h2.trans h1).symm, h3.symm, h3n.symm⟩

theorem spin6_pair_herm_not_norm :
    herm (cAxis 0 1 0) = 1 ∧ herm (cAxis 1 1 0) = 1 ∧
    hermRe (cAxis 0 1 0) (cAxis 0 1 0) = 1 ∧
    hermRe (cAxis 0 1 0) (cAxis 1 1 0) = 0 ∧
    hermRe (cAxis 0 1 0) (cAxis 0 1 0) ≠ hermRe (cAxis 0 1 0) (cAxis 1 1 0) := by
  have h : herm (cAxis 0 1 0) = 1 ∧ herm (cAxis 1 1 0) = 1 ∧
      hermRe (cAxis 0 1 0) (cAxis 0 1 0) = 1 ∧
      hermRe (cAxis 0 1 0) (cAxis 1 1 0) = 0 := by
    unfold herm hermRe cAxis gNorm
    grind
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, by
    rw [h.2.2.1, h.2.2.2]
    decide⟩

theorem spin6_rot90_squares_sign (a : Int) : rot90 (rot90 (cAxis 0 a 0)) = cAxis 0 (-a) 0 := by
  unfold rot90 cAxis
  grind
