import Init

/-!
Integer matrices with finite sums, circulant identities and block constructions.
The reversal in this file acts on column coordinates by i ↦ n - 1 - i.
The Legendre pair construction uses the normalization in which both sums are 1.
The block patterns follow Lemmas 1 and 2 at
https://www3.stat.sinica.edu.tw/ss_newpaper/SS-2024-0379_na.pdf#page=18
-/

namespace Weighing

def Sign (x : Int) : Prop := x = 1 ∨ x = -1

theorem sign_neg {x : Int} (hx : Sign x) : Sign (-x) := by
  rcases hx with h | h <;> rw [h] <;> simp [Sign]

theorem sign_sq {x : Int} (hx : Sign x) : x*x = 1 := by
  rcases hx with h | h <;> rw [h] <;> decide

def total : Nat → (Int → Int) → Int
  | 0, _ => 0
  | n+1, f => total n f + f n

theorem total_neg (n : Nat) (f : Int → Int) :
    total n (fun k => -f k) = -total n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih] <;> omega

theorem total_one (n : Nat) : total n (fun _ => 1) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih] <;> omega

abbrev Word := Int → Int
def Period (n : Nat) (a : Word) : Prop := ∀ k : Int, a (k+n) = a k
def shift (a : Word) (i : Nat) : Word := fun k => a (k+i)
def rev (n : Nat) (a : Word) : Word := fun k => a ((n : Int)-1-k)
def dot (n : Nat) (a b : Word) := total n (fun k => a k * b k)
def paf (n : Nat) (a : Word) (i : Nat) := dot n a (shift a i)

theorem telescope (n : Nat) (f : Word) :
    total n (fun k => f (k+1)) + f 0 = total n f + f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : ((n.succ : Nat) : Int) = (n : Int) + 1 := by omega
    simp only [total, e]
    omega

theorem shifted {n : Nat} {f : Word} (h : Period n f) (i : Nat) :
    total n (shift f i) = total n f := by
  induction i with
  | zero =>
    apply congrArg (total n)
    funext k
    simp [shift]
  | succ i ih =>
    have e : shift f (i+1) = fun k => shift f i (k+1) := by
      funext k
      unfold shift
      exact congrArg f (by omega)
    have t := telescope n (shift f i)
    have b : shift f i n = shift f i 0 := by
      unfold shift
      rw [Int.add_comm (n : Int), h i, Int.zero_add]
    rw [b, ih] at t
    rw [e]
    omega

theorem reversed (n : Nat) (f : Word) : total n (rev n f) = total n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    have e : rev (n+1) f = rev n (fun k => f (k+1)) := by
      funext k
      unfold rev
      exact congrArg f (by omega)
    have b : rev (n+1) f n = f 0 := by
      unfold rev
      exact congrArg f (by omega)
    rw [total, b, e, ih, telescope, total]

theorem dot_comm (n : Nat) (a b : Word) : dot n a b = dot n b a := by
  simp only [dot, Int.mul_comm]

theorem dot_rev (n : Nat) (a b : Word) :
    dot n (rev n a) (rev n b) = dot n a b :=
  reversed n (fun k => a k * b k)

theorem dot_sq (n : Nat) (a : Word) (h : ∀ k, Sign (a k)) : dot n a a = n := by
  have e : (fun k => a k * a k) = (fun _ : Int => (1 : Int)) :=
    funext (fun k => sign_sq (h k))
  rw [dot, e, total_one]

theorem dot_shift {n : Nat} {a : Word} (h : Period n a) {i j : Nat} (le : i ≤ j) :
    dot n (shift a i) (shift a j) = paf n a (j-i) := by
  let f : Word := fun k => a k * a (k + ((j-i : Nat) : Int))
  have hf : Period n f := by
    intro k
    unfold f
    rw [Int.add_right_comm k (n : Int), h k, h (k + ((j-i : Nat) : Int))]
  have e : (fun k => shift a i k * shift a j k) = shift f i := by
    funext k
    have t : k + (i : Int) + ((j-i : Nat) : Int) = k + j := by omega
    simp only [shift, f, t]
  rw [dot, e]
  exact shifted hf i

theorem cross {n : Nat} {a b : Word} (ha : Period n a) (hb : Period n b) (i j : Nat) :
    dot n (shift a i) (rev n (shift b j)) =
    dot n (shift b i) (rev n (shift a j)) := by
  let f : Word := fun k => a k * b ((n : Int)-1-k+i+j)
  have ph : Period n f := by
    intro k
    have eq : (n : Int)-1-k+i+j = ((n : Int)-1-(k+n)+i+j)+n := by omega
    unfold f
    rw [ha k, eq, hb ((n : Int)-1-(k+n)+i+j)]
  have e : (fun k => shift a i k * rev n (shift b j) k) = shift f i := by
    funext k
    have t : (n : Int)-1-(k+i)+i+j = (n : Int)-1-k+j := by omega
    simp only [shift, rev, f, t]
  have d : (fun k => shift b i k * rev n (shift a j) k) =
      rev n (shift f j) := by
    funext k
    have t : (n : Int)-1-((n : Int)-1-k+j)+i+j = k+i := by omega
    simp only [shift, rev, f, t, Int.mul_comm]
  unfold dot
  rw [e, d, reversed, shifted ph, shifted ph]

structure Legendre (n : Nat) (a b : Word) : Prop where
  pa : Period n a
  pb : Period n b
  sa : ∀ k, Sign (a k)
  sb : ∀ k, Sign (b k)
  ua : total n a = 1
  ub : total n b = 1
  corr : ∀ i : Nat, 0 < i → i < n → paf n a i + paf n b i = -2

variable {n : Nat} {a b : Word}

theorem legendre_dot (h : Legendre n a b) (i j : Fin n) :
    dot n (shift a i.val) (shift a j.val) + dot n (shift b i.val) (shift b j.val) =
    if i = j then 2*(n : Int) else -2 := by
  by_cases e : i = j
  · subst j
    rw [ite_eq_left rfl, dot_sq n (shift a i.val) (fun k => h.sa (k+i.val)),
        dot_sq n (shift b i.val) (fun k => h.sb (k+i.val))]
    omega
  rw [ite_eq_right e]
  have ne : i.val ≠ j.val := fun he => e (Fin.ext he)
  by_cases l : i.val ≤ j.val
  · rw [dot_shift h.pa l, dot_shift h.pb l]
    exact h.corr _ (by omega) (by omega)
  · have r : j.val ≤ i.val := by omega
    rw [dot_comm n (shift a i.val), dot_comm n (shift b i.val),
        dot_shift h.pa r, dot_shift h.pb r]
    exact h.corr _ (by omega) (by omega)

/-- Two single columns followed by two blocks of n columns. -/
structure Row where
  u : Int
  v : Int
  l : Word
  r : Word

def Row.binary (x : Row) : Prop :=
  Sign x.u ∧ Sign x.v ∧ (∀ k, Sign (x.l k)) ∧ (∀ k, Sign (x.r k))

def prod (n : Nat) (x y : Row) :=
  x.u*y.u + x.v*y.v + dot n x.l y.l + dot n x.r y.r

theorem prod_comm (m : Nat) (x y : Row) : prod m x y = prod m y x := by
  unfold prod
  rw [Int.mul_comm x.u, Int.mul_comm x.v, dot_comm m x.l, dot_comm m x.r]

def unitWord : Word := fun _ => 1
def minus (f : Word) : Word := fun k => -f k

theorem dot_minus_l (m : Nat) (f g : Word) : dot m (minus f) g = -dot m f g := by
  simp only [dot, minus, Int.neg_mul, total_neg]

theorem dot_minus_r (m : Nat) (f g : Word) : dot m f (minus g) = -dot m f g := by
  simp only [dot, minus, Int.mul_neg, total_neg]

theorem dot_unit (m : Nat) (f : Word) : dot m unitWord f = total m f := by
  simp [dot, unitWord]

inductive Idx (m : Nat) where
  | p | q | x (i : Fin m) | y (i : Fin m)
  deriving DecidableEq

def border (m : Nat) (f g : Word) : Idx m → Row
  | .p => ⟨1,1,minus unitWord,minus unitWord⟩
  | .q => ⟨1,-1,minus unitWord,unitWord⟩
  | .x i => ⟨1,1,shift f i.val,shift g i.val⟩
  | .y i => ⟨1,-1,rev m (shift g i.val),minus (rev m (shift f i.val))⟩

theorem border_binary (h : Legendre n a b) (i : Idx n) :
    (border n a b i).binary := by
  have one : Sign 1 := Or.inl rfl
  have neg : Sign (-1) := Or.inr rfl
  cases i with
  | p => exact ⟨one,one,fun _ => neg,fun _ => neg⟩
  | q => exact ⟨one,neg,fun _ => neg,fun _ => one⟩
  | x i => exact ⟨one,one,fun k => h.sa (k+i.val),fun k => h.sb (k+i.val)⟩
  | y i => exact ⟨one,neg,fun k => h.sb ((n : Int)-1-k+i.val),
      fun k => sign_neg (h.sa ((n : Int)-1-k+i.val))⟩

theorem border_cross (h : Legendre n a b) (i j : Fin n) :
    prod n (border n a b (.x i)) (border n a b (.y j)) = 0 := by
  simp only [prod, border, dot_minus_r, cross h.pa h.pb, Int.one_mul]
  omega

def BlockHadamard (m : Nat) (rows : Idx m → Row) : Prop :=
  (∀ i, (rows i).binary) ∧
  ∀ i j, prod m (rows i) (rows j) = if i = j then 2*(m : Int)+2 else 0

theorem legendre_hadamard (h : Legendre n a b) : BlockHadamard n (border n a b) := by
  refine ⟨border_binary h, ?_⟩
  have u : total n unitWord = n := total_one n
  intro i j
  cases i with
  | p =>
    cases j <;> simp [prod, border, dot_minus_l, dot_minus_r, dot_unit, u,
      reversed, shifted h.pa, shifted h.pb, h.ua, h.ub] <;> omega
  | q =>
    cases j <;> simp [prod, border, dot_minus_l, dot_minus_r, dot_unit, u,
      reversed, shifted h.pa, shifted h.pb, h.ua, h.ub] <;> omega
  | x i =>
    cases j with
    | p | q =>
      rw [prod_comm]
      simp [prod, border, dot_minus_l, dot_unit, shifted h.pa,
        shifted h.pb, h.ua, h.ub] <;> omega
    | x j =>
      have e := legendre_dot h i j
      by_cases he : i = j <;> simp [prod, border, he] at e ⊢ <;> omega
    | y j => simpa using border_cross h i j
  | y i =>
    cases j with
    | p | q =>
      rw [prod_comm]
      simp [prod, border, dot_minus_l, dot_minus_r, dot_unit, reversed,
        shifted h.pa, shifted h.pb, h.ua, h.ub] <;> omega
    | x j =>
      rw [prod_comm]
      simpa using border_cross h j i
    | y j =>
      have e := legendre_dot h i j
      by_cases he : i = j <;>
        simp [prod, border, he, dot_minus_l, dot_minus_r, dot_rev] at e ⊢ <;> omega

/-! Square integer matrices. All scalar sums in a block product use Fin n once. -/

def partialSum (f : Fin n → Int) : (m : Nat) → m ≤ n → Int
  | 0, _ => 0
  | m+1, hm => partialSum f m (by omega) + f ⟨m,hm⟩

def sum (f : Fin n → Int) := partialSum f n (Nat.le_refl n)

theorem sum_total (f : Fin n → Int) (g : Word) (h : ∀ i, f i = g i.val) :
    sum f = total n g := by
  have H (m : Nat) (hm : m ≤ n) : partialSum f m hm = total m g := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [partialSum, ih, total, h]
  exact H n (Nat.le_refl n)

theorem sum_scale (f : Fin n → Int) (z : Int) :
    sum (fun i => z * f i) = z * sum f := by
  have H (m : Nat) (hm : m ≤ n) :
      partialSum (fun i => z * f i) m hm = z * partialSum f m hm := by
    induction m with
    | zero => simp [partialSum]
    | succ m ih => rw [partialSum, ih, partialSum, Int.mul_add]
  exact H n (Nat.le_refl n)

theorem sum_scale_r (f : Fin n → Int) (z : Int) :
    sum (fun i => f i * z) = sum f * z := by
  simp only [Int.mul_comm _ z, sum_scale]

theorem sum_plus (f g : Fin n → Int) :
    sum (fun i => f i + g i) = sum f + sum g := by
  have H (m : Nat) (hm : m ≤ n) :
      partialSum (fun i => f i + g i) m hm = partialSum f m hm + partialSum g m hm := by
    induction m with
    | zero => rfl
    | succ m ih => simp only [partialSum, ih] <;> omega
  exact H n (Nat.le_refl n)

theorem sum_zero : sum (fun _ : Fin n => 0) = 0 := by
  simpa using sum_scale (fun _ : Fin n => 1) 0

theorem sum_neg (f : Fin n → Int) : sum (fun i => -f i) = -sum f := by
  simpa using sum_scale f (-1)

theorem sum_exchange (f : Fin n → Fin n → Int) :
    sum (fun i => sum (f i)) = sum (fun j => sum (fun i => f i j)) := by
  have H (m : Nat) (hm : m ≤ n) :
      partialSum (fun i => sum (f i)) m hm =
      sum (fun j => partialSum (fun i => f i j) m hm) := by
    induction m with
    | zero => simp [partialSum, sum_zero]
    | succ m ih => simp only [partialSum, ih, sum_plus]
  exact H n (Nat.le_refl n)

def delta (i j : Fin n) : Int := if i = j then 1 else 0

theorem sum_delta (i : Fin n) (f : Fin n → Int) :
    sum (fun k => delta i k * f k) = f i := by
  have H (m : Nat) (hm : m ≤ n) :
      partialSum (fun k => delta i k * f k) m hm =
      if i.val < m then f i else 0 := by
    induction m with
    | zero => simp [partialSum]
    | succ m ih =>
      rw [partialSum, ih]
      by_cases e : i = (⟨m,hm⟩ : Fin n)
      · subst i
        simp [delta]
      · have ne : i.val ≠ m := fun h => e (Fin.ext h)
        have s : i.val < m + 1 ↔ i.val < m := by omega
        simp [delta, e, s]
  simpa [sum, i.isLt] using H n (Nat.le_refl n)

abbrev Mat (m : Nat) := Fin m → Fin m → Int
def tr (A : Mat n) : Mat n := fun i j => A j i
def neg (A : Mat n) : Mat n := fun i j => -A i j
def mm (A B : Mat n) : Mat n := fun i j => sum (fun k => A i k * B k j)
infixl:70 " ⬝ " => mm

theorem tr_tr (A : Mat n) : tr (tr A) = A := rfl

theorem tr_mul (A B : Mat n) : tr (A ⬝ B) = tr B ⬝ tr A := by
  funext i j
  simp only [tr, mm, Int.mul_comm]

theorem assoc (A B C : Mat n) : (A ⬝ B) ⬝ C = A ⬝ (B ⬝ C) := by
  funext i j
  unfold mm
  simp only [← sum_scale_r, ← sum_scale, Int.mul_assoc]
  exact sum_exchange (fun k l => A i l * (B l k * C k j))

theorem id_mul (A : Mat n) : delta ⬝ A = A := by
  funext i j
  exact sum_delta i (fun k => A k j)

theorem mul_id (A : Mat n) : A ⬝ delta = A := by
  have h : tr (delta (n := n)) = delta := by
    funext i j
    simp only [tr, delta, eq_comm]
  have t := congrArg tr (id_mul (tr A))
  rwa [tr_mul, tr_tr, h] at t

/-! Translation, reflection and circulants. -/

theorem translated (ha : Period n a) (d : Int) :
    total n (fun k => a (k+d)) = total n a := by
  by_cases h : 0 ≤ d
  · have e : shift a d.toNat = fun k => a (k+d) := by
      funext k
      exact congrArg a (by omega)
    rw [← e, shifted ha]
  · let g : Word := fun k => a (k+d)
    have hg : Period n g := by
      intro k
      unfold g
      rw [Int.add_right_comm, ha]
    have e : shift g (-d).toNat = a := by
      funext k
      unfold shift g
      exact congrArg a (by omega)
    have t := shifted hg (-d).toNat
    rw [e] at t
    exact t.symm

theorem reflected (ha : Period n a) (d : Int) :
    total n (fun k => a (d-k)) = total n a := by
  let g : Word := fun k => a (k + (d-n+1))
  have e : (fun k => a (d-k)) = rev n g := by
    funext k
    unfold rev g
    exact congrArg a (by omega)
  rw [e, reversed]
  exact translated ha _

def circ (n : Nat) (a : Word) : Mat n := fun i j => a ((j.val : Int) - i.val)

theorem circ_product (i j : Fin n) :
    (circ n a ⬝ circ n b) i j =
    total n (fun k => a (k - i.val) * b (j.val - k)) :=
  sum_total _ _ (fun _ => rfl)

theorem circ_comm (ha : Period n a) (hb : Period n b) :
    circ n a ⬝ circ n b = circ n b ⬝ circ n a := by
  funext i j
  rw [circ_product, circ_product]
  let f : Word := fun k => a (k - i.val) * b (j.val - k)
  have hf : Period n f := by
    intro k
    have e : k+n-i.val = k-i.val+n := by omega
    have t : (j.val : Int)-k = j.val-(k+n)+n := by omega
    unfold f
    rw [e, ha, t, hb]
  have e : (fun k : Int => b (k - i.val) * a (j.val - k)) =
      fun k => f (i.val + (j.val : Int) - k) := by
    funext k
    unfold f
    rw [Int.mul_comm]
    congr 2 <;> omega
  rw [e, reflected hf]

def dual (f : Word) : Word := fun k => f (-k)

theorem dual_period (ha : Period n a) : Period n (dual a) := by
  intro k
  have e : -k = -(k+n)+n := by omega
  unfold dual
  rw [e, ha]

theorem tr_circ (a : Word) : tr (circ n a) = circ n (dual a) := by
  funext i j
  unfold tr circ dual
  exact congrArg a (by omega)

theorem circ_paf_of_le (ha : Period n a) {i j : Fin n} (h : i.val ≤ j.val) :
    (circ n a ⬝ tr (circ n a)) i j = paf n a (j.val-i.val) := by
  let f : Word := fun k => a k * a (k + ((j.val-i.val : Nat) : Int))
  have hf : Period n f := by
    intro k
    unfold f
    rw [Int.add_right_comm k (n : Int), ha, ha]
  have e : (circ n a ⬝ tr (circ n a)) i j =
      total n (fun k => f (k + -(j.val : Int))) := by
    apply sum_total
    intro k
    unfold circ tr f
    rw [Int.mul_comm]
    congr 2 <;> omega
  rw [e, translated hf]
  rfl

/-- Row i and row j have scalar product equal to the autocorrelation at their distance. -/
theorem circulant_gram (ha : Period n a) (i j : Fin n) :
    (circ n a ⬝ tr (circ n a)) i j = paf n a ((i.val-j.val)+(j.val-i.val)) := by
  by_cases le : i.val ≤ j.val
  · rw [circ_paf_of_le ha le]
    congr 1
    omega
  · have e : (circ n a ⬝ tr (circ n a)) i j = (circ n a ⬝ tr (circ n a)) j i := by
      simp only [mm, tr, Int.mul_comm]
    rw [e, circ_paf_of_le ha (by omega)]
    congr 1
    omega

def back (i : Fin n) : Fin n := ⟨n-1-i.val,by omega⟩

def reversal (n : Nat) : Mat n := fun i j => delta (back i) j

theorem back_back (i : Fin n) : back (back i) = i := by
  apply Fin.ext
  simp only [back]
  omega

theorem tr_reversal : tr (reversal n) = reversal n := by
  funext i j
  have e : back j = i ↔ back i = j := by
    constructor <;> intro h <;> rw [← h, back_back]
  simp only [tr, reversal, delta, e]

theorem reversal_left (A : Mat n) (i j : Fin n) :
    (reversal n ⬝ A) i j = A (back i) j :=
  sum_delta (back i) (fun k => A k j)

theorem reversal_right (A : Mat n) (i j : Fin n) :
    (A ⬝ reversal n) i j = A i (back j) := by
  change tr (A ⬝ reversal n) j i = _
  rw [tr_mul, tr_reversal, reversal_left]
  rfl

theorem reversal_sq : reversal n ⬝ reversal n = delta := by
  funext i j
  rw [reversal_left]
  simp only [reversal, back_back]

theorem circ_reversal (a : Word) :
    circ n a ⬝ reversal n = reversal n ⬝ tr (circ n a) := by
  funext i j
  rw [reversal_left, reversal_right]
  simp only [circ, tr, back]
  exact congrArg a (by omega)

/-! Block product reductions. The assumptions hold for every family of circulants. -/

variable {T : Type} {A : T → Mat n} {R : Mat n}

structure Compatible (A : T → Mat n) (R : Mat n) : Prop where
  symm : tr R = R
  invol : R ⬝ R = delta
  turn : ∀ s, A s ⬝ R = R ⬝ tr (A s)
  comm : ∀ s t, A s ⬝ A t = A t ⬝ A s
  mixed : ∀ s t, tr (A s) ⬝ A t = A t ⬝ tr (A s)

theorem compatible_circulants (f : T → Word) (hp : ∀ t, Period n (f t)) :
    Compatible (fun t => circ n (f t)) (reversal n) where
  symm := tr_reversal
  invol := reversal_sq
  turn t := circ_reversal _
  comm s t := circ_comm (hp s) (hp t)
  mixed s t := by
    rw [tr_circ]
    exact circ_comm (dual_period (hp s)) (hp t)

/-- The contribution of a column block to a product of two block rows. -/
def pair (X Y : Mat n) : Mat n := X ⬝ tr Y

theorem pair_neg_left (X Y : Mat n) (i j : Fin n) :
    pair (neg X) Y i j = -pair X Y i j := by
  simp only [pair, mm, neg, Int.neg_mul, sum_neg]

theorem pair_neg_right (X Y : Mat n) (i j : Fin n) :
    pair X (neg Y) i j = -pair X Y i j := by
  simp only [pair, mm, neg, tr, Int.mul_neg, sum_neg]

namespace Compatible
variable (H : Compatible A R)
include H

theorem turnT (s : T) : tr (A s) ⬝ R = R ⬝ A s := by
  calc
    tr (A s) ⬝ R = R ⬝ (R ⬝ tr (A s)) ⬝ R := by rw [← assoc, H.invol, id_mul]
    _ = R ⬝ A s := by rw [← H.turn, assoc, assoc, H.invol, mul_id]

theorem commT (s t : T) : tr (A s) ⬝ tr (A t) = tr (A t) ⬝ tr (A s) := by
  rw [← tr_mul, ← tr_mul, H.comm s t]

theorem plain_R (s t : T) :
    pair (A s) (A t ⬝ R) = pair (A t ⬝ R) (A s) := by
  rw [pair, pair, tr_mul, H.symm, ← H.turn t, ← assoc, H.comm s t,
      assoc, H.turn s, ← assoc]

theorem plain_TR (s t : T) :
    pair (A s) (tr (A t) ⬝ R) = pair (tr (A t) ⬝ R) (A s) := by
  rw [pair, pair, tr_mul, H.symm, tr_tr, ← H.turnT t, ← assoc, ← H.mixed,
      assoc, H.turn s, ← assoc]

theorem cancel_R (X Y : Mat n) : pair (X ⬝ R) (Y ⬝ R) = pair X Y := by
  rw [pair, tr_mul, H.symm, ← assoc, assoc X R, H.invol, mul_id]
  rfl

theorem TR_TR (s t : T) :
    pair (tr (A s)) (tr (A t)) = pair (A t) (A s) := by
  rw [pair, tr_tr, H.mixed]
  rfl

end Compatible

theorem pair_trans_right (X Y : Mat n) : pair X (tr Y) = X ⬝ Y := rfl
theorem pair_trans_left (X Y : Mat n) : pair (tr X) Y = tr X ⬝ tr Y := rfl

/-! Goethals-Seidel array. -/

inductive Four where
  | a | b | c | d
  deriving DecidableEq

def row4 (A B C D : Mat n) : Four → Mat n
  | .a => A
  | .b => B
  | .c => C
  | .d => D

def gs (A : Four → Mat n) (R : Mat n) : Four → Four → Mat n
  | .a => row4 (A .a) (A .b ⬝ R) (A .c ⬝ R) (A .d ⬝ R)
  | .b => row4 (neg (A .b ⬝ R)) (A .a) (tr (A .d) ⬝ R) (neg (tr (A .c) ⬝ R))
  | .c => row4 (neg (A .c ⬝ R)) (neg (tr (A .d) ⬝ R)) (A .a) (tr (A .b) ⬝ R)
  | .d => row4 (neg (A .d ⬝ R)) (tr (A .c) ⬝ R) (neg (tr (A .b) ⬝ R)) (A .a)

def gram4 (M : Four → Four → Mat n) (p q : Four) (i j : Fin n) : Int :=
  let g := fun k => pair (M p k) (M q k) i j
  g .a + g .b + g .c + g .d

def diagonal4 (A : Four → Mat n) (i j : Fin n) : Int :=
  let g := fun k => pair (A k) (A k) i j
  g .a + g .b + g .c + g .d

theorem goethals_seidel {F : Four → Mat n} (H : Compatible F R)
    (p q : Four) (i j : Fin n) :
    gram4 (gs F R) p q i j = if p = q then diagonal4 F i j else 0 := by
  cases p <;> cases q <;>
    simp [gram4, diagonal4, gs, row4, pair_neg_left, pair_neg_right,
      H.plain_R, H.plain_TR, H.cancel_R, H.TR_TR] <;>
    (try simp only [pair_trans_right, pair_trans_left, H.comm, H.commT]) <;> omega

/-! Kharaghani array. Adjacent block rows test the sum of the four
    skew parts. These are exactly the additional off-diagonal conditions. -/

inductive Eight where
  | a | b | c | d | e | f | g | h
  deriving DecidableEq

def row8 (A B C D E F G H : Mat n) : Eight → Mat n
  | .a => A
  | .b => B
  | .c => C
  | .d => D
  | .e => E
  | .f => F
  | .g => G
  | .h => H

def kharaghani (A : Eight → Mat n) (R : Mat n) : Eight → Eight → Mat n
  | .a => row8 (A .a) (A .b) (A .d ⬝ R) (A .c ⬝ R)
      (A .f ⬝ R) (A .e ⬝ R) (A .h ⬝ R) (A .g ⬝ R)
  | .b => row8 (neg (A .b)) (A .a) (A .c ⬝ R) (neg (A .d ⬝ R))
      (A .e ⬝ R) (neg (A .f ⬝ R)) (A .g ⬝ R) (neg (A .h ⬝ R))
  | .c => row8 (neg (A .d ⬝ R)) (neg (A .c ⬝ R)) (A .a) (A .b)
      (neg (tr (A .h) ⬝ R)) (tr (A .g) ⬝ R) (tr (A .f) ⬝ R) (neg (tr (A .e) ⬝ R))
  | .d => row8 (neg (A .c ⬝ R)) (A .d ⬝ R) (neg (A .b)) (A .a)
      (tr (A .g) ⬝ R) (tr (A .h) ⬝ R) (neg (tr (A .e) ⬝ R)) (neg (tr (A .f) ⬝ R))
  | .e => row8 (neg (A .f ⬝ R)) (neg (A .e ⬝ R)) (tr (A .h) ⬝ R) (neg (tr (A .g) ⬝ R))
      (A .a) (A .b) (neg (tr (A .d) ⬝ R)) (tr (A .c) ⬝ R)
  | .f => row8 (neg (A .e ⬝ R)) (A .f ⬝ R) (neg (tr (A .g) ⬝ R)) (neg (tr (A .h) ⬝ R))
      (neg (A .b)) (A .a) (tr (A .c) ⬝ R) (tr (A .d) ⬝ R)
  | .g => row8 (neg (A .h ⬝ R)) (neg (A .g ⬝ R)) (neg (tr (A .f) ⬝ R)) (tr (A .e) ⬝ R)
      (tr (A .d) ⬝ R) (neg (tr (A .c) ⬝ R)) (A .a) (A .b)
  | .h => row8 (neg (A .g ⬝ R)) (A .h ⬝ R) (tr (A .e) ⬝ R) (tr (A .f) ⬝ R)
      (neg (tr (A .c) ⬝ R)) (neg (tr (A .d) ⬝ R)) (neg (A .b)) (A .a)

def gram8 (M : Eight → Eight → Mat n) (p q : Eight) (i j : Fin n) : Int :=
  let g := fun k => pair (M p k) (M q k) i j
  g .a + g .b + g .c + g .d + g .e + g .f + g .g + g .h

def diagonal8 (A : Eight → Mat n) (i j : Fin n) : Int :=
  let g := fun k => pair (A k) (A k) i j
  g .a + g .b + g .c + g .d + g .e + g .f + g .g + g .h

def defect (A : Eight → Mat n) (i j : Fin n) : Int :=
  let d := fun s t => pair (A s) (A t) i j - pair (A t) (A s) i j
  d .a .b + d .c .d + d .e .f + d .g .h

def Amicable (A : Eight → Mat n) : Prop := ∀ i j, defect A i j = 0

def residual (z : Int) : Eight → Eight → Int
  | .a, .b | .c, .d | .e, .f | .g, .h => -z
  | .b, .a | .d, .c | .f, .e | .h, .g => z
  | _, _ => 0

set_option maxHeartbeats 4000000 in
theorem kharaghani_gram {F : Eight → Mat n} (H : Compatible F R)
    (p q : Eight) (i j : Fin n) :
    gram8 (kharaghani F R) p q i j =
    if p = q then diagonal8 F i j else residual (defect F i j) p q := by
  cases p <;> cases q <;>
    simp [gram8, diagonal8, residual, defect, kharaghani, row8, pair_neg_left,
      pair_neg_right, H.plain_R, H.plain_TR, H.cancel_R, H.TR_TR] <;>
    (try simp only [pair_trans_right, pair_trans_left, H.comm, H.commT]) <;> omega

theorem kharaghani_iff {F : Eight → Mat n} (H : Compatible F R) :
    (∀ p q i j, gram8 (kharaghani F R) p q i j =
         if p = q then diagonal8 F i j else 0) ↔ Amicable F := by
  constructor
  · intro h i j
    have t := h .b .a i j
    rw [kharaghani_gram H] at t
    exact t
  · intro h p q i j
    have e : residual 0 p q = 0 := by cases p <;> cases q <;> rfl
    rw [kharaghani_gram H, h i j, e]

/-! Sequence criteria. A row index is a block number and a coordinate.
    The single condition at distance 0 records the weight. -/

def fourSum (f : Four → Int) :=
  f .a + f .b + f .c + f .d

def eightSum (f : Eight → Int) :=
  f .a + f .b + f .c + f .d + f .e + f .f + f .g + f .h

def Complementary (n : Nat) (agg : (T → Int) → Int) (f : T → Word) (w : Int) : Prop :=
  ∀ d : Nat, d < n → agg (fun t => paf n (f t) d) = if d = 0 then w else 0

def Ternary (x : Int) : Prop := x = 0 ∨ Sign x

theorem ternary_neg {x : Int} (h : Ternary x) : Ternary (-x) := by
  rcases h with e | s
  · exact Or.inl (by omega)
  · exact Or.inr (sign_neg s)

theorem paf_diagonal (f : T → Word) (agg : (T → Int) → Int) (w : Int)
    (hp : ∀ s, Period n (f s)) (hc : Complementary n agg f w) (i j : Fin n) :
    agg (fun t => pair (circ n (f t)) (circ n (f t)) i j) =
      if i = j then w else 0 := by
  let d := (i.val - j.val) + (j.val - i.val)
  have e : (fun t => pair (circ n (f t)) (circ n (f t)) i j) =
      fun t => paf n (f t) d := funext (fun t => circulant_gram (hp t) i j)
  have hd : d = 0 ↔ i = j := by unfold d; omega
  rw [e, hc d (by unfold d; omega)]
  simp only [hd]

theorem goethals_seidel_paf (f : Four → Word) (w : Int)
    (hp : ∀ s, Period n (f s)) (ht : ∀ s k, Ternary (f s k))
    (hc : Complementary n fourSum f w) :
    let M := gs (fun t => circ n (f t)) (reversal n)
    (∀ p q i j, Ternary (M p q i j)) ∧
    (∀ p q i j, gram4 M p q i j = if (p,i) = (q,j) then w else 0) := by
  constructor
  · intro p q i j
    cases p <;> cases q <;> simp only [gs, row4, neg, reversal_right, tr, circ] <;>
      first | exact ht _ _ | exact ternary_neg (ht _ _)
  · intro p q i j
    have e : diagonal4 (fun t => circ n (f t)) i j = if i = j then w else 0 :=
      paf_diagonal f fourSum w hp hc i j
    rw [goethals_seidel (compatible_circulants f hp), e]
    by_cases h : p = q <;> simp [h]

theorem kharaghani_paf (f : Eight → Word) (w : Int)
    (hp : ∀ s, Period n (f s)) (ht : ∀ s k, Ternary (f s k))
    (hc : Complementary n eightSum f w) (ha : Amicable (fun t => circ n (f t))) :
    let M := kharaghani (fun t => circ n (f t)) (reversal n)
    (∀ p q i j, Ternary (M p q i j)) ∧
    (∀ p q i j, gram8 M p q i j = if (p,i) = (q,j) then w else 0) := by
  constructor
  · intro p q i j
    cases p <;> cases q <;> simp only [kharaghani, row8, neg, reversal_right, tr, circ] <;>
      first | exact ht _ _ | exact ternary_neg (ht _ _)
  · intro p q i j
    have e : diagonal8 (fun t => circ n (f t)) i j = if i = j then w else 0 :=
      paf_diagonal f eightSum w hp hc i j
    rw [(kharaghani_iff (compatible_circulants f hp)).mpr ha, e]
    by_cases h : p = q <;> simp [h]

/-! The search pattern permits two nonsymmetric words. Only their sum must
be symmetric. The second and fourth blocks are equal. -/
theorem paired_sum_amicable {F : Eight → Mat n} (H : Compatible F R)
    (same : F .d = F .b)
    (evenSum : ∀ i j, F .a j i + F .c j i = F .a i j + F .c i j)
    (hb : tr (F .b) = F .b)
    (he : tr (F .e) = F .e) (hf : tr (F .f) = F .f)
    (hg : tr (F .g) = F .g) (hh : tr (F .h) = F .h) :
    Amicable F := by
  intro i j
  have cancel :
      (F .b ⬝ tr (F .a)) i j + (F .b ⬝ tr (F .c)) i j =
      (F .b ⬝ F .a) i j + (F .b ⬝ F .c) i j := by
    simp only [mm, tr, ← sum_plus, ← Int.mul_add]
    exact congrArg sum (funext (fun k => congrArg (fun z => F .b i k * z) (evenSum k j)))
  simp only [defect, pair, same, hb, he, hf, hg, hh]
  rw [H.comm .a .b, H.comm .c .b, H.comm .e .f, H.comm .g .h]
  omega

/-! An exact three-coordinate counterexample to omitting amicability. -/
namespace Counterexample

def words : Eight → Word
  | .a => fun k => if k % 3 = 0 then 1 else 0
  | .b => fun k => if k % 3 = 1 then 1 else 0
  | _ => fun _ => 0

def blocks (s : Eight) := circ 3 (words s)

theorem periodic (s : Eight) : Period 3 (words s) := by
  intro k
  cases s <;> simp [words] <;> omega

theorem ternary (s : Eight) (k : Int) : Ternary (words s k) := by
  cases s <;> simp [words, Ternary, Sign] <;> omega

theorem complementary : Complementary 3 eightSum words 2 := by
  intro d hd
  have e : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases e with h | h | h <;> subst d <;> decide

theorem compatible : Compatible blocks (reversal 3) :=
  compatible_circulants words periodic

theorem diagonal : ∀ i j, diagonal8 blocks i j = if i = j then 2 else 0 := by
  decide

theorem off_diagonal : gram8 (kharaghani blocks (reversal 3)) .a .b 0 1 = 1 := by
  rw [kharaghani_gram compatible]
  decide

theorem fails : ¬Amicable blocks := by
  intro h
  have e := (kharaghani_iff compatible).mpr h .a .b 0 1
  rw [off_diagonal] at e
  contradiction
end Counterexample

end Weighing
