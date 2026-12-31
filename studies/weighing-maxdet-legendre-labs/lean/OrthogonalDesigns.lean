import Init

/-! Lean 4.37.1, pure Init. Integer Gram and Laurent coefficient identities. -/
namespace OrthogonalDesigns

def Sign (x : Int) : Prop := x = 1 ∨ x = -1
def Ternary (x : Int) : Prop := x = 0 ∨ Sign x

theorem sign_mul {x y : Int} (hx : Sign x) (hy : Sign y) : Sign (x*y) := by
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy] <;> simp [Sign]

theorem sign_neg {x : Int} (hx : Sign x) : Sign (-x) := by
  rcases hx with h | h <;> rw [h] <;> simp [Sign]

theorem sign_sq {x : Int} (hx : Sign x) : x*x = 1 := by
  rcases hx with h | h <;> rw [h] <;> decide

theorem ternary_mul {x y : Int} (hx : Ternary x) (hy : Ternary y) :
    Ternary (x*y) := by
  rcases hx with h | h
  · exact Or.inl (by rw [h, Int.zero_mul])
  rcases hy with k | k
  · exact Or.inl (by rw [k, Int.mul_zero])
  · exact Or.inr (sign_mul h k)

def total : Nat → (Int → Int) → Int
  | 0, _ => 0
  | n+1, f => total n f + f n

theorem total_add (n : Nat) (f g : Int → Int) :
    total n (fun k => f k + g k) = total n f + total n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih] <;> omega

theorem total_neg (n : Nat) (f : Int → Int) :
    total n (fun k => -f k) = -total n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih] <;> omega

theorem total_one (n : Nat) : total n (fun _ => 1) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih] <;> omega

/-- Supply a column enumeration, e.g. the list of all indices, each once. -/
structure Enumeration (I : Type) where
  size : Nat
  sum : (I → Int) → Int
  count : sum (fun _ => 1) = size
  scale : ∀ (x : Int) (f : I → Int), sum (fun i => x * f i) = x * sum f

variable {I J : Type}

def listSum (f : I → Int) : List I → Int
  | [] => 0
  | i :: t => f i + listSum f t

def enumerate (xs : List I) : Enumeration I where
  size := xs.length
  sum f := listSum f xs
  count := by
    induction xs with
    | nil => rfl
    | cons i t ih => simp only [listSum, List.length_cons, ih] <;> omega
  scale x f := by
    induction xs with
    | nil => simp [listSum]
    | cons i t ih => simp only [listSum, ih, Int.mul_add]

def grid (s : Enumeration I) (t : Enumeration J) : Enumeration (I × J) where
  size := s.size * t.size
  sum f := s.sum (fun i => t.sum (fun j => f (i,j)))
  count := by
    have h := s.scale (t.size : Int) (fun _ => 1)
    simp only [Int.mul_one, s.count] at h
    simp only [t.count, h]
    exact Int.mul_comm (t.size : Int) (s.size : Int)
  scale x f := by simp only [t.scale, s.scale]

def Gram (s : Enumeration I) (M : I → I → Int) (i j : I) : Int :=
  s.sum (fun k => M i k * M j k)

def Weighing [DecidableEq I] (s : Enumeration I) (w : Int) (M : I → I → Int) : Prop :=
  (∀ i j, Ternary (M i j)) ∧ ∀ i j, Gram s M i j = if i = j then w else 0

def Hadamard [DecidableEq I] (s : Enumeration I) (M : I → I → Int) : Prop :=
  (∀ i j, Sign (M i j)) ∧ Weighing s s.size M

def tensor (A : I → I → Int) (B : J → J → Int) (i j : I × J) : Int :=
  A i.1 j.1 * B i.2 j.2

theorem tensor_gram (s : Enumeration I) (t : Enumeration J)
    (A : I → I → Int) (B : J → J → Int) (i j : I × J) :
    Gram (grid s t) (tensor A B) i j =
    Gram s A i.1 j.1 * Gram t B i.2 j.2 := by
  have e (k : I) :
      t.sum (fun l => (A i.1 k * B i.2 l) * (A j.1 k * B j.2 l)) =
      Gram t B i.2 j.2 * (A i.1 k * A j.1 k) := by
    rw [Int.mul_comm (Gram t B i.2 j.2), Gram, ← t.scale]
    apply congrArg t.sum
    funext l
    rw [← Int.mul_assoc, Int.mul_right_comm (A i.1 k) (B i.2 l), Int.mul_assoc]
  change s.sum (fun k => t.sum (fun l => (A i.1 k * B i.2 l) *
    (A j.1 k * B j.2 l))) = _
  simp only [e, s.scale]
  exact Int.mul_comm _ _

theorem weighing_tensor [DecidableEq I] [DecidableEq J]
    {s : Enumeration I} {t : Enumeration J} {w v : Int}
    {A : I → I → Int} {B : J → J → Int}
    (ha : Weighing s w A) (hb : Weighing t v B) :
    Weighing (grid s t) (w*v) (tensor A B) := by
  refine ⟨fun i j => ternary_mul (ha.1 i.1 j.1) (hb.1 i.2 j.2), ?_⟩
  rintro ⟨i,j⟩ ⟨k,l⟩
  rw [tensor_gram, ha.2, hb.2]
  by_cases h : i = k <;> by_cases g : j = l <;> simp [h, g]

theorem hadamard_tensor [DecidableEq I] [DecidableEq J]
    {s : Enumeration I} {t : Enumeration J} {A : I → I → Int} {B : J → J → Int}
    (ha : Hadamard s A) (hb : Hadamard t B) :
    Hadamard (grid s t) (tensor A B) := by
  refine ⟨fun i j => sign_mul (ha.1 i.1 j.1) (hb.1 i.2 j.2), ?_⟩
  exact weighing_tensor ha.2 hb.2

/-- Ordinary square matrices indexed by Fin n, with the canonical column order. -/
def columns (m : Nat) := enumerate (List.finRange m)

theorem kronecker_closed {m n : Nat} {w v : Int}
    {A : Fin m → Fin m → Int} {B : Fin n → Fin n → Int}
    (ha : Weighing (columns m) w A) (hb : Weighing (columns n) v B) :
    (grid (columns m) (columns n)).size = m*n ∧
    Weighing (grid (columns m) (columns n)) (w*v) (tensor A B) := by
  refine ⟨?_, weighing_tensor ha hb⟩
  change (List.finRange m).length * (List.finRange n).length = _
  rw [List.length_finRange, List.length_finRange]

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
  | zero => unfold shift; simp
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
    rw [if_pos rfl, dot_sq n (shift a i.val) (fun k => h.sa (k+i.val)),
        dot_sq n (shift b i.val) (fun k => h.sb (k+i.val))]
    omega
  rw [if_neg e]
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
  have tm (f : Word) : total n (minus f) = -total n f := total_neg n f
  intro i j
  cases i with
  | p =>
    cases j <;> simp [prod, border, dot_minus_l, dot_minus_r, dot_unit, tm, u,
      reversed, shifted h.pa, shifted h.pb, h.ua, h.ub] <;> omega
  | q =>
    cases j <;> simp [prod, border, dot_minus_l, dot_minus_r, dot_unit, tm, u,
      reversed, shifted h.pa, shifted h.pb, h.ua, h.ub] <;> omega
  | x i =>
    cases j with
    | p | q =>
      rw [prod_comm]
      simp [prod, border, dot_minus_l, dot_minus_r, dot_unit, shifted h.pa,
        shifted h.pb, h.ua, h.ub] <;> omega
    | x j =>
      have e := legendre_dot h i j
      by_cases he : i = j <;> simp [prod, border, he] at e ⊢ <;> omega
    | y j => simpa using border_cross h i j
  | y i =>
    cases j with
    | p | q =>
      rw [prod_comm]
      simp [prod, border, dot_minus_l, dot_minus_r, dot_unit, tm, reversed,
        shifted h.pa, shifted h.pb, h.ua, h.ub] <;> omega
    | x j =>
      rw [prod_comm]
      simpa using border_cross h j i
    | y j =>
      have e := legendre_dot h i j
      by_cases he : i = j <;>
        simp [prod, border, he, dot_minus_l, dot_minus_r, dot_rev] at e ⊢ <;> omega

/-! Aperiodic autocorrelation. For a word of length n we use only entries
    0,...,n-1. An extension by arbitrary signs outside this interval is harmless. -/
def ac (m : Nat) (f : Word) (k : Nat) : Int :=
  total (m-k) (fun i => f i * f (i+k))

/-- Coefficient at signed lag t of A(z) A(z⁻¹). Negative lags interchange
    the two factors. The product is in the integral Laurent polynomial ring. -/
def powerCoeff (m : Nat) (f : Word) (t : Int) : Int :=
  total (m-t.natAbs) (fun i =>
    if t < 0 then f (i+t.natAbs) * f i else f i * f (i+t.natAbs))

theorem power_ac (m : Nat) (f : Word) (t : Int) :
    powerCoeff m f t = ac m f t.natAbs := by
  by_cases ht : t < 0 <;> simp [powerCoeff, ac, ht, Int.mul_comm]

theorem ac_zero (m : Nat) (f : Word) (s : ∀ k, Sign (f k)) : ac m f 0 = m := by
  simpa [ac, dot] using dot_sq m f s

def Golay (m : Nat) (f g : Word) : Prop :=
  (∀ k, Sign (f k)) ∧ (∀ k, Sign (g k)) ∧
    ∀ k : Nat, 0 < k → k < m → ac m f k + ac m g k = 0

/-- The coefficientwise form implies constant combined power at every unit phase. -/
theorem golay_parseval (h : Golay n a b) (t : Int) :
    powerCoeff n a t + powerCoeff n b t = if t = 0 then 2*(n : Int) else 0 := by
  rw [power_ac, power_ac]
  by_cases z : t = 0
  · subst t
    simp [ac_zero n a h.1, ac_zero n b h.2.1] <;> omega
  rw [if_neg z]
  by_cases lt : t.natAbs < n
  · exact h.2.2 _ (by omega) lt
  · have e : n-t.natAbs = 0 := by omega
    simp [ac, e, total]

/-- Exact evaluation of the formal power spectrum. The supplied weights can
    e.g. be the coefficients of powers of a root in a cyclotomic basis. -/
def spectrum (m : Nat) (f w : Word) : Int :=
  powerCoeff m f 0 * w 0 + total (m-1) (fun t =>
    powerCoeff m f (t+1) * w (t+1) + powerCoeff m f (-(t+1)) * w (-(t+1)))

theorem golay_spectrum (h : Golay n a b) (w : Word) (hw : w 0 = 1) :
    spectrum n a w + spectrum n b w = 2*(n : Int) := by
  have side (m : Nat) :
      total m (fun t => powerCoeff n a (t+1) * w (t+1) +
        powerCoeff n a (-(t+1)) * w (-(t+1))) +
      total m (fun t => powerCoeff n b (t+1) * w (t+1) +
        powerCoeff n b (-(t+1)) * w (-(t+1))) = 0 := by
    induction m with
    | zero => rfl
    | succ m ih =>
      have aux (k : Int) (hk : k ≠ 0) :
          powerCoeff n a k * w k + powerCoeff n b k * w k = 0 := by
        rw [← Int.add_mul, golay_parseval h, if_neg hk, Int.zero_mul]
      have p := aux ((m : Int)+1) (by omega)
      have q := aux (-((m : Int)+1)) (by omega)
      simp only [total]
      omega
  have e := golay_parseval h 0
  rw [if_pos rfl] at e
  have d := side (n-1)
  simp only [spectrum, hw, Int.mul_one]
  omega

theorem total_parity {f : Word} (s : ∀ k, Sign (f k)) (m : Nat) :
    total m f % 2 = (m : Int) % 2 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [total]
    rcases s m with p | p <;> omega

theorem ac_parity (s : ∀ k, Sign (a k)) (m k : Nat) :
    ac m a k % 2 = ((m-k : Nat) : Int) % 2 :=
  total_parity (f := fun i => a i * a (i+k))
    (fun i => sign_mul (s i) (s (i+k))) (m-k)

theorem square_mod_four (x : Int) : (x*x) % 4 = x % 2 := by
  rw [Int.mul_emod]
  have e : x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 := by omega
  rcases e with h | h | h | h <;> rw [h] <;> omega

theorem square_nonneg (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

/-- Sum sidelobes in increasing order of overlap. -/
def partialEnergy (m : Nat) (f : Word) : Nat → Int
  | 0 => 0
  | r+1 => partialEnergy m f r + ac m f (m-(r+1)) * ac m f (m-(r+1))

def energy (m : Nat) (f : Word) : Int := partialEnergy m f (m-1)

theorem partial_energy_law (s : ∀ k, Sign (a k)) (m r : Nat) (le : r ≤ m) :
    (((r+1)/2 : Nat) : Int) ≤ partialEnergy m a r ∧
    partialEnergy m a r % 4 = (((r+1)/2 : Nat) : Int) % 4 := by
  induction r with
  | zero => simp [partialEnergy]
  | succ r ih =>
    have prev := ih (by omega)
    have par := ac_parity s m (m-(r+1))
    have nonneg := square_nonneg (ac m a (m-(r+1)))
    have res := square_mod_four (ac m a (m-(r+1)))
    have inc : (((r+1+1)/2 : Nat) : Int) = (((r+1)/2 : Nat) : Int) +
        ((m-(m-(r+1)) : Nat) : Int) % 2 := by omega
    rw [partialEnergy, inc]
    constructor
    · omega
    · rw [Int.add_emod, prev.2, res, par]
      have b := Int.add_emod (((r+1)/2 : Nat) : Int)
        (((m-(m-(r+1)) : Nat) : Int) % 2) 4
      have sm : (((m-(m-(r+1)) : Nat) : Int) % 2) % 4 =
          ((m-(m-(r+1)) : Nat) : Int) % 2 := by omega
      rw [sm] at b
      exact b.symm

theorem energy_law (s : ∀ k, Sign (a k)) (m : Nat) :
    ((m/2 : Nat) : Int) ≤ energy m a ∧
    energy m a % 4 = ((m/2 : Nat) : Int) % 4 := by
  have h := partial_energy_law s m (m-1) (by omega)
  have e : (m-1+1)/2 = m/2 := by omega
  rw [e] at h
  exact h

theorem energy_lower (s : ∀ k, Sign (a k)) (m : Nat) :
    (((m-1)/2 : Nat) : Int) ≤ energy m a := by
  have h := (energy_law s m).1
  omega

end OrthogonalDesigns
