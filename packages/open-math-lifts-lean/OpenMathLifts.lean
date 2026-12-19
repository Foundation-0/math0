namespace OpenMathLifts

def foldN {α : Type} (z : α) (op : α → α → α) (f : Nat → α) :
    Nat → α
  | 0 => z
  | n + 1 => op (foldN z op f n) (f n)

def sumN (n : Nat) (f : Nat → Nat) : Nat :=
  foldN 0 Nat.add f n

def sumZ (n : Nat) (f : Nat → Int) : Int :=
  foldN 0 Int.add f n

def qr (s : Nat) : Nat → Nat × Nat
  | 0 => (0, 0)
  | a + 1 =>
    let t := qr s a
    if t.2 + 1 = s then (t.1 + 1, 0) else (t.1, t.2 + 1)

def divN (a s : Nat) : Nat := (qr s a).1
def modN (a s : Nat) : Nat := (qr s a).2

theorem natAddLeftCancel {n m k : Nat} (h : n + m = n + k) : m = k := by
  induction n with
  | zero =>
    rw [Nat.zero_add, Nat.zero_add] at h
    exact h
  | succ n ih =>
    rw [Nat.succ_add, Nat.succ_add] at h
    exact ih (Nat.succ.inj h)

theorem natAddRightCancel {n m k : Nat} (h : n + m = k + m) : n = k := by
  apply natAddLeftCancel (n := m)
  calc m + n = n + m := Nat.add_comm m n
    _ = k + m := h
    _ = m + k := Nat.add_comm k m

theorem natDiffExists {a b : Nat} (h : a ≤ b) : ∃ t, b = a + t := by
  cases Nat.le.dest h with
  | intro t ht => exact ⟨t, ht.symm⟩

theorem natExistsEqAddOfLt {a b : Nat} (h : a < b) : ∃ t, b = a + t + 1 := by
  cases Nat.le.dest h with
  | intro t ht =>
    exact ⟨t, ht.symm.trans (Nat.succ_add a t)⟩

theorem qrSpec (s a : Nat) : a = s * (qr s a).1 + (qr s a).2 := by
  induction a with
  | zero => rfl
  | succ a ih =>
    cases hqr : qr s a with
    | mk q r =>
      rw [hqr] at ih
      unfold qr
      rw [hqr]
      dsimp
      split
      · rename_i h
        change a + 1 = s * (q + 1) + 0
        calc a + 1 = (s * q + r) + 1 := congrArg (fun t => t + 1) ih
          _ = s * q + (r + 1) := Nat.add_assoc (s * q) r 1
          _ = s * q + s := by rw [h]
          _ = s * (q + 1) := (Nat.mul_succ s q).symm
          _ = s * (q + 1) + 0 := (Nat.add_zero (s * (q + 1))).symm
      · rename_i h
        change a + 1 = s * q + (r + 1)
        calc a + 1 = (s * q + r) + 1 := congrArg (fun t => t + 1) ih
          _ = s * q + (r + 1) := Nat.add_assoc (s * q) r 1

theorem qrRemLt (s a : Nat) (hs : 0 < s) : (qr s a).2 < s := by
  induction a with
  | zero => exact hs
  | succ a ih =>
    cases hqr : qr s a with
    | mk q r =>
      rw [hqr] at ih
      unfold qr
      rw [hqr]
      dsimp
      split
      · rename_i h
        change 0 < s
        exact hs
      · rename_i h
        change r + 1 < s
        exact Nat.lt_of_le_of_ne (Nat.succ_le_of_lt ih) h

theorem qrUniqueLe (s q r q' r' : Nat) (hqq : q ≤ q')
    (hr : r < s)
    (h : s * q + r = s * q' + r') : q = q' ∧ r = r' := by
  obtain ⟨t, ht⟩ := natDiffExists hqq
  rw [ht] at h
  have harr : s * (q + t) + r' = s * q + (s * t + r') := by
    calc s * (q + t) + r' = (s * q + s * t) + r' := by rw [Nat.mul_add]
      _ = s * q + (s * t + r') := Nat.add_assoc (s * q) (s * t) r'
  rw [harr] at h
  have hr_eq : r = s * t + r' := natAddLeftCancel h
  have ht0 : t = 0 := by
    cases Nat.eq_zero_or_pos t with
    | inl hz => exact hz
    | inr hpos =>
      have hsle1 : s ≤ s * t := by
        calc s = s * 1 := (Nat.mul_one s).symm
          _ ≤ s * t := Nat.mul_le_mul_left s hpos
      have hstle : s * t ≤ r := by
        rw [hr_eq]
        exact Nat.le_add_right (s * t) r'
      have hsler : s ≤ r := Nat.le_trans hsle1 hstle
      exact False.elim (Nat.not_lt_of_le hsler hr)
  have hqeq : q = q' := by
    rw [ht, ht0, Nat.add_zero]
  have hr0 : r = r' := by
    rw [ht0, Nat.mul_zero, Nat.zero_add] at hr_eq
    exact hr_eq
  exact ⟨hqeq, hr0⟩

theorem qrUnique (s q r q' r' : Nat)
    (hr : r < s) (hr' : r' < s)
    (h : s * q + r = s * q' + r') : q = q' ∧ r = r' := by
  cases Nat.le_total q q' with
  | inl hle => exact qrUniqueLe s q r q' r' hle hr h
  | inr hge =>
    have hrev := qrUniqueLe s q' r' q r hge hr' h.symm
    exact ⟨hrev.1.symm, hrev.2.symm⟩

theorem qrOfRepr (s a q r : Nat) (hr : r < s)
    (h : a = s * q + r) : divN a s = q ∧ modN a s = r := by
  have hs := qrSpec s a
  have hb := qrRemLt s a (Nat.lt_of_le_of_lt (Nat.zero_le r) hr)
  have heq : s * (qr s a).1 + (qr s a).2 = s * q + r := hs.symm.trans h
  have hu := qrUnique s (qr s a).1 (qr s a).2 q r hb hr heq
  unfold divN modN
  exact hu

theorem modN_of_lt (s a : Nat) (h : a < s) : modN a s = a := by
  have hz : a = s * 0 + a := by
    calc a = 0 + a := (Nat.zero_add a).symm
      _ = s * 0 + a := by rw [Nat.mul_zero]
  exact (qrOfRepr s a 0 a h hz).2

theorem divN_of_lt (s a : Nat) (h : a < s) : divN a s = 0 := by
  have hz : a = s * 0 + a := by
    calc a = 0 + a := (Nat.zero_add a).symm
      _ = s * 0 + a := by rw [Nat.mul_zero]
  exact (qrOfRepr s a 0 a h hz).1

theorem modN_mul (s t : Nat) (hs : 0 < s) : modN (s * t) s = 0 := by
  have hz : s * t = s * t + 0 := (Nat.add_zero (s * t)).symm
  exact (qrOfRepr s (s * t) t 0 hs hz).2

theorem divN_mul (s t : Nat) (hs : 0 < s) : divN (s * t) s = t := by
  have hz : s * t = s * t + 0 := (Nat.add_zero (s * t)).symm
  exact (qrOfRepr s (s * t) t 0 hs hz).1

theorem modN_mul_add (s t r : Nat) (hr : r < s) :
    modN (s * t + r) s = r :=
  (qrOfRepr s (s * t + r) t r hr rfl).2

theorem divN_mul_add (s t r : Nat) (hr : r < s) :
    divN (s * t + r) s = t :=
  (qrOfRepr s (s * t + r) t r hr rfl).1

theorem modN_self (s : Nat) (hs : 0 < s) : modN s s = 0 := by
  have h : s = s * 1 + 0 := by
    calc s = s * 1 := (Nat.mul_one s).symm
      _ = s * 1 + 0 := (Nat.add_zero (s * 1)).symm
  exact (qrOfRepr s s 1 0 hs h).2

theorem divN_self (s : Nat) (hs : 0 < s) : divN s s = 1 := by
  have h : s = s * 1 + 0 := by
    calc s = s * 1 := (Nat.mul_one s).symm
      _ = s * 1 + 0 := (Nat.add_zero (s * 1)).symm
  exact (qrOfRepr s s 1 0 hs h).1

theorem natMulCombine (s q r t : Nat) :
    (s * q + r) + s * t = s * (q + t) + r := by
  calc (s * q + r) + s * t = s * q + (r + s * t) :=
        Nat.add_assoc (s * q) r (s * t)
    _ = s * q + (s * t + r) := by rw [Nat.add_comm r (s * t)]
    _ = (s * q + s * t) + r := (Nat.add_assoc (s * q) (s * t) r).symm
    _ = s * (q + t) + r := by rw [← Nat.mul_add]

theorem modN_add_mul (a s t : Nat) (hs : 0 < s) :
    modN (a + s * t) s = modN a s := by
  have spec := qrSpec s a
  have hb := qrRemLt s a hs
  let q0 := (qr s a).1
  let r0 := (qr s a).2
  change a = s * q0 + r0 at spec
  have hrep : a + s * t = s * (q0 + t) + r0 := by
    calc a + s * t = (s * q0 + r0) + s * t := by rw [spec]
      _ = s * (q0 + t) + r0 := natMulCombine s q0 r0 t
  calc modN (a + s * t) s = modN (s * (q0 + t) + r0) s := by rw [hrep]
    _ = r0 := modN_mul_add s (q0 + t) r0 hb
    _ = modN a s := rfl

theorem qrTwo (i : Nat) :
    qr 2 (2 * i) = (i, 0) ∧ qr 2 (2 * i + 1) = (i, 1) := by
  induction i with
  | zero => exact ⟨rfl, rfl⟩
  | succ i ih =>
    have heven : qr 2 (2 * (i + 1)) = (i + 1, 0) := by
      have hx : 2 * (i + 1) = (2 * i + 1) + 1 := by
        calc 2 * (i + 1) = 2 * i + 2 := Nat.mul_succ 2 i
          _ = (2 * i + 1) + 1 := rfl
      rw [hx]
      unfold qr
      rw [ih.2]
      dsimp
    have hodd : qr 2 (2 * (i + 1) + 1) = (i + 1, 1) := by
      unfold qr
      rw [heven]
      dsimp
    exact ⟨heven, hodd⟩

theorem natLtTwo (r : Nat) (h : r < 2) : r = 0 ∨ r = 1 := by
  cases r with
  | zero => exact Or.inl rfl
  | succ r =>
    cases r with
    | zero => exact Or.inr rfl
    | succ r =>
      have h1 : r + 2 < 2 := h
      have h2 : r + 1 < 1 := Nat.le_of_succ_le_succ h1
      have h3 : r < 0 := Nat.le_of_succ_le_succ h2
      exact False.elim (Nat.not_lt_zero r h3)

theorem parityForm (i : Nat) :
    i = 2 * divN i 2 ∨ i = 2 * divN i 2 + 1 := by
  have spec := qrSpec 2 i
  change i = 2 * divN i 2 + modN i 2 at spec
  have hlt : modN i 2 < 2 := qrRemLt 2 i (Nat.succ_pos 1)
  cases natLtTwo (modN i 2) hlt with
  | inl h0 =>
    rw [h0] at spec
    exact Or.inl (spec.trans (Nat.add_zero (2 * divN i 2)))
  | inr h1 =>
    rw [h1] at spec
    exact Or.inr spec

theorem modTwoDouble (i : Nat) : modN (2 * i) 2 = 0 := by
  unfold modN
  rw [(qrTwo i).1]

theorem divTwoDouble (i : Nat) : divN (2 * i) 2 = i := by
  unfold divN
  rw [(qrTwo i).1]

theorem modTwoDoubleSucc (i : Nat) : modN (2 * i + 1) 2 = 1 := by
  unfold modN
  rw [(qrTwo i).2]

theorem divTwoDoubleSucc (i : Nat) : divN (2 * i + 1) 2 = i := by
  unfold divN
  rw [(qrTwo i).2]

theorem natAddSubCancel : (a b : Nat) → a + b - b = a
  | a, 0 => rfl
  | a, b+1 => by
    change (a + b).succ - b.succ = a
    rw [Nat.succ_sub_succ]
    exact natAddSubCancel a b

theorem natAddSubAssoc {m k : Nat} (h : k ≤ m) (n : Nat) :
    n + m - k = n + (m - k) := by
  cases Nat.le.dest h with
  | intro l hl =>
    rw [← hl]
    have hre : n + (k + l) = (n + l) + k := by
      calc n + (k + l) = k + (n + l) := Nat.add_left_comm n k l
        _ = (n + l) + k := Nat.add_comm k (n + l)
    rw [hre, natAddSubCancel (n + l) k]
    have hkl : k + l - k = l := by
      rw [Nat.add_comm k l]
      exact natAddSubCancel l k
    rw [hkl]

theorem natSubAddComm {n m k : Nat} (h : k ≤ n) :
    n + m - k = n - k + m := by
  calc n + m - k = m + n - k := by rw [Nat.add_comm n m]
    _ = m + (n - k) := natAddSubAssoc h m
    _ = n - k + m := Nat.add_comm m (n - k)

theorem natLeSubOfAddLe {a b c : Nat} (h : a + b ≤ c) : a ≤ c - b := by
  cases Nat.le.dest h with
  | intro t ht =>
    rw [← ht]
    have hre : (a + b) + t = (a + t) + b := by
      calc (a + b) + t = a + (b + t) := Nat.add_assoc a b t
        _ = a + (t + b) := by rw [Nat.add_comm b t]
        _ = (a + t) + b := (Nat.add_assoc a t b).symm
    rw [hre, natAddSubCancel (a + t) b]
    exact Nat.le_add_right a t

theorem natCurLeStep {b cur prev : Nat} (hb : 2 ≤ b) (hp : prev ≤ cur) :
    cur ≤ b * cur - prev := by
  have hcp : cur + prev ≤ cur + cur := Nat.add_le_add_left hp cur
  have hcc : cur + cur = 2 * cur := (Nat.two_mul cur).symm
  have h2 : 2 * cur ≤ b * cur := Nat.mul_le_mul_right cur hb
  have hsum : cur + prev ≤ b * cur := by
    rw [hcc] at hcp
    exact Nat.le_trans hcp h2
  exact natLeSubOfAddLe hsum

theorem natAddMul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.mul_add c a b, Nat.mul_comm c a, Nat.mul_comm c b]

theorem natMulAssoc : (a b c : Nat) → (a * b) * c = a * (b * c)
  | a, b, 0 => rfl
  | a, b, c + 1 => by
    calc (a * b) * (c + 1) = (a * b) * c + a * b := Nat.mul_succ (a * b) c
      _ = a * (b * c) + a * b := by rw [natMulAssoc a b c]
      _ = a * ((b * c) + b) := (Nat.mul_add a (b * c) b).symm
      _ = a * (b * (c + 1)) := by rw [Nat.mul_succ b c]

theorem natLeOneEqZeroOrEqOne {n : Nat} (h : n ≤ 1) : n = 0 ∨ n = 1 := by
  cases n with
  | zero => exact Or.inl rfl
  | succ n =>
    cases n with
    | zero => exact Or.inr rfl
    | succ n =>
      have h1 : n + 1 ≤ 0 := Nat.le_of_succ_le_succ h
      exact False.elim (Nat.not_succ_le_zero n h1)

theorem natAddSubCancelLeft (a b : Nat) : a + b - a = b := by
  rw [Nat.add_comm a b]
  exact natAddSubCancel b a

theorem natSubAddCancel {n m : Nat} (h : m ≤ n) : n - m + m = n := by
  cases natDiffExists h with
  | intro d hd =>
    rw [hd]
    calc m + d - m + m = d + m := by
          rw [Nat.add_comm m d, natAddSubCancel d m]
      _ = m + d := Nat.add_comm d m

theorem natSuccSub {m n : Nat} (h : n ≤ m) : m.succ - n = (m - n).succ := by
  cases natDiffExists h with
  | intro d hd =>
    rw [hd]
    calc (n + d).succ - n = n + (d + 1) - n := by
          rw [← Nat.add_succ n d]
      _ = d + 1 := natAddSubCancelLeft n (d + 1)
      _ = (n + d - n).succ := by
          rw [Nat.add_comm n d, natAddSubCancel d n]

theorem natSubEqZeroOfLe {n m : Nat} (h : n ≤ m) : n - m = 0 := by
  induction h with
  | refl => exact Nat.sub_self n
  | step _hle ih =>
    rw [Nat.sub_succ, ih]
    rfl

theorem natSubPosOfLt {m n : Nat} (h : m < n) : 0 < n - m := by
  cases natExistsEqAddOfLt h with
  | intro d hd =>
    rw [hd]
    have hz : m + d + 1 - m = d + 1 := by
      calc m + d + 1 - m = m + (d + 1) - m := by rw [← Nat.add_assoc m d 1]
        _ = d + 1 := natAddSubCancelLeft m (d + 1)
    rw [hz]
    exact Nat.succ_pos d

theorem natLtOfSubPos {n m : Nat} (h : 0 < n - m) : m < n := by
  cases Nat.lt_or_ge m n with
  | inl hlt => exact hlt
  | inr hge =>
    have hz : n - m = 0 := natSubEqZeroOfLe hge
    rw [hz] at h
    exact False.elim (Nat.lt_irrefl 0 h)

theorem natSubEqOfEqAdd {a b c : Nat} (h : a = c + b) : a - b = c := by
  rw [h]
  exact natAddSubCancel c b

theorem natSubSub (n m k : Nat) : n - m - k = n - (m + k) := by
  induction k with
  | zero => rw [Nat.sub_zero, Nat.add_zero]
  | succ k ih =>
    calc n - m - (k + 1) = (n - m - k).pred := Nat.sub_succ (n - m) k
      _ = (n - (m + k)).pred := by rw [ih]
      _ = n - ((m + k) + 1) := (Nat.sub_succ n (m + k)).symm
      _ = n - (m + (k + 1)) := by rw [Nat.add_succ m k]

theorem natSubSubSelf {n m : Nat} (h : m ≤ n) : n - (n - m) = m := by
  cases natDiffExists h with
  | intro d hd =>
    rw [hd]
    have hsub : m + d - m = d := natAddSubCancelLeft m d
    rw [hsub]
    exact natAddSubCancel m d

theorem natSubRightComm (m n k : Nat) : m - n - k = m - k - n := by
  calc m - n - k = m - (n + k) := natSubSub m n k
    _ = m - (k + n) := by rw [Nat.add_comm n k]
    _ = m - k - n := (natSubSub m k n).symm

theorem natLeOfAddLeAddRight {a b c : Nat} (h : a + b ≤ c + b) : a ≤ c := by
  induction b with
  | zero =>
    rw [Nat.add_zero, Nat.add_zero] at h
    exact h
  | succ b ih =>
    have hs : (a + b).succ ≤ (c + b).succ := by
      calc (a + b).succ = a + (b + 1) := (Nat.add_succ a b).symm
        _ ≤ c + (b + 1) := h
        _ = (c + b).succ := Nat.add_succ c b
    exact ih (Nat.le_of_succ_le_succ hs)

theorem natSubLeIffLeAdd {a b c : Nat} : a - b ≤ c ↔ a ≤ c + b := by
  constructor
  · intro h
    cases Nat.le_total b a with
    | inl hba =>
      have h1 : (a - b) + b ≤ c + b := Nat.add_le_add_right h b
      rw [natSubAddCancel hba] at h1
      exact h1
    | inr hab =>
      calc a ≤ b := hab
        _ ≤ b + c := Nat.le_add_right b c
        _ = c + b := Nat.add_comm b c
  · intro h
    have hs := Nat.sub_le_sub_right h b
    rw [natAddSubCancel c b] at hs
    exact hs

theorem natMulLtMulRight {a b c : Nat} (ha : 0 < a) : b * a < c * a ↔ b < c := by
  constructor
  · intro hlt
    cases Nat.lt_or_ge b c with
    | inl hbc => exact hbc
    | inr hcb =>
      have hle : c * a ≤ b * a := Nat.mul_le_mul_right a hcb
      exact False.elim (Nat.not_lt_of_le hle hlt)
  · intro hbc
    cases natExistsEqAddOfLt hbc with
    | intro d hd =>
      rw [hd, Nat.add_assoc b d 1]
      rw [natAddMul b (d + 1) a]
      exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.succ_pos d) ha)

theorem natLtOfMulLtMulLeft {g a b : Nat} (h : g * a < g * b) : a < b := by
  cases Nat.lt_or_ge a b with
  | inl hab => exact hab
  | inr hba =>
    have hle : g * b ≤ g * a := Nat.mul_le_mul_left g hba
    exact False.elim (Nat.not_lt_of_le hle h)

theorem natMulLeftCancel {n m k : Nat} (hn : 0 < n) (h : n * m = n * k) : m = k := by
  apply Nat.le_antisymm
  · exact Nat.le_of_mul_le_mul_left (Nat.le_of_eq h) hn
  · exact Nat.le_of_mul_le_mul_left (Nat.le_of_eq h.symm) hn

theorem natPowAdd (a m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero =>
    rw [Nat.add_zero, Nat.pow_zero, Nat.mul_one]
  | succ n ih =>
    calc a ^ (m + (n + 1)) = a ^ (m + n) * a := by
          rw [Nat.add_succ, Nat.pow_succ]
      _ = (a ^ m * a ^ n) * a := by rw [ih]
      _ = a ^ m * (a ^ n * a) := natMulAssoc (a ^ m) (a ^ n) a
      _ = a ^ m * a ^ (n + 1) := by rw [← Nat.pow_succ]

theorem natPowOne (a : Nat) : a ^ 1 = a := by
  calc a ^ 1 = a ^ 0 * a := Nat.pow_succ a 0
    _ = 1 * a := by rw [Nat.pow_zero]
    _ = a := Nat.one_mul a

theorem natSelfLtDouble (m : Nat) (hm : 0 < m) : m < 2 * m := by
  have h : m < m + m := Nat.lt_add_of_pos_right hm
  rw [← Nat.two_mul m] at h
  exact h

theorem twoMulSuccPredAll (m : Nat) :
    2 * (m + 1) - 1 = 2 * m + 1 := by
  have h : 2 * (m + 1) = 2 * m + 2 := Nat.mul_succ 2 m
  rw [h]
  exact rfl

namespace A

structure NCRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  addAssoc : ∀ a b c, add (add a b) c = add a (add b c)
  addComm : ∀ a b, add a b = add b a
  addZero : ∀ a, add a zero = a
  addNeg : ∀ a, add a (neg a) = zero
  mulAssoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  oneMul : ∀ a, mul one a = a
  mulOne : ∀ a, mul a one = a
  leftDist : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  rightDist : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)

def NCRing.sub {R : Type} (s : NCRing R) (a b : R) : R :=
  s.add a (s.neg b)

def NCRing.two {R : Type} (s : NCRing R) : R :=
  s.add s.one s.one

def ncC {R : Type} (s : NCRing R) (x y z w : R) : R :=
  s.sub (s.mul x (s.sub (s.mul y z) (s.mul w y))) z

def ncD {R : Type} (s : NCRing R) (x y z w m : R) : R :=
  s.sub
    (s.sub (s.mul (s.mul y z) x) (s.mul (s.mul y x) w))
    (s.mul w (s.sub m s.one))


theorem zeroAdd {R : Type} (s : NCRing R) (a : R) : s.add s.zero a = a := by
  rw [s.addComm s.zero a, s.addZero a]

theorem negAdd {R : Type} (s : NCRing R) (a : R) : s.add (s.neg a) a = s.zero := by
  rw [s.addComm (s.neg a) a, s.addNeg a]

theorem cancelLeft {R : Type} (s : NCRing R) {a b c : R}
    (h : s.add a b = s.add a c) : b = c := by
  have h1 : s.add (s.neg a) (s.add a b) = s.add (s.neg a) (s.add a c) :=
    congrArg (s.add (s.neg a)) h
  rw [← s.addAssoc (s.neg a) a b, ← s.addAssoc (s.neg a) a c,
      negAdd s a, zeroAdd s b, zeroAdd s c] at h1
  exact h1

theorem cancelRight {R : Type} (s : NCRing R) {a b c : R}
    (h : s.add a c = s.add b c) : a = b := by
  apply cancelLeft s (a := c)
  calc s.add c a = s.add a c := s.addComm c a
    _ = s.add b c := h
    _ = s.add c b := s.addComm b c

theorem negZero {R : Type} (s : NCRing R) : s.neg s.zero = s.zero := by
  calc s.neg s.zero = s.add s.zero (s.neg s.zero) := (zeroAdd s (s.neg s.zero)).symm
    _ = s.zero := s.addNeg s.zero

theorem negNeg {R : Type} (s : NCRing R) (a : R) : s.neg (s.neg a) = a := by
  have h1 : s.add (s.neg a) a = s.zero := negAdd s a
  have h2 : s.add (s.neg a) (s.neg (s.neg a)) = s.zero := s.addNeg (s.neg a)
  have h : s.add (s.neg a) a = s.add (s.neg a) (s.neg (s.neg a)) := h1.trans h2.symm
  exact (cancelLeft s h).symm

theorem negUnique {R : Type} (s : NCRing R) {a b : R}
    (h : s.add a b = s.zero) : s.neg a = b := by
  have h2 : s.add a (s.neg a) = s.zero := s.addNeg a
  exact cancelLeft s (h2.trans h.symm)

theorem negAddDistrib {R : Type} (s : NCRing R) (a b : R) :
    s.neg (s.add a b) = s.add (s.neg b) (s.neg a) := by
  apply negUnique s
  calc s.add (s.add a b) (s.add (s.neg b) (s.neg a))
        = s.add a (s.add b (s.add (s.neg b) (s.neg a))) := s.addAssoc a b _
      _ = s.add a (s.add (s.add b (s.neg b)) (s.neg a)) := by
            rw [← s.addAssoc b (s.neg b) (s.neg a)]
      _ = s.add a (s.add s.zero (s.neg a)) := by rw [s.addNeg b]
      _ = s.add a (s.neg a) := by rw [zeroAdd s]
      _ = s.zero := s.addNeg a

theorem subDef {R : Type} (s : NCRing R) (a b : R) :
    s.sub a b = s.add a (s.neg b) := rfl

theorem subSelf {R : Type} (s : NCRing R) (a : R) : s.sub a a = s.zero :=
  s.addNeg a

theorem addSubCancel {R : Type} (s : NCRing R) (a b : R) :
    s.add (s.sub a b) b = a := by
  calc s.add (s.sub a b) b = s.add (s.add a (s.neg b)) b := rfl
    _ = s.add a (s.add (s.neg b) b) := s.addAssoc a (s.neg b) b
    _ = s.add a s.zero := by rw [negAdd s b]
    _ = a := s.addZero a

theorem subAddCancel {R : Type} (s : NCRing R) (a b : R) :
    s.sub (s.add a b) b = a := by
  calc s.sub (s.add a b) b = s.add (s.add a b) (s.neg b) := rfl
    _ = s.add a (s.add b (s.neg b)) := s.addAssoc a b (s.neg b)
    _ = s.add a s.zero := by rw [s.addNeg b]
    _ = a := s.addZero a

theorem subZero {R : Type} (s : NCRing R) (a : R) : s.sub a s.zero = a := by
  calc s.sub a s.zero = s.add a (s.neg s.zero) := rfl
    _ = s.add a s.zero := by rw [negZero s]
    _ = a := s.addZero a

theorem zeroSub {R : Type} (s : NCRing R) (a : R) : s.sub s.zero a = s.neg a := by
  calc s.sub s.zero a = s.add s.zero (s.neg a) := rfl
    _ = s.neg a := zeroAdd s (s.neg a)

theorem negSub {R : Type} (s : NCRing R) (a b : R) :
    s.neg (s.sub a b) = s.sub b a := by
  calc s.neg (s.sub a b) = s.neg (s.add a (s.neg b)) := rfl
    _ = s.add (s.neg (s.neg b)) (s.neg a) := negAddDistrib s a (s.neg b)
    _ = s.add b (s.neg a) := by rw [negNeg s b]
    _ = s.sub b a := rfl

theorem subSub {R : Type} (s : NCRing R) (a b c : R) :
    s.sub (s.sub a b) c = s.sub a (s.add b c) := by
  calc s.sub (s.sub a b) c = s.add (s.add a (s.neg b)) (s.neg c) := rfl
    _ = s.add a (s.add (s.neg b) (s.neg c)) := s.addAssoc a (s.neg b) (s.neg c)
    _ = s.add a (s.neg (s.add c b)) := by rw [← negAddDistrib s c b]
    _ = s.add a (s.neg (s.add b c)) := by rw [s.addComm c b]
    _ = s.sub a (s.add b c) := rfl

theorem subAddEq {R : Type} (s : NCRing R) (a b c : R) :
    s.sub a (s.add b c) = s.sub (s.sub a b) c := (subSub s a b c).symm

theorem addSubAssoc {R : Type} (s : NCRing R) (a b c : R) :
    s.add a (s.sub b c) = s.sub (s.add a b) c := by
  calc s.add a (s.sub b c) = s.add a (s.add b (s.neg c)) := rfl
    _ = s.sub (s.add a b) c := (s.addAssoc a b (s.neg c)).symm

theorem subAddAssoc {R : Type} (s : NCRing R) (a b c : R) :
    s.sub (s.sub a b) (s.neg c) = s.sub (s.add a c) b := by
  calc s.sub (s.sub a b) (s.neg c)
      = s.add (s.add a (s.neg b)) (s.neg (s.neg c)) := rfl
    _ = s.add (s.add a (s.neg b)) c := by rw [negNeg s c]
    _ = s.add a (s.add (s.neg b) c) := s.addAssoc a (s.neg b) c
    _ = s.add a (s.add c (s.neg b)) := by rw [s.addComm (s.neg b) c]
    _ = s.add (s.add a c) (s.neg b) := (s.addAssoc a c (s.neg b)).symm
    _ = s.sub (s.add a c) b := rfl

theorem eqOfSubEqZero {R : Type} (s : NCRing R) {a b : R}
    (h : s.sub a b = s.zero) : a = b := by
  have h1 : s.add (s.sub a b) b = s.add s.zero b := congrArg (fun t => s.add t b) h
  rw [addSubCancel s a b, zeroAdd s b] at h1
  exact h1

theorem subEqZeroOfEq {R : Type} (s : NCRing R) {a b : R}
    (h : a = b) : s.sub a b = s.zero := by
  rw [h, subSelf s b]

theorem addLeftComm {R : Type} (s : NCRing R) (a b c : R) :
    s.add a (s.add b c) = s.add b (s.add a c) := by
  calc s.add a (s.add b c) = s.add (s.add a b) c := (s.addAssoc a b c).symm
    _ = s.add (s.add b a) c := by rw [s.addComm a b]
    _ = s.add b (s.add a c) := s.addAssoc b a c

theorem addAddComm {R : Type} (s : NCRing R) (a b c d : R) :
    s.add (s.add a b) (s.add c d) = s.add (s.add a c) (s.add b d) := by
  calc s.add (s.add a b) (s.add c d)
      = s.add a (s.add b (s.add c d)) := s.addAssoc a b (s.add c d)
    _ = s.add a (s.add (s.add b c) d) := congrArg (s.add a) (s.addAssoc b c d).symm
    _ = s.add a (s.add (s.add c b) d) := congrArg (s.add a) (congrArg (fun t => s.add t d) (s.addComm b c))
    _ = s.add a (s.add c (s.add b d)) := congrArg (s.add a) (s.addAssoc c b d)
    _ = s.add (s.add a c) (s.add b d) := (s.addAssoc a c (s.add b d)).symm

theorem subAddSub {R : Type} (s : NCRing R) (a b c : R) :
    s.add (s.sub c b) (s.sub a c) = s.sub a b := by
  calc s.add (s.sub c b) (s.sub a c)
      = s.add (s.add c (s.neg b)) (s.add a (s.neg c)) := rfl
    _ = s.add (s.add c a) (s.add (s.neg b) (s.neg c)) :=
        addAddComm s c (s.neg b) a (s.neg c)
    _ = s.add (s.add a c) (s.add (s.neg b) (s.neg c)) := by
        rw [s.addComm c a]
    _ = s.add (s.add a c) (s.add (s.neg c) (s.neg b)) := by
        rw [s.addComm (s.neg b) (s.neg c)]
    _ = s.add a (s.add c (s.add (s.neg c) (s.neg b))) :=
        s.addAssoc a c (s.add (s.neg c) (s.neg b))
    _ = s.add a (s.add (s.add c (s.neg c)) (s.neg b)) :=
        congrArg (s.add a) (s.addAssoc c (s.neg c) (s.neg b)).symm
    _ = s.add a (s.add s.zero (s.neg b)) := by rw [s.addNeg c]
    _ = s.add a (s.neg b) := by rw [zeroAdd s (s.neg b)]
    _ = s.sub a b := rfl

theorem subSubSameLeft {R : Type} (s : NCRing R) (a b c : R) :
    s.sub (s.sub a b) (s.sub a c) = s.sub c b := by
  have hmove := subAddSub s a b c
  have h := congrArg (fun t => s.sub t (s.sub a c)) hmove
  rw [subAddCancel s (s.sub c b) (s.sub a c)] at h
  exact h.symm

theorem subSubSelf {R : Type} (s : NCRing R) (a b : R) :
    s.sub a (s.sub a b) = b := by
  have h := subSubSameLeft s a s.zero b
  rw [subZero s a, subZero s b] at h
  exact h

theorem addSubSelfRight {R : Type} (s : NCRing R) (a b : R) :
    s.sub (s.add a b) b = a := subAddCancel s a b

theorem negAddComm {R : Type} (s : NCRing R) (a b : R) :
    s.neg (s.add a b) = s.add (s.neg a) (s.neg b) := by
  rw [negAddDistrib s a b, s.addComm (s.neg b) (s.neg a)]

theorem subAddSubGen {R : Type} (s : NCRing R) (a b c d : R) :
    s.add (s.sub a b) (s.sub c d) = s.sub (s.add a c) (s.add b d) := by
  calc s.add (s.sub a b) (s.sub c d)
      = s.add (s.add a (s.neg b)) (s.add c (s.neg d)) := rfl
    _ = s.add (s.add a c) (s.add (s.neg b) (s.neg d)) :=
        addAddComm s a (s.neg b) c (s.neg d)
    _ = s.add (s.add a c) (s.neg (s.add b d)) := by
        rw [← negAddComm s b d]
    _ = s.sub (s.add a c) (s.add b d) := rfl

theorem mulZeroRight {R : Type} (s : NCRing R) (a : R) :
    s.mul a s.zero = s.zero := by
  have hdist := s.leftDist a s.zero s.zero
  rw [s.addZero s.zero] at hdist
  have h : s.add (s.mul a s.zero) (s.mul a s.zero) =
      s.add (s.mul a s.zero) s.zero := by
    calc s.add (s.mul a s.zero) (s.mul a s.zero) = s.mul a s.zero := hdist.symm
      _ = s.add (s.mul a s.zero) s.zero := (s.addZero (s.mul a s.zero)).symm
  exact cancelLeft s h

theorem mulZeroLeft {R : Type} (s : NCRing R) (a : R) :
    s.mul s.zero a = s.zero := by
  have hdist := s.rightDist s.zero s.zero a
  rw [s.addZero s.zero] at hdist
  have h : s.add (s.mul s.zero a) (s.mul s.zero a) =
      s.add (s.mul s.zero a) s.zero := by
    calc s.add (s.mul s.zero a) (s.mul s.zero a) = s.mul s.zero a := hdist.symm
      _ = s.add (s.mul s.zero a) s.zero := (s.addZero (s.mul s.zero a)).symm
  exact cancelLeft s h

theorem mulNegRight {R : Type} (s : NCRing R) (a b : R) :
    s.mul a (s.neg b) = s.neg (s.mul a b) := by
  apply Eq.symm
  apply negUnique s
  calc s.add (s.mul a b) (s.mul a (s.neg b))
      = s.mul a (s.add b (s.neg b)) := (s.leftDist a b (s.neg b)).symm
    _ = s.mul a s.zero := by rw [s.addNeg b]
    _ = s.zero := mulZeroRight s a

theorem mulNegLeft {R : Type} (s : NCRing R) (a b : R) :
    s.mul (s.neg a) b = s.neg (s.mul a b) := by
  apply Eq.symm
  apply negUnique s
  calc s.add (s.mul a b) (s.mul (s.neg a) b)
      = s.add (s.mul (s.neg a) b) (s.mul a b) := s.addComm _ _
    _ = s.mul (s.add (s.neg a) a) b := (s.rightDist (s.neg a) a b).symm
    _ = s.mul s.zero b := by rw [negAdd s a]
    _ = s.zero := mulZeroLeft s b

theorem mulSub {R : Type} (s : NCRing R) (a b c : R) :
    s.mul a (s.sub b c) = s.sub (s.mul a b) (s.mul a c) := by
  calc s.mul a (s.sub b c) = s.mul a (s.add b (s.neg c)) := rfl
    _ = s.add (s.mul a b) (s.mul a (s.neg c)) := s.leftDist a b (s.neg c)
    _ = s.add (s.mul a b) (s.neg (s.mul a c)) := by rw [mulNegRight s a c]
    _ = s.sub (s.mul a b) (s.mul a c) := rfl

theorem subMul {R : Type} (s : NCRing R) (a b c : R) :
    s.mul (s.sub a b) c = s.sub (s.mul a c) (s.mul b c) := by
  calc s.mul (s.sub a b) c = s.mul (s.add a (s.neg b)) c := rfl
    _ = s.add (s.mul a c) (s.mul (s.neg b) c) := s.rightDist a (s.neg b) c
    _ = s.add (s.mul a c) (s.neg (s.mul b c)) := by rw [mulNegLeft s b c]
    _ = s.sub (s.mul a c) (s.mul b c) := rfl

theorem foldCongr {R : Type} (s : NCRing R) {f g : Nat → R}
    (h : ∀ i, f i = g i) (n : Nat) :
    foldN s.zero s.add f n = foldN s.zero s.add g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change s.add (foldN s.zero s.add f n) (f n) =
      s.add (foldN s.zero s.add g n) (g n)
    rw [ih, h n]

theorem foldZero {R : Type} (s : NCRing R) (n : Nat) :
    foldN s.zero s.add (fun _ => s.zero) n = s.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change s.add (foldN s.zero s.add (fun _ => s.zero) n) s.zero = s.zero
    rw [ih, s.addZero s.zero]

theorem foldAdd {R : Type} (s : NCRing R) (f g : Nat → R) (n : Nat) :
    foldN s.zero s.add (fun i => s.add (f i) (g i)) n =
      s.add (foldN s.zero s.add f n) (foldN s.zero s.add g n) := by
  induction n with
  | zero =>
    change s.zero = s.add s.zero s.zero
    exact (s.addZero s.zero).symm
  | succ n ih =>
    change s.add (foldN s.zero s.add (fun i => s.add (f i) (g i)) n)
        (s.add (f n) (g n)) =
      s.add (s.add (foldN s.zero s.add f n) (f n))
        (s.add (foldN s.zero s.add g n) (g n))
    rw [ih]
    exact addAddComm s (foldN s.zero s.add f n) (foldN s.zero s.add g n) (f n) (g n)

theorem foldSub {R : Type} (s : NCRing R) (f g : Nat → R) (n : Nat) :
    foldN s.zero s.add (fun i => s.sub (f i) (g i)) n =
      s.sub (foldN s.zero s.add f n) (foldN s.zero s.add g n) := by
  induction n with
  | zero =>
    change s.zero = s.sub s.zero s.zero
    exact (subSelf s s.zero).symm
  | succ n ih =>
    change s.add (foldN s.zero s.add (fun i => s.sub (f i) (g i)) n)
        (s.sub (f n) (g n)) =
      s.sub (s.add (foldN s.zero s.add f n) (f n))
        (s.add (foldN s.zero s.add g n) (g n))
    rw [ih]
    exact subAddSubGen s (foldN s.zero s.add f n) (foldN s.zero s.add g n) (f n) (g n)

theorem foldSwap {R : Type} (s : NCRing R) (n m : Nat) (f : Nat → Nat → R) :
    foldN s.zero s.add (fun i => foldN s.zero s.add (fun k => f i k) m) n =
      foldN s.zero s.add (fun k => foldN s.zero s.add (fun i => f i k) n) m := by
  induction n with
  | zero =>
    change s.zero =
      foldN s.zero s.add (fun k => foldN s.zero s.add (fun i => f i k) 0) m
    have hz : ∀ k, foldN s.zero s.add (fun i => f i k) 0 = s.zero := fun _ => rfl
    rw [foldCongr s hz m, foldZero s m]
  | succ n ih =>
    change s.add (foldN s.zero s.add (fun i => foldN s.zero s.add (fun k => f i k) m) n)
        (foldN s.zero s.add (fun k => f (n) k) m) =
      foldN s.zero s.add (fun k =>
        s.add (foldN s.zero s.add (fun i => f i k) n) (f n k)) m
    rw [ih, ← foldAdd s (fun k => foldN s.zero s.add (fun i => f i k) n)
      (fun k => f n k) m]

abbrev Mat (R : Type) := Nat → Nat → R

def matMul {R : Type} (s : NCRing R) (n : Nat) (X Y : Mat R) : Mat R :=
  fun i j => foldN s.zero s.add (fun k => s.mul (X i k) (Y k j)) n

def matId {R : Type} (s : NCRing R) : Mat R :=
  fun i j => if i = j then s.one else s.zero

def matAdd {R : Type} (s : NCRing R) (X Y : Mat R) : Mat R :=
  fun i j => s.add (X i j) (Y i j)

def matSub {R : Type} (s : NCRing R) (X Y : Mat R) : Mat R :=
  fun i j => s.sub (X i j) (Y i j)

def matTrace {R : Type} (s : NCRing R) (n : Nat) (X : Mat R) : R :=
  foldN s.zero s.add (fun i => X i i) n

def natOne {R : Type} (s : NCRing R) (n : Nat) : R :=
  foldN s.zero s.add (fun _ => s.one) n

theorem traceAdd {R : Type} (s : NCRing R) (n : Nat) (X Y : Mat R) :
    matTrace s n (matAdd s X Y) =
      s.add (matTrace s n X) (matTrace s n Y) := by
  unfold matTrace matAdd
  exact foldAdd s (fun i => X i i) (fun i => Y i i) n

theorem traceSub {R : Type} (s : NCRing R) (n : Nat) (X Y : Mat R) :
    matTrace s n (matSub s X Y) =
      s.sub (matTrace s n X) (matTrace s n Y) := by
  unfold matTrace matSub
  exact foldSub s (fun i => X i i) (fun i => Y i i) n

theorem matIdDiag {R : Type} (s : NCRing R) (i : Nat) :
    matId s i i = s.one := by
  unfold matId
  rw [ite_eq_left rfl]

theorem traceMatId {R : Type} (s : NCRing R) (n : Nat) :
    matTrace s n (matId s) = natOne s n := by
  unfold matTrace natOne
  apply foldCongr s
  intro i
  exact matIdDiag s i

theorem trace_cycle {R : Type} (s : NCRing R)
    (comm : ∀ a b, s.mul a b = s.mul b a) (n : Nat) (X Y : Mat R) :
    matTrace s n (matMul s n X Y) = matTrace s n (matMul s n Y X) := by
  unfold matTrace matMul
  rw [foldSwap s n n (fun i k => s.mul (X i k) (Y k i))]
  apply foldCongr s
  intro k
  apply foldCongr s
  intro i
  exact comm (X i k) (Y k i)

theorem trace_discrepancy {R : Type} (s : NCRing R)
    (comm : ∀ a b, s.mul a b = s.mul b a)
    (n : Nat) (hn : 1 ≤ n) (X Y : Mat R) :
    s.sub (matTrace s n (matSub s (matMul s n X Y) (matId s)))
          (matTrace s n (matSub s (matMul s n Y X)
                                  (matAdd s (matId s) (matId s)))) =
      natOne s n := by
  have _hnpos := hn
  rw [traceSub s n (matMul s n X Y) (matId s),
      traceSub s n (matMul s n Y X) (matAdd s (matId s) (matId s)),
      traceAdd s n (matId s) (matId s),
      traceMatId s n,
      trace_cycle s comm n X Y,
      subSubSameLeft s (matTrace s n (matMul s n Y X)) (natOne s n)
        (s.add (natOne s n) (natOne s n)),
      subAddCancel s (natOne s n) (natOne s n)]

abbrev Seq := Nat → Int

def SeqEq (f g : Seq) : Prop := ∀ i, f i = g i

def Linear (T : Seq → Seq) : Prop :=
  (∀ f g : Seq, SeqEq (T (fun i => f i + g i))
                       (fun i => T f i + T g i)) ∧
  (∀ (a : Int) (f : Seq), SeqEq (T (fun i => a * f i))
                                 (fun i => a * T f i))

def leftShift (f : Seq) : Seq := fun i => f (i + 1)

def rightShift (f : Seq) : Seq
  | 0 => 0
  | i + 1 => f i

def e0 : Seq
  | 0 => 1
  | _ + 1 => 0

def splitSeq (f : Seq) : Seq × Seq :=
  (fun i => f (2 * i), fun i => f (2 * i + 1))

def weave (a b : Seq) (i : Nat) : Int :=
  if modN i 2 = 0 then a (divN i 2) else b (divN i 2)

theorem twoMul {R : Type} (s : NCRing R) (a : R) :
    s.mul s.two a = s.add a a := by
  calc s.mul s.two a = s.mul (s.add s.one s.one) a := rfl
    _ = s.add (s.mul s.one a) (s.mul s.one a) := s.rightDist s.one s.one a
    _ = s.add a (s.mul s.one a) := by rw [s.oneMul a]
    _ = s.add a a := by rw [s.oneMul a]

theorem ncC_zero {R : Type} (s : NCRing R) (x y : R) :
    ncC s x y s.zero s.zero = s.zero := by
  unfold ncC
  rw [mulZeroRight s y, mulZeroLeft s y, subSelf s s.zero,
      mulZeroRight s x, subSelf s s.zero]

theorem ncC_one {R : Type} (s : NCRing R) (x y : R) :
    ncC s x y (s.sub (s.mul x y) s.one)
              (s.sub (s.mul y x) s.two) = s.one := by
  have hzexp :
      s.mul y (s.sub (s.mul x y) s.one) =
        s.sub (s.mul (s.mul y x) y) y := by
    calc s.mul y (s.sub (s.mul x y) s.one)
        = s.sub (s.mul y (s.mul x y)) (s.mul y s.one) :=
          mulSub s y (s.mul x y) s.one
      _ = s.sub (s.mul y (s.mul x y)) y := by rw [s.mulOne y]
      _ = s.sub (s.mul (s.mul y x) y) y := by
            rw [← s.mulAssoc y x y]
  have hwexp :
      s.mul (s.sub (s.mul y x) s.two) y =
        s.sub (s.mul (s.mul y x) y) (s.add y y) := by
    calc s.mul (s.sub (s.mul y x) s.two) y
        = s.sub (s.mul (s.mul y x) y) (s.mul s.two y) :=
          subMul s (s.mul y x) s.two y
      _ = s.sub (s.mul (s.mul y x) y) (s.add y y) := by
            rw [twoMul s y]
  unfold ncC
  rw [hzexp, hwexp, subSubSameLeft s (s.mul (s.mul y x) y) y (s.add y y),
      subAddCancel s y y, subSubSelf s (s.mul x y) s.one]

theorem ncD_zero {R : Type} (s : NCRing R) (x y m : R) :
    ncD s x y s.zero s.zero m = s.zero := by
  unfold ncD
  rw [mulZeroRight s y, mulZeroLeft s x, mulZeroRight s (s.mul y x),
      subSelf s s.zero, mulZeroLeft s (s.sub m s.one), subSelf s s.zero]

theorem ncD_collapse {R : Type} (s : NCRing R) (x y m : R) :
    ncD s x y (s.sub (s.mul x y) s.one)
              (s.sub (s.mul y x) m) m = s.sub (s.mul m m) m := by
  have hzexp :
      s.mul y (s.sub (s.mul x y) s.one) =
        s.sub (s.mul (s.mul y x) y) y := by
    calc s.mul y (s.sub (s.mul x y) s.one)
        = s.sub (s.mul y (s.mul x y)) (s.mul y s.one) :=
          mulSub s y (s.mul x y) s.one
      _ = s.sub (s.mul y (s.mul x y)) y := by rw [s.mulOne y]
      _ = s.sub (s.mul (s.mul y x) y) y := by
            rw [← s.mulAssoc y x y]
  have hfirst :
      s.mul (s.mul y (s.sub (s.mul x y) s.one)) x =
        s.sub (s.mul (s.mul y x) (s.mul y x)) (s.mul y x) := by
    calc s.mul (s.mul y (s.sub (s.mul x y) s.one)) x
        = s.mul (s.sub (s.mul (s.mul y x) y) y) x := by rw [hzexp]
      _ = s.sub (s.mul (s.mul (s.mul y x) y) x) (s.mul y x) :=
          subMul s (s.mul (s.mul y x) y) y x
      _ = s.sub (s.mul (s.mul y x) (s.mul y x)) (s.mul y x) := by
          rw [s.mulAssoc (s.mul y x) y x]
  have hsecond :
      s.mul (s.mul y x) (s.sub (s.mul y x) m) =
        s.sub (s.mul (s.mul y x) (s.mul y x)) (s.mul (s.mul y x) m) :=
    mulSub s (s.mul y x) (s.mul y x) m
  have hright :
      s.mul (s.sub (s.mul y x) m) (s.sub m s.one) =
        s.sub (s.sub (s.mul (s.mul y x) m) (s.mul y x))
              (s.sub (s.mul m m) m) := by
    calc s.mul (s.sub (s.mul y x) m) (s.sub m s.one)
        = s.sub (s.mul (s.mul y x) (s.sub m s.one))
                (s.mul m (s.sub m s.one)) :=
          subMul s (s.mul y x) m (s.sub m s.one)
      _ = s.sub (s.sub (s.mul (s.mul y x) m) (s.mul y x))
                (s.sub (s.mul m m) m) := by
          rw [mulSub s (s.mul y x) m s.one, mulSub s m m s.one,
              s.mulOne (s.mul y x), s.mulOne m]
  unfold ncD
  rw [hfirst, hsecond,
      subSubSameLeft s (s.mul (s.mul y x) (s.mul y x)) (s.mul y x)
        (s.mul (s.mul y x) m),
      hright,
      subSubSelf s (s.sub (s.mul (s.mul y x) m) (s.mul y x))
        (s.sub (s.mul m m) m)]

theorem incompatible {R : Type} (s : NCRing R) (h : s.one ≠ s.zero) :
    ¬ ∃ x y : R, s.mul x y = s.one ∧ s.mul y x = s.two := by
  intro hw
  cases hw with
  | intro x hx =>
    cases hx with
    | intro y hxy =>
      have hz : s.sub (s.mul x y) s.one = s.zero := by
        rw [hxy.1, subSelf s s.one]
      have hwz : s.sub (s.mul y x) s.two = s.zero := by
        rw [hxy.2, subSelf s s.two]
      have hone := ncC_one s x y
      rw [hz, hwz, ncC_zero s x y] at hone
      exact h hone.symm

theorem intMulZero (a : Int) : a * 0 = 0 := by
  cases a with
  | ofNat n => rfl
  | negSucc n => rfl

theorem shifts_linear : Linear leftShift ∧ Linear rightShift := by
  constructor
  · constructor
    · intro f g i
      rfl
    · intro a f i
      rfl
  · constructor
    · intro f g i
      cases i with
      | zero => rfl
      | succ i => rfl
    · intro a f i
      cases i with
      | zero =>
        change (0 : Int) = a * 0
        exact (intMulZero a).symm
      | succ i => rfl

theorem shift_left_inverse (f : Seq) : SeqEq (leftShift (rightShift f)) f := by
  intro i
  rfl

theorem shift_failure :
    rightShift (leftShift e0) 0 = 0 ∧ e0 0 = 1 ∧
    rightShift (leftShift e0) 0 ≠ e0 0 :=
  ⟨rfl, rfl, nofun⟩

theorem weave_split (f : Seq) :
    SeqEq (weave (splitSeq f).1 (splitSeq f).2) f := by
  intro i
  cases parityForm i with
  | inl hi =>
    have hm : modN i 2 = 0 := by
      rw [hi]
      exact modTwoDouble (divN i 2)
    unfold weave splitSeq
    rw [hm, ite_eq_left rfl]
    exact congrArg f hi.symm
  | inr hi =>
    have hm : modN i 2 = 1 := by
      rw [hi]
      exact modTwoDoubleSucc (divN i 2)
    unfold weave splitSeq
    rw [hm, ite_eq_right nofun]
    exact congrArg f hi.symm

theorem split_weave (a b : Seq) :
    SeqEq (splitSeq (weave a b)).1 a ∧ SeqEq (splitSeq (weave a b)).2 b := by
  constructor
  · intro i
    change weave a b (2 * i) = a i
    unfold weave
    rw [modTwoDouble i, ite_eq_left rfl, divTwoDouble i]
  · intro i
    change weave a b (2 * i + 1) = b i
    unfold weave
    rw [modTwoDoubleSucc i, ite_eq_right nofun, divTwoDoubleSucc i]

end A

namespace B

def p (m : Nat) : Nat := 2 * m
def q (m : Nat) : Nat := p m + 1
def n (m : Nat) : Nat := p m * q m

def u (a : Nat) : Int := if a = 0 then 0 else 1
def v (m b : Nat) : Int := if b ≤ m then -1 else 0

def c (m j : Nat) : Int :=
  u (modN j (p m)) + v m (modN j (q m))

def M (m k l : Nat) : Int :=
  c m (modN (k + n m - l) (n m))

def delta (s a l : Nat) : Nat :=
  modN (modN a s + s - modN l s) s

def hit (i j : Nat) : Int := if i = j then 1 else 0

def L (m k t : Nat) : Int :=
  if t < p m then hit (modN k (p m)) t
  else hit (modN k (q m)) (t - p m)

def R (m t l : Nat) : Int :=
  let last := v m (delta (q m) (q m - 1) l)
  if t < p m then u (delta (p m) t l) + last
  else v m (delta (q m) (t - p m) l) - last

theorem natTwoTwoMul (a : Nat) : 2 * (2 * a) = 4 * a := by
  calc 2 * (2 * a) = (2 * 2) * a := (natMulAssoc 2 2 a).symm
    _ = 4 * a := rfl

theorem natDoubleMulSquare (a : Nat) : (2 * a) * (2 * a) = 4 * (a * a) := by
  have hin : a * (2 * a) = 2 * (a * a) := by
    calc a * (2 * a) = (a * 2) * a := (natMulAssoc a 2 a).symm
      _ = (2 * a) * a := by rw [Nat.mul_comm a 2]
      _ = 2 * (a * a) := natMulAssoc 2 a a
  calc (2 * a) * (2 * a) = 2 * (a * (2 * a)) := natMulAssoc 2 a (2 * a)
    _ = 2 * (2 * (a * a)) := by rw [hin]
    _ = 4 * (a * a) := natTwoTwoMul (a * a)

theorem diagonal (m k : Nat) (hm : 1 ≤ m) (hk : k < n m) :
    M m k k = -1 ∧ M m k k ≠ 0 := by
  have _hk := hk
  have hp : 0 < p m := by
    unfold p
    exact Nat.mul_pos (Nat.succ_pos 1) hm
  have hq : 0 < q m := by
    unfold q
    exact Nat.succ_pos (p m)
  have hn : 0 < n m := by
    unfold n
    exact Nat.mul_pos hp hq
  have hraw : k + n m - k = n m := by
    calc k + n m - k = n m + k - k := by rw [Nat.add_comm k (n m)]
      _ = n m := natAddSubCancel (n m) k
  unfold M
  rw [hraw, modN_self (n m) hn]
  unfold c u v
  rw [modN_of_lt (p m) 0 hp, modN_of_lt (q m) 0 hq,
      ite_eq_left rfl, ite_eq_left (Nat.zero_le m)]
  exact ⟨rfl, nofun⟩

theorem entry_range (m k l : Nat) (hm : 1 ≤ m)
    (hk : k < n m) (hl : l < n m) :
    M m k l = -1 ∨ M m k l = 0 ∨ M m k l = 1 := by
  have _huse : 1 ≤ m ∧ k < n m ∧ l < n m := ⟨hm, hk, hl⟩
  unfold M c u v
  cases Nat.decEq (modN (modN (k + n m - l) (n m)) (p m)) 0 with
  | isTrue hu0 =>
    rw [hu0, ite_eq_left rfl]
    cases Nat.decLe (modN (modN (k + n m - l) (n m)) (q m)) m with
    | isTrue hv1 =>
      rw [ite_eq_left hv1]
      exact Or.inl rfl
    | isFalse hv0 =>
      rw [ite_eq_right hv0]
      exact Or.inr (Or.inl rfl)
  | isFalse hu1 =>
    rw [ite_eq_right hu1]
    cases Nat.decLe (modN (modN (k + n m - l) (n m)) (q m)) m with
    | isTrue hv1 =>
      rw [ite_eq_left hv1]
      exact Or.inr (Or.inl rfl)
    | isFalse hv0 =>
      rw [ite_eq_right hv0]
      exact Or.inr (Or.inr rfl)

theorem natEqOneOfMulSuccEqOne (g d : Nat) (h : 1 = g * (d + 1)) : g = 1 := by
  have hd : 1 ≤ d + 1 := Nat.succ_pos d
  have hle : g ≤ 1 := by
    calc g = g * 1 := (Nat.mul_one g).symm
      _ ≤ g * (d + 1) := Nat.mul_le_mul_left g hd
      _ = 1 := h.symm
  cases natLeOneEqZeroOrEqOne hle with
  | inl hz =>
    rw [hz, Nat.zero_mul] at h
    exact False.elim (Nat.noConfusion h)
  | inr hg => exact hg

theorem consecutive (m g : Nat)
    (hp : ∃ a, p m = g * a) (hq : ∃ b, q m = g * b) : g = 1 := by
  obtain ⟨a, hpa⟩ := hp
  obtain ⟨b, hqb⟩ := hq
  have hsum : g * a + 1 = g * b := by
    calc g * a + 1 = p m + 1 := by rw [hpa]
      _ = q m := rfl
      _ = g * b := hqb
  have hltmul : g * a < g * b := by
    rw [← hsum]
    exact Nat.lt_add_one (g * a)
  have hab : a < b := natLtOfMulLtMulLeft hltmul
  obtain ⟨d, hd⟩ := natExistsEqAddOfLt hab
  have hdexp : b = a + (d + 1) := by
    calc b = a + d + 1 := hd
      _ = a + (d + 1) := Nat.add_assoc a d 1
  rw [hdexp, Nat.mul_add g a (d + 1)] at hsum
  have hone : 1 = g * (d + 1) := natAddLeftCancel hsum
  exact natEqOneOfMulSuccEqOne g d hone

theorem quadratic (m : Nat) :
    4 * n m = (4 * m) * (4 * m) + 2 * (4 * m) := by
  unfold n q p
  calc 4 * ((2 * m) * (2 * m + 1))
      = 4 * ((2 * m) * (2 * m) + 2 * m) := by
        rw [Nat.mul_add (2 * m) (2 * m) 1, Nat.mul_one]
    _ = 4 * ((2 * m) * (2 * m)) + 4 * (2 * m) :=
        Nat.mul_add 4 ((2 * m) * (2 * m)) (2 * m)
    _ = (4 * m) * (4 * m) + 2 * (4 * m) := by
        have h4 : 4 * m = 2 * (2 * m) := (natTwoTwoMul m).symm
        rw [h4, natDoubleMulSquare (2 * m), natTwoTwoMul (2 * m)]

/-! ### Helpers & Final Locked Proofs for `B.fooling` and `B.factorization` -/

theorem intZeroAdd : ∀ (x : Int), 0 + x = x
  | Int.ofNat n => congrArg Int.ofNat (Nat.zero_add n)
  | Int.negSucc _ => rfl

theorem intAddZero : ∀ (x : Int), x + 0 = x
  | Int.ofNat n => congrArg Int.ofNat (Nat.add_zero n)
  | Int.negSucc _ => rfl

theorem intZeroMul : ∀ (x : Int), 0 * x = 0
  | Int.ofNat n => congrArg Int.ofNat (Nat.zero_mul n)
  | Int.negSucc n => congrArg Int.negOfNat (Nat.zero_mul (n + 1))

theorem intOneMul : ∀ (x : Int), 1 * x = x
  | Int.ofNat n => congrArg Int.ofNat (Nat.one_mul n)
  | Int.negSucc n => congrArg Int.negSucc (by
      change (1 * (n + 1)) - 1 = n
      rw [Nat.one_mul, natAddSubCancel n 1])

theorem intAddCancelSmall (a b d : Int)
    (ha : a = 0 ∨ a = 1) (hb : b = -1 ∨ b = 0) (hd : d = -1 ∨ d = 0) :
    (a + d) + (b - d) = a + b := by
  cases ha with
  | inl ha0 =>
    rw [ha0]
    cases hb with
    | inl hb1 =>
      rw [hb1]
      cases hd with
      | inl hd1 => rw [hd1]; rfl
      | inr hd0 => rw [hd0]; rfl
    | inr hb0 =>
      rw [hb0]
      cases hd with
      | inl hd1 => rw [hd1]; rfl
      | inr hd0 => rw [hd0]; rfl
  | inr ha1 =>
    rw [ha1]
    cases hb with
    | inl hb1 =>
      rw [hb1]
      cases hd with
      | inl hd1 => rw [hd1]; rfl
      | inr hd0 => rw [hd0]; rfl
    | inr hb0 =>
      rw [hb0]
      cases hd with
      | inl hd1 => rw [hd1]; rfl
      | inr hd0 => rw [hd0]; rfl

theorem u_cases (a : Nat) : u a = 0 ∨ u a = 1 := by
  unfold u
  cases Nat.decEq a 0 with
  | isTrue h => rw [ite_eq_left h]; exact Or.inl rfl
  | isFalse h => rw [ite_eq_right h]; exact Or.inr rfl

theorem v_cases (m b : Nat) : v m b = -1 ∨ v m b = 0 := by
  unfold v
  cases Nat.decLe b m with
  | isTrue h => rw [ite_eq_left h]; exact Or.inl rfl
  | isFalse h => rw [ite_eq_right h]; exact Or.inr rfl

theorem sumZ_zero : ∀ (N : Nat) (f : Nat → Int),
    (∀ t, t < N → f t = 0) → sumZ N f = 0
  | 0, _, _ => rfl
  | N + 1, f, h => by
    change sumZ N f + f N = 0
    have h1 : sumZ N f = 0 := sumZ_zero N f (fun t ht => h t (Nat.lt_succ_of_lt ht))
    have h2 : f N = 0 := h N (Nat.lt_succ_self N)
    rw [h1, h2]
    rfl

theorem sumZ_single : ∀ (N idx : Nat) (f : Nat → Int),
    idx < N → (∀ t, t < N → t ≠ idx → f t = 0) → sumZ N f = f idx
  | 0, idx, _, hidx, _ => False.elim (Nat.not_lt_zero idx hidx)
  | N + 1, idx, f, hidx, h0 => by
    change sumZ N f + f N = f idx
    cases Nat.decEq idx N with
    | isTrue heq =>
      have hz : sumZ N f = 0 := sumZ_zero N f (fun t ht => by
        apply h0 t (Nat.lt_succ_of_lt ht)
        intro hti
        rw [heq] at hti
        rw [hti] at ht
        exact Nat.lt_irrefl N ht)
      rw [hz, intZeroAdd, heq]
    | isFalse hne =>
      have hilt : idx < N := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hidx) hne
      have ih : sumZ N f = f idx :=
        sumZ_single N idx f hilt (fun t ht htne => h0 t (Nat.lt_succ_of_lt ht) htne)
      have hN0 : f N = 0 := h0 N (Nat.lt_succ_self N) (fun h => hne h.symm)
      rw [ih, hN0, intAddZero]

theorem sumZ_two_hits : ∀ (N i1 i2 : Nat) (f : Nat → Int),
    i1 < i2 → i2 < N →
    (∀ t, t < N → t ≠ i1 → t ≠ i2 → f t = 0) →
    sumZ N f = f i1 + f i2
  | 0, _, i2, _, _, hi2, _ => False.elim (Nat.not_lt_zero i2 hi2)
  | N + 1, i1, i2, f, h12, hi2, h0 => by
    change sumZ N f + f N = f i1 + f i2
    cases Nat.decEq i2 N with
    | isTrue heq =>
      have hi1 : i1 < N := by rw [← heq]; exact h12
      have hs : sumZ N f = f i1 :=
        sumZ_single N i1 f hi1 (fun t ht ht1 => by
          apply h0 t (Nat.lt_succ_of_lt ht) ht1
          intro ht2
          rw [heq] at ht2
          rw [ht2] at ht
          exact Nat.lt_irrefl N ht)
      rw [hs, heq]
    | isFalse hne =>
      have hi2lt : i2 < N := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi2) hne
      have ih : sumZ N f = f i1 + f i2 :=
        sumZ_two_hits N i1 i2 f h12 hi2lt (fun t ht ht1 ht2 =>
          h0 t (Nat.lt_succ_of_lt ht) ht1 ht2)
      have hN1 : N ≠ i1 := by
        intro h
        rw [← h] at h12
        exact Nat.lt_irrefl N (Nat.lt_trans h12 hi2lt)
      have hN2 : N ≠ i2 := fun h => hne h.symm
      have hN0 : f N = 0 := h0 N (Nat.lt_succ_self N) hN1 hN2
      rw [ih, hN0, intAddZero]

theorem modN_modN_mul (s t a : Nat) (hs : 0 < s) :
    modN (modN a (s * t)) s = modN a s := by
  have hspec1 : a = (s * t) * divN a (s * t) + modN a (s * t) := qrSpec (s * t) a
  have hspec2 : modN a (s * t) = s * divN (modN a (s * t)) s + modN (modN a (s * t)) s :=
    qrSpec s (modN a (s * t))
  have hrepr : a = s * (t * divN a (s * t) + divN (modN a (s * t)) s) + modN (modN a (s * t)) s := by
    calc a = (s * t) * divN a (s * t) + modN a (s * t) := hspec1
      _ = s * (t * divN a (s * t)) + (s * divN (modN a (s * t)) s + modN (modN a (s * t)) s) := by
          rw [natMulAssoc s t (divN a (s * t)), ← hspec2]
      _ = (s * (t * divN a (s * t)) + s * divN (modN a (s * t)) s) + modN (modN a (s * t)) s :=
          (Nat.add_assoc _ _ _).symm
      _ = s * (t * divN a (s * t) + divN (modN a (s * t)) s) + modN (modN a (s * t)) s := by
          rw [← Nat.mul_add]
  have hlt : modN (modN a (s * t)) s < s := qrRemLt s (modN a (s * t)) hs
  exact (qrOfRepr s a _ _ hlt hrepr).2.symm

theorem modN_modN_mul_right (s t a : Nat) (ht : 0 < t) :
    modN (modN a (s * t)) t = modN a t := by
  rw [Nat.mul_comm s t]
  exact modN_modN_mul t s a ht

theorem modN_sub_pos_and_compl (N k l : Nat) (hk : k < N) (hl : l < N) (hne : k ≠ l) :
    0 < modN (k + N - l) N ∧
    modN (k + N - l) N < N ∧
    modN (l + N - k) N = N - modN (k + N - l) N := by
  have hN : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le k) hk
  have hlt : modN (k + N - l) N < N := qrRemLt N (k + N - l) hN
  cases Nat.decLe l k with
  | isTrue hlk =>
    have hlt_lk : l < k := Nat.lt_of_le_of_ne hlk (fun h => hne h.symm)
    have hdiff_pos : 0 < k - l := natSubPosOfLt hlt_lk
    have hdiff_lt : k - l < N := Nat.lt_of_le_of_lt (Nat.sub_le k l) hk
    have heq1 : k + N - l = N * 1 + (k - l) := by
      rw [Nat.mul_one, Nat.add_comm k N, natAddSubAssoc hlk N]
    have hm1 : modN (k + N - l) N = k - l := by
      rw [heq1]
      exact modN_mul_add N 1 (k - l) hdiff_lt
    have hkl_le : k ≤ l + N := Nat.le_trans (Nat.le_of_lt hk) (Nat.le_add_left N l)
    have h2lt : l + N - k < N := by
      have hsum : (l + N - k) + k = l + N := natSubAddCancel hkl_le
      have hlt2 : (l + N - k) + k < N + k := by
        rw [hsum, Nat.add_comm l N]
        exact Nat.add_lt_add_left hlt_lk N
      exact Nat.lt_of_add_lt_add_right hlt2
    have hm2 : modN (l + N - k) N = l + N - k := modN_of_lt N (l + N - k) h2lt
    have hcompl : l + N - k = N - (k - l) := by
      symm
      apply natSubEqOfEqAdd
      have hsum1 : (l + N - k) + k = l + N := natSubAddCancel hkl_le
      have hsum2 : (k - l) + l = k := natSubAddCancel hlk
      have hsum3 : ((l + N - k) + (k - l)) + l = N + l := by
        calc ((l + N - k) + (k - l)) + l
            = (l + N - k) + ((k - l) + l) := Nat.add_assoc _ _ _
          _ = (l + N - k) + k := by rw [hsum2]
          _ = l + N := hsum1
          _ = N + l := Nat.add_comm l N
      exact (natAddRightCancel hsum3).symm
    exact ⟨by rw [hm1]; exact hdiff_pos, hlt, by rw [hm2, hm1, hcompl]⟩
  | isFalse hnotlk =>
    have hlt_kl : k < l := Nat.lt_of_not_ge hnotlk
    have hle_kl : k ≤ l := Nat.le_of_lt hlt_kl
    have hl_le : l ≤ k + N := Nat.le_trans (Nat.le_of_lt hl) (Nat.le_add_left N k)
    have h1lt : k + N - l < N := by
      have hsum : (k + N - l) + l = k + N := natSubAddCancel hl_le
      have hlt1 : (k + N - l) + l < N + l := by
        rw [hsum, Nat.add_comm k N]
        exact Nat.add_lt_add_left hlt_kl N
      exact Nat.lt_of_add_lt_add_right hlt1
    have h1pos : 0 < k + N - l := natSubPosOfLt (by
      have h1 : l < N + k := Nat.lt_of_lt_of_le hl (Nat.le_add_right N k)
      rw [Nat.add_comm N k] at h1
      exact h1)
    have hm1 : modN (k + N - l) N = k + N - l := modN_of_lt N (k + N - l) h1lt
    have hdiff_lt : l - k < N := Nat.lt_of_le_of_lt (Nat.sub_le l k) hl
    have heq2 : l + N - k = N * 1 + (l - k) := by
      rw [Nat.mul_one, Nat.add_comm l N, natAddSubAssoc hle_kl N]
    have hm2 : modN (l + N - k) N = l - k := by
      rw [heq2]
      exact modN_mul_add N 1 (l - k) hdiff_lt
    have hcompl : l - k = N - (k + N - l) := by
      symm
      apply natSubEqOfEqAdd
      have hsum1 : (k + N - l) + l = k + N := natSubAddCancel hl_le
      have hsum2 : (l - k) + k = l := natSubAddCancel hle_kl
      have hsum3 : ((l - k) + (k + N - l)) + k = N + k := by
        calc ((l - k) + (k + N - l)) + k
            = (k + N - l) + ((l - k) + k) := by
                rw [Nat.add_comm (l - k) (k + N - l), Nat.add_assoc]
          _ = (k + N - l) + l := by rw [hsum2]
          _ = k + N := hsum1
          _ = N + k := Nat.add_comm k N
      exact (natAddRightCancel hsum3).symm
    exact ⟨by rw [hm1]; exact h1pos, hlt, by rw [hm2, hm1, hcompl]⟩

theorem modN_compl_div (s t j : Nat) (hs : 0 < s) (hj : j < s * t) :
    (modN j s = 0 → modN (s * t - j) s = 0) ∧
    (modN j s ≠ 0 → modN (s * t - j) s = s - modN j s) := by
  have hspec : j = s * divN j s + modN j s := qrSpec s j
  have hrlt : modN j s < s := qrRemLt s j hs
  constructor
  · intro hr0
    have hjeq : j = s * divN j s := by
      rw [hr0, Nat.add_zero] at hspec
      exact hspec
    have hqlt : divN j s < t := by
      have h1 : s * divN j s < s * t := by rw [← hjeq]; exact hj
      exact natLtOfMulLtMulLeft h1
    obtain ⟨d, hd⟩ := natExistsEqAddOfLt hqlt
    have hsub : s * t - j = s * (d + 1) := by
      apply natSubEqOfEqAdd
      calc s * t
          = s * (divN j s + (d + 1)) := by rw [hd, Nat.add_assoc]
        _ = s * divN j s + s * (d + 1) := Nat.mul_add s (divN j s) (d + 1)
        _ = s * (d + 1) + s * divN j s := Nat.add_comm _ _
        _ = s * (d + 1) + j := by rw [← hjeq]
    rw [hsub]
    exact modN_mul s (d + 1) hs
  · intro hrne
    have hrpos : 0 < modN j s := by
      cases Nat.decEq (modN j s) 0 with
      | isTrue h => exact False.elim (hrne h)
      | isFalse h =>
        cases h0 : modN j s with
        | zero => exact False.elim (h h0)
        | succ _ => exact Nat.succ_pos _
    have hqlt : divN j s < t := by
      have hle : s * divN j s ≤ j := by
        calc s * divN j s ≤ s * divN j s + modN j s := Nat.le_add_right _ _
          _ = j := hspec.symm
      exact natLtOfMulLtMulLeft (Nat.lt_of_le_of_lt hle hj)
    obtain ⟨d, hd⟩ := natExistsEqAddOfLt hqlt
    have hsr_lt : s - modN j s < s := by
      have h1 : (s - modN j s) + modN j s = s := natSubAddCancel (Nat.le_of_lt hrlt)
      have h2 : (s - modN j s) + 0 < (s - modN j s) + modN j s := Nat.add_lt_add_left hrpos _
      rw [Nat.add_zero, h1] at h2
      exact h2
    have hsub : s * t - j = s * d + (s - modN j s) := by
      apply natSubEqOfEqAdd
      have h1 : (s - modN j s) + modN j s = s := natSubAddCancel (Nat.le_of_lt hrlt)
      calc s * t
          = s * (divN j s + d + 1) := by rw [hd]
        _ = s * (divN j s + d) + s := by rw [Nat.mul_add, Nat.mul_one]
        _ = (s * divN j s + s * d) + ((s - modN j s) + modN j s) := by
            rw [Nat.mul_add, h1]
        _ = (s * d + s * divN j s) + ((s - modN j s) + modN j s) := by
            rw [Nat.add_comm (s * divN j s) (s * d)]
        _ = s * d + (s * divN j s + ((s - modN j s) + modN j s)) := Nat.add_assoc _ _ _
        _ = s * d + ((s - modN j s) + (s * divN j s + modN j s)) := by
            rw [← Nat.add_assoc (s * divN j s), Nat.add_comm (s * divN j s) (s - modN j s), Nat.add_assoc]
        _ = (s * d + (s - modN j s)) + (s * divN j s + modN j s) := (Nat.add_assoc _ _ _).symm
        _ = (s * d + (s - modN j s)) + j := by rw [← hspec]
    rw [hsub]
    exact modN_mul_add s d (s - modN j s) hsr_lt

theorem not_both_div_pq (m j : Nat) (hm : 1 ≤ m) (hj0 : 0 < j) (hjn : j < n m) :
    ¬ (modN j (p m) = 0 ∧ modN j (q m) = 0) := by
  intro ⟨hp0, hq0⟩
  have hp_pos : 0 < p m := Nat.mul_pos (Nat.succ_pos 1) hm
  have hjp : j = p m * divN j (p m) := by
    have hs : j = p m * divN j (p m) + modN j (p m) := qrSpec (p m) j
    rw [hp0, Nat.add_zero] at hs
    exact hs
  have hjq : j = q m * divN j (q m) := by
    have hs : j = q m * divN j (q m) + modN j (q m) := qrSpec (q m) j
    rw [hq0, Nat.add_zero] at hs
    exact hs
  let a := divN j (p m)
  let b := divN j (q m)
  have ha_pos : 0 < a := by
    cases ha : a with
    | zero =>
      have hjz : j = 0 := by rw [hjp, show divN j (p m) = 0 from ha, Nat.mul_zero]
      rw [hjz] at hj0
      exact False.elim (Nat.lt_irrefl 0 hj0)
    | succ _ => exact Nat.succ_pos _
  have ha_lt : a < q m := by
    have h1 : p m * a < p m * q m := by
      change p m * divN j (p m) < n m
      rw [← hjp]
      exact hjn
    exact natLtOfMulLtMulLeft h1
  have hqa : q m * a = q m * b + a := by
    change (p m + 1) * a = q m * b + a
    rw [natAddMul (p m) 1 a, Nat.one_mul]
    have hpa : p m * a = q m * b := by
      change p m * divN j (p m) = q m * divN j (q m)
      rw [← hjp, ← hjq]
    rw [hpa]
  have hba : b < a := by
    have h1 : q m * b < q m * a := by
      rw [hqa]
      have h2 : q m * b + 0 < q m * b + a := Nat.add_lt_add_left ha_pos (q m * b)
      rw [Nat.add_zero] at h2
      exact h2
    exact natLtOfMulLtMulLeft h1
  obtain ⟨d, hd⟩ := natExistsEqAddOfLt hba
  have ha_eq : a = q m * (d + 1) := by
    have h1 : q m * b + q m * (d + 1) = q m * b + a := by
      calc q m * b + q m * (d + 1)
          = q m * (b + (d + 1)) := (Nat.mul_add _ _ _).symm
        _ = q m * a := by rw [← Nat.add_assoc, ← hd]
        _ = q m * b + a := hqa
    exact (natAddLeftCancel h1).symm
  have hq_le_a : q m ≤ a := by
    rw [ha_eq]
    calc q m = q m * 1 := (Nat.mul_one (q m)).symm
      _ ≤ q m * (d + 1) := Nat.mul_le_mul_left (q m) (Nat.succ_pos d)
  exact Nat.lt_irrefl a (Nat.lt_of_lt_of_le ha_lt hq_le_a)

theorem fooling (m k l : Nat) (hm : 1 ≤ m)
    (hk : k < n m) (hl : l < n m) (hne : k ≠ l) :
    M m k l * M m l k = 0 := by
  have hp_pos : 0 < p m := Nat.mul_pos (Nat.succ_pos 1) hm
  have hq_pos : 0 < q m := Nat.succ_pos (p m)
  let j := modN (k + n m - l) (n m)
  let j' := modN (l + n m - k) (n m)
  have hpair := modN_sub_pos_and_compl (n m) k l hk hl hne
  have hj0 : 0 < j := hpair.1
  have hjn : j < n m := hpair.2.1
  have hj'_eq : j' = n m - j := hpair.2.2
  have hp_compl := modN_compl_div (p m) (q m) j hp_pos hjn
  have hq_compl : (modN j (q m) = 0 → modN (n m - j) (q m) = 0) ∧
                  (modN j (q m) ≠ 0 → modN (n m - j) (q m) = q m - modN j (q m)) := by
    have hswap : n m = q m * p m := Nat.mul_comm (p m) (q m)
    have hjn' : j < q m * p m := by rw [← hswap]; exact hjn
    have hc := modN_compl_div (q m) (p m) j hq_pos hjn'
    rw [← hswap] at hc
    exact hc
  change c m j * c m j' = 0
  cases Nat.decEq (modN j (p m)) 0 with
  | isTrue ha0 =>
    have hbne : modN j (q m) ≠ 0 := fun hb0 => not_both_div_pq m j hm hj0 hjn ⟨ha0, hb0⟩
    have ha'0 : modN j' (p m) = 0 := by rw [hj'_eq]; exact hp_compl.1 ha0
    have hb'_eq : modN j' (q m) = q m - modN j (q m) := by rw [hj'_eq]; exact hq_compl.2 hbne
    cases Nat.decLe (modN j (q m)) m with
    | isTrue hble =>
      have hnotle' : ¬ (q m - modN j (q m) ≤ m) := by
        intro hle'
        have hsum : (q m - modN j (q m)) + modN j (q m) = q m :=
          natSubAddCancel (Nat.le_of_lt (qrRemLt (q m) j hq_pos))
        have hle2 : q m ≤ m + m := by
          rw [← hsum]
          exact Nat.add_le_add hle' hble
        have h2m : m + m = 2 * m := by
          rw [Nat.succ_mul 1 m, Nat.one_mul]
        rw [h2m] at hle2
        exact Nat.lt_irrefl (2 * m) (Nat.lt_of_lt_of_le (Nat.lt_succ_self (2 * m)) hle2)
      have hcj' : c m j' = 0 := by
        unfold c u v
        rw [ha'0, hb'_eq, ite_eq_left rfl, ite_eq_right hnotle']
        rfl
      rw [hcj']
      exact A.intMulZero (c m j)
    | isFalse hbgt =>
      have hcj : c m j = 0 := by
        unfold c u v
        rw [ha0, ite_eq_left rfl, ite_eq_right hbgt]
        rfl
      rw [hcj]
      exact intZeroMul (c m j')
  | isFalse hane =>
    have ha'_ne : modN j' (p m) ≠ 0 := by
      have ha'_eq : modN j' (p m) = p m - modN j (p m) := by
        rw [hj'_eq]
        exact hp_compl.2 hane
      rw [ha'_eq]
      intro hz
      have hpos : 0 < p m - modN j (p m) := natSubPosOfLt (qrRemLt (p m) j hp_pos)
      rw [hz] at hpos
      exact Nat.lt_irrefl 0 hpos
    cases Nat.decEq (modN j (q m)) 0 with
    | isTrue hb0 =>
      have hcj : c m j = 0 := by
        unfold c u v
        rw [hb0, ite_eq_right hane, ite_eq_left (Nat.zero_le m)]
        rfl
      rw [hcj]
      exact intZeroMul (c m j')
    | isFalse hbne =>
      have hb'_eq : modN j' (q m) = q m - modN j (q m) := by rw [hj'_eq]; exact hq_compl.2 hbne
      cases Nat.decLe (modN j (q m)) m with
      | isTrue hble =>
        have hcj : c m j = 0 := by
          unfold c u v
          rw [ite_eq_right hane, ite_eq_left hble]
          rfl
        rw [hcj]
        exact intZeroMul (c m j')
      | isFalse hbgt =>
        have hbge : m + 1 ≤ modN j (q m) := Nat.lt_of_not_ge hbgt
        have hble' : q m - modN j (q m) ≤ m := by
          have hle_sum : q m ≤ m + modN j (q m) := by
            have hq_def : q m = m + (m + 1) := by
              unfold q p
              rw [← Nat.add_assoc, Nat.succ_mul 1 m, Nat.one_mul]
            exact Nat.le_trans (Nat.le_of_eq hq_def) (Nat.add_le_add_left hbge m)
          exact natSubLeIffLeAdd.mpr hle_sum
        have hcj' : c m j' = 0 := by
          unfold c u v
          rw [hb'_eq, ite_eq_right ha'_ne, ite_eq_left hble']
          rfl
        rw [hcj']
        exact A.intMulZero (c m j)

theorem modN_delta_eq (s t k l : Nat) (hs : 0 < s) (hl : l < s * t) :
    delta s (modN k s) l = modN (modN (k + s * t - l) (s * t)) s := by
  rw [modN_modN_mul s t (k + s * t - l) hs]
  unfold delta
  have hlt_l : modN l s < s := qrRemLt s l hs
  have hlt_k : modN k s < s := qrRemLt s k hs
  have hmod_mod : modN (modN k s) s = modN k s := modN_of_lt s (modN k s) hlt_k
  rw [hmod_mod]
  have hspec_k : k = s * divN k s + modN k s := qrSpec s k
  have hspec_l : l = s * divN l s + modN l s := qrSpec s l
  have hql_lt : divN l s < t := by
    have hle : s * divN l s ≤ l := by
      calc s * divN l s ≤ s * divN l s + modN l s := Nat.le_add_right _ _
        _ = l := hspec_l.symm
    exact natLtOfMulLtMulLeft (Nat.lt_of_le_of_lt hle hl)
  obtain ⟨d, hd⟩ := natExistsEqAddOfLt hql_lt
  have hml_le_s : modN l s ≤ modN k s + s := Nat.le_trans (Nat.le_of_lt hlt_l) (Nat.le_add_left s (modN k s))
  have hdiff : k + s * t - l = (modN k s + s - modN l s) + s * (divN k s + d) := by
    apply natSubEqOfEqAdd
    have h1 : (modN k s + s - modN l s) + modN l s = modN k s + s := natSubAddCancel hml_le_s
    have hstep : (s * divN k s + modN k s) + ((s * divN l s + s * d) + s) =
                 ((modN k s + s) + s * (divN k s + d)) + s * divN l s := by
      let A := s * divN k s
      let B := modN k s
      let C := s * divN l s
      let D := s * d
      have hmul : s * (divN k s + d) = A + D := Nat.mul_add s (divN k s) d
      rw [hmul]
      calc (A + B) + ((C + D) + s)
          = (B + A) + (s + (D + C)) := by
              rw [Nat.add_comm A B, Nat.add_comm (C + D) s, Nat.add_comm C D]
        _ = B + (A + (s + (D + C))) := Nat.add_assoc B A _
        _ = B + (s + (A + (D + C))) := by
              rw [← Nat.add_assoc A s (D + C), Nat.add_comm A s, Nat.add_assoc s A (D + C)]
        _ = (B + s) + (A + (D + C)) := (Nat.add_assoc B s _).symm
        _ = (B + s) + ((A + D) + C) := by rw [← Nat.add_assoc A D C]
        _ = ((B + s) + (A + D)) + C := (Nat.add_assoc (B + s) (A + D) C).symm
    calc k + s * t
        = (s * divN k s + modN k s) + s * (divN l s + d + 1) := by rw [← hspec_k, ← hd]
      _ = (s * divN k s + modN k s) + ((s * divN l s + s * d) + s) := by
          rw [Nat.mul_add, Nat.mul_one, Nat.mul_add]
      _ = ((modN k s + s) + s * (divN k s + d)) + s * divN l s := hstep
      _ = ((modN k s + s - modN l s) + modN l s + s * (divN k s + d)) + s * divN l s := by
          rw [h1]
      _ = ((modN k s + s - modN l s) + s * (divN k s + d)) + (s * divN l s + modN l s) := by
          rw [Nat.add_assoc (modN k s + s - modN l s) (modN l s) (s * (divN k s + d))]
          rw [Nat.add_comm (modN l s) (s * (divN k s + d))]
          rw [← Nat.add_assoc (modN k s + s - modN l s) (s * (divN k s + d)) (modN l s)]
          rw [Nat.add_assoc ((modN k s + s - modN l s) + s * (divN k s + d)) (modN l s) (s * divN l s)]
          rw [Nat.add_comm (modN l s) (s * divN l s)]
      _ = ((modN k s + s - modN l s) + s * (divN k s + d)) + l := by rw [← hspec_l]
  rw [hdiff]
  exact (modN_add_mul (modN k s + s - modN l s) s (divN k s + d) hs).symm

theorem modN_delta_eq_q (m k l : Nat) (hl : l < n m) :
    delta (q m) (modN k (q m)) l = modN (modN (k + n m - l) (n m)) (q m) := by
  have hq_pos : 0 < q m := Nat.succ_pos (p m)
  have hswap : n m = q m * p m := Nat.mul_comm (p m) (q m)
  rw [hswap] at hl ⊢
  exact modN_delta_eq (q m) (p m) k l hq_pos hl

theorem factorization (m k l : Nat) (hm : 1 ≤ m)
    (hk : k < n m) (hl : l < n m) :
    sumZ (4 * m) (fun t => L m k t * R m t l) = M m k l := by
  have _hk := hk
  have hp_pos : 0 < p m := Nat.mul_pos (Nat.succ_pos 1) hm
  have hq_pos : 0 < q m := Nat.succ_pos (p m)
  have h4m : 4 * m = p m + p m := by
    unfold p
    rw [← natTwoTwoMul m, Nat.succ_mul 1 (2 * m), Nat.one_mul]
  let i1 := modN k (p m)
  have hi1_lt_p : i1 < p m := qrRemLt (p m) k hp_pos
  have hi1_lt_4m : i1 < 4 * m := by
    rw [h4m]
    exact Nat.lt_of_lt_of_le hi1_lt_p (Nat.le_add_right (p m) (p m))
  let bq := modN k (q m)
  have hbq_lt_q : bq < q m := qrRemLt (q m) k hq_pos
  have hbq_le_p : bq ≤ p m := Nat.le_of_lt_succ hbq_lt_q
  let last := v m (delta (q m) (q m - 1) l)
  have hqm1 : q m - 1 = p m := natAddSubCancel (p m) 1
  have hf_i1 : L m k i1 * R m i1 l = u (delta (p m) i1 l) + last := by
    unfold L R hit
    rw [ite_eq_left hi1_lt_p, ite_eq_left rfl, intOneMul, ite_eq_left hi1_lt_p]
  have hu_eq : delta (p m) i1 l = modN (modN (k + n m - l) (n m)) (p m) :=
    modN_delta_eq (p m) (q m) k l hp_pos hl
  have hv_eq : delta (q m) bq l = modN (modN (k + n m - l) (n m)) (q m) :=
    modN_delta_eq_q m k l hl
  cases Nat.decEq bq (p m) with
  | isTrue hbq_last =>
    have hsum : sumZ (4 * m) (fun t => L m k t * R m t l) = L m k i1 * R m i1 l := by
      apply sumZ_single (4 * m) i1 (fun t => L m k t * R m t l) hi1_lt_4m
      intro t ht htne
      unfold L hit
      cases Nat.decLt t (p m) with
      | isTrue htp =>
        rw [ite_eq_left htp, ite_eq_right (fun h => htne h.symm), intZeroMul]
      | isFalse htge =>
        have hge : p m ≤ t := Nat.le_of_not_lt htge
        have hsub_lt : t - p m < p m := by
          have hsumt : (t - p m) + p m = t := natSubAddCancel hge
          have h1 : (t - p m) + p m < p m + p m := by rw [hsumt, ← h4m]; exact ht
          exact Nat.lt_of_add_lt_add_right h1
        have hneq : bq ≠ t - p m := by
          intro heq
          rw [hbq_last] at heq
          rw [← heq] at hsub_lt
          exact Nat.lt_irrefl (p m) hsub_lt
        rw [ite_eq_right htge, ite_eq_right hneq, intZeroMul]
    rw [hsum, hf_i1]
    unfold M c
    rw [hu_eq, ← hv_eq]
    have hlast_eq : last = v m (delta (q m) bq l) := by
      change v m (delta (q m) (q m - 1) l) = v m (delta (q m) bq l)
      rw [hqm1, hbq_last]
    rw [hlast_eq]
  | isFalse hbq_ne =>
    have hbq_lt_p : bq < p m := Nat.lt_of_le_of_ne hbq_le_p hbq_ne
    let i2 := p m + bq
    have hi1_lt_i2 : i1 < i2 := Nat.lt_of_lt_of_le hi1_lt_p (Nat.le_add_right (p m) bq)
    have hi2_lt_4m : i2 < 4 * m := by
      rw [h4m]
      exact Nat.add_lt_add_left hbq_lt_p (p m)
    have hnot_i2 : ¬ (i2 < p m) := by
      intro hlt
      exact Nat.lt_irrefl (p m) (Nat.lt_of_le_of_lt (Nat.le_add_right (p m) bq) hlt)
    have hi2_sub : i2 - p m = bq := natAddSubCancelLeft (p m) bq
    have hf_i2 : L m k i2 * R m i2 l = v m (delta (q m) bq l) - last := by
      unfold L R hit
      rw [ite_eq_right hnot_i2, hi2_sub, ite_eq_left rfl, intOneMul]
      dsimp
      rw [ite_eq_right hnot_i2]
    have hsum : sumZ (4 * m) (fun t => L m k t * R m t l) =
                L m k i1 * R m i1 l + L m k i2 * R m i2 l := by
      apply sumZ_two_hits (4 * m) i1 i2 (fun t => L m k t * R m t l) hi1_lt_i2 hi2_lt_4m
      intro t _ ht1 ht2
      unfold L hit
      cases Nat.decLt t (p m) with
      | isTrue htp =>
        rw [ite_eq_left htp, ite_eq_right (fun h => ht1 h.symm), intZeroMul]
      | isFalse htge =>
        have hge : p m ≤ t := Nat.le_of_not_lt htge
        have hneq : bq ≠ t - p m := by
          intro heq
          apply ht2
          have hsumt : (t - p m) + p m = t := natSubAddCancel hge
          rw [← heq, Nat.add_comm] at hsumt
          exact hsumt.symm
        rw [ite_eq_right htge, ite_eq_right hneq, intZeroMul]
    rw [hsum, hf_i1, hf_i2]
    unfold M c
    rw [hu_eq, ← hv_eq]
    exact intAddCancelSmall _ _ _ (u_cases _) (v_cases _ _) (v_cases _ _)

end B

namespace C

def hist {α : Type} (z : α) (step : Nat → (Nat → α) → α) :
    Nat → (Nat → α)
  | 0 => fun _ => z
  | t + 1 => fun i =>
    if i = t then step t (hist z step t) else hist z step t i

def earlier {α : Type} (z : α) (step : Nat → (Nat → α) → α)
    (i : Nat) : α :=
  hist z step (i + 1) i

def a061313 : Nat → Nat :=
  earlier 0 (fun i get =>
    if i < 2 then 0
    else if modN i 2 = 0 then get (divN i 2) + 1
    else get (divN i 2 + 1) + 2)

theorem histStableAux {α : Type} (z : α) (step : Nat → (Nat → α) → α)
    (i d : Nat) :
    hist z step (i + 1 + d) i = earlier z step i := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have ht : i + 1 + (d + 1) = (i + 1 + d) + 1 :=
      Nat.add_assoc (i + 1) d 1
    rw [ht]
    unfold hist
    have hlt : i < i + 1 + d := by
      have hp : 0 < d + 1 := Nat.succ_pos d
      have hmain : i < i + (d + 1) := Nat.lt_add_of_pos_right hp
      have hcomm : i + (d + 1) = i + 1 + d := by
        calc i + (d + 1) = i + d + 1 := Nat.add_assoc i d 1
          _ = i + 1 + d := (Nat.add_right_comm i 1 d).symm
      rw [hcomm] at hmain
      exact hmain
    have hne : ¬ i = i + 1 + d := Nat.ne_of_lt hlt
    rw [ite_eq_right hne]
    exact ih

theorem earlierStep {α : Type} (z : α) (step : Nat → (Nat → α) → α)
    (i : Nat) :
    earlier z step i = step i (hist z step i) := by
  change (if i = i then step i (hist z step i) else hist z step i i) =
    step i (hist z step i)
  rw [ite_eq_left rfl]

def tree {α : Type} (below root : α) (goL goR : α → α) : Nat → α :=
  earlier below (fun i get =>
    if i < 2 then below
    else if i = 2 then root
    else if modN i 2 = 0 then goR (get (divN i 2))
    else goL (get (divN i 2 + 1)))

structure Mat2 where
  pL : Nat
  qL : Nat
  pR : Nat
  qR : Nat

def rootMat : Mat2 := ⟨0, 1, 1, 1⟩

def leftMat (s : Mat2) : Mat2 :=
  ⟨s.pL, s.qL, s.pL + s.pR, s.qL + s.qR⟩

def rightMat (s : Mat2) : Mat2 :=
  ⟨s.pL + s.pR, s.qL + s.qR, s.pR, s.qR⟩

def sbMat : Nat → Mat2 := tree rootMat rootMat leftMat rightMat

def sbMediant (n : Nat) : Nat × Nat :=
  let s := sbMat n
  (s.pL + s.pR, s.qL + s.qR)

def bumpFrom (a : Nat) : List Nat → List Nat
  | [] => [a + 1]
  | b :: xs => a :: bumpFrom b xs

def bumpLast : List Nat → List Nat
  | [] => []
  | a :: xs => bumpFrom a xs

def hirzCF : Nat → List Nat :=
  tree [1] [1, 2] (fun xs => xs ++ [2]) bumpLast

abbrev Frac := Nat × Nat

def cfStep (s : Frac × Frac) (b : Nat) : Frac × Frac :=
  let prev := s.1
  let cur := s.2
  (cur, (b * cur.1 - prev.1, b * cur.2 - prev.2))

def hirzEval : List Nat → Frac
  | [] => (1, 0)
  | h :: xs => (xs.foldl cfStep ((1, 0), (h, 1))).2

def hirzSum : List Nat → Nat
  | [] => 0
  | b :: xs => b + hirzSum xs

def GoodTail : List Nat → Prop
  | [] => True
  | b :: xs => 2 ≤ b ∧ GoodTail xs

theorem twoSuccTime (j : Nat) : (j + 1) + 1 + j = 2 * (j + 1) := by
  calc (j + 1) + 1 + j = (j + 1) + j + 1 := Nat.add_right_comm (j + 1) 1 j
    _ = (j + 1) + (j + 1) := (Nat.add_succ (j + 1) j).symm
    _ = 2 * (j + 1) := (Nat.two_mul (j + 1)).symm

theorem twoSuccOddTime (j : Nat) : (j + 2) + 1 + j = 2 * (j + 1) + 1 := by
  have h := congrArg (fun t => t + 1) (twoSuccTime j)
  calc (j + 2) + 1 + j = (j + 1 + 1) + 1 + j := rfl
    _ = (j + 1 + 1) + j + 1 := Nat.add_right_comm (j + 1 + 1) 1 j
    _ = ((j + 1) + 1 + j) + 1 := rfl
    _ = 2 * (j + 1) + 1 := h

theorem doubleAddTwoPred (j : Nat) :
    2 * (j + 2) - 1 = 2 * (j + 1) + 1 := by
  have h : 2 * (j + 2) = 2 * (j + 1) + 2 := Nat.mul_succ 2 (j + 1)
  rw [h]
  exact rfl

theorem twoLtDoubleAddOne (j : Nat) : 2 < 2 * (j + 1) + 1 := by
  have hge : 2 ≤ 2 * (j + 1) := by
    have hx : 2 * (j + 1) = 2 + 2 * j := by
      calc 2 * (j + 1) = 2 * j + 2 := Nat.mul_succ 2 j
        _ = 2 + 2 * j := Nat.add_comm (2 * j) 2
    rw [hx]
    exact Nat.le_add_right 2 (2 * j)
  exact Nat.lt_of_le_of_lt hge (Nat.lt_add_one (2 * (j + 1)))

theorem twoLtDoubleAddTwo (j : Nat) : 2 < 2 * (j + 2) := by
  have hx : 2 * (j + 2) = 2 + 2 * (j + 1) := by
    calc 2 * (j + 2) = 2 * (j + 1) + 2 := Nat.mul_succ 2 (j + 1)
      _ = 2 + 2 * (j + 1) := Nat.add_comm (2 * (j + 1)) 2
  rw [hx]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.succ_pos 1) (Nat.succ_pos j))

theorem a_one : a061313 1 = 0 := rfl

theorem a_even (k : Nat) (hk : 1 ≤ k) :
    a061313 (2 * k) = a061313 k + 1 := by
  cases k with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hk)
  | succ j =>
    unfold a061313
    rw [earlierStep]
    have hge : 2 ≤ 2 * (j + 1) := by
      have hx : 2 * (j + 1) = 2 + 2 * j := by
        calc 2 * (j + 1) = 2 * j + 2 := Nat.mul_succ 2 j
          _ = 2 + 2 * j := Nat.add_comm (2 * j) 2
      rw [hx]
      exact Nat.le_add_right 2 (2 * j)
    have hnot : ¬ 2 * (j + 1) < 2 := Nat.not_lt_of_le hge
    rw [ite_eq_right hnot, modTwoDouble (j + 1), ite_eq_left rfl,
        divTwoDouble (j + 1)]
    have hstab := histStableAux 0
      (fun i get =>
        if i < 2 then 0
        else if modN i 2 = 0 then get (divN i 2) + 1
        else get (divN i 2 + 1) + 2) (j + 1) j
    rw [twoSuccTime j] at hstab
    exact congrArg (fun t => t + 1) hstab

theorem a_odd (k : Nat) (hk : 1 ≤ k) :
    a061313 (2 * k + 1) = a061313 (k + 1) + 2 := by
  cases k with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hk)
  | succ j =>
    unfold a061313
    rw [earlierStep]
    have hgeeven : 2 ≤ 2 * (j + 1) := by
      have hx : 2 * (j + 1) = 2 + 2 * j := by
        calc 2 * (j + 1) = 2 * j + 2 := Nat.mul_succ 2 j
          _ = 2 + 2 * j := Nat.add_comm (2 * j) 2
      rw [hx]
      exact Nat.le_add_right 2 (2 * j)
    have hle : 2 * (j + 1) ≤ 2 * (j + 1) + 1 :=
      Nat.le_add_right (2 * (j + 1)) 1
    have hnot : ¬ 2 * (j + 1) + 1 < 2 :=
      Nat.not_lt_of_le (Nat.le_trans hgeeven hle)
    rw [ite_eq_right hnot, modTwoDoubleSucc (j + 1), ite_eq_right nofun,
        divTwoDoubleSucc (j + 1)]
    have hstab := histStableAux 0
      (fun i get =>
        if i < 2 then 0
        else if modN i 2 = 0 then get (divN i 2) + 1
        else get (divN i 2 + 1) + 2) (j + 2) j
    rw [twoSuccOddTime j] at hstab
    exact congrArg (fun t => t + 2) hstab

theorem sb_root : sbMat 2 = rootMat := rfl

theorem sbMatEvenAux (n : Nat) (hn : 2 ≤ n) :
    sbMat (2 * n) = rightMat (sbMat n) := by
  cases n with
  | zero => exact False.elim (Nat.not_succ_le_zero 1 hn)
  | succ n0 =>
    cases n0 with
    | zero =>
      have h10 : 1 ≤ 0 := Nat.le_of_succ_le_succ hn
      exact False.elim (Nat.not_succ_le_zero 0 h10)
    | succ j =>
      unfold sbMat tree
      rw [earlierStep]
      have hgt : 2 < 2 * (j + 2) := twoLtDoubleAddTwo j
      have hnotlt : ¬ 2 * (j + 2) < 2 :=
        Nat.not_lt_of_le (Nat.le_of_lt hgt)
      have hne : ¬ 2 * (j + 2) = 2 := Nat.ne_of_gt hgt
      rw [ite_eq_right hnotlt, ite_eq_right hne,
          modTwoDouble (j + 2), ite_eq_left rfl, divTwoDouble (j + 2)]
      have hstab := histStableAux rootMat
        (fun i get =>
          if i < 2 then rootMat
          else if i = 2 then rootMat
          else if modN i 2 = 0 then rightMat (get (divN i 2))
          else leftMat (get (divN i 2 + 1))) (j + 2) (j + 1)
      rw [twoSuccTime (j + 1)] at hstab
      exact congrArg rightMat hstab

theorem sbMatOddAux (n : Nat) (hn : 2 ≤ n) :
    sbMat (2 * n - 1) = leftMat (sbMat n) := by
  cases n with
  | zero => exact False.elim (Nat.not_succ_le_zero 1 hn)
  | succ n0 =>
    cases n0 with
    | zero =>
      have h10 : 1 ≤ 0 := Nat.le_of_succ_le_succ hn
      exact False.elim (Nat.not_succ_le_zero 0 h10)
    | succ j =>
      rw [doubleAddTwoPred j]
      unfold sbMat tree
      rw [earlierStep]
      have hgt : 2 < 2 * (j + 1) + 1 := twoLtDoubleAddOne j
      have hnotlt : ¬ 2 * (j + 1) + 1 < 2 :=
        Nat.not_lt_of_le (Nat.le_of_lt hgt)
      have hne : ¬ 2 * (j + 1) + 1 = 2 := Nat.ne_of_gt hgt
      rw [ite_eq_right hnotlt, ite_eq_right hne,
          modTwoDoubleSucc (j + 1), ite_eq_right nofun,
          divTwoDoubleSucc (j + 1)]
      have hstab := histStableAux rootMat
        (fun i get =>
          if i < 2 then rootMat
          else if i = 2 then rootMat
          else if modN i 2 = 0 then rightMat (get (divN i 2))
          else leftMat (get (divN i 2 + 1))) (j + 2) j
      rw [twoSuccOddTime j] at hstab
      exact congrArg leftMat hstab

theorem sb_children (n : Nat) (hn : 2 ≤ n) :
    sbMat (2 * n - 1) = leftMat (sbMat n) ∧
    sbMat (2 * n) = rightMat (sbMat n) :=
  ⟨sbMatOddAux n hn, sbMatEvenAux n hn⟩

theorem sbInduction (P : Nat → Prop)
    (h2 : P 2)
    (hodd : ∀ n, 2 ≤ n → P n → P (2 * n - 1))
    (heven : ∀ n, 2 ≤ n → P n → P (2 * n)) :
    ∀ n, 2 ≤ n → P n := by
  intro n
  revert n
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    cases Nat.decEq n 2 with
    | isTrue hn2 =>
      cases hn2
      exact h2
    | isFalse hn2 =>
      generalize hmdiv : divN n 2 = m
      have hpar := parityForm n
      rw [hmdiv] at hpar
      cases hpar with
      | inl hpare =>
        cases m with
        | zero =>
          rw [hpare] at hn
          exact False.elim (Nat.not_succ_le_zero 1 hn)
        | succ m0 =>
          cases m0 with
          | zero =>
            exact False.elim (hn2 hpare)
          | succ m1 =>
            have hmge : 2 ≤ Nat.succ (Nat.succ m1) := Nat.le_add_left 2 m1
            have hmpos : 0 < Nat.succ (Nat.succ m1) := Nat.succ_pos (Nat.succ m1)
            have hltm : Nat.succ (Nat.succ m1) < n := by
              rw [hpare]
              exact natSelfLtDouble (Nat.succ (Nat.succ m1)) hmpos
            have hrec := ih (Nat.succ (Nat.succ m1)) hltm hmge
            have hchild := heven (Nat.succ (Nat.succ m1)) hmge hrec
            rw [hpare]
            exact hchild
      | inr hparo =>
        cases m with
        | zero =>
          rw [hparo] at hn
          have h10 : 1 ≤ 0 := Nat.le_of_succ_le_succ hn
          exact False.elim (Nat.not_succ_le_zero 0 h10)
        | succ m0 =>
          have hmpos : 0 < Nat.succ m0 := Nat.succ_pos m0
          have hmge : 2 ≤ Nat.succ m0 + 1 := by
            change 2 ≤ Nat.succ (Nat.succ m0)
            exact Nat.le_add_left 2 m0
          have hlt1 : Nat.succ m0 + 1 < 2 * Nat.succ m0 + 1 := by
            exact Nat.succ_lt_succ (natSelfLtDouble (Nat.succ m0) hmpos)
          have hltm : Nat.succ m0 + 1 < n := by
            rw [hparo]
            exact hlt1
          have hrec := ih (Nat.succ m0 + 1) hltm hmge
          have hchild := hodd (Nat.succ m0 + 1) hmge hrec
          have hidx : 2 * (Nat.succ m0 + 1) - 1 = n := by
            calc 2 * (Nat.succ m0 + 1) - 1 = 2 * Nat.succ m0 + 1 :=
                  twoMulSuccPredAll (Nat.succ m0)
              _ = n := hparo.symm
          rw [hidx] at hchild
          exact hchild

theorem detLeftStep (pL qL pR qR : Nat)
    (h : pR * qL = pL * qR + 1) :
    (pL + pR) * qL = pL * (qL + qR) + 1 := by
  rw [natAddMul, Nat.mul_add, h, Nat.add_assoc]

theorem detRightStep (pL qL pR qR : Nat)
    (h : pR * qL = pL * qR + 1) :
    pR * (qL + qR) = (pL + pR) * qR + 1 := by
  rw [Nat.mul_add, natAddMul, h, Nat.add_right_comm]

theorem unimodular (n : Nat) (hn : 2 ≤ n) :
    (sbMat n).pR * (sbMat n).qL = (sbMat n).pL * (sbMat n).qR + 1 := by
  exact sbInduction
    (fun n => (sbMat n).pR * (sbMat n).qL =
      (sbMat n).pL * (sbMat n).qR + 1)
    rfl
    (fun m hm ih => by
      rw [sbMatOddAux m hm]
      exact detLeftStep (sbMat m).pL (sbMat m).qL (sbMat m).pR (sbMat m).qR ih)
    (fun m hm ih => by
      rw [sbMatEvenAux m hm]
      exact detRightStep (sbMat m).pL (sbMat m).qL (sbMat m).pR (sbMat m).qR ih)
    n hn

theorem treeEvenAux {α : Type} (below root : α) (goL goR : α → α)
    (n : Nat) (hn : 2 ≤ n) :
    tree below root goL goR (2 * n) = goR (tree below root goL goR n) := by
  cases n with
  | zero => exact False.elim (Nat.not_succ_le_zero 1 hn)
  | succ n0 =>
    cases n0 with
    | zero =>
      have h10 : 1 ≤ 0 := Nat.le_of_succ_le_succ hn
      exact False.elim (Nat.not_succ_le_zero 0 h10)
    | succ j =>
      unfold tree
      rw [earlierStep]
      have hgt : 2 < 2 * (j + 2) := twoLtDoubleAddTwo j
      have hnotlt : ¬ 2 * (j + 2) < 2 :=
        Nat.not_lt_of_le (Nat.le_of_lt hgt)
      have hne : ¬ 2 * (j + 2) = 2 := Nat.ne_of_gt hgt
      rw [ite_eq_right hnotlt, ite_eq_right hne,
          modTwoDouble (j + 2), ite_eq_left rfl, divTwoDouble (j + 2)]
      have hstab := histStableAux below
        (fun i get =>
          if i < 2 then below
          else if i = 2 then root
          else if modN i 2 = 0 then goR (get (divN i 2))
          else goL (get (divN i 2 + 1))) (j + 2) (j + 1)
      rw [twoSuccTime (j + 1)] at hstab
      exact congrArg goR hstab

theorem treeOddAux {α : Type} (below root : α) (goL goR : α → α)
    (n : Nat) (hn : 2 ≤ n) :
    tree below root goL goR (2 * n - 1) = goL (tree below root goL goR n) := by
  cases n with
  | zero => exact False.elim (Nat.not_succ_le_zero 1 hn)
  | succ n0 =>
    cases n0 with
    | zero =>
      have h10 : 1 ≤ 0 := Nat.le_of_succ_le_succ hn
      exact False.elim (Nat.not_succ_le_zero 0 h10)
    | succ j =>
      rw [doubleAddTwoPred j]
      unfold tree
      rw [earlierStep]
      have hgt : 2 < 2 * (j + 1) + 1 := twoLtDoubleAddOne j
      have hnotlt : ¬ 2 * (j + 1) + 1 < 2 :=
        Nat.not_lt_of_le (Nat.le_of_lt hgt)
      have hne : ¬ 2 * (j + 1) + 1 = 2 := Nat.ne_of_gt hgt
      rw [ite_eq_right hnotlt, ite_eq_right hne,
          modTwoDoubleSucc (j + 1), ite_eq_right nofun,
          divTwoDoubleSucc (j + 1)]
      have hstab := histStableAux below
        (fun i get =>
          if i < 2 then below
          else if i = 2 then root
          else if modN i 2 = 0 then goR (get (divN i 2))
          else goL (get (divN i 2 + 1))) (j + 2) j
      rw [twoSuccOddTime j] at hstab
      exact congrArg goL hstab

theorem hirzCFEvenAux (n : Nat) (hn : 2 ≤ n) :
    hirzCF (2 * n) = bumpLast (hirzCF n) :=
  treeEvenAux [1] [1, 2] (fun xs => xs ++ [2]) bumpLast n hn

theorem hirzCFOddAux (n : Nat) (hn : 2 ≤ n) :
    hirzCF (2 * n - 1) = hirzCF n ++ [2] :=
  treeOddAux [1] [1, 2] (fun xs => xs ++ [2]) bumpLast n hn

def CFOrdered (st : Frac × Frac) : Prop :=
  st.1.1 ≤ st.2.1 ∧ st.1.2 ≤ st.2.2

theorem cfStepOrdered (st : Frac × Frac) (b : Nat)
    (hb : 2 ≤ b) (h : CFOrdered st) : CFOrdered (cfStep st b) := by
  cases st with
  | mk prev cur =>
    cases prev with
    | mk p1 p2 =>
      cases cur with
      | mk c1 c2 =>
        exact ⟨natCurLeStep hb h.1, natCurLeStep hb h.2⟩

theorem foldlAppendOne {α β : Type} (f : α → β → α) (init : α) (b : β) :
    ∀ xs : List β, List.foldl f init (xs ++ [b]) = f (List.foldl f init xs) b
  | [] => rfl
  | c :: xs => by
    exact foldlAppendOne f (f init c) b xs

theorem stepCoordSucc (b c prev : Nat) (hb : 2 ≤ b) (hp : prev ≤ c) :
    (b + 1) * c - prev = (b * c - prev) + c := by
  have hb1 : 1 ≤ b := Nat.le_trans (Nat.succ_pos 1) hb
  have hc_le_bc : c ≤ b * c := by
    calc c = 1 * c := (Nat.one_mul c).symm
      _ ≤ b * c := Nat.mul_le_mul_right c hb1
  have hpbc : prev ≤ b * c := Nat.le_trans hp hc_le_bc
  calc (b + 1) * c - prev = (b * c + 1 * c) - prev := by rw [natAddMul b 1 c]
    _ = (b * c + c) - prev := by rw [Nat.one_mul c]
    _ = (b * c - prev) + c := natSubAddComm hpbc

theorem leftStepCoord (a b : Nat) : 2 * (a + b) - b = a + (a + b) := by
  have hre : (a + b) + (a + b) = (a + (a + b)) + b := by
    calc (a + b) + (a + b) = a + (b + (a + b)) := Nat.add_assoc a b (a + b)
      _ = a + ((b + a) + b) := congrArg (fun t => a + t) (Nat.add_assoc b a b).symm
      _ = a + ((a + b) + b) := by rw [Nat.add_comm b a]
      _ = a + (a + b) + b := (Nat.add_assoc a (a + b) b).symm
  calc 2 * (a + b) - b = ((a + b) + (a + b)) - b := by rw [Nat.two_mul (a + b)]
    _ = (a + (a + b)) + b - b := by rw [hre]
    _ = a + (a + b) := natAddSubCancel (a + (a + b)) b

theorem cfInitialOrdered : CFOrdered ((1, 0), (1, 1)) :=
  ⟨Nat.le_refl 1, Nat.zero_le 1⟩

theorem foldlBumpFromRel :
    ∀ (b : Nat) (xs : List Nat) (init : Frac × Frac),
      2 ≤ b → GoodTail xs → CFOrdered init →
      List.foldl cfStep init (bumpFrom b xs) =
        let st := List.foldl cfStep init (b :: xs)
        (st.1, (st.2.1 + st.1.1, st.2.2 + st.1.2))
  | b, [], init, hb, _hg, ho => by
    cases init with
    | mk prev cur =>
      cases prev with
      | mk p1 p2 =>
        cases cur with
        | mk c1 c2 =>
          dsimp [bumpFrom, List.foldl, cfStep]
          congr
          · exact stepCoordSucc b c1 p1 hb ho.1
          · exact stepCoordSucc b c2 p2 hb ho.2
  | b, c :: xs, init, hb, hg, ho => by
    exact foldlBumpFromRel c xs (cfStep init b) hg.1 hg.2
      (cfStepOrdered init b hb ho)

theorem goodTailAppendTwo : ∀ xs : List Nat,
    GoodTail xs → GoodTail (xs ++ [2])
  | [], _ => ⟨Nat.le_refl 2, True.intro⟩
  | _b :: xs, h =>
    ⟨h.1, goodTailAppendTwo xs h.2⟩

theorem goodTailBumpFrom : ∀ (b : Nat) (xs : List Nat),
    2 ≤ b → GoodTail xs → GoodTail (bumpFrom b xs)
  | b, [], hb, _ =>
    ⟨Nat.le_trans hb (Nat.le_add_right b 1), True.intro⟩
  | _b, c :: xs, hb, h =>
    ⟨hb, goodTailBumpFrom c xs h.1 h.2⟩

theorem bumpFromNonEmpty (b : Nat) (xs : List Nat) :
    bumpFrom b xs ≠ [] := by
  cases xs with
  | nil => nofun
  | cons c cs => nofun

theorem appendTwoNonEmpty (xs : List Nat) (h : xs ≠ []) :
    xs ++ [2] ≠ [] := by
  cases xs with
  | nil => exact False.elim (h rfl)
  | cons c cs => nofun

theorem canonicalStrong (n : Nat) (hn : 2 ≤ n) :
    ∃ xs : List Nat, hirzCF n = (1 :: xs) ∧ xs ≠ [] ∧ GoodTail xs := by
  exact sbInduction
    (fun n => ∃ xs : List Nat, hirzCF n = (1 :: xs) ∧ xs ≠ [] ∧ GoodTail xs)
    ⟨[2], rfl, nofun, ⟨Nat.le_refl 2, True.intro⟩⟩
    (fun m hm ih => by
      rw [hirzCFOddAux m hm]
      obtain ⟨xs, hcf, hne, hg⟩ := ih
      rw [hcf]
      exact ⟨xs ++ [2], rfl, appendTwoNonEmpty xs hne, goodTailAppendTwo xs hg⟩)
    (fun m hm ih => by
      rw [hirzCFEvenAux m hm]
      obtain ⟨xs, hcf, hne, hg⟩ := ih
      cases xs with
      | nil => exact False.elim (hne rfl)
      | cons b ys =>
        rw [hcf]
        exact ⟨bumpFrom b ys, rfl, bumpFromNonEmpty b ys,
          goodTailBumpFrom b ys hg.1 hg.2⟩)
    n hn

theorem canonical (n : Nat) (hn : 2 ≤ n) :
    ∃ xs : List Nat, hirzCF n = (1 :: xs) ∧ GoodTail xs := by
  obtain ⟨xs, hcf, _hne, hg⟩ := canonicalStrong n hn
  exact ⟨xs, hcf, hg⟩

theorem evalStateStrong (n : Nat) (hn : 2 ≤ n) :
    ∃ xs : List Nat, hirzCF n = (1 :: xs) ∧ xs ≠ [] ∧ GoodTail xs ∧
      List.foldl cfStep ((1, 0), (1, 1)) xs =
        (((sbMat n).pR, (sbMat n).qR),
          ((sbMat n).pL + (sbMat n).pR, (sbMat n).qL + (sbMat n).qR)) := by
  exact sbInduction
    (fun n => ∃ xs : List Nat, hirzCF n = (1 :: xs) ∧ xs ≠ [] ∧ GoodTail xs ∧
      List.foldl cfStep ((1, 0), (1, 1)) xs =
        (((sbMat n).pR, (sbMat n).qR),
          ((sbMat n).pL + (sbMat n).pR, (sbMat n).qL + (sbMat n).qR)))
    ⟨[2], rfl, nofun, ⟨Nat.le_refl 2, True.intro⟩, rfl⟩
    (fun m hm ih => by
      obtain ⟨xs, hcf, hne, hg, hstate⟩ := ih
      rw [hirzCFOddAux m hm, hcf]
      refine ⟨xs ++ [2], rfl, appendTwoNonEmpty xs hne,
        goodTailAppendTwo xs hg, ?_⟩
      rw [foldlAppendOne cfStep ((1, 0), (1, 1)) 2 xs, hstate,
          sbMatOddAux m hm]
      cases hsm : sbMat m with
      | mk pL qL pR qR =>
        dsimp [cfStep, leftMat]
        congr
        · exact leftStepCoord pL pR
        · exact leftStepCoord qL qR)
    (fun m hm ih => by
      obtain ⟨xs, hcf, hne, hg, hstate⟩ := ih
      rw [hirzCFEvenAux m hm]
      cases xs with
      | nil => exact False.elim (hne rfl)
      | cons b ys =>
        rw [hcf]
        refine ⟨bumpFrom b ys, rfl, bumpFromNonEmpty b ys,
          goodTailBumpFrom b ys hg.1 hg.2, ?_⟩
        rw [foldlBumpFromRel b ys ((1, 0), (1, 1)) hg.1 hg.2 cfInitialOrdered,
            hstate, sbMatEvenAux m hm]
        cases hsm : sbMat m with
        | mk pL qL pR qR =>
          dsimp [rightMat])
    n hn

theorem eval_exact (n : Nat) (hn : 2 ≤ n) :
    hirzEval (hirzCF n) = sbMediant n := by
  obtain ⟨xs, hcf, _hne, _hg, hstate⟩ := evalStateStrong n hn
  rw [hcf]
  change (List.foldl cfStep ((1, 0), (1, 1)) xs).2 = sbMediant n
  rw [hstate]
  rfl

theorem hirzSumAppendTwo : ∀ xs : List Nat,
    hirzSum (xs ++ [2]) = hirzSum xs + 2
  | [] => rfl
  | _b :: xs => by
    change (_b + hirzSum (xs ++ [2])) = (_b + hirzSum xs) + 2
    rw [hirzSumAppendTwo xs, Nat.add_assoc]

theorem hirzSumBumpFrom : ∀ (b : Nat) (xs : List Nat),
    hirzSum (bumpFrom b xs) = hirzSum (b :: xs) + 1
  | b, [] => rfl
  | b, c :: xs => by
    change b + hirzSum (bumpFrom c xs) = (b + (c + hirzSum xs)) + 1
    rw [hirzSumBumpFrom c xs]
    exact (Nat.add_assoc b (c + hirzSum xs) 1).symm

theorem hirzSumBumpLastCons (b : Nat) (xs : List Nat) :
    hirzSum (bumpLast (b :: xs)) = hirzSum (b :: xs) + 1 := by
  change hirzSum (bumpFrom b xs) = hirzSum (b :: xs) + 1
  exact hirzSumBumpFrom b xs

theorem aTwoMulSubOne (m : Nat) (hm : 2 ≤ m) :
    a061313 (2 * m - 1) = a061313 m + 2 := by
  cases m with
  | zero => exact False.elim (Nat.not_succ_le_zero 1 hm)
  | succ m0 =>
    cases m0 with
    | zero =>
      have h10 : 1 ≤ 0 := Nat.le_of_succ_le_succ hm
      exact False.elim (Nat.not_succ_le_zero 0 h10)
    | succ j =>
      rw [doubleAddTwoPred j]
      exact a_odd (j + 1) (Nat.succ_pos j)

theorem zabolotskii (n : Nat) (hn : 2 ≤ n) :
    hirzSum (hirzCF n) = a061313 n + 2 := by
  exact sbInduction
    (fun n => hirzSum (hirzCF n) = a061313 n + 2)
    (by
      have ha : a061313 2 = 1 := a_even 1 (Nat.le_refl 1)
      rw [ha]
      exact rfl)
    (fun m hm ih => by
      rw [hirzCFOddAux m hm, hirzSumAppendTwo, ih, aTwoMulSubOne m hm])
    (fun m hm ih => by
      rw [hirzCFEvenAux m hm]
      obtain ⟨xs, hcf, _hne, _hg⟩ := canonicalStrong m hm
      cases xs with
      | nil => exact False.elim (_hne rfl)
      | cons b ys =>
        rw [hcf, hirzSumBumpLastCons 1 (b :: ys), ← hcf, ih, a_even m (Nat.le_trans (Nat.succ_pos 1) hm)])
    n hn

theorem boundary :
    hirzCF 1 = [1] ∧ hirzSum [1] = 1 ∧ a061313 1 + 2 = 2 ∧
    hirzSum [1] ≠ a061313 1 + 2 :=
  ⟨rfl, rfl, rfl, fun h => Nat.noConfusion (Nat.succ.inj h)⟩

end C

namespace D

def scaledVol (r : Nat) (degs : Nat → Nat) : Nat :=
  sumN r (fun v => 2 ^ (r - 1 - degs v))

def scaledVmin (r : Nat) : Nat :=
  let k := divN r 2
  if r < 2 then 0
  else if modN r 2 = 0 then (2 * k - 1) * 2 ^ (k - 1) + 1
  else 3 * k * 2 ^ (k - 1) + 1

def starDeg (r : Nat) (inDeg : Nat → Nat) (v : Nat) : Nat :=
  if v < r - 1 then 1 + inDeg v else r - 1

def Handshake (r : Nat) (f : Nat → Nat) : Prop :=
  2 * sumN (r - 1) f = (r - 1) * (r - 2)

def Capped (r : Nat) (f : Nat → Nat) : Prop :=
  ∀ v, v < r - 1 → f v ≤ r - 2

def Balanced (r : Nat) (f : Nat → Nat) : Prop :=
  ∀ v, v < r - 1 →
    f v = divN (r - 2) 2 ∨ f v = divN (r - 1) 2

def circTourn (r i j : Nat) : Bool :=
  let s := r - 1
  let h := divN s 2
  if i < s then
    if j < s then
      if i < j then (if j - i ≤ h then true else false)
      else (if h < i - j then true else false)
    else false
  else false

def circIn (r j : Nat) : Nat :=
  sumN (r - 1) (fun i => if circTourn r i j = true then 1 else 0)

theorem pow2Lower : ∀ t : Nat, 2 + t ≤ 2 * 2 ^ t
  | 0 => Nat.le_refl 2
  | t + 1 => by
    have ih : 2 + t ≤ 2 * 2 ^ t := pow2Lower t
    have hstep : 2 + (t + 1) ≤ 2 * 2 ^ t + 1 := by
      change (2 + t) + 1 ≤ 2 * 2 ^ t + 1
      exact Nat.add_le_add_right ih 1
    have hxpos : 0 < 2 ^ t := Nat.two_pow_pos t
    have hx1 : 1 ≤ 2 ^ t := hxpos
    have htwole : 2 ≤ 2 * 2 ^ t := by
      calc 2 = 2 * 1 := (Nat.mul_one 2).symm
        _ ≤ 2 * 2 ^ t := Nat.mul_le_mul_left 2 hx1
    have honele : 1 ≤ 2 * 2 ^ t := Nat.le_trans (Nat.succ_pos 1) htwole
    have hdoublele : 2 * 2 ^ t + 1 ≤ 2 * 2 ^ t + 2 * 2 ^ t :=
      Nat.add_le_add_left honele (2 * 2 ^ t)
    have htarget : 2 * 2 ^ t + 2 * 2 ^ t = 2 * 2 ^ (t + 1) := by
      calc 2 * 2 ^ t + 2 * 2 ^ t = 2 * (2 * 2 ^ t) :=
            (Nat.two_mul (2 * 2 ^ t)).symm
        _ = 2 * (2 ^ t * 2) := by rw [Nat.mul_comm 2 (2 ^ t)]
        _ = 2 * 2 ^ (t + 1) := by rw [← Nat.pow_succ]
    exact Nat.le_trans (Nat.le_trans hstep hdoublele) (Nat.le_of_eq htarget)

theorem pow2Gap : ∀ t : Nat, t + 4 ≤ 2 ^ (t + 2)
  | 0 => Nat.le_refl 4
  | t + 1 => by
    have ih : t + 4 ≤ 2 ^ (t + 2) := pow2Gap t
    have hstep : (t + 1) + 4 ≤ 2 ^ (t + 2) + 1 := by
      change (t + 4) + 1 ≤ 2 ^ (t + 2) + 1
      exact Nat.add_le_add_right ih 1
    have hxpos : 0 < 2 ^ (t + 2) := Nat.two_pow_pos (t + 2)
    have hx1 : 1 ≤ 2 ^ (t + 2) := hxpos
    have hdoublele : 2 ^ (t + 2) + 1 ≤ 2 ^ (t + 2) + 2 ^ (t + 2) :=
      Nat.add_le_add_left hx1 (2 ^ (t + 2))
    have htarget : 2 ^ (t + 2) + 2 ^ (t + 2) = 2 ^ ((t + 1) + 2) := by
      calc 2 ^ (t + 2) + 2 ^ (t + 2) = 2 * (2 ^ (t + 2)) :=
            (Nat.two_mul (2 ^ (t + 2))).symm
        _ = 2 ^ (t + 2) * 2 := Nat.mul_comm 2 (2 ^ (t + 2))
        _ = 2 ^ ((t + 2) + 1) := (Nat.pow_succ 2 (t + 2)).symm
        _ = 2 ^ ((t + 1) + 2) := rfl
    exact Nat.le_trans (Nat.le_trans hstep hdoublele) (Nat.le_of_eq htarget)

theorem pow2Strict (t : Nat) (ht : 1 ≤ t) : 2 + t < 2 * 2 ^ t := by
  cases t with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 ht)
  | succ u =>
    have hg : u + 4 ≤ 2 ^ (u + 2) := pow2Gap u
    have hrewrite : (2 + (u + 1)) + 1 = u + 4 := by
      calc (2 + (u + 1)) + 1 = (2 + u) + 1 + 1 := by rw [Nat.add_succ 2 u]
        _ = (2 + u) + 2 := rfl
        _ = (u + 2) + 2 := congrArg (fun z => z + 2) (Nat.add_comm 2 u)
        _ = u + 4 := rfl
    have hsucc : (2 + (u + 1)).succ ≤ 2 ^ (u + 2) := by
      change (2 + (u + 1)) + 1 ≤ 2 ^ (u + 2)
      rw [hrewrite]
      exact hg
    have hlt : 2 + (u + 1) < 2 ^ (u + 2) := Nat.lt_of_succ_le hsucc
    have hpow : 2 ^ (u + 2) = 2 * 2 ^ (u + 1) := by
      calc 2 ^ (u + 2) = 2 ^ ((u + 1) + 1) := rfl
        _ = 2 ^ (u + 1) * 2 := Nat.pow_succ 2 (u + 1)
        _ = 2 * 2 ^ (u + 1) := Nat.mul_comm (2 ^ (u + 1)) 2
    rw [hpow] at hlt
    exact hlt

theorem pow2ScaleLe (t : Nat) : 2 * 2 ^ t ≤ 2 + t * 2 ^ t := by
  cases t with
  | zero => exact Nat.le_refl 2
  | succ t0 =>
    cases t0 with
    | zero => exact Nat.le_refl 4
    | succ u =>
      have ht2 : 2 ≤ u + 2 := Nat.le_add_left 2 u
      have hcoef : 2 * 2 ^ (u + 2) ≤ (u + 2) * 2 ^ (u + 2) :=
        Nat.mul_le_mul_right (2 ^ (u + 2)) ht2
      calc 2 * 2 ^ (u + 2) ≤ (u + 2) * 2 ^ (u + 2) := hcoef
        _ ≤ (u + 2) * 2 ^ (u + 2) + 2 :=
          Nat.le_add_right ((u + 2) * 2 ^ (u + 2)) 2
        _ = 2 + (u + 2) * 2 ^ (u + 2) := Nat.add_comm ((u + 2) * 2 ^ (u + 2)) 2

theorem natAddAddComm (a b c d : Nat) :
    (a + b) + (c + d) = (a + c) + (b + d) := by
  calc (a + b) + (c + d) = a + (b + (c + d)) := Nat.add_assoc a b (c + d)
    _ = a + ((b + c) + d) := congrArg (fun x => a + x) (Nat.add_assoc b c d).symm
    _ = a + ((c + b) + d) := by rw [Nat.add_comm b c]
    _ = a + (c + (b + d)) := congrArg (fun x => a + x) (Nat.add_assoc c b d)
    _ = (a + c) + (b + d) := (Nat.add_assoc a c (b + d)).symm

theorem sumNSucc (n : Nat) (f : Nat → Nat) :
    sumN (n + 1) f = sumN n f + f n := rfl

theorem sumNCongr (f g : Nat → Nat) (n : Nat)
    (h : ∀ i, f i = g i) : sumN n f = sumN n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change sumN n f + f n = sumN n g + g n
    rw [ih, h n]

theorem sumNAddFunc (f g : Nat → Nat) (n : Nat) :
    sumN n (fun i => f i + g i) = sumN n f + sumN n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change sumN n (fun i => f i + g i) + (f n + g n) =
      (sumN n f + f n) + (sumN n g + g n)
    rw [ih]
    exact natAddAddComm (sumN n f) (sumN n g) (f n) (g n)

theorem sumNConst (n c : Nat) : sumN n (fun _ => c) = n * c := by
  induction n with
  | zero =>
    change 0 = 0 * c
    exact (Nat.zero_mul c).symm
  | succ n ih =>
    change sumN n (fun _ => c) + c = (n + 1) * c
    rw [ih, natAddMul n 1 c, Nat.one_mul c]

theorem sumNMulConst (c : Nat) (f : Nat → Nat) (n : Nat) :
    sumN n (fun i => c * f i) = c * sumN n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change sumN n (fun i => c * f i) + c * f n = c * (sumN n f + f n)
    rw [ih, Nat.mul_add c (sumN n f) (f n)]

theorem sumNPointwiseLe (f g : Nat → Nat) (n : Nat)
    (h : ∀ i, i < n → f i ≤ g i) : sumN n f ≤ sumN n g := by
  induction n with
  | zero => exact Nat.zero_le 0
  | succ n ih =>
    change sumN n f + f n ≤ sumN n g + g n
    exact Nat.add_le_add
      (ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_add_one n))))
      (h n (Nat.lt_add_one n))

theorem sumNSplit (a b : Nat) (f : Nat → Nat) :
    sumN (a + b) f = sumN a f + sumN b (fun i => f (a + i)) := by
  induction b with
  | zero =>
    change sumN a f = sumN a f + 0
    exact (Nat.add_zero (sumN a f)).symm
  | succ b ih =>
    change sumN (a + b) f + f (a + b) =
      sumN a f + (sumN b (fun i => f (a + i)) + f (a + b))
    rw [ih, Nat.add_assoc]

theorem succSubCount (b c : Nat) :
    (b + 1) - c = (b - c) + (if c < b + 1 then 1 else 0) := by
  cases Nat.decLt c (b + 1) with
  | isTrue hlt =>
    rw [ite_eq_left hlt]
    have hle : c ≤ b := Nat.le_of_succ_le_succ hlt
    calc (b + 1) - c = (b - c).succ := natSuccSub hle
      _ = (b - c) + 1 := rfl
  | isFalse hnlt =>
    rw [ite_eq_right hnlt]
    have hbc1 : b + 1 ≤ c := (Nat.not_lt).mp hnlt
    have hbc : b < c := Nat.lt_of_lt_of_le (Nat.lt_add_one b) hbc1
    have hble : b ≤ c := Nat.le_of_lt hbc
    rw [natSubEqZeroOfLe hble, natSubEqZeroOfLe hbc1]

theorem countGeTail : ∀ (b c : Nat),
    sumN b (fun x => if c < x + 1 then 1 else 0) = b - c
  | 0, c => by
    change 0 = 0 - c
    exact (Nat.zero_sub c).symm
  | b + 1, c => by
    change sumN b (fun x => if c < x + 1 then 1 else 0) +
        (if c < b + 1 then 1 else 0) = (b + 1) - c
    rw [countGeTail b c, succSubCount b c]

theorem sumNHeadTail (n : Nat) (f : Nat → Nat) :
    sumN (n + 1) f = f 0 + sumN n (fun i => f (i + 1)) := by
  calc sumN (n + 1) f = sumN (1 + n) f := by rw [Nat.add_comm n 1]
    _ = sumN 1 f + sumN n (fun i => f (1 + i)) := sumNSplit 1 n f
    _ = f 0 + sumN n (fun i => f (i + 1)) := by
      have h1 : sumN 1 f = f 0 := by
        change 0 + f 0 = f 0
        exact Nat.zero_add (f 0)
      rw [h1]
      apply congrArg (fun x => f 0 + x)
      apply sumNCongr
      intro i
      exact congrArg f (Nat.add_comm 1 i)

theorem subIdxSucc (n i : Nat) :
    (n + 1) - 1 - (i + 1) = n - 1 - i := by
  calc (n + 1) - 1 - (i + 1) = n - (i + 1) := by
        rw [natAddSubCancel n 1]
    _ = n - (1 + i) := by rw [Nat.add_comm i 1]
    _ = n - 1 - i := (natSubSub n 1 i).symm

theorem sumNReverse (f : Nat → Nat) :
    ∀ n : Nat, sumN n f = sumN n (fun i => f (n - 1 - i))
  | 0 => rfl
  | n + 1 => by
    let rev : Nat → Nat := fun i => f ((n + 1) - 1 - i)
    have ih := sumNReverse f n
    have htailcongr :
        sumN n (fun i => f (n - 1 - i)) =
          sumN n (fun i => rev (i + 1)) := by
      apply sumNCongr
      intro i
      exact congrArg f (subIdxSucc n i).symm
    have hhead : (n + 1) - 1 - 0 = n := by
      calc (n + 1) - 1 - 0 = (n + 1) - 1 := rfl
        _ = n := natAddSubCancel n 1
    calc sumN (n + 1) f = sumN n f + f n := rfl
      _ = f n + sumN n f := Nat.add_comm (sumN n f) (f n)
      _ = f n + sumN n (fun i => f (n - 1 - i)) := by rw [ih]
      _ = f n + sumN n (fun i => rev (i + 1)) := by rw [htailcongr]
      _ = rev 0 + sumN n (fun i => rev (i + 1)) := by
          change f n + sumN n (fun i => rev (i + 1)) =
            f ((n + 1) - 1 - 0) + sumN n (fun i => rev (i + 1))
          rw [congrArg f hhead]
      _ = sumN (n + 1) rev := (sumNHeadTail n rev).symm

theorem sumNCongrBounded (f g : Nat → Nat) :
    ∀ n : Nat, (∀ i, i < n → f i = g i) → sumN n f = sumN n g
  | 0, _h => rfl
  | n + 1, h => by
    change sumN n f + f n = sumN n g + g n
    rw [sumNCongrBounded f g n
      (fun i hi => h i (Nat.lt_trans hi (Nat.lt_add_one n))),
      h n (Nat.lt_add_one n)]

theorem countLeGeTotal (b c : Nat) :
    sumN b (fun x => if x + 1 ≤ c then 1 else 0) +
      sumN b (fun x => if c < x + 1 then 1 else 0) = b := by
  calc sumN b (fun x => if x + 1 ≤ c then 1 else 0) +
        sumN b (fun x => if c < x + 1 then 1 else 0)
      = sumN b (fun x =>
          (if x + 1 ≤ c then 1 else 0) +
          (if c < x + 1 then 1 else 0)) :=
        (sumNAddFunc _ _ b).symm
    _ = sumN b (fun _ => 1) := by
        apply sumNCongr
        intro x
        cases Nat.decLe (x + 1) c with
        | isTrue hle =>
          have hnlt : ¬ c < x + 1 := Nat.not_lt_of_le hle
          rw [ite_eq_left hle, ite_eq_right hnlt]
        | isFalse hnle =>
          have hlt : c < x + 1 := (Nat.not_le).mp hnle
          rw [ite_eq_right hnle, ite_eq_left hlt]
    _ = b * 1 := sumNConst b 1
    _ = b := Nat.mul_one b

theorem countLeTail (b c : Nat) :
    sumN b (fun x => if x + 1 ≤ c then 1 else 0) = b - (b - c) := by
  have htotal := countLeGeTotal b c
  have hfar : sumN b (fun x => if c < x + 1 then 1 else 0) = b - c :=
    countGeTail b c
  have hsub : b - sumN b (fun x => if c < x + 1 then 1 else 0) =
      sumN b (fun x => if x + 1 ≤ c then 1 else 0) :=
    natSubEqOfEqAdd htotal.symm
  rw [hfar] at hsub
  exact hsub.symm

theorem subPredRev (j x : Nat) (hx : x < j) :
    j - (j - 1 - x) = x + 1 := by
  have hxs : x + 1 ≤ j := hx
  have hidx : j - 1 - x = j - (x + 1) := by
    calc j - 1 - x = j - (1 + x) := natSubSub j 1 x
      _ = j - (x + 1) := by rw [Nat.add_comm 1 x]
  rw [hidx]
  exact natSubSubSelf hxs

theorem countSmallClose (j h : Nat) :
    sumN j (fun i => if j - i ≤ h then 1 else 0) = j - (j - h) := by
  calc sumN j (fun i => if j - i ≤ h then 1 else 0)
      = sumN j (fun x => if j - (j - 1 - x) ≤ h then 1 else 0) :=
        sumNReverse (fun i => if j - i ≤ h then 1 else 0) j
    _ = sumN j (fun x => if x + 1 ≤ h then 1 else 0) := by
        apply sumNCongrBounded
        intro x hx
        rw [subPredRev j x hx]
    _ = j - (j - h) := countLeTail j h

theorem natEqAddOfLeAdd {a b c d : Nat} (hab : a ≤ b) (hcd : c ≤ d)
    (hsum : a + c = b + d) : a = b ∧ c = d := by
  have hbc : b + c ≤ b + d := Nat.add_le_add_left hcd b
  rw [← hsum] at hbc
  have hba : b ≤ a := natLeOfAddLeAddRight hbc
  have heqab : a = b := Nat.le_antisymm hab hba
  rw [heqab] at hsum
  exact ⟨heqab, natAddLeftCancel hsum⟩

theorem sumNEqOfLeEq (f g : Nat → Nat) :
    ∀ n : Nat, (∀ i, i < n → f i ≤ g i) →
      sumN n f = sumN n g → ∀ i, i < n → f i = g i
  | 0, _hle, _hsum, i, hi => False.elim (Nat.not_lt_zero i hi)
  | n + 1, hle, hsum, i, hi => by
    have hsumle : sumN n f ≤ sumN n g :=
      sumNPointwiseLe f g n (fun x hx => hle x (Nat.lt_trans hx (Nat.lt_add_one n)))
    have htail : f n ≤ g n := hle n (Nat.lt_add_one n)
    have hsplit : sumN n f = sumN n g ∧ f n = g n :=
      natEqAddOfLeAdd hsumle htail hsum
    cases Nat.lt_or_ge i n with
    | inl hin =>
      exact sumNEqOfLeEq f g n
        (fun x hx => hle x (Nat.lt_trans hx (Nat.lt_add_one n))) hsplit.1 i hin
    | inr hge =>
      have hi1 : i < n + 1 := hi
      have hie : i = n := Nat.le_antisymm (Nat.le_of_succ_le_succ hi1) hge
      rw [hie]
      exact hsplit.2

theorem twoLeDouble (k : Nat) (hk : 1 ≤ k) : 2 ≤ 2 * k := by
  calc 2 = 2 * 1 := (Nat.mul_one 2).symm
    _ ≤ 2 * k := Nat.mul_le_mul_left 2 hk

theorem mulPowFactor (a P E : Nat) : a * (P * E) = (a * E) * P := by
  calc a * (P * E) = (a * P) * E := (natMulAssoc a P E).symm
    _ = (P * a) * E := by rw [Nat.mul_comm a P]
    _ = P * (a * E) := natMulAssoc P a E
    _ = (a * E) * P := Nat.mul_comm P (a * E)

theorem chordCaseQ (d t u : Nat) :
    (2 + (d + t)) * 2 ^ u ≤ 2 * 2 ^ (u + t) + d * 2 ^ u := by
  have hfactored : 2 * 2 ^ (u + t) + d * 2 ^ u =
      (2 * 2 ^ t + d) * 2 ^ u := by
    rw [natPowAdd 2 u t, mulPowFactor 2 (2 ^ u) (2 ^ t)]
    exact (natAddMul (2 * 2 ^ t) d (2 ^ u)).symm
  rw [hfactored]
  have hexp : 2 + t ≤ 2 * 2 ^ t := pow2Lower t
  have hshift : (2 + t) + d ≤ 2 * 2 ^ t + d :=
    Nat.add_le_add_right hexp d
  have hrearr : 2 + (d + t) = (2 + t) + d := by
    calc 2 + (d + t) = d + (2 + t) := Nat.add_left_comm 2 d t
      _ = (2 + t) + d := Nat.add_comm d (2 + t)
  have hcoeff : 2 + (d + t) ≤ 2 * 2 ^ t + d := by
    rw [hrearr]
    exact hshift
  exact Nat.mul_le_mul_right (2 ^ u) hcoeff

theorem chordCaseD (q t u : Nat) :
    (2 + q) * 2 ^ (u + t) ≤ 2 * 2 ^ u + (q + t) * 2 ^ (u + t) := by
  have hLexp : (2 + q) * 2 ^ t = 2 * 2 ^ t + q * 2 ^ t :=
    natAddMul 2 q (2 ^ t)
  have hRexp : (q + t) * 2 ^ t + 2 = q * 2 ^ t + (t * 2 ^ t + 2) := by
    calc (q + t) * 2 ^ t + 2 = (q * 2 ^ t + t * 2 ^ t) + 2 := by
          rw [natAddMul q t (2 ^ t)]
      _ = q * 2 ^ t + (t * 2 ^ t + 2) :=
          Nat.add_assoc (q * 2 ^ t) (t * 2 ^ t) 2
  have hcore0 : 2 * 2 ^ t + q * 2 ^ t ≤
      (2 + t * 2 ^ t) + q * 2 ^ t :=
    Nat.add_le_add_right (pow2ScaleLe t) (q * 2 ^ t)
  have hcoreR : (2 + t * 2 ^ t) + q * 2 ^ t =
      q * 2 ^ t + (t * 2 ^ t + 2) := by
    calc (2 + t * 2 ^ t) + q * 2 ^ t =
          2 + (t * 2 ^ t + q * 2 ^ t) :=
        Nat.add_assoc 2 (t * 2 ^ t) (q * 2 ^ t)
      _ = 2 + (q * 2 ^ t + t * 2 ^ t) := by
          rw [Nat.add_comm (t * 2 ^ t) (q * 2 ^ t)]
      _ = q * 2 ^ t + (2 + t * 2 ^ t) :=
          Nat.add_left_comm 2 (q * 2 ^ t) (t * 2 ^ t)
      _ = q * 2 ^ t + (t * 2 ^ t + 2) := by
          rw [Nat.add_comm 2 (t * 2 ^ t)]
  have hcoef : (2 + q) * 2 ^ t ≤ (q + t) * 2 ^ t + 2 := by
    rw [hLexp, hRexp, ← hcoreR]
    exact hcore0
  calc (2 + q) * 2 ^ (u + t)
      = ((2 + q) * 2 ^ t) * 2 ^ u := by
        rw [natPowAdd 2 u t, mulPowFactor (2 + q) (2 ^ u) (2 ^ t)]
    _ ≤ ((q + t) * 2 ^ t + 2) * 2 ^ u :=
        Nat.mul_le_mul_right (2 ^ u) hcoef
    _ = 2 * 2 ^ u + (q + t) * 2 ^ (u + t) := by
        calc ((q + t) * 2 ^ t + 2) * 2 ^ u
            = ((q + t) * 2 ^ t) * 2 ^ u + 2 * 2 ^ u :=
              natAddMul ((q + t) * 2 ^ t) 2 (2 ^ u)
          _ = (q + t) * 2 ^ (u + t) + 2 * 2 ^ u := by
              rw [← mulPowFactor (q + t) (2 ^ u) (2 ^ t), ← natPowAdd 2 u t]
          _ = 2 * 2 ^ u + (q + t) * 2 ^ (u + t) :=
              Nat.add_comm ((q + t) * 2 ^ (u + t)) (2 * 2 ^ u)

theorem chordQFactor (d t u : Nat) :
    2 * 2 ^ (u + t) + d * 2 ^ u =
      (2 * 2 ^ t + d) * 2 ^ u := by
  rw [natPowAdd 2 u t, mulPowFactor 2 (2 ^ u) (2 ^ t)]
  exact (natAddMul (2 * 2 ^ t) d (2 ^ u)).symm

theorem chordDLeftFactor (q t u : Nat) :
    (2 + q) * 2 ^ (u + t) = ((2 + q) * 2 ^ t) * 2 ^ u := by
  rw [natPowAdd 2 u t, mulPowFactor (2 + q) (2 ^ u) (2 ^ t)]

theorem chordDRightFactor (q t u : Nat) :
    2 * 2 ^ u + (q + t) * 2 ^ (u + t) =
      ((q + t) * 2 ^ t + 2) * 2 ^ u := by
  calc 2 * 2 ^ u + (q + t) * 2 ^ (u + t)
      = (q + t) * 2 ^ (u + t) + 2 * 2 ^ u :=
        Nat.add_comm (2 * 2 ^ u) ((q + t) * 2 ^ (u + t))
    _ = ((q + t) * 2 ^ t) * 2 ^ u + 2 * 2 ^ u := by
        rw [natPowAdd 2 u t, mulPowFactor (q + t) (2 ^ u) (2 ^ t)]
    _ = ((q + t) * 2 ^ t + 2) * 2 ^ u :=
        (natAddMul ((q + t) * 2 ^ t) 2 (2 ^ u)).symm

theorem chordQStrict (d t u : Nat) (ht : 1 ≤ t) :
    (2 + (d + t)) * 2 ^ u < 2 * 2 ^ (u + t) + d * 2 ^ u := by
  rw [chordQFactor d t u]
  have hexp : 2 + t < 2 * 2 ^ t := pow2Strict t ht
  have hshift : (2 + t) + d < 2 * 2 ^ t + d :=
    Nat.add_lt_add_right hexp d
  have hrearr : 2 + (d + t) = (2 + t) + d := by
    calc 2 + (d + t) = d + (2 + t) := Nat.add_left_comm 2 d t
      _ = (2 + t) + d := Nat.add_comm d (2 + t)
  have hcoeff : 2 + (d + t) < 2 * 2 ^ t + d := by
    rw [hrearr]
    exact hshift
  exact (natMulLtMulRight (Nat.two_pow_pos u)).mpr hcoeff

theorem chordDStrict (q t u : Nat) (ht : 2 ≤ t) :
    (2 + q) * 2 ^ (u + t) <
      2 * 2 ^ u + (q + t) * 2 ^ (u + t) := by
  rw [chordDLeftFactor q t u, chordDRightFactor q t u]
  have hLexp : (2 + q) * 2 ^ t = 2 * 2 ^ t + q * 2 ^ t :=
    natAddMul 2 q (2 ^ t)
  have hRexp : (q + t) * 2 ^ t + 2 = q * 2 ^ t + (t * 2 ^ t + 2) := by
    calc (q + t) * 2 ^ t + 2 = (q * 2 ^ t + t * 2 ^ t) + 2 := by
          rw [natAddMul q t (2 ^ t)]
      _ = q * 2 ^ t + (t * 2 ^ t + 2) :=
          Nat.add_assoc (q * 2 ^ t) (t * 2 ^ t) 2
  have hmulle : 2 * 2 ^ t ≤ t * 2 ^ t :=
    Nat.mul_le_mul_right (2 ^ t) ht
  have hsumle : 2 * 2 ^ t + q * 2 ^ t ≤ t * 2 ^ t + q * 2 ^ t :=
    Nat.add_le_add_right hmulle (q * 2 ^ t)
  have hsumcomm : t * 2 ^ t + q * 2 ^ t = q * 2 ^ t + t * 2 ^ t :=
    Nat.add_comm (t * 2 ^ t) (q * 2 ^ t)
  have hle : 2 * 2 ^ t + q * 2 ^ t ≤ q * 2 ^ t + t * 2 ^ t := by
    rw [← hsumcomm]
    exact hsumle
  have hltbase : q * 2 ^ t + t * 2 ^ t < q * 2 ^ t + (t * 2 ^ t + 2) := by
    rw [← Nat.add_assoc (q * 2 ^ t) (t * 2 ^ t) 2]
    exact Nat.lt_add_of_pos_right (Nat.succ_pos 1)
  have hraw : 2 * 2 ^ t + q * 2 ^ t < q * 2 ^ t + (t * 2 ^ t + 2) :=
    Nat.lt_of_le_of_lt hle hltbase
  have hcoeff : (2 + q) * 2 ^ t < (q + t) * 2 ^ t + 2 := by
    rw [hLexp, hRexp]
    exact hraw
  exact (natMulLtMulRight (Nat.two_pow_pos u)).mpr hcoeff

theorem chordQEqZero (d t u : Nat)
    (h : (2 + (d + t)) * 2 ^ u =
      2 * 2 ^ (u + t) + d * 2 ^ u) : t = 0 := by
  cases Nat.eq_zero_or_pos t with
  | inl hz => exact hz
  | inr hp =>
    have hs := chordQStrict d t u hp
    exact False.elim ((Nat.ne_of_lt hs) h)

theorem chordDEqZeroOne (q t u : Nat)
    (h : (2 + q) * 2 ^ (u + t) =
      2 * 2 ^ u + (q + t) * 2 ^ (u + t)) : t = 0 ∨ t = 1 := by
  cases Nat.lt_or_ge t 2 with
  | inl hlt => exact natLtTwo t hlt
  | inr hge =>
    have hs := chordDStrict q t u hge
    exact False.elim ((Nat.ne_of_lt hs) h)

theorem coeffEqOne (q : Nat) : (2 + q) * 2 = (q + 1) * 2 + 2 := by
  calc (2 + q) * 2 = 2 * 2 + q * 2 := natAddMul 2 q 2
    _ = 4 + q * 2 := rfl
    _ = q * 2 + 4 := Nat.add_comm 4 (q * 2)
    _ = (q * 2 + 2) + 2 := rfl
    _ = (q * 2 + 1 * 2) + 2 := rfl
    _ = (q + 1) * 2 + 2 := by rw [← natAddMul q 1 2]

theorem powFactorOne (a u : Nat) :
    a * 2 ^ (u + 1) = (a * 2) * 2 ^ u := by
  rw [natPowAdd 2 u 1, natPowOne, mulPowFactor a (2 ^ u) 2]

theorem chordDLeftFactorOne (q u : Nat) :
    (2 + q) * 2 ^ (u + 1) = ((2 + q) * 2) * 2 ^ u := by
  have h := chordDLeftFactor q 1 u
  rw [natPowOne] at h
  exact h

theorem chordDOneEq (q u : Nat) :
    (2 + q) * 2 ^ (u + 1) =
      2 * 2 ^ u + (q + 1) * 2 ^ (u + 1) := by
  calc (2 + q) * 2 ^ (u + 1)
      = ((2 + q) * 2) * 2 ^ u := chordDLeftFactorOne q u
    _ = ((q + 1) * 2 + 2) * 2 ^ u := by rw [coeffEqOne q]
    _ = ((q + 1) * 2) * 2 ^ u + 2 * 2 ^ u :=
        natAddMul ((q + 1) * 2) 2 (2 ^ u)
    _ = (q + 1) * 2 ^ (u + 1) + 2 * 2 ^ u := by
        rw [← powFactorOne (q + 1) u]
    _ = 2 * 2 ^ u + (q + 1) * 2 ^ (u + 1) :=
        Nat.add_comm ((q + 1) * 2 ^ (u + 1)) (2 * 2 ^ u)

theorem chord (N d q : Nat) (hd : d ≤ N) (hq : q ≤ N) :
    (2 + q) * 2 ^ (N - q) ≤ 2 * 2 ^ (N - d) + d * 2 ^ (N - q) := by
  have _hd := hd
  cases Nat.le_total d q with
  | inl hdq =>
    obtain ⟨t, ht⟩ := natDiffExists hdq
    obtain ⟨u, hu⟩ := natDiffExists hq
    rw [ht] at hu
    rw [ht]
    have hNq : N - (d + t) = u := by
      calc N - (d + t) = ((d + t) + u) - (d + t) := by rw [hu]
        _ = (u + (d + t)) - (d + t) := by rw [Nat.add_comm (d + t) u]
        _ = u := natAddSubCancel u (d + t)
    have hNexp : N = d + (t + u) := by
      calc N = (d + t) + u := hu
        _ = d + (t + u) := Nat.add_assoc d t u
    have hNd : N - d = u + t := by
      calc N - d = (d + (t + u)) - d := by rw [hNexp]
        _ = ((t + u) + d) - d := by rw [Nat.add_comm d (t + u)]
        _ = t + u := natAddSubCancel (t + u) d
        _ = u + t := Nat.add_comm t u
    rw [hNq, hNd]
    exact chordCaseQ d t u
  | inr hqd =>
    obtain ⟨t, ht⟩ := natDiffExists hqd
    obtain ⟨u, hu⟩ := natDiffExists hd
    rw [ht] at hu
    rw [ht]
    have hNd : N - (q + t) = u := by
      calc N - (q + t) = ((q + t) + u) - (q + t) := by rw [hu]
        _ = (u + (q + t)) - (q + t) := by rw [Nat.add_comm (q + t) u]
        _ = u := natAddSubCancel u (q + t)
    have hNexp : N = q + (t + u) := by
      calc N = (q + t) + u := hu
        _ = q + (t + u) := Nat.add_assoc q t u
    have hNq : N - q = u + t := by
      calc N - q = (q + (t + u)) - q := by rw [hNexp]
        _ = ((t + u) + q) - q := by rw [Nat.add_comm q (t + u)]
        _ = t + u := natAddSubCancel (t + u) q
        _ = u + t := Nat.add_comm t u
    rw [hNd, hNq]
    exact chordCaseD q t u

theorem chord_eq (N d q : Nat) (hd : d ≤ N) (hq : q ≤ N) :
    (2 * 2 ^ (N - d) + d * 2 ^ (N - q) =
      (2 + q) * 2 ^ (N - q)) ↔ (d = q ∨ d = q + 1) := by
  constructor
  · intro heq
    cases Nat.le_total d q with
    | inl hdq =>
      obtain ⟨t, ht⟩ := natDiffExists hdq
      obtain ⟨u, hu⟩ := natDiffExists hq
      rw [ht] at hu
      rw [ht] at heq
      have hNq : N - (d + t) = u := by
        calc N - (d + t) = ((d + t) + u) - (d + t) := by rw [hu]
          _ = (u + (d + t)) - (d + t) := by rw [Nat.add_comm (d + t) u]
          _ = u := natAddSubCancel u (d + t)
      have hNexp : N = d + (t + u) := by
        calc N = (d + t) + u := hu
          _ = d + (t + u) := Nat.add_assoc d t u
      have hNd : N - d = u + t := by
        calc N - d = (d + (t + u)) - d := by rw [hNexp]
          _ = ((t + u) + d) - d := by rw [Nat.add_comm d (t + u)]
          _ = t + u := natAddSubCancel (t + u) d
          _ = u + t := Nat.add_comm t u
      rw [hNq, hNd] at heq
      have ht0 := chordQEqZero d t u heq.symm
      rw [ht0, Nat.add_zero] at ht
      exact Or.inl ht.symm
    | inr hqd =>
      obtain ⟨t, ht⟩ := natDiffExists hqd
      obtain ⟨u, hu⟩ := natDiffExists hd
      rw [ht] at hu
      rw [ht] at heq
      have hNd : N - (q + t) = u := by
        calc N - (q + t) = ((q + t) + u) - (q + t) := by rw [hu]
          _ = (u + (q + t)) - (q + t) := by rw [Nat.add_comm (q + t) u]
          _ = u := natAddSubCancel u (q + t)
      have hNexp : N = q + (t + u) := by
        calc N = (q + t) + u := hu
          _ = q + (t + u) := Nat.add_assoc q t u
      have hNq : N - q = u + t := by
        calc N - q = (q + (t + u)) - q := by rw [hNexp]
          _ = ((t + u) + q) - q := by rw [Nat.add_comm q (t + u)]
          _ = t + u := natAddSubCancel (t + u) q
          _ = u + t := Nat.add_comm t u
      rw [hNd, hNq] at heq
      have h01 := chordDEqZeroOne q t u heq.symm
      cases h01 with
      | inl h0 =>
        rw [h0, Nat.add_zero] at ht
        exact Or.inl ht
      | inr h1 =>
        rw [h1] at ht
        exact Or.inr ht
  · intro hor
    cases hor with
    | inl hdq =>
      rw [hdq]
      exact (natAddMul 2 q (2 ^ (N - q))).symm
    | inr hdq1 =>
      have hd1 : q + 1 ≤ N := by
        rw [← hdq1]
        exact hd
      obtain ⟨u, hu⟩ := natDiffExists hd1
      rw [hdq1]
      have hNd : N - (q + 1) = u := by
        calc N - (q + 1) = ((q + 1) + u) - (q + 1) := by rw [hu]
          _ = (u + (q + 1)) - (q + 1) := by rw [Nat.add_comm (q + 1) u]
          _ = u := natAddSubCancel u (q + 1)
      have hNexp : N = q + (1 + u) := by
        calc N = (q + 1) + u := hu
          _ = q + (1 + u) := Nat.add_assoc q 1 u
      have hNq : N - q = u + 1 := by
        calc N - q = (q + (1 + u)) - q := by rw [hNexp]
          _ = ((1 + u) + q) - q := by rw [Nat.add_comm q (1 + u)]
          _ = 1 + u := natAddSubCancel (1 + u) q
          _ = u + 1 := Nat.add_comm 1 u
      rw [hNd, hNq]
      exact (chordDOneEq q u).symm

theorem circ_total (r i j : Nat) (hi : i < r - 1) (hj : j < r - 1)
    (hne : i ≠ j) :
    circTourn r i j = true ∨ circTourn r j i = true := by
  cases Nat.lt_or_ge i j with
  | inl hij =>
    cases Nat.decLe (j - i) (divN (r - 1) 2) with
    | isTrue hd =>
      apply Or.inl
      unfold circTourn
      rw [ite_eq_left hi, ite_eq_left hj, ite_eq_left hij, ite_eq_left hd]
    | isFalse hd =>
      apply Or.inr
      have hlt : divN (r - 1) 2 < j - i := (Nat.not_le).mp hd
      have hji : ¬ j < i := Nat.not_lt_of_le (Nat.le_of_lt hij)
      unfold circTourn
      rw [ite_eq_left hj, ite_eq_left hi, ite_eq_right hji, ite_eq_left hlt]
  | inr hge =>
    have hle : j ≤ i := hge
    have hjen : ¬ j = i := fun h => hne h.symm
    have hji : j < i := Nat.lt_of_le_of_ne hle hjen
    cases Nat.decLe (i - j) (divN (r - 1) 2) with
    | isTrue hd =>
      apply Or.inr
      unfold circTourn
      rw [ite_eq_left hj, ite_eq_left hi, ite_eq_left hji, ite_eq_left hd]
    | isFalse hd =>
      apply Or.inl
      have hlt : divN (r - 1) 2 < i - j := (Nat.not_le).mp hd
      have hij : ¬ i < j := Nat.not_lt_of_le (Nat.le_of_lt hji)
      unfold circTourn
      rw [ite_eq_left hi, ite_eq_left hj, ite_eq_right hij, ite_eq_left hlt]

theorem countEvenTotal (h j : Nat) (_hj : j < 2 * h) :
    j - (j - h) + ((2 * h - (j + 1)) - h) =
      (if j < h then h - 1 else h) := by
  cases Nat.decLt j h with
  | isTrue hjh =>
    rw [ite_eq_left hjh]
    have hsmall0 : j - h = 0 := natSubEqZeroOfLe (Nat.le_of_lt hjh)
    have hsmall : j - (j - h) = j := by
      rw [hsmall0, Nat.sub_zero]
    have h2h : 2 * h - h = h := by
      calc 2 * h - h = (h + h) - h := by rw [Nat.two_mul h]
        _ = h := natAddSubCancel h h
    have hlarge : (2 * h - (j + 1)) - h = h - (j + 1) := by
      calc (2 * h - (j + 1)) - h = (2 * h - h) - (j + 1) :=
            natSubRightComm (2 * h) (j + 1) h
        _ = h - (j + 1) := by rw [h2h]
    have hsubid : h - (j + 1) = h - 1 - j := by
      calc h - (j + 1) = h - (1 + j) := by rw [Nat.add_comm j 1]
        _ = h - 1 - j := (natSubSub h 1 j).symm
    have hjle : j ≤ h - 1 := Nat.le_sub_one_of_lt hjh
    have htotal : j + (h - (j + 1)) = h - 1 := by
      calc j + (h - (j + 1)) = j + (h - 1 - j) := by rw [hsubid]
        _ = (h - 1 - j) + j := Nat.add_comm j (h - 1 - j)
        _ = h - 1 := natSubAddCancel hjle
    rw [hsmall, hlarge, htotal]
  | isFalse hjh =>
    rw [ite_eq_right hjh]
    have hle : h ≤ j := Nat.le_of_not_lt hjh
    have hsmall : j - (j - h) = h := natSubSubSelf hle
    have hlej1 : h ≤ j + 1 :=
      Nat.le_trans hle (Nat.le_add_right j 1)
    have hsumle : 2 * h ≤ h + (j + 1) := by
      calc 2 * h = h + h := Nat.two_mul h
        _ ≤ h + (j + 1) := Nat.add_le_add_left hlej1 h
    have hTle : 2 * h - (j + 1) ≤ h :=
      (natSubLeIffLeAdd).mpr hsumle
    have hlarge0 : (2 * h - (j + 1)) - h = 0 :=
      natSubEqZeroOfLe hTle
    rw [hsmall, hlarge0, Nat.add_zero]

theorem countOddTotal (h j : Nat) (_hj : j < 2 * h + 1) :
    j - (j - h) + (((2 * h + 1) - (j + 1)) - h) = h := by
  cases Nat.decLt j h with
  | isTrue hjh =>
    have hsmall0 : j - h = 0 := natSubEqZeroOfLe (Nat.le_of_lt hjh)
    have hsmall : j - (j - h) = j := by
      rw [hsmall0, Nat.sub_zero]
    have h2h1 : (2 * h + 1) - h = h + 1 := by
      calc (2 * h + 1) - h = ((h + h) + 1) - h := by rw [Nat.two_mul h]
        _ = (h + (h + 1)) - h := by rw [Nat.add_assoc h h 1]
        _ = ((h + 1) + h) - h := by rw [Nat.add_comm h (h + 1)]
        _ = h + 1 := natAddSubCancel (h + 1) h
    have hlarge : ((2 * h + 1) - (j + 1)) - h = h - j := by
      calc ((2 * h + 1) - (j + 1)) - h = ((2 * h + 1) - h) - (j + 1) :=
            natSubRightComm (2 * h + 1) (j + 1) h
        _ = (h + 1) - (j + 1) := by rw [h2h1]
        _ = h - j := Nat.succ_sub_succ h j
    have htotal : j + (h - j) = h := by
      calc j + (h - j) = (h - j) + j := Nat.add_comm j (h - j)
        _ = h := natSubAddCancel (Nat.le_of_lt hjh)
    rw [hsmall, hlarge, htotal]
  | isFalse hjh =>
    have hle : h ≤ j := Nat.le_of_not_lt hjh
    have hsmall : j - (j - h) = h := natSubSubSelf hle
    have hlej1 : h + 1 ≤ j + 1 := Nat.add_le_add_right hle 1
    have hsumle : 2 * h + 1 ≤ h + (j + 1) := by
      calc 2 * h + 1 = (h + h) + 1 := by rw [Nat.two_mul h]
        _ = h + (h + 1) := Nat.add_assoc h h 1
        _ ≤ h + (j + 1) := Nat.add_le_add_left hlej1 h
    have hTle : (2 * h + 1) - (j + 1) ≤ h :=
      (natSubLeIffLeAdd).mpr hsumle
    have hlarge0 : ((2 * h + 1) - (j + 1)) - h = 0 :=
      natSubEqZeroOfLe hTle
    rw [hsmall, hlarge0, Nat.add_zero]

theorem circTournSuccExpand (s i j : Nat) :
    circTourn (s + 1) i j =
      (if i < s then
        if j < s then
          if i < j then (if j - i ≤ divN s 2 then true else false)
          else (if divN s 2 < i - j then true else false)
        else false
      else false) := rfl

theorem addSuccSub (j x : Nat) : (j + 1 + x) - j = x + 1 := by
  calc (j + 1 + x) - j = (j + (1 + x)) - j := by rw [Nat.add_assoc j 1 x]
    _ = (j + (x + 1)) - j := by rw [Nat.add_comm 1 x]
    _ = x + 1 := natAddSubCancelLeft j (x + 1)

theorem circSmallSummand (s j i : Nat) (hj : j < s) (hi : i < j) :
    (if circTourn (s + 1) i j = true then 1 else 0) =
      (if j - i ≤ divN s 2 then 1 else 0) := by
  have his : i < s := Nat.lt_trans hi hj
  rw [circTournSuccExpand, ite_eq_left his, ite_eq_left hj, ite_eq_left hi]
  cases Nat.decLe (j - i) (divN s 2) with
  | isTrue hd =>
    rw [ite_eq_left hd, ite_eq_left rfl, ite_eq_left hd]
  | isFalse hd =>
    rw [ite_eq_right hd, ite_eq_right nofun, ite_eq_right hd]

theorem circLargeSummand (s j T x : Nat)
    (hj : j < s) (hx : x < T) (hT : s = (j + 1) + T) :
    (if circTourn (s + 1) ((j + 1) + x) j = true then 1 else 0) =
      (if divN s 2 < x + 1 then 1 else 0) := by
  have hilt : (j + 1) + x < (j + 1) + T := Nat.add_lt_add_left hx (j + 1)
  have his : (j + 1) + x < s := by
    rw [← hT] at hilt
    exact hilt
  have hji : j < (j + 1) + x := by
    have hj1 : j < j + 1 := Nat.lt_add_one j
    have hj1le : j + 1 ≤ (j + 1) + x := Nat.le_add_right (j + 1) x
    exact Nat.lt_of_lt_of_le hj1 hj1le
  have hij : ¬ (j + 1) + x < j := Nat.not_lt_of_le (Nat.le_of_lt hji)
  have hdiff : ((j + 1) + x) - j = x + 1 := addSuccSub j x
  rw [circTournSuccExpand, ite_eq_left his, ite_eq_left hj, ite_eq_right hij, hdiff]
  cases Nat.decLt (divN s 2) (x + 1) with
  | isTrue hd =>
    rw [ite_eq_left hd, ite_eq_left rfl, ite_eq_left hd]
  | isFalse hd =>
    rw [ite_eq_right hd, ite_eq_right nofun, ite_eq_right hd]

theorem circ_asymm (r i j : Nat) (h : circTourn r i j = true) :
    circTourn r j i = false := by
  unfold circTourn at h
  cases Nat.decLt i (r - 1) with
  | isFalse hi =>
    rw [ite_eq_right hi] at h
    exact False.elim (Bool.noConfusion h)
  | isTrue hi =>
    rw [ite_eq_left hi] at h
    cases Nat.decLt j (r - 1) with
    | isFalse hj =>
      rw [ite_eq_right hj] at h
      exact False.elim (Bool.noConfusion h)
    | isTrue hj =>
      rw [ite_eq_left hj] at h
      cases Nat.decLt i j with
      | isTrue hij =>
        rw [ite_eq_left hij] at h
        cases Nat.decLe (j - i) (divN (r - 1) 2) with
        | isFalse hd =>
          rw [ite_eq_right hd] at h
          exact False.elim (Bool.noConfusion h)
        | isTrue hd =>
          rw [ite_eq_left hd] at h
          unfold circTourn
          rw [ite_eq_left hj, ite_eq_left hi]
          have hji : ¬ j < i := Nat.not_lt_of_le (Nat.le_of_lt hij)
          rw [ite_eq_right hji]
          have hnot : ¬ divN (r - 1) 2 < j - i := Nat.not_lt_of_le hd
          rw [ite_eq_right hnot]
      | isFalse hij =>
        rw [ite_eq_right hij] at h
        cases Nat.decLt (divN (r - 1) 2) (i - j) with
        | isFalse hd =>
          rw [ite_eq_right hd] at h
          exact False.elim (Bool.noConfusion h)
        | isTrue hd =>
          rw [ite_eq_left hd] at h
          have hpos : 0 < i - j := Nat.zero_lt_of_lt hd
          have hji : j < i := natLtOfSubPos hpos
          unfold circTourn
          rw [ite_eq_left hj, ite_eq_left hi, ite_eq_left hji]
          have hnot : ¬ i - j ≤ divN (r - 1) 2 := Nat.not_le_of_lt hd
          rw [ite_eq_right hnot]

theorem circ_loopless (r i : Nat) : circTourn r i i = false := by
  unfold circTourn
  cases Nat.decLt i (r - 1) with
  | isFalse hout =>
    rw [ite_eq_right hout]
  | isTrue hin =>
    rw [ite_eq_left hin, ite_eq_left hin]
    have hnolt : ¬ i < i := Nat.lt_irrefl i
    rw [ite_eq_right hnolt, Nat.sub_self i]
    exact ite_eq_right (Nat.not_lt_zero (divN (r - 1) 2))

theorem circInCountAux (s j : Nat) (hj : j < s) :
    sumN s (fun i => if circTourn (s + 1) i j = true then 1 else 0) =
      (if modN s 2 = 0 then
        (if j < divN s 2 then divN s 2 - 1 else divN s 2)
       else divN s 2) := by
  obtain ⟨T, hT⟩ := natDiffExists hj
  have hsmall : sumN j (fun i => if circTourn (s + 1) i j = true then 1 else 0) =
      j - (j - divN s 2) := by
    calc sumN j (fun i => if circTourn (s + 1) i j = true then 1 else 0)
        = sumN j (fun i => if j - i ≤ divN s 2 then 1 else 0) := by
          apply sumNCongrBounded
          intro i hi
          exact circSmallSummand s j i hj hi
      _ = j - (j - divN s 2) := countSmallClose j (divN s 2)
  have hlarge : sumN T (fun x => if circTourn (s + 1) ((j + 1) + x) j = true then 1 else 0) =
      T - divN s 2 := by
    calc sumN T (fun x => if circTourn (s + 1) ((j + 1) + x) j = true then 1 else 0)
        = sumN T (fun x => if divN s 2 < x + 1 then 1 else 0) := by
          apply sumNCongrBounded
          intro x hx
          exact circLargeSummand s j T x hj hx hT
      _ = T - divN s 2 := countGeTail T (divN s 2)
  have hdiag : (if circTourn (s + 1) j j = true then 1 else 0) = 0 := by
    rw [circ_loopless (s + 1) j, ite_eq_right nofun]
  have hsumval : sumN s (fun i => if circTourn (s + 1) i j = true then 1 else 0) =
      j - (j - divN s 2) + (T - divN s 2) := by
    calc sumN s (fun i => if circTourn (s + 1) i j = true then 1 else 0)
        = sumN ((j + 1) + T) (fun i => if circTourn (s + 1) i j = true then 1 else 0) := by
          rw [hT]
      _ = sumN (j + 1) (fun i => if circTourn (s + 1) i j = true then 1 else 0) +
            sumN T (fun x => if circTourn (s + 1) ((j + 1) + x) j = true then 1 else 0) :=
          sumNSplit (j + 1) T _
      _ = (sumN j (fun i => if circTourn (s + 1) i j = true then 1 else 0) +
            (if circTourn (s + 1) j j = true then 1 else 0)) +
            sumN T (fun x => if circTourn (s + 1) ((j + 1) + x) j = true then 1 else 0) := rfl
      _ = sumN j (fun i => if circTourn (s + 1) i j = true then 1 else 0) +
            sumN T (fun x => if circTourn (s + 1) ((j + 1) + x) j = true then 1 else 0) := by
          rw [hdiag, Nat.add_zero]
      _ = j - (j - divN s 2) + (T - divN s 2) := by
          rw [hsmall, hlarge]
  rw [hsumval]
  have hTsub : s - (j + 1) = T := by
    apply natSubEqOfEqAdd
    calc s = (j + 1) + T := hT
      _ = T + (j + 1) := Nat.add_comm (j + 1) T
  have hpar := parityForm s
  cases hpar with
  | inl heven0 =>
    have heven : s = 2 * divN s 2 := heven0
    have hmod : modN s 2 = 0 := by
      rw [heven]
      exact modTwoDouble (divN s 2)
    rw [hmod, ite_eq_left rfl]
    have hj2 : j < 2 * divN s 2 := by
      rw [← heven]
      exact hj
    have hTval : T = 2 * divN s 2 - (j + 1) :=
      hTsub.symm.trans (congrArg (fun x => x - (j + 1)) heven)
    rw [hTval]
    exact countEvenTotal (divN s 2) j hj2
  | inr hodd0 =>
    have hodd : s = 2 * divN s 2 + 1 := hodd0
    have hmod : modN s 2 = 1 := by
      rw [hodd]
      exact modTwoDoubleSucc (divN s 2)
    rw [hmod, ite_eq_right nofun]
    have hj2 : j < 2 * divN s 2 + 1 := by
      rw [← hodd]
      exact hj
    have hTval : T = (2 * divN s 2 + 1) - (j + 1) :=
      hTsub.symm.trans (congrArg (fun x => x - (j + 1)) hodd)
    rw [hTval]
    exact countOddTotal (divN s 2) j hj2

theorem circ_degrees (r j : Nat) (hr : 2 ≤ r) (hj : j < r - 1) :
    circIn r j =
      (if modN (r - 1) 2 = 0 then
         (if j < divN (r - 1) 2 then divN (r - 1) 2 - 1
          else divN (r - 1) 2)
       else divN (r - 1) 2) := by
  have hr1 : 1 ≤ r := Nat.le_trans (Nat.succ_pos 1) hr
  have hs : (r - 1) + 1 = r := natSubAddCancel hr1
  have haux := circInCountAux (r - 1) j hj
  rw [hs] at haux
  unfold circIn
  exact haux

theorem predAddSelf (h : Nat) (hh : 1 ≤ h) : (h - 1) + h = 2 * h - 1 := by
  cases h with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hh)
  | succ a =>
    calc (a + 1 - 1) + (a + 1) = a + (a + 1) := rfl
      _ = 2 * a + 1 := by
        calc a + (a + 1) = (a + a) + 1 := (Nat.add_assoc a a 1).symm
          _ = 2 * a + 1 := by rw [Nat.two_mul a]
      _ = 2 * (a + 1) - 1 := (twoMulSuccPredAll a).symm

theorem twoMulFactorSwap (a b : Nat) : 2 * (a * b) = a * (2 * b) := by
  calc 2 * (a * b) = (2 * a) * b := (natMulAssoc 2 a b).symm
    _ = (a * 2) * b := by rw [Nat.mul_comm 2 a]
    _ = a * (2 * b) := natMulAssoc a 2 b

theorem sumCircInEven (h : Nat) (hh : 1 ≤ h) :
    sumN (2 * h) (circIn (2 * h + 1)) = h * ((h - 1) + h) := by
  have hsucc : 2 ≤ 2 * h + 1 :=
    Nat.le_trans (twoLeDouble h hh) (Nat.le_add_right (2 * h) 1)
  have hmod : modN (2 * h) 2 = 0 := modTwoDouble h
  have hdiv : divN (2 * h) 2 = h := divTwoDouble h
  have hred : (2 * h + 1) - 1 = 2 * h := rfl
  have hform : ∀ j, j < 2 * h →
      circIn (2 * h + 1) j = (if j < h then h - 1 else h) := by
    intro j hj
    have hd := circ_degrees (2 * h + 1) j hsucc hj
    rw [hred, hmod, ite_eq_left rfl, hdiv] at hd
    exact hd
  have hfirst : sumN h (circIn (2 * h + 1)) = sumN h (fun _ => h - 1) := by
    apply sumNCongrBounded
    intro i hi
    have hle2 : h ≤ 2 * h := by
      calc h = 1 * h := (Nat.one_mul h).symm
        _ ≤ 2 * h := Nat.mul_le_mul_right h (Nat.succ_pos 1)
    rw [hform i (Nat.lt_of_lt_of_le hi hle2), ite_eq_left hi]
  have hsecond : sumN h (fun i => circIn (2 * h + 1) (h + i)) =
      sumN h (fun _ => h) := by
    apply sumNCongrBounded
    intro i hi
    have hge : ¬ h + i < h := Nat.not_lt_of_le (Nat.le_add_right h i)
    have hin : h + i < 2 * h := by
      have hlt : h + i < h + h := Nat.add_lt_add_left hi h
      rwa [← Nat.two_mul h] at hlt
    rw [hform (h + i) hin, ite_eq_right hge]
  calc sumN (2 * h) (circIn (2 * h + 1))
      = sumN (h + h) (circIn (2 * h + 1)) := by rw [Nat.two_mul h]
    _ = sumN h (circIn (2 * h + 1)) +
        sumN h (fun i => circIn (2 * h + 1) (h + i)) := sumNSplit h h _
    _ = sumN h (fun _ => h - 1) + sumN h (fun _ => h) := by
        rw [hfirst, hsecond]
    _ = h * (h - 1) + h * h := by rw [sumNConst h (h - 1), sumNConst h h]
    _ = h * ((h - 1) + h) := (Nat.mul_add h (h - 1) h).symm

theorem sumCircInOdd (h : Nat) :
    sumN (2 * h + 1) (circIn (2 * h + 2)) = (2 * h + 1) * h := by
  have hsucc2 : 2 ≤ 2 * h + 2 := by
    have hh1 : 1 ≤ h + 1 := Nat.succ_pos h
    have hdbl : 2 ≤ 2 * (h + 1) := twoLeDouble (h + 1) hh1
    calc 2 ≤ 2 * (h + 1) := hdbl
      _ = 2 * h + 2 := Nat.mul_succ 2 h
  have hmod : modN (2 * h + 1) 2 = 1 := modTwoDoubleSucc h
  have hdiv : divN (2 * h + 1) 2 = h := divTwoDoubleSucc h
  have hred : (2 * h + 2) - 1 = 2 * h + 1 := rfl
  have hform : ∀ j, j < 2 * h + 1 → circIn (2 * h + 2) j = h := by
    intro j hj
    have hd := circ_degrees (2 * h + 2) j hsucc2 hj
    rw [hred, hmod, ite_eq_right nofun, hdiv] at hd
    exact hd
  calc sumN (2 * h + 1) (circIn (2 * h + 2))
      = sumN (2 * h + 1) (fun _ => h) := by
        apply sumNCongrBounded
        intro j hj
        exact hform j hj
    _ = (2 * h + 1) * h := sumNConst (2 * h + 1) h

theorem circHandshakeSucc (s : Nat) (hs : 1 ≤ s) :
    2 * sumN s (circIn (s + 1)) = s * (s - 1) := by
  have hpar := parityForm s
  cases hpar with
  | inl heven =>
    have hh : 1 ≤ divN s 2 := by
      cases Nat.eq_zero_or_pos (divN s 2) with
      | inl hz =>
        have hs0 : s = 0 := by
          calc s = 2 * divN s 2 := heven
            _ = 0 := by rw [hz]
        rw [hs0] at hs
        exact False.elim (Nat.not_succ_le_zero 0 hs)
      | inr hp => exact hp
    calc 2 * sumN s (circIn (s + 1))
        = 2 * sumN (2 * divN s 2) (circIn (2 * divN s 2 + 1)) :=
          congrArg (fun x => 2 * sumN x (circIn (x + 1))) heven
      _ = 2 * (divN s 2 * ((divN s 2 - 1) + divN s 2)) := by
          rw [sumCircInEven (divN s 2) hh]
      _ = 2 * (divN s 2 * (2 * divN s 2 - 1)) := by
          rw [predAddSelf (divN s 2) hh]
      _ = (2 * divN s 2) * (2 * divN s 2 - 1) :=
          (natMulAssoc 2 (divN s 2) (2 * divN s 2 - 1)).symm
      _ = s * (s - 1) :=
          (congrArg (fun x => x * (x - 1)) heven).symm
  | inr hodd =>
    calc 2 * sumN s (circIn (s + 1))
        = 2 * sumN (2 * divN s 2 + 1) (circIn (2 * divN s 2 + 2)) :=
          congrArg (fun x => 2 * sumN x (circIn (x + 1))) hodd
      _ = 2 * ((2 * divN s 2 + 1) * divN s 2) := by
          rw [sumCircInOdd (divN s 2)]
      _ = (2 * divN s 2 + 1) * (2 * divN s 2) :=
          twoMulFactorSwap (2 * divN s 2 + 1) (divN s 2)
      _ = s * (s - 1) :=
          (congrArg (fun x => x * (x - 1)) hodd).symm

theorem divTwoPred (h : Nat) (hh : 1 ≤ h) :
    divN (2 * h - 1) 2 = h - 1 := by
  cases h with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hh)
  | succ a =>
    calc divN (2 * (a + 1) - 1) 2 = divN (2 * a + 1) 2 := by
          rw [twoMulSuccPredAll a]
      _ = a := divTwoDoubleSucc a
      _ = (a + 1) - 1 := rfl

theorem circInLeHalf (s j : Nat) (hs : 1 ≤ s) (hj : j < s) :
    circIn (s + 1) j ≤ divN s 2 := by
  have hs2 : 2 ≤ s + 1 := Nat.succ_le_succ hs
  have hd := circ_degrees (s + 1) j hs2 hj
  have hred : (s + 1) - 1 = s := rfl
  rw [hred] at hd
  cases Nat.decEq (modN s 2) 0 with
  | isTrue hm =>
    rw [hm, ite_eq_left rfl] at hd
    cases Nat.decLt j (divN s 2) with
    | isTrue hjh =>
      rw [ite_eq_left hjh] at hd
      rw [hd]
      exact Nat.sub_le (divN s 2) 1
    | isFalse hjh =>
      rw [ite_eq_right hjh] at hd
      rw [hd]
      exact Nat.le_refl (divN s 2)
  | isFalse hm =>
    rw [ite_eq_right hm] at hd
    rw [hd]
    exact Nat.le_refl (divN s 2)

theorem halfLePred (s : Nat) (hs : 1 ≤ s) : divN s 2 ≤ s - 1 := by
  have hpar := parityForm s
  cases hpar with
  | inl heven =>
    have hh : 1 ≤ divN s 2 := by
      cases Nat.eq_zero_or_pos (divN s 2) with
      | inl hz =>
        have hs0 : s = 0 := by
          calc s = 2 * divN s 2 := heven
            _ = 0 := by rw [hz]
        rw [hs0] at hs
        exact False.elim (Nat.not_succ_le_zero 0 hs)
      | inr hp => exact hp
    calc divN s 2 ≤ (divN s 2 - 1) + divN s 2 :=
          Nat.le_add_left (divN s 2) (divN s 2 - 1)
      _ = 2 * divN s 2 - 1 := predAddSelf (divN s 2) hh
      _ = s - 1 := (congrArg (fun x => x - 1) heven).symm
  | inr hodd =>
    calc divN s 2 ≤ divN s 2 + divN s 2 := Nat.le_add_right (divN s 2) (divN s 2)
      _ = 2 * divN s 2 := (Nat.two_mul (divN s 2)).symm
      _ = s - 1 := by
        calc 2 * divN s 2 = (2 * divN s 2 + 1) - 1 := rfl
          _ = s - 1 := by rw [← hodd]

theorem circCappedSucc (s : Nat) (hs : 1 ≤ s) : Capped (s + 1) (circIn (s + 1)) := by
  intro v hv
  exact Nat.le_trans (circInLeHalf s v hs hv) (halfLePred s hs)

theorem circBalancedSucc (s : Nat) (hs : 1 ≤ s) : Balanced (s + 1) (circIn (s + 1)) := by
  intro v hv
  have hs2 : 2 ≤ s + 1 := Nat.succ_le_succ hs
  have hd := circ_degrees (s + 1) v hs2 hv
  have hred : (s + 1) - 1 = s := rfl
  rw [hred] at hd
  have hpar := parityForm s
  cases hpar with
  | inl heven =>
    have hh : 1 ≤ divN s 2 := by
      cases Nat.eq_zero_or_pos (divN s 2) with
      | inl hz =>
        have hs0 : s = 0 := by
          calc s = 2 * divN s 2 := heven
            _ = 0 := by rw [hz]
        rw [hs0] at hs
        exact False.elim (Nat.not_succ_le_zero 0 hs)
      | inr hp => exact hp
    have hmod : modN s 2 = 0 := by
      rw [heven]
      exact modTwoDouble (divN s 2)
    have hd1 : divN ((s + 1) - 2) 2 = divN s 2 - 1 := by
      change divN (s - 1) 2 = divN s 2 - 1
      calc divN (s - 1) 2 = divN (2 * divN s 2 - 1) 2 := by
            rw [congrArg (fun x => x - 1) heven]
        _ = divN s 2 - 1 := divTwoPred (divN s 2) hh
    rw [hmod, ite_eq_left rfl] at hd
    cases Nat.decLt v (divN s 2) with
    | isTrue hlt =>
      rw [ite_eq_left hlt] at hd
      exact Or.inl (hd.trans hd1.symm)
    | isFalse hge =>
      rw [ite_eq_right hge] at hd
      exact Or.inr hd
  | inr hodd =>
    have hmod : modN s 2 = 1 := by
      rw [hodd]
      exact modTwoDoubleSucc (divN s 2)
    rw [hmod, ite_eq_right nofun] at hd
    have hd1 : divN ((s + 1) - 2) 2 = divN s 2 := by
      change divN (s - 1) 2 = divN s 2
      calc divN (s - 1) 2 = divN (2 * divN s 2) 2 := by
            rw [show s - 1 = 2 * divN s 2 from by
              calc s - 1 = (2 * divN s 2 + 1) - 1 := congrArg (fun x => x - 1) hodd
                _ = 2 * divN s 2 := rfl]
        _ = divN s 2 := divTwoDouble (divN s 2)
    exact Or.inl (hd.trans hd1.symm)

theorem divNTwoLe (a : Nat) : divN a 2 ≤ a := by
  have hpar := parityForm a
  cases hpar with
  | inl he =>
    calc divN a 2 ≤ divN a 2 + divN a 2 := Nat.le_add_right (divN a 2) (divN a 2)
      _ = 2 * divN a 2 := (Nat.two_mul (divN a 2)).symm
      _ = a := he.symm
  | inr ho =>
    calc divN a 2 ≤ divN a 2 + divN a 2 := Nat.le_add_right (divN a 2) (divN a 2)
      _ = 2 * divN a 2 := (Nat.two_mul (divN a 2)).symm
      _ ≤ 2 * divN a 2 + 1 := Nat.le_add_right (2 * divN a 2) 1
      _ = a := ho.symm

theorem sumNMulConstRight (c : Nat) (f : Nat → Nat) (n : Nat) :
    sumN n (fun i => f i * c) = sumN n f * c := by
  induction n with
  | zero =>
    change 0 = 0 * c
    rw [Nat.zero_mul]
  | succ n ih =>
    change sumN n (fun i => f i * c) + f n * c =
      (sumN n f + f n) * c
    rw [ih, natAddMul (sumN n f) (f n) c]

theorem chordSum (r : Nat) (_hr : 2 ≤ r) (f : Nat → Nat) (hc : Capped r f) :
    (r - 1) * (2 + divN (r - 2) 2) * 2 ^ (r - 2 - divN (r - 2) 2) ≤
      2 * sumN (r - 1) (fun v => 2 ^ (r - 2 - f v)) +
        sumN (r - 1) f * 2 ^ (r - 2 - divN (r - 2) 2) := by
  let N := r - 2
  let q := divN (r - 2) 2
  let P := 2 ^ (r - 2 - divN (r - 2) 2)
  have hqN : divN (r - 2) 2 ≤ r - 2 := divNTwoLe (r - 2)
  have hpoint : ∀ v, v < r - 1 →
      (2 + q) * P ≤ 2 * 2 ^ (r - 2 - f v) + f v * P := by
    intro v hv
    exact chord N (f v) q (hc v hv) hqN
  have hsum := sumNPointwiseLe
    (fun _ => (2 + q) * P)
    (fun v => 2 * 2 ^ (r - 2 - f v) + f v * P)
    (r - 1) hpoint
  rw [sumNConst (r - 1) ((2 + q) * P)] at hsum
  rw [sumNAddFunc (fun v => 2 * 2 ^ (r - 2 - f v))
      (fun v => f v * P) (r - 1)] at hsum
  rw [sumNMulConst 2 (fun v => 2 ^ (r - 2 - f v)) (r - 1)] at hsum
  rw [sumNMulConstRight P f (r - 1)] at hsum
  have hfactor : (r - 1) * ((2 + q) * P) =
      (r - 1) * (2 + q) * P := (natMulAssoc (r - 1) (2 + q) P).symm
  rw [hfactor] at hsum
  exact hsum

theorem chordSumEq (r : Nat) (f : Nat → Nat)
    (hpoint : ∀ v, v < r - 1 →
      (2 + divN (r - 2) 2) * 2 ^ (r - 2 - divN (r - 2) 2) =
        2 * 2 ^ (r - 2 - f v) + f v * 2 ^ (r - 2 - divN (r - 2) 2)) :
    (r - 1) * (2 + divN (r - 2) 2) * 2 ^ (r - 2 - divN (r - 2) 2) =
      2 * sumN (r - 1) (fun v => 2 ^ (r - 2 - f v)) +
        sumN (r - 1) f * 2 ^ (r - 2 - divN (r - 2) 2) := by
  let q := divN (r - 2) 2
  let P := 2 ^ (r - 2 - divN (r - 2) 2)
  have hsum : sumN (r - 1) (fun _ => (2 + q) * P) =
      sumN (r - 1) (fun v => 2 * 2 ^ (r - 2 - f v) + f v * P) := by
    apply sumNCongrBounded
    intro v hv
    exact hpoint v hv
  rw [sumNConst (r - 1) ((2 + q) * P)] at hsum
  rw [sumNAddFunc (fun v => 2 * 2 ^ (r - 2 - f v))
      (fun v => f v * P) (r - 1)] at hsum
  rw [sumNMulConst 2 (fun v => 2 ^ (r - 2 - f v)) (r - 1)] at hsum
  rw [sumNMulConstRight P f (r - 1)] at hsum
  have hfactor : (r - 1) * ((2 + q) * P) =
      (r - 1) * (2 + q) * P := (natMulAssoc (r - 1) (2 + q) P).symm
  rw [hfactor] at hsum
  exact hsum

theorem starVolDecomp (r : Nat) (hr : 2 ≤ r) (f : Nat → Nat) :
    scaledVol r (starDeg r f) =
      sumN (r - 1) (fun v => 2 ^ (r - 2 - f v)) + 1 := by
  unfold scaledVol
  have hrle1 : 1 ≤ r := Nat.le_trans (Nat.succ_pos 1) hr
  have hr1 : r = (r - 1) + 1 := (natSubAddCancel hrle1).symm
  calc sumN r (fun v => 2 ^ (r - 1 - starDeg r f v))
      = sumN ((r - 1) + 1) (fun v => 2 ^ (r - 1 - starDeg r f v)) := by rw [← hr1]
    _ = sumN (r - 1) (fun v => 2 ^ (r - 1 - starDeg r f v)) +
        2 ^ (r - 1 - starDeg r f (r - 1)) := rfl
    _ = sumN (r - 1) (fun v => 2 ^ (r - 2 - f v)) + 1 := by
        have hlast : 2 ^ (r - 1 - starDeg r f (r - 1)) = 1 := by
          unfold starDeg
          rw [ite_eq_right (Nat.lt_irrefl (r - 1))]
          have hz : r - 1 - (r - 1) = 0 := Nat.sub_self (r - 1)
          rw [hz]
        have hconv : sumN (r - 1) (fun v => 2 ^ (r - 1 - starDeg r f v)) =
            sumN (r - 1) (fun v => 2 ^ (r - 2 - f v)) := by
          apply sumNCongrBounded
          intro v hv
          unfold starDeg
          rw [ite_eq_left hv]
          calc 2 ^ (r - 1 - (1 + f v)) = 2 ^ (r - 1 - 1 - f v) := by
                rw [← natSubSub (r - 1) 1 (f v)]
            _ = 2 ^ (r - 2 - f v) := rfl
        rw [hlast, hconv]

theorem succEqPredAddTwo (k : Nat) (hk : 1 ≤ k) : k + 1 = (k - 1) + 2 := by
  cases k with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hk)
  | succ a => rfl

theorem twoAddPred (k : Nat) (hk : 1 ≤ k) : 2 + (k - 1) = k + 1 := by
  calc 2 + (k - 1) = (k - 1) + 2 := Nat.add_comm 2 (k - 1)
    _ = k + 1 := (succEqPredAddTwo k hk).symm

theorem doublePredSubTwo (k : Nat) (hk : 1 ≤ k) : 2 * k - 2 = 2 * (k - 1) := by
  cases k with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hk)
  | succ a => rfl

theorem twoMulSubSelf (x : Nat) : 2 * x - x = x := by
  calc 2 * x - x = x + x - x := by rw [Nat.two_mul x]
    _ = x := natAddSubCancel x x

theorem starEvenKey (k P : Nat) (hk : 1 ≤ k) :
    (2 * k - 1) * (k + 1) * P =
      2 * ((2 * k - 1) * P) + ((2 * k - 1) * (k - 1)) * P := by
  let A := 2 * k - 1
  have hm : A * (k + 1) = 2 * A + A * (k - 1) := by
    calc A * (k + 1) = A * ((k - 1) + 2) := by rw [succEqPredAddTwo k hk]
      _ = A * (k - 1) + A * 2 := Nat.mul_add A (k - 1) 2
      _ = A * (k - 1) + 2 * A := by rw [Nat.mul_comm A 2]
      _ = 2 * A + A * (k - 1) := Nat.add_comm (A * (k - 1)) (2 * A)
  calc (2 * k - 1) * (k + 1) * P = A * (k + 1) * P := rfl
    _ = (2 * A + A * (k - 1)) * P := by rw [hm]
    _ = (2 * A) * P + (A * (k - 1)) * P := natAddMul (2 * A) (A * (k - 1)) P
    _ = 2 * (A * P) + (A * (k - 1)) * P := by rw [natMulAssoc 2 A P]
    _ = 2 * ((2 * k - 1) * P) + ((2 * k - 1) * (k - 1)) * P := rfl

theorem mulTwoRightFactor (a x : Nat) : a * (2 * x) = 2 * (a * x) := by
  calc a * (2 * x) = (a * 2) * x := (natMulAssoc a 2 x).symm
    _ = (2 * a) * x := by rw [Nat.mul_comm a 2]
    _ = 2 * (a * x) := natMulAssoc 2 a x

theorem threeAddDoublePred (k : Nat) (hk : 1 ≤ k) :
    3 + (2 * k - 1) = 2 * k + 2 := by
  have hk2 : 1 ≤ 2 * k := by
    calc 1 ≤ 2 := Nat.succ_pos 1
      _ ≤ 2 * k := by
        calc 2 = 2 * 1 := (Nat.mul_one 2).symm
          _ ≤ 2 * k := Nat.mul_le_mul_left 2 hk
  have hpred : 2 * k - 1 + 1 = 2 * k := natSubAddCancel hk2
  calc 3 + (2 * k - 1) = (2 * k - 1) + 3 := Nat.add_comm 3 (2 * k - 1)
    _ = (2 * k - 1) + (1 + 2) := rfl
    _ = ((2 * k - 1) + 1) + 2 := (Nat.add_assoc (2 * k - 1) 1 2).symm
    _ = 2 * k + 2 := by rw [hpred]

theorem twoDoubleAddTwo (k : Nat) : 2 * k + 2 = 2 * (k + 1) := by
  calc 2 * k + 2 = 2 * k + 2 * 1 := rfl
    _ = 2 * (k + 1) := (Nat.mul_add 2 k 1).symm

theorem starOddCoeff (k : Nat) (hk : 1 ≤ k) :
    (2 * k) * (k + 1) = 3 * k + k * (2 * k - 1) := by
  calc (2 * k) * (k + 1) = 2 * (k * (k + 1)) := natMulAssoc 2 k (k + 1)
    _ = k * (2 * (k + 1)) := (mulTwoRightFactor k (k + 1)).symm
    _ = k * (2 * k + 2) := by rw [← twoDoubleAddTwo k]
    _ = k * (3 + (2 * k - 1)) := by rw [threeAddDoublePred k hk]
    _ = k * 3 + k * (2 * k - 1) := Nat.mul_add k 3 (2 * k - 1)
    _ = 3 * k + k * (2 * k - 1) := by rw [Nat.mul_comm k 3]

theorem oddPredSubPred (k : Nat) (hk : 1 ≤ k) :
    (2 * k - 1) - (k - 1) = k := by
  calc (2 * k - 1) - (k - 1) = ((k - 1) + k) - (k - 1) := by
        rw [← predAddSelf k hk]
    _ = (k + (k - 1)) - (k - 1) := by rw [Nat.add_comm (k - 1) k]
    _ = k := natAddSubCancel k (k - 1)

theorem powTwoPredFactor (k : Nat) (hk : 1 ≤ k) :
    2 ^ k = 2 * 2 ^ (k - 1) := by
  cases k with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hk)
  | succ a =>
    change 2 ^ (a + 1) = 2 * 2 ^ a
    rw [Nat.pow_succ, Nat.mul_comm]

theorem starOddKey (k : Nat) (hk : 1 ≤ k) :
    (2 * k) * (k + 1) * 2 ^ k =
      2 * (3 * k * 2 ^ (k - 1)) + (k * (2 * k - 1)) * 2 ^ k := by
  let P := 2 ^ k
  let Q := 2 ^ (k - 1)
  have hP : P = 2 * Q := powTwoPredFactor k hk
  have hfirst : (3 * k) * P = 2 * (3 * k * Q) := by
    rw [hP]
    exact mulTwoRightFactor (3 * k) Q
  calc (2 * k) * (k + 1) * 2 ^ k = (2 * k) * (k + 1) * P := rfl
    _ = (3 * k + k * (2 * k - 1)) * P := by rw [starOddCoeff k hk]
    _ = (3 * k) * P + (k * (2 * k - 1)) * P := natAddMul (3 * k) (k * (2 * k - 1)) P
    _ = 2 * (3 * k * Q) + (k * (2 * k - 1)) * P := by rw [hfirst]
    _ = 2 * (3 * k * 2 ^ (k - 1)) + (k * (2 * k - 1)) * 2 ^ k := rfl

theorem doublePredOddRepr (k : Nat) (hk : 1 ≤ k) :
    2 * k - 1 = 2 * (k - 1) + 1 := by
  have hkrep : k = (k - 1) + 1 := (natSubAddCancel hk).symm
  calc 2 * k - 1 = 2 * ((k - 1) + 1) - 1 := congrArg (fun x => 2 * x - 1) hkrep
    _ = 2 * (k - 1) + 1 := twoMulSuccPredAll (k - 1)

theorem doubleSuccSubSelf (a : Nat) : (2 * a + 1) - a = a + 1 := by
  calc (2 * a + 1) - a = ((a + a) + 1) - a := by rw [Nat.two_mul a]
    _ = (a + (a + 1)) - a := by rw [← Nat.add_assoc a a 1]
    _ = ((a + 1) + a) - a := by rw [Nat.add_comm a (a + 1)]
    _ = a + 1 := natAddSubCancel (a + 1) a

theorem starLowerEven (k : Nat) (hk : 1 ≤ k) (f : Nat → Nat)
    (hh : Handshake (2 * k) f) (hc : Capped (2 * k) f) :
    scaledVmin (2 * k) ≤ scaledVol (2 * k) (starDeg (2 * k) f) := by
  let H := sumN (2 * k - 1) f
  let rest := sumN (2 * k - 1) (fun v => 2 ^ (2 * k - 2 - f v))
  let P := 2 ^ (k - 1)
  have hsub : 2 * k - 2 = 2 * (k - 1) := doublePredSubTwo k hk
  have hH0 : 2 * H = (2 * k - 1) * (2 * k - 2) := hh
  rw [hsub, mulTwoRightFactor (2 * k - 1) (k - 1)] at hH0
  have hH : H = (2 * k - 1) * (k - 1) :=
    natMulLeftCancel (Nat.succ_pos 1) hH0
  have hr2 : 2 ≤ 2 * k := twoLeDouble k hk
  have hcs0 := chordSum (2 * k) hr2 f hc
  change (2 * k - 1) * (2 + divN (2 * k - 2) 2) *
      2 ^ (2 * k - 2 - divN (2 * k - 2) 2) ≤
    2 * rest + H * 2 ^ (2 * k - 2 - divN (2 * k - 2) 2) at hcs0
  rw [hsub, divTwoDouble (k - 1), twoMulSubSelf (k - 1),
      twoAddPred k hk, hH, starEvenKey k P hk] at hcs0
  have h2 : 2 * ((2 * k - 1) * P) ≤ 2 * rest :=
    natLeOfAddLeAddRight hcs0
  have hrest : (2 * k - 1) * P ≤ rest :=
    Nat.le_of_mul_le_mul_left h2 (Nat.succ_pos 1)
  have hvol := starVolDecomp (2 * k) hr2 f
  have hmin : scaledVmin (2 * k) = (2 * k - 1) * 2 ^ (k - 1) + 1 := by
    unfold scaledVmin
    rw [divTwoDouble k, modTwoDouble k]
    have hge : 2 ≤ 2 * k := twoLeDouble k hk
    have hnot : ¬ 2 * k < 2 := Nat.not_lt_of_le hge
    rw [ite_eq_right hnot, ite_eq_left rfl]
  rw [hmin, hvol]
  exact Nat.add_le_add_right hrest 1

theorem starLowerOdd (k : Nat) (hk : 1 ≤ k) (f : Nat → Nat)
    (hh : Handshake (2 * k + 1) f) (hc : Capped (2 * k + 1) f) :
    scaledVmin (2 * k + 1) ≤ scaledVol (2 * k + 1) (starDeg (2 * k + 1) f) := by
  let H := sumN (2 * k) f
  let rest := sumN (2 * k) (fun v => 2 ^ (2 * k - 1 - f v))
  have hH0 : 2 * H = (2 * k) * (2 * k - 1) := hh
  rw [natMulAssoc 2 k (2 * k - 1)] at hH0
  have hH : H = k * (2 * k - 1) :=
    natMulLeftCancel (Nat.succ_pos 1) hH0
  have hr2 : 2 ≤ 2 * k + 1 := by
    have hkk : 2 ≤ 2 * k := twoLeDouble k hk
    exact Nat.le_trans hkk (Nat.le_add_right (2 * k) 1)
  have hrepr := doublePredOddRepr k hk
  have hcs0 := chordSum (2 * k + 1) hr2 f hc
  change (2 * k) * (2 + divN (2 * k - 1) 2) *
      2 ^ (2 * k - 1 - divN (2 * k - 1) 2) ≤
    2 * rest + H * 2 ^ (2 * k - 1 - divN (2 * k - 1) 2) at hcs0
  rw [hrepr, divTwoDoubleSucc (k - 1), doubleSuccSubSelf (k - 1),
      natSubAddCancel hk, twoAddPred k hk] at hcs0
  rw [hH, starOddKey k hk] at hcs0
  have h2 : 2 * (3 * k * 2 ^ (k - 1)) ≤ 2 * rest :=
    natLeOfAddLeAddRight hcs0
  have hrest : 3 * k * 2 ^ (k - 1) ≤ rest :=
    Nat.le_of_mul_le_mul_left h2 (Nat.succ_pos 1)
  have hvol := starVolDecomp (2 * k + 1) hr2 f
  have hred1 : (2 * k + 1) - 1 = 2 * k := rfl
  have hred2 : (2 * k + 1) - 2 = 2 * k - 1 := rfl
  rw [hred1, hred2] at hvol
  have hmin : scaledVmin (2 * k + 1) = 3 * k * 2 ^ (k - 1) + 1 := by
    unfold scaledVmin
    rw [divTwoDoubleSucc k, modTwoDoubleSucc k]
    have hge0 : 2 ≤ 2 * k := twoLeDouble k hk
    have hge : 2 ≤ 2 * k + 1 := Nat.le_trans hge0 (Nat.le_add_right (2 * k) 1)
    have hnot : ¬ 2 * k + 1 < 2 := Nat.not_lt_of_le hge
    rw [ite_eq_right hnot, ite_eq_right nofun]
  rw [hmin, hvol]
  exact Nat.add_le_add_right hrest 1

theorem starRestEvenBalanced (k : Nat) (hk : 1 ≤ k) (f : Nat → Nat)
    (hb : Balanced (2 * k) f) :
    sumN (2 * k - 1) (fun v => 2 ^ (2 * k - 2 - f v)) =
      (2 * k - 1) * 2 ^ (k - 1) := by
  have hconv : sumN (2 * k - 1) (fun v => 2 ^ (2 * k - 2 - f v)) =
      sumN (2 * k - 1) (fun _ => 2 ^ (k - 1)) := by
    apply sumNCongrBounded
    intro v hv
    have hbv0 := hb v hv
    have hd2 : divN (2 * k - 2) 2 = k - 1 := by
      rw [doublePredSubTwo k hk]
      exact divTwoDouble (k - 1)
    have hd1 : divN (2 * k - 1) 2 = k - 1 := by
      rw [doublePredOddRepr k hk]
      exact divTwoDoubleSucc (k - 1)
    have hval : f v = k - 1 := by
      cases hbv0 with
      | inl h => exact h.trans hd2
      | inr h => exact h.trans hd1
    rw [hval, doublePredSubTwo k hk, twoMulSubSelf (k - 1)]
  rw [hconv, sumNConst (2 * k - 1) (2 ^ (k - 1))]

theorem starEqEvenReverse (k : Nat) (hk : 1 ≤ k) (f : Nat → Nat)
    (hb : Balanced (2 * k) f) :
    scaledVol (2 * k) (starDeg (2 * k) f) = scaledVmin (2 * k) := by
  have hr2 : 2 ≤ 2 * k := twoLeDouble k hk
  have hmin : scaledVmin (2 * k) = (2 * k - 1) * 2 ^ (k - 1) + 1 := by
    unfold scaledVmin
    rw [divTwoDouble k, modTwoDouble k]
    have hge : 2 ≤ 2 * k := twoLeDouble k hk
    have hnot : ¬ 2 * k < 2 := Nat.not_lt_of_le hge
    rw [ite_eq_right hnot, ite_eq_left rfl]
  rw [starVolDecomp (2 * k) hr2 f, hmin,
      starRestEvenBalanced k hk f hb]

theorem starEqEvenForward (k : Nat) (hk : 1 ≤ k) (f : Nat → Nat)
    (hh : Handshake (2 * k) f) (hc : Capped (2 * k) f)
    (hvolEq : scaledVol (2 * k) (starDeg (2 * k) f) = scaledVmin (2 * k)) :
    Balanced (2 * k) f := by
  let H := sumN (2 * k - 1) f
  let rest := sumN (2 * k - 1) (fun v => 2 ^ (2 * k - 2 - f v))
  let P := 2 ^ (k - 1)
  have hsub : 2 * k - 2 = 2 * (k - 1) := doublePredSubTwo k hk
  have hH0 : 2 * H = (2 * k - 1) * (2 * k - 2) := hh
  rw [hsub, mulTwoRightFactor (2 * k - 1) (k - 1)] at hH0
  have hH : H = (2 * k - 1) * (k - 1) :=
    natMulLeftCancel (Nat.succ_pos 1) hH0
  have hr2 : 2 ≤ 2 * k := twoLeDouble k hk
  have hvol := starVolDecomp (2 * k) hr2 f
  have hmin : scaledVmin (2 * k) = (2 * k - 1) * 2 ^ (k - 1) + 1 := by
    unfold scaledVmin
    rw [divTwoDouble k, modTwoDouble k]
    have hge : 2 ≤ 2 * k := twoLeDouble k hk
    have hnot : ¬ 2 * k < 2 := Nat.not_lt_of_le hge
    rw [ite_eq_right hnot, ite_eq_left rfl]
  rw [hvol, hmin] at hvolEq
  have hrest : rest = (2 * k - 1) * P := natAddRightCancel hvolEq
  have hqle : k - 1 ≤ 2 * k - 2 := by
    calc k - 1 ≤ (k - 1) + (k - 1) := Nat.le_add_right (k - 1) (k - 1)
      _ = 2 * (k - 1) := (Nat.two_mul (k - 1)).symm
      _ = 2 * k - 2 := (doublePredSubTwo k hk).symm
  have hexpN : (2 * k - 2) - (k - 1) = k - 1 := by
    calc (2 * k - 2) - (k - 1) = 2 * (k - 1) - (k - 1) := by
          rw [doublePredSubTwo k hk]
      _ = k - 1 := twoMulSubSelf (k - 1)
  have hchle : ∀ v, v < 2 * k - 1 →
      (2 + (k - 1)) * P ≤ 2 * 2 ^ (2 * k - 2 - f v) + f v * P := by
    intro v hv
    have hc0 := chord (2 * k - 2) (f v) (k - 1) (hc v hv) hqle
    rw [hexpN] at hc0
    exact hc0
  have hbdecomp : sumN (2 * k - 1)
      (fun v => 2 * 2 ^ (2 * k - 2 - f v) + f v * P) =
      2 * rest + H * P := by
    rw [sumNAddFunc (fun v => 2 * 2 ^ (2 * k - 2 - f v))
        (fun v => f v * P) (2 * k - 1)]
    rw [sumNMulConst 2 (fun v => 2 ^ (2 * k - 2 - f v)) (2 * k - 1)]
    rw [sumNMulConstRight P f (2 * k - 1)]
  have hleft : sumN (2 * k - 1) (fun _ => (2 + (k - 1)) * P) =
      2 * rest + H * P := by
    calc sumN (2 * k - 1) (fun _ => (2 + (k - 1)) * P)
        = (2 * k - 1) * ((2 + (k - 1)) * P) :=
          sumNConst (2 * k - 1) ((2 + (k - 1)) * P)
      _ = (2 * k - 1) * (2 + (k - 1)) * P :=
          (natMulAssoc (2 * k - 1) (2 + (k - 1)) P).symm
      _ = (2 * k - 1) * (k + 1) * P := by rw [twoAddPred k hk]
      _ = 2 * ((2 * k - 1) * P) + ((2 * k - 1) * (k - 1)) * P :=
          starEvenKey k P hk
      _ = 2 * rest + H * P := by rw [← hrest, ← hH]
  have hsumEq : sumN (2 * k - 1) (fun _ => (2 + (k - 1)) * P) =
      sumN (2 * k - 1) (fun v => 2 * 2 ^ (2 * k - 2 - f v) + f v * P) :=
    hleft.trans hbdecomp.symm
  have hpoint : ∀ v, v < 2 * k - 1 → f v = k - 1 ∨ f v = (k - 1) + 1 := by
    intro v hv
    have hpeq := sumNEqOfLeEq
      (fun _ => (2 + (k - 1)) * P)
      (fun v => 2 * 2 ^ (2 * k - 2 - f v) + f v * P)
      (2 * k - 1) hchle hsumEq v hv
    have hinput : 2 * 2 ^ (2 * k - 2 - f v) +
        f v * 2 ^ ((2 * k - 2) - (k - 1)) =
        (2 + (k - 1)) * 2 ^ ((2 * k - 2) - (k - 1)) := by
      rw [hexpN]
      exact hpeq.symm
    exact (chord_eq (2 * k - 2) (f v) (k - 1) (hc v hv) hqle).mp hinput
  have hqlepoint : ∀ v, v < 2 * k - 1 → k - 1 ≤ f v := by
    intro v hv
    cases hpoint v hv with
    | inl hq =>
      rw [hq]
      exact Nat.le_refl (k - 1)
    | inr hq1 =>
      rw [hq1]
      exact Nat.le_add_right (k - 1) 1
  have hsumq : sumN (2 * k - 1) (fun _ => k - 1) = H := by
    calc sumN (2 * k - 1) (fun _ => k - 1) = (2 * k - 1) * (k - 1) :=
          sumNConst (2 * k - 1) (k - 1)
      _ = H := hH.symm
  have hqeq : ∀ v, v < 2 * k - 1 → f v = k - 1 := by
    intro v hv
    have hqeq0 := sumNEqOfLeEq
      (fun _ => k - 1) f (2 * k - 1) hqlepoint hsumq v hv
    exact hqeq0.symm
  intro v hv
  have hd2 : divN (2 * k - 2) 2 = k - 1 := by
    rw [doublePredSubTwo k hk]
    exact divTwoDouble (k - 1)
  have hval := hqeq v hv
  exact Or.inl (hval.trans hd2.symm)

theorem starEqOddForward (k : Nat) (hk : 1 ≤ k) (f : Nat → Nat)
    (hh : Handshake (2 * k + 1) f) (hc : Capped (2 * k + 1) f)
    (hvolEq : scaledVol (2 * k + 1) (starDeg (2 * k + 1) f) = scaledVmin (2 * k + 1)) :
    Balanced (2 * k + 1) f := by
  let H := sumN (2 * k) f
  let rest := sumN (2 * k) (fun v => 2 ^ (2 * k - 1 - f v))
  let P := 2 ^ k
  have hH0 : 2 * H = (2 * k) * (2 * k - 1) := hh
  rw [natMulAssoc 2 k (2 * k - 1)] at hH0
  have hH : H = k * (2 * k - 1) :=
    natMulLeftCancel (Nat.succ_pos 1) hH0
  have hr2 : 2 ≤ 2 * k + 1 := by
    have hkk : 2 ≤ 2 * k := twoLeDouble k hk
    exact Nat.le_trans hkk (Nat.le_add_right (2 * k) 1)
  have hvol := starVolDecomp (2 * k + 1) hr2 f
  have hmin : scaledVmin (2 * k + 1) = 3 * k * 2 ^ (k - 1) + 1 := by
    unfold scaledVmin
    rw [divTwoDoubleSucc k, modTwoDoubleSucc k]
    have hge0 : 2 ≤ 2 * k := twoLeDouble k hk
    have hge : 2 ≤ 2 * k + 1 := Nat.le_trans hge0 (Nat.le_add_right (2 * k) 1)
    have hnot : ¬ 2 * k + 1 < 2 := Nat.not_lt_of_le hge
    rw [ite_eq_right hnot, ite_eq_right nofun]
  have hvol0 := hvolEq
  rw [hvol, hmin] at hvol0
  have hred1 : (2 * k + 1) - 1 = 2 * k := rfl
  have hred2 : (2 * k + 1) - 2 = 2 * k - 1 := rfl
  rw [hred1, hred2] at hvol0
  have hrest : rest = 3 * k * 2 ^ (k - 1) := natAddRightCancel hvol0
  have hqle : k - 1 ≤ 2 * k - 1 := by
    calc k - 1 ≤ k := Nat.sub_le k 1
      _ ≤ (k - 1) + k := Nat.le_add_left k (k - 1)
      _ = 2 * k - 1 := predAddSelf k hk
  have hexpN : (2 * k - 1) - (k - 1) = k := oddPredSubPred k hk
  have hchle : ∀ v, v < 2 * k →
      (2 + (k - 1)) * P ≤ 2 * 2 ^ (2 * k - 1 - f v) + f v * P := by
    intro v hv
    have hc0 := chord (2 * k - 1) (f v) (k - 1) (hc v hv) hqle
    rw [hexpN] at hc0
    exact hc0
  have hbdecomp : sumN (2 * k)
      (fun v => 2 * 2 ^ (2 * k - 1 - f v) + f v * P) =
      2 * rest + H * P := by
    rw [sumNAddFunc (fun v => 2 * 2 ^ (2 * k - 1 - f v))
        (fun v => f v * P) (2 * k)]
    rw [sumNMulConst 2 (fun v => 2 ^ (2 * k - 1 - f v)) (2 * k)]
    rw [sumNMulConstRight P f (2 * k)]
  have hleft : sumN (2 * k) (fun _ => (2 + (k - 1)) * P) =
      2 * rest + H * P := by
    calc sumN (2 * k) (fun _ => (2 + (k - 1)) * P)
        = (2 * k) * ((2 + (k - 1)) * P) :=
          sumNConst (2 * k) ((2 + (k - 1)) * P)
      _ = (2 * k) * (2 + (k - 1)) * P :=
          (natMulAssoc (2 * k) (2 + (k - 1)) P).symm
      _ = (2 * k) * (k + 1) * P := by rw [twoAddPred k hk]
      _ = 2 * (3 * k * 2 ^ (k - 1)) + (k * (2 * k - 1)) * P :=
          starOddKey k hk
      _ = 2 * rest + H * P := by rw [← hrest, ← hH]
  have hsumEq : sumN (2 * k) (fun _ => (2 + (k - 1)) * P) =
      sumN (2 * k) (fun v => 2 * 2 ^ (2 * k - 1 - f v) + f v * P) :=
    hleft.trans hbdecomp.symm
  intro v hv
  have hpeq := sumNEqOfLeEq
    (fun _ => (2 + (k - 1)) * P)
    (fun v => 2 * 2 ^ (2 * k - 1 - f v) + f v * P)
    (2 * k) hchle hsumEq v hv
  have hinput : 2 * 2 ^ (2 * k - 1 - f v) +
      f v * 2 ^ ((2 * k - 1) - (k - 1)) =
      (2 + (k - 1)) * 2 ^ ((2 * k - 1) - (k - 1)) := by
    rw [hexpN]
    exact hpeq.symm
  have hvals := (chord_eq (2 * k - 1) (f v) (k - 1) (hc v hv) hqle).mp hinput
  have hd1 : divN (2 * k - 1) 2 = k - 1 := by
    rw [doublePredOddRepr k hk]
    exact divTwoDoubleSucc (k - 1)
  have hd2 : divN (2 * k) 2 = k := divTwoDouble k
  cases hvals with
  | inl hq =>
    exact Or.inl (hq.trans hd1.symm)
  | inr hq1 =>
    have hkq : (k - 1) + 1 = k := natSubAddCancel hk
    have hvk : f v = k := hq1.trans hkq
    exact Or.inr (hvk.trans hd2.symm)

theorem starEqOddReverse (k : Nat) (hk : 1 ≤ k) (f : Nat → Nat)
    (hh : Handshake (2 * k + 1) f) (hc : Capped (2 * k + 1) f)
    (hb : Balanced (2 * k + 1) f) :
    scaledVol (2 * k + 1) (starDeg (2 * k + 1) f) = scaledVmin (2 * k + 1) := by
  let H := sumN (2 * k) f
  let rest := sumN (2 * k) (fun v => 2 ^ (2 * k - 1 - f v))
  let P := 2 ^ k
  have hH0 : 2 * H = (2 * k) * (2 * k - 1) := hh
  rw [natMulAssoc 2 k (2 * k - 1)] at hH0
  have hH : H = k * (2 * k - 1) :=
    natMulLeftCancel (Nat.succ_pos 1) hH0
  have hqle : k - 1 ≤ 2 * k - 1 := by
    calc k - 1 ≤ k := Nat.sub_le k 1
      _ ≤ (k - 1) + k := Nat.le_add_left k (k - 1)
      _ = 2 * k - 1 := predAddSelf k hk
  have hexpN : (2 * k - 1) - (k - 1) = k := oddPredSubPred k hk
  have hd1 : divN (2 * k - 1) 2 = k - 1 := by
    rw [doublePredOddRepr k hk]
    exact divTwoDoubleSucc (k - 1)
  have hd2 : divN (2 * k) 2 = k := divTwoDouble k
  have hkq : (k - 1) + 1 = k := natSubAddCancel hk
  have hpoint : ∀ v, v < 2 * k →
      (2 + (k - 1)) * P =
        2 * 2 ^ (2 * k - 1 - f v) + f v * P := by
    intro v hv
    have hbv := hb v hv
    have hcand : f v = k - 1 ∨ f v = (k - 1) + 1 := by
      cases hbv with
      | inl h => exact Or.inl (h.trans hd1)
      | inr h => exact Or.inr ((h.trans hd2).trans hkq.symm)
    have heq := (chord_eq (2 * k - 1) (f v) (k - 1) (hc v hv) hqle).mpr hcand
    rw [hexpN] at heq
    exact heq.symm
  have hpoint2 : ∀ v, v < (2 * k + 1) - 1 →
      (2 + divN ((2 * k + 1) - 2) 2) *
        2 ^ ((2 * k + 1) - 2 - divN ((2 * k + 1) - 2) 2) =
      2 * 2 ^ ((2 * k + 1) - 2 - f v) +
        f v * 2 ^ ((2 * k + 1) - 2 - divN ((2 * k + 1) - 2) 2) := by
    intro v hv
    have hp := hpoint v hv
    change (2 + divN (2 * k - 1) 2) * 2 ^ (2 * k - 1 - divN (2 * k - 1) 2) =
      2 * 2 ^ (2 * k - 1 - f v) + f v * 2 ^ (2 * k - 1 - divN (2 * k - 1) 2)
    rw [hd1, hexpN]
    exact hp
  have hcs := chordSumEq (2 * k + 1) f hpoint2
  have hrepr := doublePredOddRepr k hk
  change (2 * k) * (2 + divN (2 * k - 1) 2) *
      2 ^ (2 * k - 1 - divN (2 * k - 1) 2) =
    2 * rest + H * 2 ^ (2 * k - 1 - divN (2 * k - 1) 2) at hcs
  rw [hrepr, divTwoDoubleSucc (k - 1), doubleSuccSubSelf (k - 1),
      natSubAddCancel hk, twoAddPred k hk] at hcs
  rw [hH, starOddKey k hk] at hcs
  have h2 : 2 * (3 * k * 2 ^ (k - 1)) = 2 * rest :=
    natAddRightCancel hcs
  have hrestX : 3 * k * 2 ^ (k - 1) = rest :=
    natMulLeftCancel (Nat.succ_pos 1) h2
  have hr2 : 2 ≤ 2 * k + 1 := by
    have hkk : 2 ≤ 2 * k := twoLeDouble k hk
    exact Nat.le_trans hkk (Nat.le_add_right (2 * k) 1)
  have hvol := starVolDecomp (2 * k + 1) hr2 f
  have hmin : scaledVmin (2 * k + 1) = 3 * k * 2 ^ (k - 1) + 1 := by
    unfold scaledVmin
    rw [divTwoDoubleSucc k, modTwoDoubleSucc k]
    have hge0 : 2 ≤ 2 * k := twoLeDouble k hk
    have hge : 2 ≤ 2 * k + 1 := Nat.le_trans hge0 (Nat.le_add_right (2 * k) 1)
    have hnot : ¬ 2 * k + 1 < 2 := Nat.not_lt_of_le hge
    rw [ite_eq_right hnot, ite_eq_right nofun]
  rw [hvol, hmin]
  change rest + 1 = 3 * k * 2 ^ (k - 1) + 1
  rw [← hrestX]

theorem star_lower (r : Nat) (hr : 2 ≤ r) (f : Nat → Nat)
    (hs : Handshake r f) (hc : Capped r f) :
    scaledVmin r ≤ scaledVol r (starDeg r f) := by
  have hpar := parityForm r
  generalize hkdef : divN r 2 = k
  cases hpar with
  | inl heven =>
    rw [hkdef] at heven
    have hk : 1 ≤ k := by
      cases Nat.eq_zero_or_pos k with
      | inl hz =>
        rw [hz] at heven
        rw [heven] at hr
        exact False.elim (Nat.not_succ_le_zero 1 hr)
      | inr hp => exact hp
    rw [heven] at hs hc ⊢
    exact starLowerEven k hk f hs hc
  | inr hodd =>
    rw [hkdef] at hodd
    have hk : 1 ≤ k := by
      cases Nat.eq_zero_or_pos k with
      | inl hz =>
        rw [hz] at hodd
        rw [hodd] at hr
        have h10 : 1 ≤ 0 := Nat.le_of_succ_le_succ hr
        exact False.elim (Nat.not_succ_le_zero 0 h10)
      | inr hp => exact hp
    rw [hodd] at hs hc ⊢
    exact starLowerOdd k hk f hs hc

theorem circInEvenRVal (k j : Nat) (hk : 1 ≤ k) (hj : j < 2 * k - 1) :
    circIn (2 * k) j = k - 1 := by
  have hs : 1 ≤ 2 * k - 1 := by
    have h2 : 2 ≤ 2 * k := twoLeDouble k hk
    exact natSubPosOfLt h2
  have hb := circBalancedSucc (2 * k - 1) hs j hj
  have hsub2 : (2 * k - 1 + 1) - 2 = 2 * k - 2 := rfl
  have hsub1 : (2 * k - 1 + 1) - 1 = 2 * k - 1 := rfl
  rw [hsub2, hsub1] at hb
  have hd2 : divN (2 * k - 2) 2 = k - 1 := by
    rw [doublePredSubTwo k hk]
    exact divTwoDouble (k - 1)
  have hd1 : divN (2 * k - 1) 2 = k - 1 := by
    rw [doublePredOddRepr k hk]
    exact divTwoDoubleSucc (k - 1)
  cases hb with
  | inl h => exact h.trans hd2
  | inr h => exact h.trans hd1

theorem circRestEvenR (k : Nat) (hk : 1 ≤ k) :
    sumN (2 * k - 1) (fun v => 2 ^ (2 * k - 2 - circIn (2 * k) v)) =
      (2 * k - 1) * 2 ^ (k - 1) := by
  have hconv : sumN (2 * k - 1) (fun v => 2 ^ (2 * k - 2 - circIn (2 * k) v)) =
      sumN (2 * k - 1) (fun _ => 2 ^ (k - 1)) := by
    apply sumNCongrBounded
    intro v hv
    rw [circInEvenRVal k v hk hv, doublePredSubTwo k hk, twoMulSubSelf (k - 1)]
  rw [hconv, sumNConst (2 * k - 1) (2 ^ (k - 1))]

theorem circInOddRVal (k j : Nat) (hj : j < 2 * k) :
    circIn (2 * k + 1) j = (if j < k then k - 1 else k) := by
  cases k with
  | zero =>
    exact False.elim (Nat.not_lt_zero j hj)
  | succ a =>
    have hk : 1 ≤ a + 1 := Nat.succ_pos a
    have hsucc : 2 ≤ 2 * (a + 1) + 1 :=
      Nat.le_trans (twoLeDouble (a + 1) hk) (Nat.le_add_right (2 * (a + 1)) 1)
    have hmod : modN (2 * (a + 1)) 2 = 0 := modTwoDouble (a + 1)
    have hdiv : divN (2 * (a + 1)) 2 = a + 1 := divTwoDouble (a + 1)
    have hred : (2 * (a + 1) + 1) - 1 = 2 * (a + 1) := rfl
    have hd := circ_degrees (2 * (a + 1) + 1) j hsucc hj
    rw [hred, hmod, ite_eq_left rfl, hdiv] at hd
    exact hd

theorem circRestOddR (k : Nat) (hk : 1 ≤ k) :
    sumN (2 * k) (fun v => 2 ^ (2 * k - 1 - circIn (2 * k + 1) v)) =
      3 * k * 2 ^ (k - 1) := by
  have hfirst : sumN k (fun v => 2 ^ (2 * k - 1 - circIn (2 * k + 1) v)) =
      k * 2 ^ k := by
    calc sumN k (fun v => 2 ^ (2 * k - 1 - circIn (2 * k + 1) v))
        = sumN k (fun _ => 2 ^ k) := by
          apply sumNCongrBounded
          intro i hi
          have hin : i < 2 * k := by
            have hle : k ≤ 2 * k := by
              calc k = 1 * k := (Nat.one_mul k).symm
                _ ≤ 2 * k := Nat.mul_le_mul_right k (Nat.succ_pos 1)
            exact Nat.lt_of_lt_of_le hi hle
          rw [circInOddRVal k i hin, ite_eq_left hi]
          have hexp : (2 * k - 1) - (k - 1) = k := oddPredSubPred k hk
          rw [hexp]
      _ = k * 2 ^ k := sumNConst k (2 ^ k)
  have hsecond : sumN k (fun i => 2 ^ (2 * k - 1 - circIn (2 * k + 1) (k + i))) =
      k * 2 ^ (k - 1) := by
    calc sumN k (fun i => 2 ^ (2 * k - 1 - circIn (2 * k + 1) (k + i)))
        = sumN k (fun _ => 2 ^ (k - 1)) := by
          apply sumNCongrBounded
          intro i hi
          have hin : k + i < 2 * k := by
            have hlt : k + i < k + k := Nat.add_lt_add_left hi k
            rwa [← Nat.two_mul k] at hlt
          have hge : ¬ k + i < k := Nat.not_lt_of_le (Nat.le_add_right k i)
          rw [circInOddRVal k (k + i) hin, ite_eq_right hge]
          have hexp : (2 * k - 1) - k = k - 1 := by
            calc (2 * k - 1) - k = ((k - 1) + k) - k := by rw [← predAddSelf k hk]
              _ = k - 1 := natAddSubCancel (k - 1) k
          rw [hexp]
      _ = k * 2 ^ (k - 1) := sumNConst k (2 ^ (k - 1))
  have hsplit : sumN (2 * k) (fun v => 2 ^ (2 * k - 1 - circIn (2 * k + 1) v)) =
      k * 2 ^ k + k * 2 ^ (k - 1) := by
    calc sumN (2 * k) (fun v => 2 ^ (2 * k - 1 - circIn (2 * k + 1) v))
        = sumN (k + k) (fun v => 2 ^ (2 * k - 1 - circIn (2 * k + 1) v)) := by
          rw [Nat.two_mul k]
      _ = sumN k (fun v => 2 ^ (2 * k - 1 - circIn (2 * k + 1) v)) +
          sumN k (fun i => 2 ^ (2 * k - 1 - circIn (2 * k + 1) (k + i))) :=
        sumNSplit k k _
      _ = k * 2 ^ k + k * 2 ^ (k - 1) := by rw [hfirst, hsecond]
  rw [hsplit]
  let Q := 2 ^ (k - 1)
  have hpow : 2 ^ k = 2 * Q := powTwoPredFactor k hk
  calc k * 2 ^ k + k * 2 ^ (k - 1) = k * (2 * Q) + k * Q := by rw [hpow]
    _ = 2 * (k * Q) + k * Q := by rw [mulTwoRightFactor k Q]
    _ = (2 + 1) * (k * Q) := by
      rw [natAddMul 2 1 (k * Q), Nat.one_mul]
    _ = 3 * (k * Q) := rfl
    _ = 3 * k * 2 ^ (k - 1) := by rw [natMulAssoc 3 k Q]

theorem circ_admissible (r : Nat) (hr : 2 ≤ r) :
    Handshake r (circIn r) ∧ Capped r (circIn r) ∧ Balanced r (circIn r) := by
  cases r with
  | zero => exact False.elim (Nat.not_succ_le_zero 1 hr)
  | succ s =>
    have hs : 1 ≤ s := Nat.le_of_succ_le_succ hr
    exact ⟨circHandshakeSucc s hs, circCappedSucc s hs, circBalancedSucc s hs⟩

theorem min_even (k : Nat) (hk : 1 ≤ k) :
    scaledVmin (2 * k) = (2 * k - 1) * 2 ^ (k - 1) + 1 := by
  unfold scaledVmin
  rw [divTwoDouble k, modTwoDouble k]
  have hge : 2 ≤ 2 * k := twoLeDouble k hk
  have hnot : ¬ 2 * k < 2 := Nat.not_lt_of_le hge
  rw [ite_eq_right hnot, ite_eq_left rfl]

theorem min_odd (k : Nat) (hk : 1 ≤ k) :
    scaledVmin (2 * k + 1) = 3 * k * 2 ^ (k - 1) + 1 := by
  unfold scaledVmin
  rw [divTwoDoubleSucc k, modTwoDoubleSucc k]
  have hge0 : 2 ≤ 2 * k := twoLeDouble k hk
  have hge : 2 ≤ 2 * k + 1 := Nat.le_trans hge0 (Nat.le_add_right (2 * k) 1)
  have hnot : ¬ 2 * k + 1 < 2 := Nat.not_lt_of_le hge
  rw [ite_eq_right hnot, ite_eq_right nofun]

theorem star_eq (r : Nat) (hr : 2 ≤ r) (f : Nat → Nat)
    (hs : Handshake r f) (hc : Capped r f) :
    (scaledVol r (starDeg r f) = scaledVmin r) ↔ Balanced r f := by
  constructor
  · intro hvol
    have hpar := parityForm r
    generalize hkdef : divN r 2 = k
    cases hpar with
    | inl heven =>
      rw [hkdef] at heven
      have hk : 1 ≤ k := by
        cases Nat.eq_zero_or_pos k with
        | inl hz =>
          rw [hz] at heven
          rw [heven] at hr
          exact False.elim (Nat.not_succ_le_zero 1 hr)
        | inr hp => exact hp
      rw [heven] at hs hc hvol ⊢
      exact starEqEvenForward k hk f hs hc hvol
    | inr hodd =>
      rw [hkdef] at hodd
      have hk : 1 ≤ k := by
        cases Nat.eq_zero_or_pos k with
        | inl hz =>
          rw [hz] at hodd
          rw [hodd] at hr
          have h10 : 1 ≤ 0 := Nat.le_of_succ_le_succ hr
          exact False.elim (Nat.not_succ_le_zero 0 h10)
        | inr hp => exact hp
      rw [hodd] at hs hc hvol ⊢
      exact starEqOddForward k hk f hs hc hvol
  · intro hb
    have hpar := parityForm r
    generalize hkdef : divN r 2 = k
    cases hpar with
    | inl heven =>
      rw [hkdef] at heven
      have hk : 1 ≤ k := by
        cases Nat.eq_zero_or_pos k with
        | inl hz =>
          rw [hz] at heven
          rw [heven] at hr
          exact False.elim (Nat.not_succ_le_zero 1 hr)
        | inr hp => exact hp
      rw [heven] at hs hc hb ⊢
      exact starEqEvenReverse k hk f hb
    | inr hodd =>
      rw [hkdef] at hodd
      have hk : 1 ≤ k := by
        cases Nat.eq_zero_or_pos k with
        | inl hz =>
          rw [hz] at hodd
          rw [hodd] at hr
          have h10 : 1 ≤ 0 := Nat.le_of_succ_le_succ hr
          exact False.elim (Nat.not_succ_le_zero 0 h10)
        | inr hp => exact hp
      rw [hodd] at hs hc hb ⊢
      exact starEqOddReverse k hk f hs hc hb

theorem circ_attains (r : Nat) (hr : 2 ≤ r) :
    scaledVol r (starDeg r (circIn r)) = scaledVmin r := by
  have hpar := parityForm r
  generalize hkdef : divN r 2 = k
  cases hpar with
  | inl heven =>
    rw [hkdef] at heven
    have hk : 1 ≤ k := by
      cases Nat.eq_zero_or_pos k with
      | inl hz =>
        rw [hz] at heven
        rw [heven] at hr
        exact False.elim (Nat.not_succ_le_zero 1 hr)
      | inr hp => exact hp
    rw [heven]
    have hr2 : 2 ≤ 2 * k := twoLeDouble k hk
    rw [starVolDecomp (2 * k) hr2 (circIn (2 * k)), min_even k hk,
        circRestEvenR k hk]
  | inr hodd =>
    rw [hkdef] at hodd
    have hk : 1 ≤ k := by
      cases Nat.eq_zero_or_pos k with
      | inl hz =>
        rw [hz] at hodd
        rw [hodd] at hr
        have h10 : 1 ≤ 0 := Nat.le_of_succ_le_succ hr
        exact False.elim (Nat.not_succ_le_zero 0 h10)
      | inr hp => exact hp
    rw [hodd]
    have hr2 : 2 ≤ 2 * k + 1 := by
      have hkk : 2 ≤ 2 * k := twoLeDouble k hk
      exact Nat.le_trans hkk (Nat.le_add_right (2 * k) 1)
    have hred1 : (2 * k + 1) - 1 = 2 * k := rfl
    have hred2 : (2 * k + 1) - 2 = 2 * k - 1 := rfl
    rw [starVolDecomp (2 * k + 1) hr2 (circIn (2 * k + 1)), min_odd k hk,
        hred1, hred2, circRestOddR k hk]


end D
end OpenMathLifts
