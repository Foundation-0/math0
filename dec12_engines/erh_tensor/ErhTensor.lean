import Init

def Nat.factorial : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * Nat.factorial n

namespace ErhTensor

/- Arithmetic via differences of naturals. Equal offsets disappear from
   both coordinates, so no quotient representation is needed. -/

private theorem nMulAssoc (a b c : Nat) : a*b*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, ih, Nat.mul_succ b, Nat.mul_add]

private theorem nAddMul (a b c : Nat) : (a+b)*c = a*c+b*c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c, Nat.mul_comm c]

private theorem nSwap (a b c d : Nat) : a+b+(c+d) = a+c+(b+d) := by
  rw [Nat.add_assoc, Nat.add_left_comm b, Nat.add_assoc]

private abbrev D := Int.subNatNat

private theorem dPos (a : Nat) : D a 0 = Int.ofNat a := by
  unfold D Int.subNatNat
  rw [Nat.zero_sub]
  rfl

private theorem dNeg (a : Nat) : D 0 a = -Int.ofNat a := by
  cases a <;> rfl

private theorem dShift (a b k : Nat) : D (a+k) (b+k) = D a b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change D (a+k).succ (b+k).succ = _
    unfold D Int.subNatNat at *
    rw [Nat.succ_sub_succ, Nat.succ_sub_succ]
    exact ih

private theorem dCases (a b : Nat) (P : Nat → Nat → Prop)
    (hp : ∀ i, P i 0) (hn : ∀ i, P 0 i)
    (step : ∀ i j k, P i j → P (i+k) (j+k)) : P a b := by
  cases Nat.le_total a b with
  | inl h =>
    obtain ⟨k, rfl⟩ := Nat.le.dest h
    have t := step 0 k a (hn k)
    rw [Nat.zero_add, Nat.add_comm k] at t
    exact t
  | inr h =>
    obtain ⟨k, rfl⟩ := Nat.le.dest h
    have t := step k 0 b (hp k)
    rw [Nat.zero_add, Nat.add_comm k] at t
    exact t

private theorem reprD (x : Int) : ∃ a b, x = D a b := by
  cases x with
  | ofNat a => exact ⟨a, 0, (dPos a).symm⟩
  | negSucc b => exact ⟨0, b+1, rfl⟩

private theorem dAdd (a b c d : Nat) : D a b + D c d = D (a+c) (b+d) := by
  induction a, b using dCases with
  | step i j k ih =>
    rw [dShift, Nat.add_right_comm i, Nat.add_right_comm j, dShift, ih]
  | hp i =>
    induction c, d using dCases with
    | step u v k ih => rw [dShift, ← Nat.add_assoc, ← Nat.add_assoc, dShift, ih]
    | hp u => rw [dPos, dPos, dPos]; rfl
    | hn v =>
      rw [dPos, dNeg, Nat.zero_add]
      cases v with
      | zero => exact (dPos i).symm
      | succ => rfl
  | hn j =>
    induction c, d using dCases with
    | step u v k ih => rw [dShift, ← Nat.add_assoc, ← Nat.add_assoc, dShift, ih]
    | hp u =>
      rw [dNeg, dPos, Nat.zero_add]
      cases j with
      | zero => rw [dPos]; exact congrArg Int.ofNat (Nat.zero_add u)
      | succ => rfl
    | hn v =>
      rw [dNeg, dNeg, dNeg]
      cases j <;> cases v <;> try rfl
      · rw [Nat.zero_add]; rfl
      · rw [Nat.succ_add]; rfl

private theorem dScale (a b n : Nat) : D a b * Int.ofNat n = D (a*n) (b*n) := by
  induction a, b using dCases with
  | step i j k ih => rw [dShift, nAddMul, nAddMul, dShift, ih]
  | hp i => rw [dPos, Nat.zero_mul, dPos]; rfl
  | hn j =>
    rw [dNeg, Nat.zero_mul, dNeg]
    cases j with
    | zero => rw [Nat.zero_mul]; exact congrArg Int.ofNat (Nat.zero_mul n)
    | succ => rfl

private theorem addC (a b : Int) : a+b = b+a := by
  obtain ⟨i,j,rfl⟩ := reprD a
  obtain ⟨k,l,rfl⟩ := reprD b
  rw [dAdd, dAdd, Nat.add_comm i, Nat.add_comm j]

private theorem addA (a b c : Int) : a+b+c = a+(b+c) := by
  obtain ⟨i,j,rfl⟩ := reprD a
  obtain ⟨k,l,rfl⟩ := reprD b
  obtain ⟨m,n,rfl⟩ := reprD c
  rw [dAdd, dAdd, dAdd, dAdd, Nat.add_assoc, Nat.add_assoc]

private theorem addL (a b c : Int) : a+(b+c) = b+(a+c) := by
  rw [← addA, addC a, addA]

private theorem addSwap (a b c d : Int) : a+b+(c+d) = a+c+(b+d) := by
  rw [addA, addL b, addA]

private theorem zeroAdd (x : Int) : 0+x = x := by rw [addC, Int.add_zero]

private theorem addNeg (x : Int) : x + -x = 0 := by
  have aux (n : Nat) : D n n = 0 := by
    have h := dShift 0 0 n
    rw [Nat.zero_add] at h
    exact h
  cases x with
  | ofNat n =>
    have h := dAdd n 0 0 n
    rw [dPos, dNeg, Nat.zero_add] at h
    exact h.trans (aux n)
  | negSucc n => exact aux (n+1)

private theorem negAdd (x : Int) : -x + x = 0 := by rw [addC, addNeg]

private theorem addCancel {a b c : Int} (h : a+b = a+c) : b = c := by
  have t := congrArg (-a + ·) h
  change -a+(a+b) = -a+(a+c) at t
  rw [← addA, ← addA, negAdd, zeroAdd, zeroAdd] at t
  exact t

private theorem negSum (a b : Int) : -(a+b) = -a + -b := by
  apply addCancel (a := a+b)
  rw [addNeg, addSwap, addNeg, addNeg, Int.add_zero]

private theorem mulC (a b : Int) : a*b = b*a := by
  cases a <;> cases b <;> unfold HMul.hMul instHMul Mul.mul Int.instMul Int.mul <;>
    dsimp only <;> rw [Nat.mul_comm]

private theorem mulNeg (a b : Int) : a * -b = -(a*b) := by
  cases a <;> cases b with
  | ofNat n =>
    cases n <;> first | rfl | exact (Int.neg_neg _).symm
  | negSucc => first | rfl | exact (Int.neg_neg _).symm

private theorem negMul (a b : Int) : -a * b = -(a*b) := by
  rw [mulC, mulNeg, mulC]

private theorem zeroMul (a : Int) : 0*a = 0 := by
  rw [mulC]
  cases a <;> rfl

private theorem mulZero (a : Int) : a*0 = 0 := by rw [mulC, zeroMul]

private theorem mulOne (a : Int) : a*1 = a := by
  obtain ⟨i,j,rfl⟩ := reprD a
  change D i j * Int.ofNat 1 = _
  rw [dScale, Nat.mul_one, Nat.mul_one]

private theorem oneMul (a : Int) : 1*a = a := by rw [mulC, mulOne]

private theorem addMul (a b c : Int) : (a+b)*c = a*c+b*c := by
  have scale (n : Nat) : (a+b)*Int.ofNat n = a*Int.ofNat n + b*Int.ofNat n := by
    obtain ⟨i,j,rfl⟩ := reprD a
    obtain ⟨k,l,rfl⟩ := reprD b
    rw [dAdd, dScale, nAddMul, nAddMul, dScale, dScale, dAdd]
  cases c with
  | ofNat n => exact scale n
  | negSucc n =>
    change (a+b) * -Int.ofNat (n+1) = a * -Int.ofNat (n+1) + b * -Int.ofNat (n+1)
    rw [mulNeg, scale, negSum, mulNeg, mulNeg]

private theorem mulAdd (a b c : Int) : a*(b+c) = a*b+a*c := by
  rw [mulC, addMul, mulC b, mulC c]

private theorem mulA (a b c : Int) : a*b*c = a*(b*c) := by
  have scale (m n : Nat) : a*Int.ofNat m*Int.ofNat n = a*Int.ofNat (m*n) := by
    obtain ⟨i,j,rfl⟩ := reprD a
    rw [dScale, dScale, dScale, nMulAssoc, nMulAssoc]
  have aux (n : Nat) : a*b*Int.ofNat n = a*(b*Int.ofNat n) := by
    cases b with
    | ofNat m => exact scale m n
    | negSucc m =>
      change a * -Int.ofNat (m+1) * _ = a * (-Int.ofNat (m+1) * _)
      rw [mulNeg, negMul, negMul, mulNeg, scale]
      rfl
  cases c with
  | ofNat n => exact aux n
  | negSucc n =>
    change a*b * -Int.ofNat (n+1) = a*(b * -Int.ofNat (n+1))
    rw [mulNeg, aux, mulNeg b, mulNeg]


private theorem mulL (a b c : Int) : a*(b*c) = b*(a*c) := by
  rw [← mulA, mulC a, mulA]

private theorem subZero {a b : Int} (h : a-b = 0) : a = b := by
  apply addCancel (a := -b)
  rw [negAdd, addC]
  exact h

/- Sparse polynomial certificates. A monomial is a sorted list of
   variable indices, with multiplicities. Only the soundness of each
   operation is needed, not uniqueness of the normal form. -/
private abbrev Env := List Int
private abbrev Mono := List Nat
private abbrev Poly := List (Mono × Int)

private def atom : Env → Nat → Int
  | [], _ => 0
  | x::_, 0 => x
  | _::xs, i+1 => atom xs i

private def mon (v : Env) : Mono → Int
  | [] => 1
  | i::is => atom v i * mon v is

private def evalP (v : Env) : Poly → Int
  | [] => 0
  | (m,c)::p => mon v m * c + evalP v p

private def ins (i : Nat) : Mono → Mono
  | [] => [i]
  | j::js => if i ≤ j then i::j::js else j::ins i js

private theorem monIns (v : Env) (i : Nat) (m : Mono) :
    mon v (ins i m) = atom v i * mon v m := by
  induction m with
  | nil => rfl
  | cons j js ih =>
    rw [ins]
    split
    · rfl
    · rw [mon, ih, mulL, mon]

private def combine : Mono → Mono → Mono
  | [], n => n
  | i::is, n => ins i (combine is n)

private theorem monCombine (v : Env) (m n : Mono) :
    mon v (combine m n) = mon v m * mon v n := by
  induction m with
  | nil => exact (oneMul _).symm
  | cons i is ih => rw [combine, monIns, ih, mon, mulA]

private def insertTerm (m : Mono) (c : Int) : Poly → Poly
  | [] => if c = 0 then [] else [(m,c)]
  | (n,d)::p =>
    if m = n then
      if c+d = 0 then p else (m,c+d)::p
    else (n,d)::insertTerm m c p

private theorem evalInsert (v : Env) (m : Mono) (c : Int) (p : Poly) :
    evalP v (insertTerm m c p) = mon v m * c + evalP v p := by
  induction p with
  | nil =>
    rw [insertTerm]
    split
    · next h => rw [h, mulZero, zeroAdd]
    · rfl
  | cons t p ih =>
    obtain ⟨n,d⟩ := t
    rw [insertTerm, evalP]
    split
    · next h =>
      subst n
      rw [← addA, ← mulAdd]
      split
      · next e => rw [e, mulZero, zeroAdd]
      · rfl
    · rw [evalP, ih, addL]

private def plusP : Poly → Poly → Poly
  | [], q => q
  | (m,c)::p, q => insertTerm m c (plusP p q)

private theorem evalPlus (v : Env) (p q : Poly) :
    evalP v (plusP p q) = evalP v p + evalP v q := by
  induction p with
  | nil => exact (zeroAdd _).symm
  | cons t p ih =>
    obtain ⟨m,c⟩ := t
    rw [plusP, evalInsert, ih, evalP, addA]

private def timesTerm (m : Mono) (c : Int) : Poly → Poly
  | [] => []
  | (n,d)::q => (combine m n, c*d)::timesTerm m c q

private theorem evalTimes (v : Env) (m : Mono) (c : Int) (q : Poly) :
    evalP v (timesTerm m c q) = mon v m * c * evalP v q := by
  induction q with
  | nil => exact (mulZero _).symm
  | cons t q ih =>
    obtain ⟨n,d⟩ := t
    rw [timesTerm, evalP, monCombine, ih, evalP, mulAdd, mulA, mulL (mon v n), mulA, mulA]

private def timesP : Poly → Poly → Poly
  | [], _ => []
  | (m,c)::p, q => plusP (timesTerm m c q) (timesP p q)

private theorem evalProduct (v : Env) (p q : Poly) :
    evalP v (timesP p q) = evalP v p * evalP v q := by
  induction p with
  | nil => exact (zeroMul _).symm
  | cons t p ih =>
    obtain ⟨m,c⟩ := t
    rw [timesP, evalPlus, evalTimes, ih, evalP, addMul]

private inductive Cert (v : Env) (x : Int) (p : Poly) : Prop where
  | mk : evalP v p = x → Cert v x p

private theorem certVar (i : Nat) {v : Env} : Cert v (atom v i) [([i],1)] :=
  .mk (by rw [evalP, evalP, Int.add_zero, mulOne, mon, mon, mulOne])

private theorem certConst {v : Env} (c : Int) : Cert v c [([],c)] :=
  .mk (by rw [evalP, evalP, Int.add_zero, mon, oneMul])

private theorem certAdd {v : Env} {a b : Int} {p q : Poly}
    (h : Cert v a p) (k : Cert v b q) : Cert v (a+b) (plusP p q) := by
  cases h with | mk h => cases k with | mk k => exact .mk (by rw [evalPlus,h,k])

private theorem certMul {v : Env} {a b : Int} {p q : Poly}
    (h : Cert v a p) (k : Cert v b q) : Cert v (a*b) (timesP p q) := by
  cases h with | mk h => cases k with | mk k => exact .mk (by rw [evalProduct,h,k])

private theorem certNeg {v : Env} {a : Int} {p : Poly}
    (h : Cert v a p) : Cert v (-a) (timesP [([],-1)] p) := by
  have t := certMul (certConst (-1)) h
  rw [negMul, oneMul] at t
  exact t

private theorem certSub {v : Env} {a b : Int} {p q : Poly}
    (h : Cert v a p) (k : Cert v b q) :
    Cert v (a-b) (plusP p (timesP [([],-1)] q)) := certAdd h (certNeg k)

private theorem certEq (v : Env) {a b : Int} {p q : Poly}
    (h : Cert v a p) (k : Cert v b q)
    (check : plusP p (timesP [([],-1)] q) = []) : a = b := by
  cases certSub h k with
  | mk e => rw [check] at e; exact subZero e.symm


private theorem nonnegRep {a : Int} (h : 0 ≤ a) : ∃ n, a = Int.ofNat n := by
  change (a+0).NonNeg at h
  rw [Int.add_zero] at h
  cases h with | mk n => exact ⟨n,rfl⟩

private theorem posRep {a : Int} (h : 0 < a) : ∃ n, a = Int.ofNat (n+1) := by
  change (a-1).NonNeg at h
  have e : ∃ n, a-1 = Int.ofNat n := by
    generalize a-1 = u at *
    cases h with | mk n => exact ⟨n,rfl⟩
  obtain ⟨n,hn⟩ := e
  refine ⟨n, ?_⟩
  change a = Int.ofNat n + 1
  rw [← hn]
  (apply certEq [a]; repeat' first | apply certSub | apply certAdd | apply certMul | apply certNeg | exact certConst 0 | exact certVar 0 | exact certVar 1 | exact certVar 2 | exact certVar 3 | exact certVar 4 | exact certVar 5 | exact certVar 6 | exact certVar 7 | exact certVar 8 | exact certVar 9 | exact certVar 10 | exact certVar 11 | exact certConst _ | rfl)

private theorem posNat (n : Nat) : 0 < Int.ofNat (n+1) := by
  change (D (n+1) (0+1)).NonNeg
  rw [dShift, dPos]
  exact .mk _

private theorem nnAdd {a b : Int} (h : 0 ≤ a) (k : 0 ≤ b) : 0 ≤ a+b := by
  obtain ⟨i,rfl⟩ := nonnegRep h
  obtain ⟨j,rfl⟩ := nonnegRep k
  exact Int.natCast_nonneg (i+j)

private theorem nnMul {a b : Int} (h : 0 ≤ a) (k : 0 ≤ b) : 0 ≤ a*b := by
  obtain ⟨i,rfl⟩ := nonnegRep h
  obtain ⟨j,rfl⟩ := nonnegRep k
  exact Int.natCast_nonneg (i*j)

private theorem posMul {a b : Int} (h : 0 < a) (k : 0 < b) : 0 < a*b := by
  obtain ⟨i,rfl⟩ := posRep h
  obtain ⟨j,rfl⟩ := posRep k
  exact posNat ((i+1)*j+i)

private theorem nnSub {a b : Int} : 0 ≤ b-a ↔ a ≤ b := by
  change ((b-a)+0).NonNeg ↔ (b-a).NonNeg
  rw [Int.add_zero]

private theorem posSub {a b : Int} : 0 < b-a ↔ a < b := by
  change (b-a-1).NonNeg ↔ (b-(a+1)).NonNeg
  rw [show b-a-1 = b-(a+1) by (apply certEq [a,b]; repeat' first | apply certSub | apply certAdd | apply certMul | apply certNeg | exact certConst 0 | exact certVar 0 | exact certVar 1 | exact certVar 2 | exact certVar 3 | exact certVar 4 | exact certVar 5 | exact certVar 6 | exact certVar 7 | exact certVar 8 | exact certVar 9 | exact certVar 10 | exact certVar 11 | exact certConst _ | rfl)]

private theorem reflI (a : Int) : a ≤ a := by
  apply nnSub.mp
  rw [Int.sub_eq_add_neg, addNeg]
  exact Int.natCast_nonneg 0

private theorem leTrans {a b c : Int} (h : a ≤ b) (k : b ≤ c) : a ≤ c := by
  apply nnSub.mp
  rw [show c-a = (b-a)+(c-b) by (apply certEq [a,b,c]; repeat' first | apply certSub | apply certAdd | apply certMul | apply certNeg | exact certConst 0 | exact certVar 0 | exact certVar 1 | exact certVar 2 | exact certVar 3 | exact certVar 4 | exact certVar 5 | exact certVar 6 | exact certVar 7 | exact certVar 8 | exact certVar 9 | exact certVar 10 | exact certVar 11 | exact certConst _ | rfl)]
  exact nnAdd (nnSub.mpr h) (nnSub.mpr k)

private theorem leAdd {a b c d : Int} (h : a ≤ b) (k : c ≤ d) : a+c ≤ b+d := by
  apply nnSub.mp
  rw [show b+d-(a+c) = (b-a)+(d-c) by (apply certEq [a,b,c,d]; repeat' first | apply certSub | apply certAdd | apply certMul | apply certNeg | exact certConst 0 | exact certVar 0 | exact certVar 1 | exact certVar 2 | exact certVar 3 | exact certVar 4 | exact certVar 5 | exact certVar 6 | exact certVar 7 | exact certVar 8 | exact certVar 9 | exact certVar 10 | exact certVar 11 | exact certConst _ | rfl)]
  exact nnAdd (nnSub.mpr h) (nnSub.mpr k)

private theorem leMul {a b c : Int} (h : a ≤ b) (k : 0 ≤ c) : c*a ≤ c*b := by
  apply nnSub.mp
  rw [show c*b-c*a = c*(b-a) by (apply certEq [a,b,c]; repeat' first | apply certSub | apply certAdd | apply certMul | apply certNeg | exact certConst 0 | exact certVar 0 | exact certVar 1 | exact certVar 2 | exact certVar 3 | exact certVar 4 | exact certVar 5 | exact certVar 6 | exact certVar 7 | exact certVar 8 | exact certVar 9 | exact certVar 10 | exact certVar 11 | exact certConst _ | rfl)]
  exact nnMul k (nnSub.mpr h)

private theorem leOfLt {a b : Int} (h : a < b) : a ≤ b := by
  obtain ⟨n,t⟩ := posRep (posSub.mpr h)
  apply nnSub.mp
  rw [t]
  exact Int.natCast_nonneg _

private theorem noLt {a : Int} (h : a < a) : False := by
  obtain ⟨n,t⟩ := posRep (posSub.mpr h)
  rw [Int.sub_eq_add_neg, addNeg] at t
  cases t

private theorem notBoth {a b : Int} (h : a ≤ b) (k : b < a) : False :=
  noLt (a := b) (leTrans (a := b+1) k h)

private theorem trich (a b : Int) : a < b ∨ a = b ∨ b < a := by
  cases e : b-a with
  | ofNat n =>
    cases n with
    | zero => exact .inr (.inl (subZero e).symm)
    | succ n => exact .inl (posSub.mp (e.symm ▸ posNat n : 0 < b-a))
  | negSucc n =>
    right; right; apply posSub.mp
    rw [show a-b = -(b-a) by (apply certEq [a,b]; repeat' first | apply certSub | apply certAdd | apply certMul | apply certNeg | exact certConst 0 | exact certVar 0 | exact certVar 1 | exact certVar 2 | exact certVar 3 | exact certVar 4 | exact certVar 5 | exact certVar 6 | exact certVar 7 | exact certVar 8 | exact certVar 9 | exact certVar 10 | exact certVar 11 | exact certConst _ | rfl), e]
    exact posNat n

private theorem total (a b : Int) : a ≤ b ∨ b ≤ a := by
  rcases trich a b with h|rfl|h
  · exact .inl (leOfLt h)
  · exact .inl (reflI _)
  · exact .inr (leOfLt h)

private theorem antisymm {a b : Int} (h : a ≤ b) (k : b ≤ a) : a = b := by
  rcases trich a b with t|t|t
  · exact False.elim (notBoth k t)
  · exact t
  · exact False.elim (notBoth h t)

private theorem mulCancelLe {a b c : Int} (k : 0 < c) (h : c*a ≤ c*b) : a ≤ b := by
  rcases trich a b with t|rfl|t
  · exact leOfLt t
  · exact reflI _
  · have u := posMul k (posSub.mpr t)
    rw [show c*(a-b) = c*a-c*b by (apply certEq [a,b,c]; repeat' first | apply certSub | apply certAdd | apply certMul | apply certNeg | exact certConst 0 | exact certVar 0 | exact certVar 1 | exact certVar 2 | exact certVar 3 | exact certVar 4 | exact certVar 5 | exact certVar 6 | exact certVar 7 | exact certVar 8 | exact certVar 9 | exact certVar 10 | exact certVar 11 | exact certConst _ | rfl)] at u
    exact False.elim (notBoth h (posSub.mp u))

private theorem sqNN (a : Int) : 0 ≤ a*a := by
  cases total 0 a with
  | inl h => exact nnMul h h
  | inr h =>
    have t := nnSub.mpr h
    rw [show a*a = (0-a)*(0-a) by (apply certEq [a]; repeat' first | apply certSub | apply certAdd | apply certMul | apply certNeg | exact certConst 0 | exact certVar 0 | exact certVar 1 | exact certVar 2 | exact certVar 3 | exact certVar 4 | exact certVar 5 | exact certVar 6 | exact certVar 7 | exact certVar 8 | exact certVar 9 | exact certVar 10 | exact certVar 11 | exact certConst _ | rfl)]
    exact nnMul t t

private theorem sqZero {a : Int} (h : a*a ≤ 0) : a = 0 := by
  rcases trich a 0 with t|t|t
  · rw [show a*a = (0-a)*(0-a) by (apply certEq [a]; repeat' first | apply certSub | apply certAdd | apply certMul | apply certNeg | exact certConst 0 | exact certVar 0 | exact certVar 1 | exact certVar 2 | exact certVar 3 | exact certVar 4 | exact certVar 5 | exact certVar 6 | exact certVar 7 | exact certVar 8 | exact certVar 9 | exact certVar 10 | exact certVar 11 | exact certConst _ | rfl)] at h
    exact False.elim (notBoth h (posMul (posSub.mpr t) (posSub.mpr t)))
  · exact t
  · exact False.elim (notBoth h (posMul t t))


/- 1. Supports of finite nonempty point sets. -/

private theorem maxR {a b : Int} (h : a ≤ b) : max a b = b := ite_eq_left h
private theorem maxL {a b : Int} (h : b ≤ a) : max a b = a := by
  rw [Int.max_def]
  split
  · next k => exact antisymm h k
  · rfl
private theorem minL {a b : Int} (h : a ≤ b) : min a b = a := ite_eq_left h
private theorem minR {a b : Int} (h : b ≤ a) : min a b = b := by
  rw [Int.min_def]
  split
  · next k => exact antisymm k h
  · rfl

private theorem maxC (a b : Int) : max a b = max b a := by
  cases total a b with
  | inl h => rw [maxR h, maxL h]
  | inr h => rw [maxL h, maxR h]

private theorem maxA (a b c : Int) : max (max a b) c = max a (max b c) := by
  cases total a b with
  | inl h =>
    rw [maxR h]
    cases total b c with
    | inl k => rw [maxR k, maxR (leTrans h k)]
    | inr k => rw [maxL k, maxR h]
  | inr h =>
    rw [maxL h]
    cases total b c with
    | inl k => rw [maxR k]
    | inr k => rw [maxL k, maxL (leTrans k h), maxL h]

private theorem maxShift (a b t : Int) : max (a+t) (b+t) = max a b + t := by
  cases total a b with
  | inl h => rw [maxR (leAdd h (reflI t)), maxR h]
  | inr h => rw [maxL (leAdd h (reflI t)), maxL h]

private theorem belowMax (a b : Int) : a ≤ max a b := by
  cases total a b with
  | inl h => rw [maxR h]; exact h
  | inr h => rw [maxL h]; exact reflI _

abbrev Point2 := Int × Int

structure PlacedSet where
  head : Point2
  tail : List Point2

def dot2 (x p : Point2) : Int := x.1 * p.1 + x.2 * p.2

def maxListAux (cur : Int) : List Point2 → Point2 → Int
  | [], _ => cur
  | x::xs, p => maxListAux (max cur (dot2 x p)) xs p

def supportFn (S : PlacedSet) (P : Point2) : Int :=
  maxListAux (dot2 S.head P) S.tail P

def unionSet (S1 S2 : PlacedSet) : PlacedSet :=
  ⟨S1.head, S1.tail ++ S2.head :: S2.tail⟩

private def shift (t x : Point2) : Point2 := (x.1+t.1, x.2+t.2)

def translateSet (S : PlacedSet) (t : Point2) : PlacedSet :=
  ⟨shift t S.head, S.tail.map (shift t)⟩

private def rows (S : PlacedSet) (x : Point2) : List Point2 → PlacedSet
  | [] => translateSet S x
  | y::ys => unionSet (translateSet S x) (rows S y ys)

def minkowskiSum (S1 S2 : PlacedSet) : PlacedSet := rows S1 S2.head S2.tail

private theorem maxPrefix (a b : Int) (xs : List Point2) (p : Point2) :
    maxListAux (max a b) xs p = max a (maxListAux b xs p) := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih => rw [maxListAux, maxA, ih, maxListAux]

theorem supportFn_union (S1 S2 : PlacedSet) (P : Point2) :
    supportFn (unionSet S1 S2) P = max (supportFn S1 P) (supportFn S2 P) := by
  have aux (a : Int) (xs : List Point2) :
      maxListAux a (xs ++ S2.head::S2.tail) P = max (maxListAux a xs P) (supportFn S2 P) := by
    induction xs generalizing a with
    | nil => exact maxPrefix _ _ _ _
    | cons x xs ih => exact ih (max a (dot2 x P))
  exact aux _ _

theorem supportFn_translate (S : PlacedSet) (t P : Point2) :
    supportFn (translateSet S t) P = supportFn S P + dot2 t P := by
  have dot (x : Point2) : dot2 (shift t x) P = dot2 x P + dot2 t P := by
    change (x.1+t.1)*P.1 + (x.2+t.2)*P.2 = _
    rw [addMul, addMul, addSwap]
    rfl
  have aux (a : Int) (xs : List Point2) :
      maxListAux (a+dot2 t P) (xs.map (shift t)) P = maxListAux a xs P + dot2 t P := by
    induction xs generalizing a with
    | nil => rfl
    | cons x xs ih => rw [List.map_cons, maxListAux, dot, maxShift, ih, maxListAux]
  change maxListAux (dot2 (shift t S.head) P) _ _ = _
  rw [dot]
  exact aux _ _

theorem supportFn_minkowski (S1 S2 : PlacedSet) (P : Point2) :
    supportFn (minkowskiSum S1 S2) P = supportFn S1 P + supportFn S2 P := by
  obtain ⟨x,xs⟩ := S2
  change supportFn (rows S1 x xs) P = supportFn S1 P + maxListAux (dot2 x P) xs P
  induction xs generalizing x with
  | nil => exact supportFn_translate _ _ _
  | cons y ys ih =>
    rw [rows, supportFn_union, supportFn_translate, ih, maxListAux, maxPrefix,
        addC (supportFn S1 P), addC (supportFn S1 P), maxShift, addC]

abbrev WeightedDir := Int × Point2

def meanWidth : List WeightedDir → PlacedSet → Int
  | [], _ => 0
  | (w,p)::mu, S => w * supportFn S p + meanWidth mu S

def splitOverlap : List WeightedDir → PlacedSet → PlacedSet → PlacedSet → Int
  | [], _, _, _ => 0
  | (w,p)::mu, U, A, B =>
    w * max (min (supportFn A p) (supportFn B p) - supportFn U p) 0 + splitOverlap mu U A B

def allNonnegWeights : List WeightedDir → Prop
  | [] => True
  | (w,_)::mu => 0 ≤ w ∧ allNonnegWeights mu

def sumWX : List WeightedDir → Int
  | [] => 0
  | (w,p)::mu => w*p.1 + sumWX mu

def sumWY : List WeightedDir → Int
  | [] => 0
  | (w,p)::mu => w*p.2 + sumWY mu

def balancedMeasure (mu : List WeightedDir) : Prop := sumWX mu = 0 ∧ sumWY mu = 0

def allYZero : List Point2 → Prop
  | [] => True
  | x::xs => x.2 = 0 ∧ allYZero xs

def onXAxis (S : PlacedSet) : Prop := S.head.2 = 0 ∧ allYZero S.tail

theorem lem_a_split_pointwise (u a b : Int) :
    max u a + max u b - u - max u (max a b) = max (min a b - u) 0 := by
  have aux (x : Int) : max u x-u = max (x-u) 0 := by
    cases total u x with
    | inl h => rw [maxR h, maxL (nnSub.mpr h)]
    | inr h =>
      have k := nnSub.mpr h
      rw [maxL h, maxR (show x-u ≤ 0 from nnSub.mp (by
        rw [show 0-(x-u) = u-x by (apply certEq [u,x]; repeat' first | apply certSub | apply certAdd | apply certMul | apply certNeg | exact certConst 0 | exact certVar 0 | exact certVar 1 | exact certVar 2 | exact certVar 3 | exact certVar 4 | exact certVar 5 | exact certVar 6 | exact certVar 7 | exact certVar 8 | exact certVar 9 | exact certVar 10 | exact certVar 11 | exact certConst _ | rfl)]; exact k)), Int.sub_eq_add_neg, addNeg]
  cases total a b with
  | inl h => rw [maxR h, minL h, ← aux]; (apply certEq [max u a,max u b,u]; repeat' first | apply certSub | apply certAdd | apply certMul | apply certNeg | exact certConst 0 | exact certVar 0 | exact certVar 1 | exact certVar 2 | exact certVar 3 | exact certVar 4 | exact certVar 5 | exact certVar 6 | exact certVar 7 | exact certVar 8 | exact certVar 9 | exact certVar 10 | exact certVar 11 | exact certConst _ | rfl)
  | inr h => rw [maxL h, minR h, ← aux]; (apply certEq [max u a,max u b,u]; repeat' first | apply certSub | apply certAdd | apply certMul | apply certNeg | exact certConst 0 | exact certVar 0 | exact certVar 1 | exact certVar 2 | exact certVar 3 | exact certVar 4 | exact certVar 5 | exact certVar 6 | exact certVar 7 | exact certVar 8 | exact certVar 9 | exact certVar 10 | exact certVar 11 | exact certConst _ | rfl)

theorem lem_a_split_pointwise_nonneg (u a b : Int) :
    0 ≤ max u a + max u b - u - max u (max a b) := by
  rw [lem_a_split_pointwise, maxC]
  exact belowMax _ _

private theorem splitStep (w x y u v X Y U V : Int) :
    w*x+X+(w*y+Y)-(w*u+U)-(w*v+V) = w*(x+y-u-v)+(X+Y-U-V) := by
  (apply certEq [w,x,y,u,v,X,Y,U,V]; repeat' first | apply certSub | apply certAdd | apply certMul | apply certNeg | exact certConst 0 | exact certVar 0 | exact certVar 1 | exact certVar 2 | exact certVar 3 | exact certVar 4 | exact certVar 5 | exact certVar 6 | exact certVar 7 | exact certVar 8 | exact certVar 9 | exact certVar 10 | exact certVar 11 | exact certConst _ | rfl)

theorem lem_a_split_identity (mu : List WeightedDir) (U A B : PlacedSet) :
    meanWidth mu (unionSet U A) + meanWidth mu (unionSet U B) - meanWidth mu U -
      meanWidth mu (unionSet U (unionSet A B)) = splitOverlap mu U A B := by
  induction mu with
  | nil => rfl
  | cons wp mu ih =>
    obtain ⟨w,p⟩ := wp
    rw [meanWidth, meanWidth, meanWidth, meanWidth, splitStep, ih, supportFn_union,
        supportFn_union, supportFn_union, supportFn_union, lem_a_split_pointwise, splitOverlap]

theorem lem_a_split_nonneg (mu : List WeightedDir) (U A B : PlacedSet)
    (h : allNonnegWeights mu) : 0 ≤ splitOverlap mu U A B := by
  induction mu with
  | nil => exact reflI _
  | cons wp mu ih =>
    obtain ⟨w,p⟩ := wp
    rw [splitOverlap, maxC]
    exact nnAdd (nnMul h.1 (belowMax _ _)) (ih h.2)

theorem mean_width_submodular (mu : List WeightedDir) (U A B : PlacedSet)
    (h : allNonnegWeights mu) :
    meanWidth mu (unionSet U (unionSet A B)) + meanWidth mu U ≤
      meanWidth mu (unionSet U A) + meanWidth mu (unionSet U B) := by
  apply nnSub.mp
  rw [show ∀ x y z : Int, x-(y+z) = x-z-y from fun x y z => by (apply certEq [x,y,z]; repeat' first | apply certSub | apply certAdd | apply certMul | apply certNeg | exact certConst 0 | exact certVar 0 | exact certVar 1 | exact certVar 2 | exact certVar 3 | exact certVar 4 | exact certVar 5 | exact certVar 6 | exact certVar 7 | exact certVar 8 | exact certVar 9 | exact certVar 10 | exact certVar 11 | exact certConst _ | rfl),
      lem_a_split_identity]
  exact lem_a_split_nonneg mu U A B h

theorem mean_width_mono_union (mu : List WeightedDir) (S1 S2 : PlacedSet)
    (h : allNonnegWeights mu) : meanWidth mu S1 ≤ meanWidth mu (unionSet S1 S2) := by
  induction mu with
  | nil => exact reflI _
  | cons wp mu ih =>
    obtain ⟨w,p⟩ := wp
    rw [meanWidth, meanWidth, supportFn_union]
    exact leAdd (leMul (belowMax _ _) h.1) (ih h.2)

theorem mean_width_minkowski_add (mu : List WeightedDir) (S1 S2 : PlacedSet) :
    meanWidth mu (minkowskiSum S1 S2) = meanWidth mu S1 + meanWidth mu S2 := by
  induction mu with
  | nil => rfl
  | cons wp mu ih =>
    obtain ⟨w,p⟩ := wp
    rw [meanWidth, supportFn_minkowski, mulAdd, ih, addSwap, meanWidth, meanWidth]

theorem mean_width_trans_inv (mu : List WeightedDir) (S : PlacedSet) (t : Point2)
    (h : balancedMeasure mu) : meanWidth mu (translateSet S t) = meanWidth mu S := by
  have aux (ms : List WeightedDir) : meanWidth ms (translateSet S t) =
      meanWidth ms S + (sumWX ms*t.1 + sumWY ms*t.2) := by
    induction ms with
    | nil => rw [sumWX, sumWY, zeroMul, zeroMul]; rfl
    | cons wp ms ih =>
      obtain ⟨w,p⟩ := wp
      rw [meanWidth, supportFn_translate, ih, meanWidth, sumWX, sumWY]
      unfold dot2
      (apply certEq [w,p.1,p.2,t.1,t.2,supportFn S p,meanWidth ms S,sumWX ms,sumWY ms]; repeat' first | apply certSub | apply certAdd | apply certMul | apply certNeg | exact certConst 0 | exact certVar 0 | exact certVar 1 | exact certVar 2 | exact certVar 3 | exact certVar 4 | exact certVar 5 | exact certVar 6 | exact certVar 7 | exact certVar 8 | exact certVar 9 | exact certVar 10 | exact certVar 11 | exact certConst _ | rfl)
  rw [aux, h.1, h.2, zeroMul, zeroMul, Int.add_zero, Int.add_zero]

theorem collinear_support_1d_collapse (S : PlacedSet) (px py1 py2 : Int) (h : onXAxis S) :
    supportFn S (px,py1) = supportFn S (px,py2) := by
  have dot (x : Point2) (hx : x.2 = 0) : dot2 x (px,py1) = dot2 x (px,py2) := by
    unfold dot2
    rw [hx, zeroMul, zeroMul]
  have aux (xs : List Point2) (a : Int) (hz : allYZero xs) :
      maxListAux a xs (px,py1) = maxListAux a xs (px,py2) := by
    induction xs generalizing a with
    | nil => rfl
    | cons x xs ih => rw [maxListAux, maxListAux, dot x hz.1, ih _ hz.2]
  unfold supportFn
  rw [dot S.head h.1]
  exact aux _ _ h.2


/- 2. Tropical arithmetic and convolution. -/

abbrev Trop := Option Int

def tAdd : Trop → Trop → Trop
  | some x, some y => some (x+y)
  | none, _ => none
  | some _, none => none

def tMin : Trop → Trop → Trop
  | none, b => b
  | a, none => a
  | some x, some y => some (min x y)

def tLe : Trop → Trop → Prop
  | some x, some y => x ≤ y
  | some _, none => True
  | none, some _ => False
  | none, none => True

theorem tAdd_comm (a b : Trop) : tAdd a b = tAdd b a := by
  cases a <;> cases b <;> first | rfl | exact congrArg some (addC _ _)

theorem tAdd_assoc (a b c : Trop) : tAdd (tAdd a b) c = tAdd a (tAdd b c) := by
  cases a <;> cases b <;> cases c <;> first | rfl | exact congrArg some (addA _ _ _)

theorem tLe_refl (a : Trop) : tLe a a := by cases a <;> first | trivial | exact reflI _

theorem tLe_trans {a b c : Trop} (h : tLe a b) (k : tLe b c) : tLe a c := by
  cases a <;> cases b <;> cases c <;>
    first | trivial | exact False.elim h | exact False.elim k | exact leTrans h k

theorem tLe_antisymm {a b : Trop} (h : tLe a b) (k : tLe b a) : a = b := by
  cases a <;> cases b <;>
    first | rfl | exact False.elim h | exact False.elim k | exact congrArg some (antisymm h k)

private theorem minPick (a b : Trop) :
    (tMin a b = a ∧ tLe a b) ∨ (tMin a b = b ∧ tLe b a) := by
  cases a with
  | none => cases b <;> exact .inr ⟨rfl, trivial⟩
  | some x =>
    cases b with
    | none => exact .inl ⟨rfl, trivial⟩
    | some y =>
      cases total x y with
      | inl h => exact .inl ⟨congrArg some (minL h),h⟩
      | inr h => exact .inr ⟨congrArg some (minR h),h⟩

theorem tMin_le_left (a b : Trop) : tLe (tMin a b) a := by
  rcases minPick a b with ⟨e,h⟩|⟨e,h⟩ <;> rw [e]
  · exact tLe_refl _
  · exact h

theorem tMin_le_right (a b : Trop) : tLe (tMin a b) b := by
  rcases minPick a b with ⟨e,h⟩|⟨e,h⟩ <;> rw [e]
  · exact h
  · exact tLe_refl _

theorem le_tMin {a b c : Trop} (h : tLe a b) (k : tLe a c) : tLe a (tMin b c) := by
  rcases minPick b c with ⟨e,_⟩|⟨e,_⟩ <;> rw [e] <;> assumption

theorem tAdd_mono {a b c d : Trop} (h : tLe a b) (k : tLe c d) :
    tLe (tAdd a c) (tAdd b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    first | trivial | exact False.elim h | exact False.elim k | exact leAdd h k

theorem tMin_comm (a b : Trop) : tMin a b = tMin b a :=
  tLe_antisymm (le_tMin (tMin_le_right _ _) (tMin_le_left _ _))
    (le_tMin (tMin_le_right _ _) (tMin_le_left _ _))

theorem tMin_assoc (a b c : Trop) : tMin (tMin a b) c = tMin a (tMin b c) :=
  tLe_antisymm
    (le_tMin (tLe_trans (tMin_le_left _ _) (tMin_le_left _ _))
      (le_tMin (tLe_trans (tMin_le_left _ _) (tMin_le_right _ _)) (tMin_le_right _ _)))
    (le_tMin (le_tMin (tMin_le_left _ _) (tLe_trans (tMin_le_right _ _) (tMin_le_left _ _)))
      (tLe_trans (tMin_le_right _ _) (tMin_le_right _ _)))

theorem tMin_idem (a : Trop) : tMin a a = a :=
  tLe_antisymm (tMin_le_left _ _) (le_tMin (tLe_refl _) (tLe_refl _))

theorem tAdd_tMin_distrib_left (a b c : Trop) :
    tAdd a (tMin b c) = tMin (tAdd a b) (tAdd a c) := by
  apply tLe_antisymm
  · exact le_tMin (tAdd_mono (tLe_refl _) (tMin_le_left _ _))
      (tAdd_mono (tLe_refl _) (tMin_le_right _ _))
  · rcases minPick b c with ⟨e,_⟩|⟨e,_⟩ <;> rw [e]
    · exact tMin_le_left _ _
    · exact tMin_le_right _ _

theorem tAdd_tMin_distrib_right (a b c : Trop) :
    tAdd (tMin a b) c = tMin (tAdd a c) (tAdd b c) := by
  rw [tAdd_comm, tAdd_tMin_distrib_left, tAdd_comm c, tAdd_comm c]

private structure Grid (α : Type) where
  plus : α → α → α
  unit : α
  comm : ∀ a b, plus a b = plus b a
  assoc : ∀ a b c, plus (plus a b) c = plus a (plus b c)
  left : ∀ a, plus unit a = a
  conv : (α → Trop) → (α → Trop) → α → Trop
  bound : ∀ f g y z, tLe (conv f g (plus y z)) (tAdd (f y) (g z))
  attain : ∀ f g x, ∃ y z, plus y z = x ∧ conv f g x = tAdd (f y) (g z)

section
variable {α : Type} (G : Grid α)

private theorem convComm (f g : α → Trop) (x : α) : G.conv f g x = G.conv g f x := by
  have aux (u v : α → Trop) : tLe (G.conv u v x) (G.conv v u x) := by
    obtain ⟨a,b,e,k⟩ := G.attain v u x
    rw [k, ← e, G.comm, tAdd_comm]
    exact G.bound _ _ _ _
  exact tLe_antisymm (aux f g) (aux g f)

private theorem convAssoc (f g h : α → Trop) (x : α) :
    G.conv (G.conv f g) h x = G.conv f (G.conv g h) x := by
  apply tLe_antisymm
  · obtain ⟨a,u,rfl,t⟩ := G.attain f (G.conv g h) x
    obtain ⟨b,c,rfl,k⟩ := G.attain g h u
    rw [t,k, ← G.assoc, ← tAdd_assoc]
    exact tLe_trans (G.bound _ _ _ _) (tAdd_mono (G.bound _ _ _ _) (tLe_refl _))
  · obtain ⟨u,c,rfl,t⟩ := G.attain (G.conv f g) h x
    obtain ⟨a,b,rfl,k⟩ := G.attain f g u
    rw [t,k,G.assoc,tAdd_assoc]
    exact tLe_trans (G.bound _ _ _ _) (tAdd_mono (tLe_refl _) (G.bound _ _ _ _))

private theorem convId (δ : α → Trop) (hz : δ G.unit = some 0)
    (hs : ∀ y, y = G.unit ∨ δ y = none) (f : α → Trop) (x : α) : G.conv δ f x = f x := by
  have upper := G.bound δ f G.unit x
  rw [G.left, hz, show tAdd (some 0) (f x) = f x by
    cases f x <;> first | rfl | exact congrArg some (zeroAdd _)] at upper
  apply tLe_antisymm upper
  obtain ⟨a,b,rfl,k⟩ := G.attain δ f x
  rw [k]
  rcases hs a with rfl|ha
  · rw [G.left,hz]
    cases f b with
    | none => trivial
    | some n => rw [tAdd,zeroAdd]; exact tLe_refl _
  · rw [ha]
    cases f (G.plus a b) <;> trivial

private theorem convMono {f₁ f₂ g₁ g₂ : α → Trop} (h : ∀ y, tLe (f₁ y) (f₂ y))
    (k : ∀ y, tLe (g₁ y) (g₂ y)) (x : α) : tLe (G.conv f₁ g₁ x) (G.conv f₂ g₂ x) := by
  obtain ⟨a,b,rfl,t⟩ := G.attain f₂ g₂ x
  rw [t]
  exact tLe_trans (G.bound _ _ _ _) (tAdd_mono (h _) (k _))
end

def delta0 : Nat → Trop
  | 0 => some 0
  | _+1 => none

def infConvAux (f g : Nat → Trop) (x : Nat) : Nat → Trop
  | 0 => tAdd (f 0) (g x)
  | k+1 => tMin (infConvAux f g x k) (tAdd (f (k+1)) (g (x-(k+1))))

def infConv (f g : Nat → Trop) (x : Nat) : Trop := infConvAux f g x x

private theorem nSub (a b : Nat) : a+b-a = b := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [Nat.succ_add, Nat.succ_sub_succ, ih]

private theorem nRestore {a b : Nat} (h : a ≤ b) : a+(b-a) = b := by
  obtain ⟨k,rfl⟩ := Nat.le.dest h
  rw [nSub]

private def Least (F : Nat → Trop) (k : Nat) (v : Trop) : Prop :=
  (∀ i, i ≤ k → tLe v (F i)) ∧ ∃ i, i ≤ k ∧ v = F i

private theorem leastStep {F : Nat → Trop} {k : Nat} {v : Trop} (h : Least F k v) :
    Least F (k+1) (tMin v (F (k+1))) := by
  constructor
  · intro i hi
    rcases Nat.lt_or_eq_of_le hi with l|rfl
    · exact tLe_trans (tMin_le_left _ _) (h.1 i (Nat.le_of_lt_succ l))
    · exact tMin_le_right _ _
  · rcases minPick v (F (k+1)) with ⟨t,_⟩|⟨t,_⟩
    · obtain ⟨i,l,e⟩ := h.2
      exact ⟨i,Nat.le.step l,t.trans e⟩
    · exact ⟨_,Nat.le.refl,t⟩

private theorem leastZero (F : Nat → Trop) : Least F 0 (F 0) := by
  refine ⟨?_,0,Nat.le.refl,rfl⟩
  intro i h
  cases h
  exact tLe_refl _

private theorem leastPrefix (f g : Nat → Trop) (x k : Nat) :
    Least (fun i => tAdd (f i) (g (x-i))) k (infConvAux f g x k) := by
  induction k with
  | zero => exact leastZero _
  | succ k ih => exact leastStep ih

theorem infConv_subadd (f g : Nat → Trop) (y z : Nat) :
    tLe (infConv f g (y+z)) (tAdd (f y) (g z)) := by
  have h := (leastPrefix f g (y+z) (y+z)).1 y (Nat.le_add_right _ _)
  dsimp only at h
  rw [nSub] at h
  exact h

private def prefixGrid : Grid Nat where
  plus := Nat.add
  unit := 0
  comm := Nat.add_comm
  assoc := Nat.add_assoc
  left := Nat.zero_add
  conv := infConv
  bound := infConv_subadd
  attain f g x := by
    obtain ⟨i,h,e⟩ := (leastPrefix f g x x).2
    exact ⟨i,x-i,nRestore h,e⟩

theorem infConv_comm (f g : Nat → Trop) (x : Nat) : infConv f g x = infConv g f x :=
  convComm prefixGrid f g x

theorem infConv_assoc (f g h : Nat → Trop) (x : Nat) :
    infConv (infConv f g) h x = infConv f (infConv g h) x :=
  convAssoc prefixGrid f g h x

theorem infConv_id_left (f : Nat → Trop) (x : Nat) : infConv delta0 f x = f x :=
  convId prefixGrid delta0 rfl (by intro i; cases i <;> first | exact .inl rfl | exact .inr rfl) f x

theorem infConv_id_right (f : Nat → Trop) (x : Nat) : infConv f delta0 x = f x := by
  rw [infConv_comm, infConv_id_left]

theorem infConv_mono {f1 f2 g1 g2 : Nat → Trop}
    (hf : ∀ y, tLe (f1 y) (f2 y)) (hg : ∀ y, tLe (g1 y) (g2 y)) (x : Nat) :
    tLe (infConv f1 g1 x) (infConv f2 g2 x) := convMono prefixGrid hf hg x

theorem infConv_tMin_distrib_left (f1 f2 g : Nat → Trop) (x : Nat) :
    infConv (fun y => tMin (f1 y) (f2 y)) g x = tMin (infConv f1 g x) (infConv f2 g x) := by
  apply tLe_antisymm
  · exact le_tMin (infConv_mono (fun _ => tMin_le_left _ _) (fun _ => tLe_refl _) x)
      (infConv_mono (fun _ => tMin_le_right _ _) (fun _ => tLe_refl _) x)
  · obtain ⟨a,b,rfl,e⟩ := prefixGrid.attain (fun y => tMin (f1 y) (f2 y)) g x
    change tLe _ (prefixGrid.conv _ _ _)
    rw [e, tAdd_tMin_distrib_right]
    exact le_tMin (tLe_trans (tMin_le_left _ _) (infConv_subadd _ _ _ _))
      (tLe_trans (tMin_le_right _ _) (infConv_subadd _ _ _ _))


/- Remainders by repeated subtraction. The fuel is irrelevant whenever
   it exceeds the dividend. -/
private theorem modRep (x n : Nat) (hn : 0 < n) : ∃ k, x = x%n + n*k := by
  have go (fuel a : Nat) (ha : a < fuel) :
      ∃ k, a = Nat.modCore.go n hn fuel a ha + n*k := by
    induction fuel generalizing a with
    | zero => cases ha
    | succ fuel ih =>
      rw [Nat.modCore.go.eq_1]
      by_cases h : n ≤ a
      · rw [dite_eq_left h]
        obtain ⟨k,e⟩ := ih (a-n)
          (Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le hn h) hn) (Nat.le_of_lt_succ ha))
        refine ⟨k+1,?_⟩
        rw [Nat.mul_succ, ← Nat.add_assoc, ← e, Nat.add_comm, nRestore h]
      · rw [dite_eq_right h]; exact ⟨0,rfl⟩
  cases x with
  | zero => exact ⟨0,rfl⟩
  | succ x =>
    change ∃ k, x.succ = Nat.mod x.succ n + n*k
    rw [Nat.mod.eq_2]
    by_cases h : n ≤ x.succ
    · rw [ite_eq_left h, Nat.modCore.eq_1, dite_eq_left hn]
      exact go _ _ _
    · rw [ite_eq_right h]; exact ⟨0,rfl⟩

private theorem modKnown {r n : Nat} (h : r < n) (k : Nat) : (r+n*k)%n = r := by
  have unique {u v i j : Nat} (hu : u < n) (e : u+n*i = v+n*j) : j ≤ i := by
    apply Nat.le_of_not_lt
    intro l
    have a := Nat.add_lt_add_right hu (n*i)
    rw [Nat.add_comm n, ← Nat.mul_succ, e] at a
    exact Nat.not_le_of_gt a (Nat.le_trans (Nat.mul_le_mul_left n l) (Nat.le_add_left _ _))
  have hn := Nat.lt_of_le_of_lt (Nat.zero_le _) h
  obtain ⟨j,e⟩ := modRep (r+n*k) n hn
  have t := Nat.le_antisymm (unique h e) (unique (Nat.mod_lt _ hn) e.symm)
  subst j
  have cancel (a b c : Nat) (w : a+c = b+c) : a = b := by
    induction c with
    | zero => exact w
    | succ c ih => exact ih (Nat.succ.inj w)
  exact (cancel _ _ _ e).symm

private theorem modSmall {x n : Nat} (h : x < n) : x%n = x := modKnown h 0

private theorem modShift (x n : Nat) (hn : 0 < n) : (x+n)%n = x%n := by
  obtain ⟨k,h⟩ := modRep x n hn
  exact (congrArg (fun u => (u+n)%n) h).trans (by
    rw [Nat.add_assoc, ← Nat.mul_succ]
    exact modKnown (Nat.mod_lt _ hn) _)

private theorem modReduce (x y n : Nat) (hn : 0 < n) : (x%n+y)%n = (x+y)%n := by
  obtain ⟨k,h⟩ := modRep x n hn
  have shift (j : Nat) : (x%n+y+n*j)%n = (x%n+y)%n := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Nat.mul_succ, ← Nat.add_assoc, modShift _ _ hn, ih]
  exact (shift k).symm.trans (by
    rw [Nat.add_right_comm, ← h])

def subMod (m x y : Nat) : Nat := (x+(m+1)-y%(m+1))%(m+1)

private abbrev Circle (m : Nat) := Fin (m+1)

private def wrap {m : Nat} (x : Nat) : Circle m :=
  ⟨x%(m+1), Nat.mod_lt _ (Nat.zero_lt_succ m)⟩

private def circleAdd {m : Nat} (x y : Circle m) : Circle m := wrap (x.val+y.val)

private def circleSub {m : Nat} (x y : Circle m) : Circle m :=
  ⟨subMod m x.val y.val, Nat.mod_lt _ (Nat.zero_lt_succ m)⟩

private theorem circleComm {m : Nat} (a b : Circle m) : circleAdd a b = circleAdd b a := by
  unfold circleAdd
  rw [Nat.add_comm]

private theorem circleAssoc {m : Nat} (a b c : Circle m) :
    circleAdd (circleAdd a b) c = circleAdd a (circleAdd b c) := by
  apply Fin.ext
  change ((a.val+b.val)%(m+1)+c.val)%(m+1) = (a.val+(b.val+c.val)%(m+1))%(m+1)
  rw [modReduce _ _ _ (Nat.zero_lt_succ m), Nat.add_comm a.val (_ % _),
      modReduce _ _ _ (Nat.zero_lt_succ m), Nat.add_comm _ a.val, Nat.add_assoc]

private theorem circleRestore {m : Nat} (a b : Circle m) : circleAdd a (circleSub b a) = b := by
  apply Fin.ext
  change (a.val+subMod m b.val a.val)%(m+1) = b.val
  unfold subMod
  rw [modSmall a.isLt, Nat.add_comm, modReduce _ _ _ (Nat.zero_lt_succ m), Nat.add_comm,
      nRestore (Nat.le_trans (Nat.le_of_lt a.isLt) (Nat.le_add_left _ _)),
      modShift _ _ (Nat.zero_lt_succ m), modSmall b.isLt]

private def origin {m : Nat} : Circle m := ⟨0, Nat.zero_lt_succ _⟩

private theorem circleZero {m : Nat} (a : Circle m) : circleAdd origin a = a := by
  apply Fin.ext
  change (0+a.val)%(m+1) = a.val
  rw [Nat.zero_add, modSmall a.isLt]

private theorem circleCancel {m : Nat} (a b : Circle m) : circleSub (circleAdd a b) a = b := by
  have aux (x : Circle m) : circleAdd (circleSub origin a) (circleAdd a x) = x := by
    rw [← circleAssoc, circleComm (circleSub _ _), circleRestore, circleZero]
  exact (aux _).symm.trans (by rw [circleRestore, aux])

private def rangeMin (F : Nat → Trop) : Nat → Trop
  | 0 => F 0
  | k+1 => tMin (rangeMin F k) (F (k+1))

private theorem rangeLeast (F : Nat → Trop) (k : Nat) : Least F k (rangeMin F k) := by
  induction k with
  | zero => exact leastZero _
  | succ k ih => exact leastStep ih

def deltaCyc (m : Nat) (x : Fin (m+1)) : Trop := delta0 x.val

private def cycCost {m : Nat} (f g : Circle m → Trop) (x : Circle m) (i : Nat) : Trop :=
  tAdd (f (wrap i)) (g (circleSub x (wrap i)))

def infConvCyc (m : Nat) (f g : Fin (m+1) → Trop) (x : Fin (m+1)) : Trop :=
  rangeMin (cycCost f g x) m

theorem infConvCyc_subadd (m : Nat) (f g : Fin (m+1) → Trop) (y z : Fin (m+1)) :
    tLe (infConvCyc m f g ⟨(y.val+z.val)%(m+1), Nat.mod_lt _ (Nat.zero_lt_succ m)⟩)
      (tAdd (f y) (g z)) := by
  have h := (rangeLeast (cycCost f g (circleAdd y z)) m).1 y.val (Nat.le_of_lt_succ y.isLt)
  have e : wrap y.val = y := Fin.ext (modSmall y.isLt)
  unfold cycCost at h
  rw [e, circleCancel] at h
  exact h

private def circleGrid (m : Nat) : Grid (Circle m) where
  plus := circleAdd
  unit := origin
  comm := circleComm
  assoc := circleAssoc
  left := circleZero
  conv := infConvCyc m
  bound := infConvCyc_subadd m
  attain f g x := by
    obtain ⟨i,_,e⟩ := (rangeLeast (cycCost f g x) m).2
    exact ⟨wrap i, circleSub x (wrap i), circleRestore _ _, e⟩

theorem infConvCyc_comm (m : Nat) (f g : Fin (m+1) → Trop) (x : Fin (m+1)) :
    infConvCyc m f g x = infConvCyc m g f x := convComm (circleGrid m) f g x

theorem infConvCyc_assoc (m : Nat) (f g h : Fin (m+1) → Trop) (x : Fin (m+1)) :
    infConvCyc m (infConvCyc m f g) h x = infConvCyc m f (infConvCyc m g h) x :=
  convAssoc (circleGrid m) f g h x

theorem infConvCyc_id_left (m : Nat) (f : Fin (m+1) → Trop) (x : Fin (m+1)) :
    infConvCyc m (deltaCyc m) f x = f x := by
  apply convId (circleGrid m) (deltaCyc m) rfl _ f x
  intro y
  cases h : y.val with
  | zero => exact .inl (Fin.ext h)
  | succ n => right; unfold deltaCyc; rw [h]; rfl

theorem infConvCyc_mono (m : Nat) {f1 f2 g1 g2 : Fin (m+1) → Trop}
    (hf : ∀ y, tLe (f1 y) (f2 y)) (hg : ∀ y, tLe (g1 y) (g2 y)) (x : Fin (m+1)) :
    tLe (infConvCyc m f1 g1 x) (infConvCyc m f2 g2 x) := convMono (circleGrid m) hf hg x


/- Natural powers on signed inputs. -/
private theorem powZero (x : Int) : x^0 = 1 := by cases x <;> rfl

private theorem powSucc (x : Int) (r : Nat) : x^(r+1) = x^r*x := by
  cases x with
  | ofNat n => rfl
  | negSucc n =>
    change (if (r+1)%2 = 0 then Int.ofNat ((n+1)^(r+1)) else -Int.ofNat ((n+1)^(r+1))) =
      (if r%2 = 0 then Int.ofNat ((n+1)^r) else -Int.ofNat ((n+1)^r)) * -Int.ofNat (n+1)
    rw [← modReduce r 1 2 (by decide)]
    have lt := Nat.mod_lt r (show 0 < 2 by decide)
    cases e : r%2 with
    | zero => rw [ite_eq_right (by decide), ite_eq_left rfl, mulNeg]; rfl
    | succ k =>
      rw [e] at lt
      have t := Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ lt)) (Nat.zero_le k)
      subst k
      rw [ite_eq_left (by decide), ite_eq_right (by decide), mulNeg, negMul, Int.neg_neg]
      rfl

private theorem powTwo (x : Int) : x^2 = x*x := by
  rw [powSucc, powSucc, powZero, oneMul]

private theorem powThree (x : Int) : x^3 = x*x*x := by rw [powSucc, powTwo]

/- 3. Character orders. The certificates for each group split the
   degree-square deficit into products of cyclic multiplicities. -/

def sumSquares : List Int → Int
  | [] => 0
  | x::xs => x*x + sumSquares xs

def weightedSum : List (Int × Int) → Int
  | [] => 0
  | (c,v)::xs => c*v + weightedSum xs

def sumWeights : List (Int × Int) → Int
  | [] => 0
  | (c,_)::xs => c + sumWeights xs

def eisenNorm (a b : Int) : Int := a*a - a*b + b*b

theorem weighted_bound_sum (xs : List (Int × Int)) (M : Int)
    (h : ∀ cv ∈ xs, 0 ≤ cv.1 ∧ cv.2 ≤ M) :
    weightedSum xs ≤ sumWeights xs * M := by
  induction xs with
  | nil => rw [sumWeights, zeroMul]; exact reflI _
  | cons cv xs ih =>
    obtain ⟨c,v⟩ := cv
    have k := h (c,v) (.head _)
    rw [weightedSum, sumWeights, addMul]
    exact leAdd (leMul k.2 k.1) (ih fun x hx => h x (.tail _ hx))

theorem foote_murty_abstract_bound (gOrd sumSq mK : Int) (xs : List (Int × Int))
    (hg : 0 < gOrd) (hw : sumWeights xs = gOrd)
    (e : gOrd * sumSq = weightedSum xs)
    (h : ∀ cv ∈ xs, 0 ≤ cv.1 ∧ cv.2 ≤ mK * mK) :
    sumSq ≤ mK * mK := by
  have hbound := weighted_bound_sum xs (mK * mK) h
  rw [hw] at hbound
  exact mulCancelLe hg (e.symm ▸ hbound)

theorem sumSquares_nonneg (xs : List Int) : 0 ≤ sumSquares xs := by
  induction xs with
  | nil => exact reflI _
  | cons x xs ih => exact nnAdd (sqNN x) ih

private theorem lePlus {a b : Int} (h : 0 ≤ b) : a ≤ a+b := by
  have t := leAdd (reflI a) h
  rw [Int.add_zero] at t
  exact t

theorem sumSquares_eq_zero_mem (xs : List Int) (h : sumSquares xs = 0) :
    ∀ x ∈ xs, x = 0 := by
  induction xs with
  | nil => intro x hx; cases hx
  | cons a xs ih =>
    rw [sumSquares] at h
    have ha := sqZero (a := a) (leTrans (lePlus (sumSquares_nonneg xs)) (h.symm ▸ reflI 0))
    rw [ha,zeroMul,zeroAdd] at h
    intro x hx
    cases hx with
    | head => exact ha
    | tail _ t => exact ih h x t

private theorem twiceNN {x : Int} (h : 0 ≤ x) : 0 ≤ 2*x := nnMul (by decide) h

private theorem pairNN {a b c : Int} (h : 0 ≤ a) (k : 0 ≤ b) (l : 0 ≤ c) :
    0 ≤ a*b+a*c+b*c := nnAdd (nnAdd (nnMul h k) (nnMul h l)) (nnMul k l)

theorem eisenNorm_cyclic3_le (m0 m1 m2 : Int) (a : 0 ≤ m0) (b : 0 ≤ m1) (c : 0 ≤ m2) :
    eisenNorm (m0-m2) (m1-m2) ≤ (m0+m1+m2)*(m0+m1+m2) := by
  apply nnSub.mp
  unfold eisenNorm
  rw [show (m0+m1+m2)*(m0+m1+m2)-((m0-m2)*(m0-m2)-(m0-m2)*(m1-m2)+(m1-m2)*(m1-m2)) =
    3*(m0*m1+m0*m2+m1*m2) by (apply certEq [m0,m1,m2]; repeat' first | apply certSub | apply certAdd | apply certMul | apply certNeg | exact certConst 0 | exact certVar 0 | exact certVar 1 | exact certVar 2 | exact certVar 3 | exact certVar 4 | exact certVar 5 | exact certVar 6 | exact certVar 7 | exact certVar 8 | exact certVar 9 | exact certVar 10 | exact certVar 11 | exact certConst _ | rfl)]
  exact nnMul (by decide) (pairNN a b c)

theorem foote_murty_C3 (n0 n1 n2 : Int) (a : 0 ≤ n0) (b : 0 ≤ n1) (c : 0 ≤ n2) :
    n0^2+n1^2+n2^2 ≤ (n0+n1+n2)^2 := by
  apply nnSub.mp
  rw [show (n0+n1+n2)^2-(n0^2+n1^2+n2^2) = 2*(n0*n1+n0*n2+n1*n2) by
    simp only [powTwo]; (apply certEq [n0,n1,n2]; repeat' first | apply certSub | apply certAdd | apply certMul | apply certNeg | exact certConst 0 | exact certVar 0 | exact certVar 1 | exact certVar 2 | exact certVar 3 | exact certVar 4 | exact certVar 5 | exact certVar 6 | exact certVar 7 | exact certVar 8 | exact certVar 9 | exact certVar 10 | exact certVar 11 | exact certConst _ | rfl)]
  exact twiceNN (pairNN a b c)

theorem foote_murty_S3 (n0 n1 n2 : Int)
    (a : 0 ≤ n0+n2) (b : 0 ≤ n1+n2) (c : 0 ≤ n0+n1) (d : 0 ≤ n2) :
    n0^2+n1^2+n2^2 ≤ (n0+n1+2*n2)^2 := by
  apply nnSub.mp
  rw [show (n0+n1+2*n2)^2-(n0^2+n1^2+n2^2) =
    2*((n0+n2)*(n1+n2)) + n2*(2*(n0+n1)+n2) by
      simp only [powTwo]; (apply certEq [n0,n1,n2]; repeat' first | apply certSub | apply certAdd | apply certMul | apply certNeg | exact certConst 0 | exact certVar 0 | exact certVar 1 | exact certVar 2 | exact certVar 3 | exact certVar 4 | exact certVar 5 | exact certVar 6 | exact certVar 7 | exact certVar 8 | exact certVar 9 | exact certVar 10 | exact certVar 11 | exact certConst _ | rfl)]
  exact nnAdd (twiceNN (nnMul a b)) (nnMul d (nnAdd (twiceNN c) d))

theorem foote_murty_D4 (n0 n1 n2 n3 n4 : Int)
    (a : 0 ≤ n0+n1) (b : 0 ≤ n2+n3) (c : 0 ≤ n4)
    (d : 0 ≤ n0+n2+n4) (e : 0 ≤ n1+n3+n4) (f : 0 ≤ n0+n3+n4) (g : 0 ≤ n1+n2+n4) :
    n0^2+n1^2+n2^2+n3^2+n4^2 ≤ (n0+n1+n2+n3+2*n4)^2 := by
  apply nnSub.mp
  rw [show (n0+n1+n2+n3+2*n4)^2-(n0^2+n1^2+n2^2+n3^2+n4^2) =
    (n0+n1+(n2+n3))*n4 + (n0+n1+n4)*(n2+n3+n4) +
    (n0+n2+n4)*(n1+n3+n4) + (n0+n3+n4)*(n1+n2+n4) by
      simp only [powTwo]; (apply certEq [n0,n1,n2,n3,n4]; repeat' first | apply certSub | apply certAdd | apply certMul | apply certNeg | exact certConst 0 | exact certVar 0 | exact certVar 1 | exact certVar 2 | exact certVar 3 | exact certVar 4 | exact certVar 5 | exact certVar 6 | exact certVar 7 | exact certVar 8 | exact certVar 9 | exact certVar 10 | exact certVar 11 | exact certConst _ | rfl)]
  exact nnAdd (nnAdd (nnAdd (nnMul (nnAdd a b) c) (nnMul (nnAdd a c) (nnAdd b c)))
    (nnMul d e)) (nnMul f g)

theorem foote_murty_D4_pole_sharp :
    let n0 : Int := -1
    let n1 : Int := 1
    let n2 : Int := 1
    let n3 : Int := 1
    let n4 : Int := 0
    0 ≤ n0+n1 ∧ 0 ≤ n2+n3 ∧ 0 ≤ n4 ∧ 0 ≤ n0+n2+n4 ∧ 0 ≤ n1+n3+n4 ∧
    0 ≤ n0+n3+n4 ∧ 0 ≤ n1+n2+n4 ∧ n0 < 0 ∧
    n0^2+n1^2+n2^2+n3^2+n4^2 = 4 ∧ (n0+n1+n2+n3+2*n4)^2 = 4 := by decide

theorem foote_murty_A4 (n0 n1 n2 n3 : Int) (a : 0 ≤ n0+n1+n2+n3) (b : 0 ≤ 2*n3)
    (c : 0 ≤ n0+n3) (d : 0 ≤ n1+n3) (e : 0 ≤ n2+n3) :
    n0^2+n1^2+n2^2+n3^2 ≤ (n0+n1+n2+3*n3)^2 := by
  apply nnSub.mp
  rw [show (n0+n1+n2+3*n3)^2-(n0^2+n1^2+n2^2+n3^2) =
    (n0+n1+n2+n3)*(2*n3) + 2*((n0+n3)*(n1+n3)+(n0+n3)*(n2+n3)+(n1+n3)*(n2+n3)) by
      simp only [powTwo]; (apply certEq [n0,n1,n2,n3]; repeat' first | apply certSub | apply certAdd | apply certMul | apply certNeg | exact certConst 0 | exact certVar 0 | exact certVar 1 | exact certVar 2 | exact certVar 3 | exact certVar 4 | exact certVar 5 | exact certVar 6 | exact certVar 7 | exact certVar 8 | exact certVar 9 | exact certVar 10 | exact certVar 11 | exact certConst _ | rfl)]
  exact nnAdd (nnMul a b) (twiceNN (pairNN c d e))

theorem foote_murty_A4_pole_witness :
    let n0 : Int := -1
    let n1 : Int := 0
    let n2 : Int := 0
    let n3 : Int := 1
    0 ≤ n0+n1+n2+n3 ∧ 0 ≤ 2*n3 ∧ 0 ≤ n0+n3 ∧ 0 ≤ n1+n3 ∧ 0 ≤ n2+n3 ∧
    n0 < 0 ∧ n0+n1+n2+3*n3 = 2 ∧ n0^2+n1^2+n2^2+n3^2 = 2 ∧ (2 : Int) ≤ 4 := by decide

theorem foote_murty_S4 (n0 n1 n2 n3 n4 : Int)
    (a : 0 ≤ n0+n2+2*n3+n4) (b : 0 ≤ n1+n2+n3+2*n4)
    (c : 0 ≤ n0+n1+2*n2+n3+n4) (d : 0 ≤ 2*n3+2*n4)
    (e : 0 ≤ n0+n1+n3+n4) (f : 0 ≤ n2+n3+n4)
    (g : 0 ≤ n0+n2+n4) (h : 0 ≤ n1+n2+n3) (i : 0 ≤ n3+n4) :
    n0^2+n1^2+n2^2+n3^2+n4^2 ≤ (n0+n1+2*n2+3*n3+3*n4)^2 := by
  apply mulCancelLe (c := 2) (by decide)
  apply nnSub.mp
  rw [show 2*(n0+n1+2*n2+3*n3+3*n4)^2-2*(n0^2+n1^2+n2^2+n3^2+n4^2) =
    2*((n0+n2+2*n3+n4)*(n1+n2+n3+2*n4)) + (n0+n1+2*n2+n3+n4)*(2*n3+2*n4) +
    2*((n2+n3+n4)*(2*(n0+n1+n3+n4)+(n2+n3+n4))) +
    2*((n0+n2+n4+(n3+n4))*(n1+n2+n3+(n3+n4))) by
      simp only [powTwo]; (apply certEq [n0,n1,n2,n3,n4]; repeat' first | apply certSub | apply certAdd | apply certMul | apply certNeg | exact certConst 0 | exact certVar 0 | exact certVar 1 | exact certVar 2 | exact certVar 3 | exact certVar 4 | exact certVar 5 | exact certVar 6 | exact certVar 7 | exact certVar 8 | exact certVar 9 | exact certVar 10 | exact certVar 11 | exact certConst _ | rfl)]
  exact nnAdd (nnAdd (nnAdd (twiceNN (nnMul a b)) (nnMul c d))
    (twiceNN (nnMul f (nnAdd (twiceNN e) f)))) (twiceNN (nnMul (nnAdd g i) (nnAdd h i)))

theorem foote_murty_S4_vanishing (n0 n1 n2 n3 n4 : Int)
    (a : 0 ≤ n0+n2+2*n3+n4) (b : 0 ≤ n1+n2+n3+2*n4)
    (c : 0 ≤ n0+n1+2*n2+n3+n4) (d : 0 ≤ 2*n3+2*n4)
    (e : 0 ≤ n0+n1+n3+n4) (f : 0 ≤ n2+n3+n4)
    (g : 0 ≤ n0+n2+n4) (h : 0 ≤ n1+n2+n3) (i : 0 ≤ n3+n4)
    (hz : n0+n1+2*n2+3*n3+3*n4 = 0) :
    n0 = 0 ∧ n1 = 0 ∧ n2 = 0 ∧ n3 = 0 ∧ n4 = 0 := by
  have bound := foote_murty_S4 n0 n1 n2 n3 n4 a b c d e f g h i
  rw [hz] at bound
  have t : sumSquares [n0,n1,n2,n3,n4] ≤ 0 := by
    simp only [sumSquares, Int.add_zero, ← addA]
    simp only [powTwo] at bound
    exact bound
  have z := sumSquares_eq_zero_mem _ (antisymm t (sumSquares_nonneg _))
  exact ⟨z _ (.head _), z _ (.tail _ (.head _)), z _ (.tail _ (.tail _ (.head _))),
    z _ (.tail _ (.tail _ (.tail _ (.head _)))),
    z _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))⟩

theorem foote_murty_S4_pole_witness :
    let n0 : Int := 0
    let n1 : Int := -1
    let n2 : Int := 0
    let n3 : Int := 1
    let n4 : Int := 0
    0 ≤ n0+n2+2*n3+n4 ∧ 0 ≤ n1+n2+n3+2*n4 ∧ 0 ≤ n0+n1+2*n2+n3+n4 ∧
    0 ≤ 2*n3+2*n4 ∧ 0 ≤ n0+n1+n3+n4 ∧ 0 ≤ n2+n3+n4 ∧ 0 ≤ n0+n2+n4 ∧
    0 ≤ n1+n2+n3 ∧ 0 ≤ n3+n4 ∧ n1 < 0 ∧ n0+n1+2*n2+3*n3+3*n4 = 2 ∧
    n0^2+n1^2+n2^2+n3^2+n4^2 = 2 ∧ (2 : Int) ≤ 4 := by decide


/- Excess bounds. Each pair of square comparisons includes the sign
   needed before the second squaring. -/

theorem delta_cleared_square_gt_27_1000 :
    (500 : Int)*500 > 10*(27*27) ∧
    ((500 : Int)*500-10*(27*27))*(500*500-10*(27*27)) > 320*(27*27)*(500*500) := by
  decide

def clearedGap (P Q : Int) : Int :=
  (Q*Q-10*(P*P))*(Q*Q-10*(P*P)) - 320*(P*P)*(Q*Q)

theorem delta_cleared_square_bracket_6dp :
    (500000 : Int)*500000 > 10*(27128*27128) ∧ 0 < clearedGap 27128 500000 ∧
    (500000 : Int)*500000 > 10*(27129*27129) ∧ clearedGap 27129 500000 < 0 := by
  decide

theorem delta_rational_sandwich_gt_27_1000 :
    let p10 : Int := 31623
    let q10 : Int := 10000
    let p5 : Int := 22360
    let q5 : Int := 10000
    p10*p10 ≥ 10*q10*q10 ∧ p5*p5 ≤ 5*q5*q5 ∧
    1000*(3*q10*p5-2*q5*p10) > 54*p10*p5 := by decide

theorem delta_rational_sandwich_sharp_6dp :
    let q10 : Int := 10000000
    let q5 : Int := 10000000
    let u10 : Int := 31622777
    let l5 : Int := 22360679
    let l10 : Int := 31622776
    let u5 : Int := 22360680
    u10*u10 ≥ 10*q10*q10 ∧ l5*l5 ≤ 5*q5*q5 ∧
    1000000*(3*q10*l5-2*q5*u10) > 2*27128*u10*l5 ∧
    l10*l10 ≤ 10*q10*q10 ∧ u5*u5 ≥ 5*q5*q5 ∧
    1000000*(3*q10*u5-2*q5*l10) < 2*27129*l10*u5 := by decide

/-- The natural-number embedding is supplied with its arithmetic laws. -/
class OrderedCommRing (R : Type) extends Zero R, Add R, Mul R, Neg R, LT R where
  one : R
  add_assoc : ∀ a b c : R, a+b+c = a+(b+c)
  add_comm : ∀ a b : R, a+b = b+a
  add_zero : ∀ a : R, a+0 = a
  add_neg : ∀ a : R, a + -a = 0
  mul_assoc : ∀ a b c : R, a*b*c = a*(b*c)
  mul_comm : ∀ a b : R, a*b = b*a
  mul_one : ∀ a : R, a*one = a
  mul_add : ∀ a b c : R, a*(b+c) = a*b+a*c
  irrefl : ∀ a : R, ¬a < a
  trans : ∀ {a b c : R}, a < b → b < c → a < c
  compare : ∀ a b : R, a < b ∨ a = b ∨ b < a
  add_lt : ∀ {a b : R}, a < b → ∀ c, c+a < c+b
  mul_pos : ∀ {a b : R}, 0 < a → 0 < b → 0 < a*b
  mul_lt : ∀ {a b c : R}, a < b → 0 < c → c*a < c*b
  ofNat : Nat → R
  nat_zero : ofNat 0 = 0
  nat_one : ofNat 1 = one
  nat_add : ∀ m n, ofNat m + ofNat n = ofNat (m+n)
  nat_mul : ∀ m n, ofNat m * ofNat n = ofNat (m*n)
  nat_lt : ∀ {m n}, m < n → ofNat m < ofNat n

instance intOrderedCommRing : OrderedCommRing Int where
  one := 1
  add_assoc := addA
  add_comm := addC
  add_zero := Int.add_zero
  add_neg := addNeg
  mul_assoc := mulA
  mul_comm := mulC
  mul_one := mulOne
  mul_add := mulAdd
  irrefl _ := noLt
  trans h k := leTrans h (leOfLt k)
  compare := trich
  add_lt := by
    intro a b h c
    apply posSub.mp
    rw [show c+b-(c+a) = b-a by (apply certEq [a,b,c]; repeat' first | apply certSub | apply certAdd | apply certMul | apply certNeg | exact certConst 0 | exact certVar 0 | exact certVar 1 | exact certVar 2 | exact certVar 3 | exact certVar 4 | exact certVar 5 | exact certVar 6 | exact certVar 7 | exact certVar 8 | exact certVar 9 | exact certVar 10 | exact certVar 11 | exact certConst _ | rfl)]
    exact posSub.mpr h
  mul_pos := posMul
  mul_lt := by
    intro a b c h k
    apply posSub.mp
    rw [show c*b-c*a = c*(b-a) by (apply certEq [a,b,c]; repeat' first | apply certSub | apply certAdd | apply certMul | apply certNeg | exact certConst 0 | exact certVar 0 | exact certVar 1 | exact certVar 2 | exact certVar 3 | exact certVar 4 | exact certVar 5 | exact certVar 6 | exact certVar 7 | exact certVar 8 | exact certVar 9 | exact certVar 10 | exact certVar 11 | exact certConst _ | rfl)]
    exact posMul k (posSub.mpr h)
  ofNat := Int.ofNat
  nat_zero := rfl
  nat_one := rfl
  nat_add _ _ := rfl
  nat_mul _ _ := rfl
  nat_lt := by
    intro m n h
    obtain ⟨k,e⟩ := Nat.le.dest h
    subst n
    rw [Nat.succ_add]
    apply posSub.mp
    change 0 < Int.ofNat m + Int.ofNat (k+1) - Int.ofNat m
    rw [show ∀ a b : Int, a+b-a = b from fun a b => by (apply certEq [a,b]; repeat' first | apply certSub | apply certAdd | apply certMul | apply certNeg | exact certConst 0 | exact certVar 0 | exact certVar 1 | exact certVar 2 | exact certVar 3 | exact certVar 4 | exact certVar 5 | exact certVar 6 | exact certVar 7 | exact certVar 8 | exact certVar 9 | exact certVar 10 | exact certVar 11 | exact certConst _ | rfl)]
    exact posNat k

section
open OrderedCommRing
variable {R : Type} [OrderedCommRing R]

private theorem nPos {k : Nat} (h : 0 < k) : (0 : R) < (OrderedCommRing.ofNat (R := R) k) := by
  rw [← nat_zero]
  exact nat_lt h

private theorem ltByMul {x y z : R} (hz : 0 < z) (h : z*x < z*y) : x < y := by
  rcases OrderedCommRing.compare x y with t|rfl|t
  · exact t
  · exact False.elim (irrefl _ h)
  · exact False.elim (irrefl _ (trans h (mul_lt t hz)))

private theorem ltBySq {x y : R} (hx : 0 < x) (hy : 0 < y) (h : x*x < y*y) : x < y := by
  rcases OrderedCommRing.compare x y with t|rfl|t
  · exact t
  · exact False.elim (irrefl _ h)
  · have k := mul_lt t hy
    rw [mul_comm y x] at k
    exact False.elim (irrefl _ (trans h (trans k (mul_lt t hx))))

private theorem scaledSq (a b : R) : a*b*(a*b) = a*a*(b*b) := by
  rw [mul_assoc, ← mul_assoc b, mul_comm b a, mul_assoc a b b, ← mul_assoc]

theorem delta_ordered_ring_lower_bound (s10 s5 : R) (ha : 0 < s10) (hb : 0 < s5)
    (ea : s10*s10 = (OrderedCommRing.ofNat (R := R) 10)) (eb : s5*s5 = (OrderedCommRing.ofNat (R := R) 5)) :
    (OrderedCommRing.ofNat (R := R) 54)*(s10*s5) < (OrderedCommRing.ofNat (R := R) 1000)*((OrderedCommRing.ofNat (R := R) 3)*s5 + -((OrderedCommRing.ofNat (R := R) 2)*s10)) := by
  have u : 0 < (OrderedCommRing.ofNat (R := R) 10000) := nPos (by decide)
  have a : (OrderedCommRing.ofNat (R := R) 10000)*s10 < (OrderedCommRing.ofNat (R := R) 31623) := by
    apply ltBySq (mul_pos u ha) (nPos (by decide))
    rw [scaledSq, ea, nat_mul, nat_mul, nat_mul]
    exact nat_lt (by decide)
  have b : (OrderedCommRing.ofNat (R := R) 22360) < (OrderedCommRing.ofNat (R := R) 10000)*s5 := by
    apply ltBySq (nPos (by decide)) (mul_pos u hb)
    rw [scaledSq, eb, nat_mul, nat_mul, nat_mul]
    exact nat_lt (by decide)
  have c : (OrderedCommRing.ofNat (R := R) 31623)*(OrderedCommRing.ofNat (R := R) 2000) < (OrderedCommRing.ofNat (R := R) 28292358)*s5 := by
    apply ltByMul u
    rw [← mul_assoc ((OrderedCommRing.ofNat (R := R) 10000)) ((OrderedCommRing.ofNat (R := R) 28292358)), mul_comm ((OrderedCommRing.ofNat (R := R) 10000)) ((OrderedCommRing.ofNat (R := R) 28292358)), mul_assoc]
    apply trans _ (mul_lt b (nPos (by decide) : 0 < (OrderedCommRing.ofNat (R := R) 28292358)))
    rw [nat_mul, nat_mul, nat_mul]
    exact nat_lt (by decide)
  have d : 0 < (OrderedCommRing.ofNat (R := R) 54)*s5 + (OrderedCommRing.ofNat (R := R) 2000) := by
    have t := add_lt (nPos (by decide) : 0 < (OrderedCommRing.ofNat (R := R) 2000)) ((OrderedCommRing.ofNat (R := R) 54)*s5)
    rw [add_zero] at t
    exact trans (mul_pos (nPos (by decide)) hb) t
  have t := mul_lt a d
  rw [mul_comm _ ((OrderedCommRing.ofNat (R := R) 10000)*s10), mul_comm _ ((OrderedCommRing.ofNat (R := R) 31623)), mul_add ((OrderedCommRing.ofNat (R := R) 31623)),
      ← mul_assoc ((OrderedCommRing.ofNat (R := R) 31623))] at t
  have v := trans t (add_lt c ((OrderedCommRing.ofNat (R := R) 31623)*(OrderedCommRing.ofNat (R := R) 54)*s5))
  rw [mul_comm ((OrderedCommRing.ofNat (R := R) 31623)*(OrderedCommRing.ofNat (R := R) 54)) s5, mul_comm ((OrderedCommRing.ofNat (R := R) 28292358)) s5, ← mul_add, nat_mul, nat_add,
      mul_comm s5, mul_assoc ((OrderedCommRing.ofNat (R := R) 10000))] at v
  have w : s10*((OrderedCommRing.ofNat (R := R) 54)*s5 + (OrderedCommRing.ofNat (R := R) 2000)) < (OrderedCommRing.ofNat (R := R) 3000)*s5 := by
    apply ltByMul u
    rw [← mul_assoc ((OrderedCommRing.ofNat (R := R) 10000)) ((OrderedCommRing.ofNat (R := R) 3000)), nat_mul]
    exact v
  rw [mul_add, ← mul_assoc s10, mul_comm s10 ((OrderedCommRing.ofNat (R := R) 54)), mul_assoc,
      mul_comm s10 ((OrderedCommRing.ofNat (R := R) 2000))] at w
  have z := add_lt w ((OrderedCommRing.ofNat (R := R) 1000) * -((OrderedCommRing.ofNat (R := R) 2)*s10))
  rw [mul_add, ← mul_assoc ((OrderedCommRing.ofNat (R := R) 1000)) ((OrderedCommRing.ofNat (R := R) 3)), nat_mul, add_comm ((OrderedCommRing.ofNat (R := R) 3000)*s5)]
  rw [add_comm _ ((OrderedCommRing.ofNat (R := R) 54)*(s10*s5) + (OrderedCommRing.ofNat (R := R) 2000)*s10), add_assoc,
      ← show (OrderedCommRing.ofNat (R := R) 1000)*((OrderedCommRing.ofNat (R := R) 2)*s10) = (OrderedCommRing.ofNat (R := R) 2000)*s10 by rw [← mul_assoc, nat_mul],
      ← mul_add, add_neg, ← nat_zero, nat_mul, Nat.mul_zero, nat_zero, add_zero] at z
  exact z

theorem delta_sandwich_universal (s10 s5 : R) (p10 q10 p5 q5 P Q : Nat)
    (ha : 0 < s10) (hb : 0 < s5)
    (hp10 : 0 < p10) (hq10 : 0 < q10) (hp5 : 0 < p5) (hq5 : 0 < q5) (hP : 0 < P) (hQ : 0 < Q)
    (ea : s10 * s10 = OrderedCommRing.ofNat (R := R) 10)
    (eb : s5 * s5 = OrderedCommRing.ofNat (R := R) 5)
    (h10 : q10 * q10 * 10 < p10 * p10)
    (h5 : p5 * p5 < q5 * q5 * 5)
    (hgap : 2 * p10 * (P * p5 + Q * q5) < 3 * Q * q10 * p5) :
    OrderedCommRing.ofNat (R := R) (2 * P) * (s10 * s5) <
      OrderedCommRing.ofNat (R := R) Q *
        (OrderedCommRing.ofNat (R := R) 3 * s5 + -(OrderedCommRing.ofNat (R := R) 2 * s10)) := by
  have a : OrderedCommRing.ofNat (R := R) q10 * s10 < OrderedCommRing.ofNat (R := R) p10 := by
    apply ltBySq (mul_pos (nPos hq10) ha) (nPos hp10)
    rw [scaledSq, ea, nat_mul, nat_mul, nat_mul]
    exact nat_lt h10
  have b : OrderedCommRing.ofNat (R := R) p5 < OrderedCommRing.ofNat (R := R) q5 * s5 := by
    apply ltBySq (nPos hp5) (mul_pos (nPos hq5) hb)
    rw [scaledSq, eb, nat_mul, nat_mul, nat_mul]
    exact nat_lt h5
  have s1 :
      OrderedCommRing.ofNat (R := R) P * OrderedCommRing.ofNat (R := R) p5 * s5 +
        OrderedCommRing.ofNat (R := R) Q * OrderedCommRing.ofNat (R := R) p5 <
      OrderedCommRing.ofNat (R := R) (P * p5 + Q * q5) * s5 := by
    have bq := mul_lt b (nPos hQ)
    have ba := add_lt bq (OrderedCommRing.ofNat (R := R) P * OrderedCommRing.ofNat (R := R) p5 * s5)
    have rhs_eq :
        OrderedCommRing.ofNat (R := R) P * OrderedCommRing.ofNat (R := R) p5 * s5 +
          OrderedCommRing.ofNat (R := R) Q * (OrderedCommRing.ofNat (R := R) q5 * s5) =
        OrderedCommRing.ofNat (R := R) (P * p5 + Q * q5) * s5 := by
      rw [← mul_assoc (OrderedCommRing.ofNat (R := R) Q),
          mul_comm (OrderedCommRing.ofNat (R := R) P * OrderedCommRing.ofNat (R := R) p5) s5,
          mul_comm (OrderedCommRing.ofNat (R := R) Q * OrderedCommRing.ofNat (R := R) q5) s5,
          ← mul_add, nat_mul, nat_mul, nat_add, mul_comm s5]
    rw [rhs_eq] at ba
    exact ba
  have h2qs : (0 : R) < OrderedCommRing.ofNat (R := R) 2 * (OrderedCommRing.ofNat (R := R) q10 * s10) :=
    mul_pos (nPos (by decide)) (mul_pos (nPos hq10) ha)
  have s2 := mul_lt s1 h2qs
  have h_pos_pq : 0 < P * p5 + Q * q5 := Nat.add_pos_left (Nat.mul_pos hP hp5) _
  have h_coef_pos : (0 : R) < OrderedCommRing.ofNat (R := R) 2 * (OrderedCommRing.ofNat (R := R) (P * p5 + Q * q5) * s5) :=
    mul_pos (nPos (by decide)) (mul_pos (nPos h_pos_pq) hb)
  have s3_raw := mul_lt a h_coef_pos
  have s3 :
      OrderedCommRing.ofNat (R := R) 2 * (OrderedCommRing.ofNat (R := R) q10 * s10) *
        (OrderedCommRing.ofNat (R := R) (P * p5 + Q * q5) * s5) <
      OrderedCommRing.ofNat (R := R) (2 * p10 * (P * p5 + Q * q5)) * s5 := by
    have lhs_eq :
        OrderedCommRing.ofNat (R := R) 2 * (OrderedCommRing.ofNat (R := R) (P * p5 + Q * q5) * s5) *
          (OrderedCommRing.ofNat (R := R) q10 * s10) =
        OrderedCommRing.ofNat (R := R) 2 * (OrderedCommRing.ofNat (R := R) q10 * s10) *
          (OrderedCommRing.ofNat (R := R) (P * p5 + Q * q5) * s5) := by
      rw [mul_assoc (OrderedCommRing.ofNat (R := R) 2),
          mul_comm (OrderedCommRing.ofNat (R := R) (P * p5 + Q * q5) * s5),
          ← mul_assoc (OrderedCommRing.ofNat (R := R) 2)]
    have rhs_eq :
        OrderedCommRing.ofNat (R := R) 2 * (OrderedCommRing.ofNat (R := R) (P * p5 + Q * q5) * s5) *
          OrderedCommRing.ofNat (R := R) p10 =
        OrderedCommRing.ofNat (R := R) (2 * p10 * (P * p5 + Q * q5)) * s5 := by
      rw [mul_assoc (OrderedCommRing.ofNat (R := R) 2),
          mul_comm (OrderedCommRing.ofNat (R := R) (P * p5 + Q * q5) * s5) (OrderedCommRing.ofNat (R := R) p10),
          ← mul_assoc (OrderedCommRing.ofNat (R := R) 2),
          ← mul_assoc (OrderedCommRing.ofNat (R := R) 2 * OrderedCommRing.ofNat (R := R) p10),
          nat_mul, nat_mul]
    rw [lhs_eq, rhs_eq] at s3_raw
    exact s3_raw
  have s4 :
      OrderedCommRing.ofNat (R := R) (2 * p10 * (P * p5 + Q * q5)) * s5 <
      OrderedCommRing.ofNat (R := R) (3 * Q * q10 * p5) * s5 := by
    have g := mul_lt (nat_lt hgap) hb
    rw [mul_comm s5, mul_comm s5] at g
    exact g
  have combined := trans s2 (trans s3 s4)
  have hqp : (0 : R) < OrderedCommRing.ofNat (R := R) q10 * OrderedCommRing.ofNat (R := R) p5 :=
    mul_pos (nPos hq10) (nPos hp5)
  have lhs_fact :
      OrderedCommRing.ofNat (R := R) 2 * (OrderedCommRing.ofNat (R := R) q10 * s10) *
        (OrderedCommRing.ofNat (R := R) P * OrderedCommRing.ofNat (R := R) p5 * s5 +
         OrderedCommRing.ofNat (R := R) Q * OrderedCommRing.ofNat (R := R) p5) =
      (OrderedCommRing.ofNat (R := R) q10 * OrderedCommRing.ofNat (R := R) p5) *
        (OrderedCommRing.ofNat (R := R) (2 * P) * (s10 * s5) +
         OrderedCommRing.ofNat (R := R) (2 * Q) * s10) := by
    have mswap : ∀ x y z w : R, x * y * (z * w) = x * z * (y * w) := fun x y z w => by
      rw [mul_assoc, ← mul_assoc y, mul_comm y z, mul_assoc z y w, ← mul_assoc]
    have h1 :
        OrderedCommRing.ofNat (R := R) 2 * (OrderedCommRing.ofNat (R := R) q10 * s10) =
        OrderedCommRing.ofNat (R := R) q10 * (OrderedCommRing.ofNat (R := R) 2 * s10) := by
      rw [← mul_assoc, mul_comm (OrderedCommRing.ofNat (R := R) 2) (OrderedCommRing.ofNat (R := R) q10), mul_assoc]
    rw [mul_add, mul_add]
    have t1 :
        OrderedCommRing.ofNat (R := R) 2 * (OrderedCommRing.ofNat (R := R) q10 * s10) *
          (OrderedCommRing.ofNat (R := R) P * OrderedCommRing.ofNat (R := R) p5 * s5) =
        OrderedCommRing.ofNat (R := R) q10 * OrderedCommRing.ofNat (R := R) p5 *
          (OrderedCommRing.ofNat (R := R) (2 * P) * (s10 * s5)) := by
      have h2 :
          OrderedCommRing.ofNat (R := R) P * OrderedCommRing.ofNat (R := R) p5 * s5 =
          OrderedCommRing.ofNat (R := R) p5 * (OrderedCommRing.ofNat (R := R) P * s5) := by
        rw [mul_comm (OrderedCommRing.ofNat (R := R) P) (OrderedCommRing.ofNat (R := R) p5), mul_assoc]
      rw [← nat_mul 2 P, h1, h2, mswap (OrderedCommRing.ofNat (R := R) q10),
          mswap (OrderedCommRing.ofNat (R := R) 2)]
    have t2 :
        OrderedCommRing.ofNat (R := R) 2 * (OrderedCommRing.ofNat (R := R) q10 * s10) *
          (OrderedCommRing.ofNat (R := R) Q * OrderedCommRing.ofNat (R := R) p5) =
        OrderedCommRing.ofNat (R := R) q10 * OrderedCommRing.ofNat (R := R) p5 *
          (OrderedCommRing.ofNat (R := R) (2 * Q) * s10) := by
      rw [← nat_mul 2 Q, h1, mul_comm (OrderedCommRing.ofNat (R := R) Q) (OrderedCommRing.ofNat (R := R) p5),
          mswap, mul_assoc (OrderedCommRing.ofNat (R := R) 2), mul_comm s10 (OrderedCommRing.ofNat (R := R) Q),
          ← mul_assoc (OrderedCommRing.ofNat (R := R) 2)]
    rw [t1, t2]
  have rhs_fact :
      OrderedCommRing.ofNat (R := R) (3 * Q * q10 * p5) * s5 =
      (OrderedCommRing.ofNat (R := R) q10 * OrderedCommRing.ofNat (R := R) p5) *
        (OrderedCommRing.ofNat (R := R) (3 * Q) * s5) := by
    rw [← nat_mul (3 * Q * q10) p5, ← nat_mul (3 * Q) q10]
    rw [mul_assoc (OrderedCommRing.ofNat (R := R) (3 * Q)) (OrderedCommRing.ofNat (R := R) q10) (OrderedCommRing.ofNat (R := R) p5)]
    rw [mul_comm (OrderedCommRing.ofNat (R := R) (3 * Q)) (OrderedCommRing.ofNat (R := R) q10 * OrderedCommRing.ofNat (R := R) p5)]
    rw [mul_assoc]
  rw [lhs_fact, rhs_fact] at combined
  have w := ltByMul hqp combined
  have z := add_lt w (OrderedCommRing.ofNat (R := R) Q * -(OrderedCommRing.ofNat (R := R) 2 * s10))
  rw [mul_add, ← mul_assoc (OrderedCommRing.ofNat (R := R) Q) (OrderedCommRing.ofNat (R := R) 3),
      mul_comm (OrderedCommRing.ofNat (R := R) Q) (OrderedCommRing.ofNat (R := R) 3), nat_mul,
      add_comm (OrderedCommRing.ofNat (R := R) (3 * Q) * s5)]
  rw [add_comm _ (OrderedCommRing.ofNat (R := R) (2 * P) * (s10 * s5) + OrderedCommRing.ofNat (R := R) (2 * Q) * s10),
      add_assoc,
      ← show OrderedCommRing.ofNat (R := R) Q * (OrderedCommRing.ofNat (R := R) 2 * s10) =
          OrderedCommRing.ofNat (R := R) (2 * Q) * s10 by
        rw [← mul_assoc, mul_comm (OrderedCommRing.ofNat (R := R) Q), nat_mul],
      ← mul_add, add_neg, ← nat_zero, nat_mul, Nat.mul_zero, nat_zero, add_zero] at z
  exact z
end


theorem mirror_gain_cleared_identity (p q : Int) :
    2*(p*p+q*q)-(p+q)*(p+q) = (p-q)*(p-q) := by (apply certEq [p,q]; repeat' first | apply certSub | apply certAdd | apply certMul | apply certNeg | exact certConst 0 | exact certVar 0 | exact certVar 1 | exact certVar 2 | exact certVar 3 | exact certVar 4 | exact certVar 5 | exact certVar 6 | exact certVar 7 | exact certVar 8 | exact certVar 9 | exact certVar 10 | exact certVar 11 | exact certConst _ | rfl)

theorem mirror_gain_cleared_pos (p q : Int) (h : q < p) :
    (p+q)*(p+q) < 2*(p*p+q*q) := by
  apply posSub.mp
  rw [mirror_gain_cleared_identity]
  exact posMul (posSub.mpr h) (posSub.mpr h)

theorem mirror_gain_loss_bound_cleared (p q : Int) (hp : 0 < p) (hq : 0 < q) :
    (p+q)*(p+q)*(p*p) < (p+q)*(p+q)*(p*p+q*q) := by
  have t : 0 < p+q := leTrans (a := 0+1) hp (lePlus (leOfLt hq))
  apply posSub.mp
  rw [mulAdd, show ∀ a b : Int, a+b-a = b from fun a b => by (apply certEq [a,b]; repeat' first | apply certSub | apply certAdd | apply certMul | apply certNeg | exact certConst 0 | exact certVar 0 | exact certVar 1 | exact certVar 2 | exact certVar 3 | exact certVar 4 | exact certVar 5 | exact certVar 6 | exact certVar 7 | exact certVar 8 | exact certVar 9 | exact certVar 10 | exact certVar 11 | exact certConst _ | rfl)]
  exact posMul (posMul t t) (posMul hq hq)

/-- Enclose twice the gain, 2/√2 - (T+1)/√(T²+1), using
    consecutive numerators for both radicals over a common denominator. -/
def mirrorBracket (T lo hi u v D : Int) : Prop :=
  0 < D ∧ 0 < u ∧ 0 < v ∧ 0 < T ∧
  u*u < 2*D*D ∧ 2*D*D < (u+1)*(u+1) ∧
  v*v < (T*T+1)*D*D ∧ (T*T+1)*D*D < (v+1)*(v+1) ∧
  2*lo*(u+1)*v < 1000000*D*(2*v-(T+1)*(u+1)) ∧
  1000000*D*(2*(v+1)-(T+1)*u) < 2*hi*u*(v+1)

theorem mirror_gain_concrete_brackets :
    mirrorBracket 2 36286 36287 1414213562 2236067977 1000000000 ∧
    mirrorBracket 5 118758 118759 1414213562 5099019513 1000000000 ∧
    mirrorBracket 10 159836 159837 1414213562 10049875621 1000000000 := by
  unfold mirrorBracket
  decide

theorem slope_separation_exact (j k : Int) : 2*j = j+k ↔ j = k := by
  rw [show 2*j = j+j by (apply certEq [j]; repeat' first | apply certSub | apply certAdd | apply certMul | apply certNeg | exact certConst 0 | exact certVar 0 | exact certVar 1 | exact certVar 2 | exact certVar 3 | exact certVar 4 | exact certVar 5 | exact certVar 6 | exact certVar 7 | exact certVar 8 | exact certVar 9 | exact certVar 10 | exact certVar 11 | exact certConst _ | rfl)]
  exact ⟨addCancel, fun h => congrArg (j+·) h⟩

/- 4. Quadratic defects, interpolation and finite differences. -/

private theorem fourth {a b c e : Int} (h : a+b = c+e) : e = a+b-c := by
  rw [h]
  (apply certEq [c,e]; repeat' first | apply certSub | apply certAdd | apply certMul | apply certNeg | exact certConst 0 | exact certVar 0 | exact certVar 1 | exact certVar 2 | exact certVar 3 | exact certVar 4 | exact certVar 5 | exact certVar 6 | exact certVar 7 | exact certVar 8 | exact certVar 9 | exact certVar 10 | exact certVar 11 | exact certConst _ | rfl)

theorem ruzsa_product_defect (a b c e Q : Int) (h : a+b = c+e) :
    Q*(c*e)-Q*(a*b) = (c-a)*(b-c)*Q := by
  rw [fourth h]
  (apply certEq [a,b,c,Q]; repeat' first | apply certSub | apply certAdd | apply certMul | apply certNeg | exact certConst 0 | exact certVar 0 | exact certVar 1 | exact certVar 2 | exact certVar 3 | exact certVar 4 | exact certVar 5 | exact certVar 6 | exact certVar 7 | exact certVar 8 | exact certVar 9 | exact certVar 10 | exact certVar 11 | exact certConst _ | rfl)

theorem ruzsa_product_defect_pos (a b c e Q : Int) (h : a+b = c+e)
    (ha : a < c) (hb : c < b) (hq : 0 < Q) : 0 < Q*(c*e)-Q*(a*b) := by
  rw [ruzsa_product_defect a b c e Q h]
  exact posMul (posMul (posSub.mpr ha) (posSub.mpr hb)) hq

theorem ruzsa_quadratic_energy_defect (a b c e Q R S : Int) (h : a+b = c+e) :
    (Q*a*a+R*a+S)+(Q*b*b+R*b+S)-((Q*c*c+R*c+S)+(Q*e*e+R*e+S)) =
    2*(c-a)*(b-c)*Q := by
  rw [fourth h]
  (apply certEq [a,b,c,Q,R,S]; repeat' first | apply certSub | apply certAdd | apply certMul | apply certNeg | exact certConst 0 | exact certVar 0 | exact certVar 1 | exact certVar 2 | exact certVar 3 | exact certVar 4 | exact certVar 5 | exact certVar 6 | exact certVar 7 | exact certVar 8 | exact certVar 9 | exact certVar 10 | exact certVar 11 | exact certConst _ | rfl)


/- Signed minors for the last column of a Vandermonde determinant. -/
private def vand3 (a b c : Int) : Int := (b-a)*(c-a)*(c-b)
private def vand4 (a b c d : Int) : Int := (b-a)*(c-a)*(d-a)*vand3 b c d

def lagW4_0 (_a b c d : Int) : Int := -vand3 b c d
def lagW4_1 (a _b c d : Int) : Int := vand3 a c d
def lagW4_2 (a b _c d : Int) : Int := -vand3 a b d
def lagW4_3 (a b c _d : Int) : Int := vand3 a b c

def lagW5_0 (_a b c d e : Int) : Int := vand4 b c d e
def lagW5_1 (a _b c d e : Int) : Int := -vand4 a c d e
def lagW5_2 (a b _c d e : Int) : Int := vand4 a b d e
def lagW5_3 (a b c _d e : Int) : Int := -vand4 a b c e
def lagW5_4 (a b c d _e : Int) : Int := vand4 a b c d

set_option maxHeartbeats 4000000 in
private theorem minor5Sum (a b c d e : Int) :
    lagW5_0 a b c d e + lagW5_1 a b c d e + lagW5_2 a b c d e +
    lagW5_3 a b c d e + lagW5_4 a b c d e = 0 := by
  unfold lagW5_0 lagW5_1 lagW5_2 lagW5_3 lagW5_4 vand4 vand3
  (apply certEq [a,b,c,d,e]; repeat' first | apply certSub | apply certAdd | apply certMul | apply certNeg | exact certConst 0 | exact certVar 0 | exact certVar 1 | exact certVar 2 | exact certVar 3 | exact certVar 4 | exact certVar 5 | exact certVar 6 | exact certVar 7 | exact certVar 8 | exact certVar 9 | exact certVar 10 | exact certVar 11 | exact certConst _ | rfl)


private def det4 (a b c d : Int) (f : Int → Int) : Int :=
  lagW4_0 a b c d * f a + lagW4_1 a b c d * f b +
  lagW4_2 a b c d * f c + lagW4_3 a b c d * f d

private def det5 (a b c d e : Int) (f : Int → Int) : Int :=
  lagW5_0 a b c d e * f a + lagW5_1 a b c d e * f b +
  lagW5_2 a b c d e * f c + lagW5_3 a b c d e * f d + lagW5_4 a b c d e * f e

set_option maxHeartbeats 2000000 in
private theorem det4Poly (a b c d u v w t : Int) (f : Int → Int)
    (h : ∀ x, f x = u+v*x+w*x*x+t*x*x*x) : det4 a b c d f = vand4 a b c d*t := by
  unfold det4
  rw [h a, h b, h c, h d]
  unfold lagW4_0 lagW4_1 lagW4_2 lagW4_3 vand4 vand3
  (apply certEq [a,b,c,d,u,v,w,t]; repeat' first | apply certSub | apply certAdd | apply certMul | apply certNeg | exact certConst 0 | exact certVar 0 | exact certVar 1 | exact certVar 2 | exact certVar 3 | exact certVar 4 | exact certVar 5 | exact certVar 6 | exact certVar 7 | exact certVar 8 | exact certVar 9 | exact certVar 10 | exact certVar 11 | exact certConst _ | rfl)

/-- Subtract the first value, then factor a node difference from each
    remaining summand. No cancellation of a possibly zero factor. -/
private theorem det5Reduce (a b c d e : Int) (f g : Int → Int)
    (h : ∀ x, f x = f a + (x-a)*g x) :
    det5 a b c d e f = (b-a)*(c-a)*(d-a)*(e-a)*det4 b c d e g := by
  have collect (p q r s t u v w x y : Int) :
      p*u+q*(u+v)+r*(u+w)+s*(u+x)+t*(u+y) =
      (p+q+r+s+t)*u+(q*v+r*w+s*x+t*y) := by (apply certEq [p,q,r,s,t,u,v,w,x,y]; repeat' first | apply certSub | apply certAdd | apply certMul | apply certNeg | exact certConst 0 | exact certVar 0 | exact certVar 1 | exact certVar 2 | exact certVar 3 | exact certVar 4 | exact certVar 5 | exact certVar 6 | exact certVar 7 | exact certVar 8 | exact certVar 9 | exact certVar 10 | exact certVar 11 | exact certConst _ | rfl)
  unfold det5
  rw [h b, h c, h d, h e, collect, minor5Sum, zeroMul, zeroAdd]
  unfold det4 lagW5_1 lagW5_2 lagW5_3 lagW5_4 lagW4_0 lagW4_1 lagW4_2 lagW4_3 vand4
  generalize b-a = B, c-a = C, d-a = D', e-a = E
  (apply certEq [B,C,D',E,b,c,d,e,g b,g c,g d,g e]; repeat' first | apply certSub | apply certAdd | apply certMul | apply certNeg | exact certConst 0 | exact certVar 0 | exact certVar 1 | exact certVar 2 | exact certVar 3 | exact certVar 4 | exact certVar 5 | exact certVar 6 | exact certVar 7 | exact certVar 8 | exact certVar 9 | exact certVar 10 | exact certVar 11 | exact certConst _ | rfl)

private theorem det4Quad (a b c d n r u v w : Int) :
    det4 a b c d (fun x => u+v*(n+x*r)+w*(n+x*r)^2) = 0 := by
  rw [det4Poly a b c d (u+v*n+w*n*n) (v*r+2*w*n*r) (w*r*r) 0 _ (by
    intro x
    rw [powTwo]
    (apply certEq [u,v,w,n,r,x]; repeat' first | apply certSub | apply certAdd | apply certMul | apply certNeg | exact certConst 0 | exact certVar 0 | exact certVar 1 | exact certVar 2 | exact certVar 3 | exact certVar 4 | exact certVar 5 | exact certVar 6 | exact certVar 7 | exact certVar 8 | exact certVar 9 | exact certVar 10 | exact certVar 11 | exact certConst _ | rfl)), mulZero]

private theorem det5Cubic (a b c d e n r u v w t : Int) :
    det5 a b c d e (fun x => u+v*(n+x*r)+w*(n+x*r)^2+t*(n+x*r)^3) = 0 := by
  rw [det5Reduce a b c d e _
    (fun x => r*(v+w*(n+a*r)+t*(n+a*r)^2) + r*(w+t*(n+a*r))*(n+x*r) + r*t*(n+x*r)^2)
    (by
      intro x
      simp only [powTwo, powThree]
      (apply certEq [u,v,w,t,n,a,r,x]; repeat' first | apply certSub | apply certAdd | apply certMul | apply certNeg | exact certConst 0 | exact certVar 0 | exact certVar 1 | exact certVar 2 | exact certVar 3 | exact certVar 4 | exact certVar 5 | exact certVar 6 | exact certVar 7 | exact certVar 8 | exact certVar 9 | exact certVar 10 | exact certVar 11 | exact certConst _ | rfl)), det4Quad, mulZero]


theorem lagrange_annihilator_k4_poly (a0 a1 a2 a3 n d c0 c1 c2 : Int) :
    lagW4_0 a0 a1 a2 a3 * (c0+c1*(n+a0*d)+c2*(n+a0*d)^2) +
    lagW4_1 a0 a1 a2 a3 * (c0+c1*(n+a1*d)+c2*(n+a1*d)^2) +
    lagW4_2 a0 a1 a2 a3 * (c0+c1*(n+a2*d)+c2*(n+a2*d)^2) +
    lagW4_3 a0 a1 a2 a3 * (c0+c1*(n+a3*d)+c2*(n+a3*d)^2) =
    0 := det4Quad a0 a1 a2 a3 n d c0 c1 c2

theorem lagrange_annihilator_k4_deg2 (a0 a1 a2 a3 n d : Int) :
    lagW4_0 a0 a1 a2 a3 * (n+a0*d)^2 +
    lagW4_1 a0 a1 a2 a3 * (n+a1*d)^2 +
    lagW4_2 a0 a1 a2 a3 * (n+a2*d)^2 +
    lagW4_3 a0 a1 a2 a3 * (n+a3*d)^2 =
    0 := by
  have h := det4Quad a0 a1 a2 a3 n d 0 0 1
  unfold det4 at h
  simp only [zeroMul, zeroAdd, oneMul] at h
  exact h

theorem lagrange_k4_vandermonde (a0 a1 a2 a3 : Int) :
    lagW4_0 a0 a1 a2 a3 * a0^3 +
    lagW4_1 a0 a1 a2 a3 * a1^3 +
    lagW4_2 a0 a1 a2 a3 * a2^3 +
    lagW4_3 a0 a1 a2 a3 * a3^3 =
    (a1-a0)*(a2-a0)*(a3-a0)*(a2-a1)*(a3-a1)*(a3-a2) := by
  change det4 a0 a1 a2 a3 (fun x => x^3) = _
  rw [det4Poly a0 a1 a2 a3 0 0 0 1 _ (by intro x; rw [powThree]; (apply certEq [x]; repeat' first | apply certSub | apply certAdd | apply certMul | apply certNeg | exact certConst 0 | exact certVar 0 | exact certVar 1 | exact certVar 2 | exact certVar 3 | exact certVar 4 | exact certVar 5 | exact certVar 6 | exact certVar 7 | exact certVar 8 | exact certVar 9 | exact certVar 10 | exact certVar 11 | exact certConst _ | rfl)), mulOne]
  unfold vand4 vand3
  rw [← mulA, ← mulA]

theorem lagrange_annihilator_k5_poly (a0 a1 a2 a3 a4 n d c0 c1 c2 c3 : Int) :
    lagW5_0 a0 a1 a2 a3 a4 * (c0+c1*(n+a0*d)+c2*(n+a0*d)^2+c3*(n+a0*d)^3) +
    lagW5_1 a0 a1 a2 a3 a4 * (c0+c1*(n+a1*d)+c2*(n+a1*d)^2+c3*(n+a1*d)^3) +
    lagW5_2 a0 a1 a2 a3 a4 * (c0+c1*(n+a2*d)+c2*(n+a2*d)^2+c3*(n+a2*d)^3) +
    lagW5_3 a0 a1 a2 a3 a4 * (c0+c1*(n+a3*d)+c2*(n+a3*d)^2+c3*(n+a3*d)^3) +
    lagW5_4 a0 a1 a2 a3 a4 * (c0+c1*(n+a4*d)+c2*(n+a4*d)^2+c3*(n+a4*d)^3) =
    0 := det5Cubic a0 a1 a2 a3 a4 n d c0 c1 c2 c3

theorem lagrange_annihilator_k5_deg3 (a0 a1 a2 a3 a4 n d : Int) :
    lagW5_0 a0 a1 a2 a3 a4 * (n+a0*d)^3 +
    lagW5_1 a0 a1 a2 a3 a4 * (n+a1*d)^3 +
    lagW5_2 a0 a1 a2 a3 a4 * (n+a2*d)^3 +
    lagW5_3 a0 a1 a2 a3 a4 * (n+a3*d)^3 +
    lagW5_4 a0 a1 a2 a3 a4 * (n+a4*d)^3 =
    0 := by
  have h := det5Cubic a0 a1 a2 a3 a4 n d 0 0 0 1
  unfold det5 at h
  simp only [zeroMul, zeroAdd, oneMul] at h
  exact h

theorem lagrange_k5_vandermonde (a0 a1 a2 a3 a4 : Int) :
    lagW5_0 a0 a1 a2 a3 a4 * a0^4 +
    lagW5_1 a0 a1 a2 a3 a4 * a1^4 +
    lagW5_2 a0 a1 a2 a3 a4 * a2^4 +
    lagW5_3 a0 a1 a2 a3 a4 * a3^4 +
    lagW5_4 a0 a1 a2 a3 a4 * a4^4 =
    (a1-a0)*(a2-a0)*(a3-a0)*(a4-a0)*(a2-a1)*(a3-a1)*(a4-a1)*(a3-a2)*(a4-a2)*(a4-a3) := by
  change det5 a0 a1 a2 a3 a4 (fun x => x^4) = _
  rw [det5Reduce a0 a1 a2 a3 a4 _ (fun x => a0*a0*a0+a0*a0*x+a0*x*x+1*x*x*x)
    (by intro x; rw [powSucc, powSucc a0, powThree, powThree]; (apply certEq [x,a0]; repeat' first | apply certSub | apply certAdd | apply certMul | apply certNeg | exact certConst 0 | exact certVar 0 | exact certVar 1 | exact certVar 2 | exact certVar 3 | exact certVar 4 | exact certVar 5 | exact certVar 6 | exact certVar 7 | exact certVar 8 | exact certVar 9 | exact certVar 10 | exact certVar 11 | exact certConst _ | rfl)),
    det4Poly a1 a2 a3 a4 (a0*a0*a0) (a0*a0) a0 1 _ (fun _ => rfl), mulOne]
  unfold vand4 vand3
  repeat rw [← mulA]

/- Multiplication by the coordinate raises the difference order by one. -/

def fwdDiff : Nat → Int → (Int → Int) → Int → Int
  | 0, _, f, n => f n
  | m+1, d, f, n => fwdDiff m d (fun x => f (x+d) - f x) n

private theorem diffCongr (m : Nat) (d : Int) (f g : Int → Int) (n : Int)
    (h : ∀ x, f x = g x) : fwdDiff m d f n = fwdDiff m d g n := by
  induction m generalizing f g with
  | zero => exact h n
  | succ m ih =>
    rw [fwdDiff, fwdDiff]
    apply ih
    intro x
    rw [h, h]

private theorem diffZero (m : Nat) (d n : Int) : fwdDiff m d (fun _ => 0) n = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => exact ih

private theorem diffLinear (m : Nat) (d n c : Int) (f g : Int → Int) :
    fwdDiff m d (fun x => f x + c*g x) n =
    fwdDiff m d f n + c*fwdDiff m d g n := by
  induction m generalizing f g with
  | zero => rfl
  | succ m ih =>
    rw [fwdDiff, fwdDiff, fwdDiff, ← ih]
    apply diffCongr
    intro x
    (apply certEq [f (x+d), f x, c, g (x+d), g x]; repeat' first | apply certSub | apply certAdd | apply certMul | apply certNeg | exact certConst 0 | exact certVar 0 | exact certVar 1 | exact certVar 2 | exact certVar 3 | exact certVar 4 | exact certVar 5 | exact certVar 6 | exact certVar 7 | exact certVar 8 | exact certVar 9 | exact certVar 10 | exact certVar 11 | exact certConst _ | rfl)

private theorem diffCoord (m : Nat) (d n : Int) (f : Int → Int) :
    fwdDiff (m+1) d (fun x => x*f x) n =
    (n+Int.ofNat (m+1)*d)*fwdDiff (m+1) d f n + Int.ofNat (m+1)*d*fwdDiff m d f n := by
  induction m generalizing f with
  | zero =>
    change (n+d)*f (n+d)-n*f n = (n+1*d)*(f (n+d)-f n)+1*d*f n
    (apply certEq [n,d,f (n+d),f n]; repeat' first | apply certSub | apply certAdd | apply certMul | apply certNeg | exact certConst 0 | exact certVar 0 | exact certVar 1 | exact certVar 2 | exact certVar 3 | exact certVar 4 | exact certVar 5 | exact certVar 6 | exact certVar 7 | exact certVar 8 | exact certVar 9 | exact certVar 10 | exact certVar 11 | exact certConst _ | rfl)
  | succ m ih =>
    let g := fun x => f (x+d)-f x
    have step : fwdDiff (m+1+1) d (fun x => x*f x) n =
        fwdDiff (m+1) d (fun x => x*g x + d*g x + d*f x) n := by
      rw [fwdDiff]
      apply diffCongr
      intro x
      unfold g
      (apply certEq [x,d,f (x+d),f x]; repeat' first | apply certSub | apply certAdd | apply certMul | apply certNeg | exact certConst 0 | exact certVar 0 | exact certVar 1 | exact certVar 2 | exact certVar 3 | exact certVar 4 | exact certVar 5 | exact certVar 6 | exact certVar 7 | exact certVar 8 | exact certVar 9 | exact certVar 10 | exact certVar 11 | exact certConst _ | rfl)
    rw [step, diffLinear, diffLinear _ _ _ _ (fun x => x*g x) g, ih]
    change _ = (n+(Int.ofNat (m+1)+1)*d)*fwdDiff (m+1) d g n +
      (Int.ofNat (m+1)+1)*d*fwdDiff m d g n
    change (n+Int.ofNat (m+1)*d)*fwdDiff (m+1) d g n +
      Int.ofNat (m+1)*d*fwdDiff m d g n + d*fwdDiff (m+1) d g n + d*fwdDiff m d g n = _
    (apply certEq [n,Int.ofNat (m+1),d,fwdDiff (m+1) d g n,fwdDiff m d g n]; repeat' first | apply certSub | apply certAdd | apply certMul | apply certNeg | exact certConst 0 | exact certVar 0 | exact certVar 1 | exact certVar 2 | exact certVar 3 | exact certVar 4 | exact certVar 5 | exact certVar 6 | exact certVar 7 | exact certVar 8 | exact certVar 9 | exact certVar 10 | exact certVar 11 | exact certConst _ | rfl)

private theorem diffPow (m r : Nat) (d n : Int) :
    fwdDiff (m+1) d (fun x => x^(r+1)) n =
    (n+Int.ofNat (m+1)*d)*fwdDiff (m+1) d (fun x => x^r) n +
    Int.ofNat (m+1)*d*fwdDiff m d (fun x => x^r) n := by
  rw [← diffCoord]
  exact diffCongr _ _ _ _ _ (fun x => (powSucc x r).trans (mulC _ _))

theorem fwdDiff_pow_zero_of_lt (m r : Nat) (h : r < m) (d n : Int) :
    fwdDiff m d (fun x => x^r) n = 0 := by
  induction r generalizing m with
  | zero =>
    cases m with
    | zero => cases h
    | succ m =>
      rw [fwdDiff, ← diffZero m d n]
      apply diffCongr
      intro x
      rw [powZero, powZero]
      rfl
  | succ r ih =>
    cases m with
    | zero => cases h
    | succ m =>
      have k := Nat.lt_of_succ_lt_succ h
      rw [diffPow, ih _ (Nat.le.step k), ih _ k, mulZero, mulZero, Int.add_zero]

theorem fwdDiff_pow_self (m : Nat) (d n : Int) :
    fwdDiff m d (fun x => x^m) n = Int.ofNat (Nat.factorial m)*d^m := by
  induction m with
  | zero => rw [fwdDiff, powZero, powZero]; rfl
  | succ m ih =>
    rw [diffPow, fwdDiff_pow_zero_of_lt (m+1) m (Nat.lt_succ_self m), mulZero,
      zeroAdd, ih, Nat.factorial, powSucc]
    change _ = Int.ofNat (m+1)*Int.ofNat (Nat.factorial m)*(d^m*d)
    rw [mulA, mulA, mulL d, mulC d]

structure CubicForm3 where
  c300 : Int
  c030 : Int
  c003 : Int
  c210 : Int
  c201 : Int
  c120 : Int
  c021 : Int
  c102 : Int
  c012 : Int
  c111 : Int

def evalCubic3 (P : CubicForm3) (x y z : Int) : Int :=
  P.c300*(x*x*x) + P.c030*(y*y*y) + P.c003*(z*z*z) +
  P.c210*(x*x*y) + P.c201*(x*x*z) + P.c120*(x*y*y) +
  P.c021*(y*y*z) + P.c102*(x*z*z) + P.c012*(y*z*z) + P.c111*(x*y*z)


private theorem diffAdd (m : Nat) (d n : Int) (f g : Int → Int) :
    fwdDiff m d (fun x => f x + g x) n = fwdDiff m d f n + fwdDiff m d g n := by
  have h := diffLinear m d n 1 f g
  rw [oneMul] at h
  exact (diffCongr m d (fun x => f x + g x) _ n (fun x => congrArg (f x + ·) (oneMul (g x)).symm)).trans h

private theorem thirdStencil (f : Int → Int) :
    fwdDiff 3 1 f 0 = f 3-3*f 2+3*f 1-f 0 := by
  change ((f 3-f 2)-(f 2-f 1))-((f 2-f 1)-(f 1-f 0)) = _
  (apply certEq [f 0,f 1,f 2,f 3]; repeat' first | apply certSub | apply certAdd | apply certMul | apply certNeg | exact certConst 0 | exact certVar 0 | exact certVar 1 | exact certVar 2 | exact certVar 3 | exact certVar 4 | exact certVar 5 | exact certVar 6 | exact certVar 7 | exact certVar 8 | exact certVar 9 | exact certVar 10 | exact certVar 11 | exact certConst _ | rfl)

private theorem thirdMonomial (c x y z a b d : Int) :
    fwdDiff 3 1 (fun t => c*((x+t*a)*(y+t*b)*(z+t*d))) 0 = 6*(c*(a*b*d)) := by
  rw [thirdStencil]
  (apply certEq [c,x,y,z,a,b,d]; repeat' first | apply certSub | apply certAdd | apply certMul | apply certNeg | exact certConst 0 | exact certVar 0 | exact certVar 1 | exact certVar 2 | exact certVar 3 | exact certVar 4 | exact certVar 5 | exact certVar 6 | exact certVar 7 | exact certVar 8 | exact certVar 9 | exact certVar 10 | exact certVar 11 | exact certConst _ | rfl)

theorem cubic_norm_fwdDiff3 (P : CubicForm3) (v0 v1 v2 h0 h1 h2 : Int) :
    fwdDiff 3 1 (fun t => evalCubic3 P (v0+t*h0) (v1+t*h1) (v2+t*h2)) 0 =
    6 * evalCubic3 P h0 h1 h2 := by
  unfold evalCubic3
  repeat rw [diffAdd]
  repeat rw [thirdMonomial]
  repeat rw [mulAdd]

theorem four_term_carry_lock (e0 e1 e2 : Int) (a : e0 = 0 ∨ e0 = 1)
    (b : e1 = 0 ∨ e1 = 1) (c : e2 = 0 ∨ e2 = 1) (h : e0-2*e1+e2 = 0) :
    e0 = e1 ∧ e1 = e2 := by
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> rcases c with rfl|rfl <;>
    first | exact ⟨rfl,rfl⟩ | cases h

private theorem digitZero (a k : Int) (lo : -12 ≤ a) (hi : a ≤ 12)
    (e : a+13*k = 0) : a = 0 ∧ k = 0 := by
  have t : a = 13*(-k) := by
    apply subZero
    rw [show a-13*(-k) = a+13*k by (apply certEq [a,k]; repeat' first | apply certSub | apply certAdd | apply certMul | apply certNeg | exact certConst 0 | exact certVar 0 | exact certVar 1 | exact certVar 2 | exact certVar 3 | exact certVar 4 | exact certVar 5 | exact certVar 6 | exact certVar 7 | exact certVar 8 | exact certVar 9 | exact certVar 10 | exact certVar 11 | exact certConst _ | rfl)]
    exact e
  rcases trich k 0 with h|rfl|h
  · have pos := posSub.mpr h
    rw [show 0-k = -k by (apply certEq [k]; repeat' first | apply certSub | apply certAdd | apply certMul | apply certNeg | exact certConst 0 | exact certVar 0 | exact certVar 1 | exact certVar 2 | exact certVar 3 | exact certVar 4 | exact certVar 5 | exact certVar 6 | exact certVar 7 | exact certVar 8 | exact certVar 9 | exact certVar 10 | exact certVar 11 | exact certConst _ | rfl)] at pos
    have bound : 13 ≤ a := by
      rw [t]
      exact leMul (a := 1) pos (show (0 : Int) ≤ 13 by decide)
    exact False.elim (notBoth (leTrans bound hi) (by decide))
  · rw [mulZero, Int.add_zero] at e
    exact ⟨e,rfl⟩
  · have bound : 13 ≤ -a := by
      rw [t,mulNeg,Int.neg_neg]
      exact leMul (a := 1) h (show (0 : Int) ≤ 13 by decide)
    have u : -a ≤ 12 := by
      apply nnSub.mp
      rw [show 12 - -a = a-(-12) by (apply certEq [a]; repeat' first | apply certSub | apply certAdd | apply certMul | apply certNeg | exact certConst 0 | exact certVar 0 | exact certVar 1 | exact certVar 2 | exact certVar 3 | exact certVar 4 | exact certVar 5 | exact certVar 6 | exact certVar 7 | exact certVar 8 | exact certVar 9 | exact certVar 10 | exact certVar 11 | exact certConst _ | rfl)]
      exact nnSub.mpr lo
    exact False.elim (notBoth (leTrans bound u) (by decide))

theorem four_term_base13_isolation (d1 d2 d3 d4 p : Int)
    (l1 : -12 ≤ d1) (u1 : d1 ≤ 12) (l2 : -12 ≤ d2) (u2 : d2 ≤ 12)
    (l3 : -12 ≤ d3) (u3 : d3 ≤ 12)
    (h : (2197*p) ∣ (d1+13*d2+169*d3+2197*d4)) :
    d1 = 0 ∧ d2 = 0 ∧ d3 = 0 ∧ p ∣ d4 := by
  obtain ⟨k,hk⟩ := h
  have t : d1+13*(d2+13*(d3+13*(d4-p*k))) = 0 := by
    rw [show d1+13*(d2+13*(d3+13*(d4-p*k))) =
      d1+13*d2+169*d3+2197*d4-2197*p*k by (apply certEq [d1,d2,d3,d4,p,k]; repeat' first | apply certSub | apply certAdd | apply certMul | apply certNeg | exact certConst 0 | exact certVar 0 | exact certVar 1 | exact certVar 2 | exact certVar 3 | exact certVar 4 | exact certVar 5 | exact certVar 6 | exact certVar 7 | exact certVar 8 | exact certVar 9 | exact certVar 10 | exact certVar 11 | exact certConst _ | rfl), hk,
      Int.sub_eq_add_neg, addNeg]
  obtain ⟨a,t1⟩ := digitZero _ _ l1 u1 t
  obtain ⟨b,t2⟩ := digitZero _ _ l2 u2 t1
  obtain ⟨c,t3⟩ := digitZero _ _ l3 u3 t2
  exact ⟨a,b,c,k,subZero t3⟩

/-- The sum of squared distances to a fixed point is nonnegative. -/
private theorem distanceSum (x : Int) (xs : List Int) :
    0 ≤ sumSquares xs + Int.ofNat xs.length*(x*x) - 2*x*xs.sum := by
  induction xs with
  | nil =>
    rw [List.sum_nil, sumSquares, List.length_nil, mulZero, show Int.ofNat 0 = 0 from rfl, zeroMul]
    exact reflI _
  | cons a xs ih =>
    rw [List.sum_cons, sumSquares, List.length_cons]
    change 0 ≤ a*a+sumSquares xs + (Int.ofNat xs.length+1)*(x*x) - 2*x*(a+xs.sum)
    rw [show a*a+sumSquares xs + (Int.ofNat xs.length+1)*(x*x) - 2*x*(a+xs.sum) =
      (a-x)*(a-x) + (sumSquares xs + Int.ofNat xs.length*(x*x) - 2*x*xs.sum) by
        (apply certEq [a,x,Int.ofNat xs.length,sumSquares xs,xs.sum]; repeat' first | apply certSub | apply certAdd | apply certMul | apply certNeg | exact certConst 0 | exact certVar 0 | exact certVar 1 | exact certVar 2 | exact certVar 3 | exact certVar 4 | exact certVar 5 | exact certVar 6 | exact certVar 7 | exact certVar 8 | exact certVar 9 | exact certVar 10 | exact certVar 11 | exact certConst _ | rfl)]
    exact nnAdd (sqNN _) ih

theorem cauchy_schwarz_list_sq (xs : List Int) :
    xs.sum * xs.sum ≤ Int.ofNat xs.length * sumSquares xs := by
  induction xs with
  | nil => exact reflI _
  | cons x xs ih =>
    apply nnSub.mp
    rw [List.sum_cons, sumSquares, List.length_cons]
    have gap (n q s : Int) : (n+1)*(x*x+q)-(x+s)*(x+s) =
        (n*q-s*s)+(q+n*(x*x)-2*x*s) := by (apply certEq [n,q,s,x]; repeat' first | apply certSub | apply certAdd | apply certMul | apply certNeg | exact certConst 0 | exact certVar 0 | exact certVar 1 | exact certVar 2 | exact certVar 3 | exact certVar 4 | exact certVar 5 | exact certVar 6 | exact certVar 7 | exact certVar 8 | exact certVar 9 | exact certVar 10 | exact certVar 11 | exact certConst _ | rfl)
    change 0 ≤ (Int.ofNat xs.length+1)*(x*x+sumSquares xs)-(x+xs.sum)*(x+xs.sum)
    rw [gap]
    exact nnAdd (nnSub.mpr ih) (distanceSum x xs)

end ErhTensor
