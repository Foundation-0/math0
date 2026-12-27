import Init

/- Finite sums and elementary arithmetic shared by the two arguments. -/

private theorem distrib (a b c : Nat) : (a+b)*c = a*c+b*c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem assoc (a b c : Nat) : a*b*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, ih, Nat.mul_succ b, Nat.mul_add]

private theorem leftComm (a b c : Nat) : a*(b*c) = b*(a*c) := by
  rw [← assoc, Nat.mul_comm a, assoc]

private theorem subBack {a b : Nat} (h : b ≤ a) : a-b+b = a := by
  induction h with
  | refl => rw [Nat.sub_self,Nat.zero_add]
  | @step n h ih =>
    have p : n.succ-b = (n-b).succ := by
      obtain ⟨k,hk⟩ := Nat.le.dest h
      subst n
      clear ih h
      induction b with
      | zero => rfl
      | succ b hb => rw [Nat.succ_add,Nat.succ_sub_succ,Nat.succ_sub_succ]; exact hb
    rw [p,Nat.succ_add,ih]

private theorem cancel {x y z : Nat} (h : x + z ≤ y + z) : x ≤ y := by
  induction z with
  | zero => exact h
  | succ z ih => exact ih (Nat.le_of_succ_le_succ h)

private theorem cancelEq {x y z : Nat} (h : x + z = y + z) : x = y :=
  Nat.le_antisymm (cancel (Nat.le_of_eq h)) (cancel (Nat.le_of_eq h.symm))

private theorem minus {a b c : Nat} (h : a+b ≤ c) : a ≤ c-b := by
  apply cancel (z := b)
  rw [subBack (Nat.le_trans (Nat.le_add_left b a) h)]
  exact h

private theorem subLe (a b : Nat) : a-b ≤ a := by
  induction b with
  | zero => exact Nat.le_refl _
  | succ b ih =>
    rw [Nat.sub_succ]
    cases h : a-b with
    | zero => exact Nat.zero_le _
    | succ k => rw [h] at ih; exact Nat.le_of_lt ih

local macro "arrange" : tactic => `(tactic|
  (try simp only [-eq_self, Nat.add_zero,Nat.zero_add,Nat.add_assoc,Nat.add_comm,
          Nat.add_left_comm,Nat.mul_zero,Nat.zero_mul,Nat.mul_one,Nat.one_mul,
          distrib,Nat.mul_add,assoc,Nat.mul_comm,leftComm])
  <;> first | rfl | exact Nat.le_refl _ | assumption)

def total {α : Type} (xs : List α) (f : α → Nat) : Nat :=
  match xs with
  | [] => 0
  | x::ys => f x + total ys f

variable {α β : Type}

private theorem mapSum (xs : List α) (g : α → β) (f : β → Nat) :
    total (xs.map g) f = total xs (fun x => f (g x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,total,total,ih]

private theorem appendSum (xs ys : List α) (f : α → Nat) :
    total (xs ++ ys) f = total xs f + total ys f := by
  induction xs with
  | nil => rw [List.nil_append,total,Nat.zero_add]
  | cons x xs ih => rw [List.cons_append,total,total,ih,Nat.add_assoc]

private theorem addSum (xs : List α) (f g : α → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [total,ih,total,total]; arrange

private theorem scale (xs : List α) (k : Nat) (f : α → Nat) :
    total xs (fun x => k * f x) = k * total xs f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [total,ih,total,Nat.mul_add]

private theorem scaleR (xs : List α) (k : Nat) (f : α → Nat) :
    total xs (fun x => f x * k) = total xs f * k := by
  induction xs with
  | nil => exact (Nat.zero_mul k).symm
  | cons x xs ih => rw [total,ih,total,distrib]

private theorem constant (xs : List α) (k : Nat) :
    total xs (fun _ => k) = xs.length * k := by
  induction xs with
  | nil => exact (Nat.zero_mul k).symm
  | cons x xs ih => rw [total,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

private theorem mono (xs : List α) {f g : α → Nat} (h : ∀ x, f x ≤ g x) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.add_le_add (h x) ih

private theorem same (xs : List α) {f g : α → Nat} (h : ∀ x, f x = g x) :
    total xs f = total xs g :=
  Nat.le_antisymm (mono xs (fun x => Nat.le_of_eq (h x)))
    (mono xs (fun x => Nat.le_of_eq (h x).symm))

@[congr] private theorem sumCongr {xs ys : List α} {f g : α → Nat} (e : xs = ys) (h : ∀ x, f x = g x) :
    total xs f = total ys g := by subst ys; exact same xs h

private theorem swap (xs : List α) (ys : List β) (f : α → β → Nat) :
    total xs (fun x => total ys (f x)) = total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil => exact (constant ys 0).symm
  | cons x xs ih =>
    change total ys (f x) + _ = total ys (fun y => f x y + total xs (fun z => f z y))
    rw [ih,addSum]

def checkTo (f : Nat → Bool) : Nat → Bool
  | 0 => f 0
  | n+1 => f (n+1) && checkTo f n

private theorem checkElt (f : Nat → Bool) (n i : Nat) (h : checkTo f n = true)
    (e : i ≤ n) : f i = true := by
  induction n with
  | zero => rw [Nat.eq_zero_of_le_zero e]; exact h
  | succ n ih =>
    have d : f (n+1) = true ∧ checkTo f n = true := by
      change (f (n+1) && checkTo f n) = true at h
      cases a' : f (n+1) <;> cases b' : checkTo f n <;> rw [a',b'] at h <;>
        first | exact ⟨rfl,rfl⟩ | contradiction
    cases Nat.eq_or_lt_of_le e with
    | inl u => rw [u]; exact d.1
    | inr u => exact ih d.2 (Nat.le_of_lt_succ u)

private theorem splitAtMem {u : α} {cs : List α} (h : u ∈ cs) :
    ∃ ds : List α, ∀ f : α → Nat, total cs f = f u + total ds f := by
  induction h with
  | head xs => exact ⟨xs,fun _ => rfl⟩
  | @tail v xs _ ih =>
    obtain ⟨ds,g⟩ := ih
    exact ⟨v::ds,fun f => by rw [total,g,total,Nat.add_left_comm]⟩

private theorem hasTerm {cs : List α} {f : α → Nat} (h : 1 ≤ total cs f) :
    ∃ u, u ∈ cs ∧ 1 ≤ f u := by
  induction cs with
  | nil => exact False.elim (Nat.not_succ_le_self _ h)
  | cons u cs ih =>
    cases Nat.lt_or_ge 0 (f u) with
    | inl p => exact ⟨u,.head _,p⟩
    | inr p =>
      rw [total,Nat.eq_zero_of_le_zero p,Nat.zero_add] at h
      obtain ⟨v,hv,g⟩ := ih h
      exact ⟨v,.tail _ hv,g⟩

private theorem boundSum (cs : List α) (f g : α → Nat) (h : ∀ u, u ∈ cs → f u ≤ g u) :
    total cs f ≤ total cs g := by
  induction cs with
  | nil => exact Nat.le_refl _
  | cons u cs ih => exact Nat.add_le_add (h u (.head _)) (ih (fun v e => h v (.tail _ e)))

/- Mixed Hamming spaces. The two entries of a profile count all changes
   and changes in ternary positions, respectively. -/
namespace Mixed

inductive Shape where
  | endPt
  | two (s : Shape)
  | three (s : Shape)

inductive Digit where
  | a | b | c

open Shape Digit

@[reducible] def Word : Shape → Type
  | endPt => Unit
  | two s => Bool × Word s
  | three s => Digit × Word s

def deg : Shape → Nat
  | endPt => 0
  | two s => deg s + 1
  | three s => deg s + 2

def size : Shape → Nat
  | endPt => 1
  | two s => size s * 2
  | three s => size s * 3

private def diff2 : Bool → Bool → Nat
  | true, true | false, false => 0
  | true, false | false, true => 1

private def diff3 : Digit → Digit → Nat
  | a,a | b,b | c,c => 0
  | a,b | a,c | b,a | b,c | c,a | c,b => 1

def dist : (s : Shape) → Word s → Word s → Nat
  | endPt => fun _ _ => 0
  | two s => fun x y => dist s x.2 y.2 + diff2 x.1 y.1
  | three s => fun x y => dist s x.2 y.2 + diff3 x.1 y.1

def ternary : (s : Shape) → Word s → Word s → Nat
  | endPt => fun _ _ => 0
  | two s => fun x y => ternary s x.2 y.2
  | three s => fun x y => ternary s x.2 y.2 + diff3 x.1 y.1

private def points : (s : Shape) → List (Word s)
  | endPt => [()]
  | two s => (points s).map (Prod.mk false) ++ (points s).map (Prod.mk true)
  | three s => (points s).map (Prod.mk a) ++ (points s).map (Prod.mk b) ++ (points s).map (Prod.mk c)

private def near : (s : Shape) → Word s → List (Word s)
  | endPt, _ => []
  | two s, (i,x) => (!i,x) :: (near s x).map (Prod.mk i)
  | three s, (a,x) => (b,x) :: (c,x) :: (near s x).map (Prod.mk a)
  | three s, (b,x) => (c,x) :: (a,x) :: (near s x).map (Prod.mk b)
  | three s, (c,x) => (a,x) :: (b,x) :: (near s x).map (Prod.mk c)

private theorem lenMap (xs : List α) (g : α → β) : (xs.map g).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,List.length_cons,ih]; rfl

private theorem lenApp (xs ys : List α) : (xs ++ ys).length = xs.length + ys.length := by
  induction xs with
  | nil => rw [List.nil_append,List.length_nil,Nat.zero_add]
  | cons x xs ih => rw [List.cons_append,List.length_cons,ih,List.length_cons,Nat.succ_add]

private theorem pointCount (s : Shape) : (points s).length = size s := by
  induction s with
  | endPt => rfl
  | two s ih | three s ih =>
    simp only [-eq_self,Word,points,lenApp,lenMap,ih,size,
        Nat.mul_succ,Nat.mul_zero,Nat.zero_add]
    rfl

private theorem degree (s : Shape) (x : Word s) : (near s x).length = deg s := by
  induction s with
  | endPt => rfl
  | two s ih | three s ih =>
    obtain ⟨i,y⟩ := x
    cases i <;> simp only [-eq_self,Word,near,List.length_cons,lenMap,ih,deg] <;> rfl

private theorem rot (xs : List α) (f g : α → Nat) :
    total xs (fun x => f x * g x) = total xs (fun x => g x * f x) :=
  same xs (fun _ => Nat.mul_comm _ _)

private theorem trans2 (u v w x : Nat) : (u+v)+(w+x)=(w+v)+(u+x) := by arrange
private theorem trans3 (i j k l m n o p q : Nat) :
    i+(j+k)+(l+(m+n))+(o+(p+q)) = m+(o+k)+(p+(i+n))+(j+(l+q)) := by arrange

private theorem layerFalse (s : Shape) (f g : Word (two s) → Nat) :
    total (points s) (fun x => f (false,x) * total (near (two s) (false,x)) g) =
    total (points s) (fun x => f (false,x) * g (true,x)) + (total (points s) (fun x => f (false,x) * total (near s x) (fun y => g (false,y)))) := by
  repeat rw [← addSum]
  apply same
  intro x
  simp only [-eq_self, near,total,mapSum,Nat.mul_add,Bool.not_false]
  rfl

private theorem layerTrue (s : Shape) (f g : Word (two s) → Nat) :
    total (points s) (fun x => f (true,x) * total (near (two s) (true,x)) g) =
    total (points s) (fun x => f (true,x) * g (false,x)) + (total (points s) (fun x => f (true,x) * total (near s x) (fun y => g (true,y)))) := by
  repeat rw [← addSum]
  apply same
  intro x
  simp only [-eq_self, near,total,mapSum,Nat.mul_add,Bool.not_true]
  rfl

private theorem layera (s : Shape) (f g : Word (three s) → Nat) :
    total (points s) (fun x => f (a,x) * total (near (three s) (a,x)) g) =
    total (points s) (fun x => f (a,x) * g (b,x)) + (total (points s) (fun x => f (a,x) * g (c,x)) + (total (points s) (fun x => f (a,x) * total (near s x) (fun y => g (a,y))))) := by
  repeat rw [← addSum]
  apply same
  intro x
  simp only [-eq_self, near,total,mapSum,Nat.mul_add]
  rfl

private theorem layerb (s : Shape) (f g : Word (three s) → Nat) :
    total (points s) (fun x => f (b,x) * total (near (three s) (b,x)) g) =
    total (points s) (fun x => f (b,x) * g (c,x)) + (total (points s) (fun x => f (b,x) * g (a,x)) + (total (points s) (fun x => f (b,x) * total (near s x) (fun y => g (b,y))))) := by
  repeat rw [← addSum]
  apply same
  intro x
  simp only [-eq_self, near,total,mapSum,Nat.mul_add]
  rfl

private theorem layerc (s : Shape) (f g : Word (three s) → Nat) :
    total (points s) (fun x => f (c,x) * total (near (three s) (c,x)) g) =
    total (points s) (fun x => f (c,x) * g (a,x)) + (total (points s) (fun x => f (c,x) * g (b,x)) + (total (points s) (fun x => f (c,x) * total (near s x) (fun y => g (c,y))))) := by
  repeat rw [← addSum]
  apply same
  intro x
  simp only [-eq_self, near,total,mapSum,Nat.mul_add]
  rfl

private theorem handshake (s : Shape) (f g : Word s → Nat) :
    total (points s) (fun x => f x * total (near s x) g) =
    total (points s) (fun x => g x * total (near s x) f) := by
  induction s with
  | endPt => rfl
  | two s ih =>
    simp only [-eq_self,points,appendSum,mapSum,layerFalse,layerTrue]
    rw [ih (fun x => f (false,x)) (fun x => g (false,x))]
    rw [rot (points s) (fun x => f (false,x)) (fun x => g (true,x))]
    rw [ih (fun x => f (true,x)) (fun x => g (true,x))]
    rw [rot (points s) (fun x => f (true,x)) (fun x => g (false,x))]
    exact trans2 _ _ _ _
  | three s ih =>
    simp only [-eq_self,points,appendSum,mapSum,layera,layerb,layerc]
    rw [ih (fun x => f (a,x)) (fun x => g (a,x))]
    rw [rot (points s) (fun x => f (a,x)) (fun x => g (b,x))]
    rw [rot (points s) (fun x => f (a,x)) (fun x => g (c,x))]
    rw [ih (fun x => f (b,x)) (fun x => g (b,x))]
    rw [rot (points s) (fun x => f (b,x)) (fun x => g (a,x))]
    rw [rot (points s) (fun x => f (b,x)) (fun x => g (c,x))]
    rw [ih (fun x => f (c,x)) (fun x => g (c,x))]
    rw [rot (points s) (fun x => f (c,x)) (fun x => g (a,x))]
    rw [rot (points s) (fun x => f (c,x)) (fun x => g (b,x))]
    exact trans3 _ _ _ _ _ _ _ _ _

private theorem subset (s : Shape) (x y : Word s) : ternary s x y ≤ dist s x y := by
  induction s with
  | endPt => exact Nat.le_refl _
  | two s ih => exact Nat.le_trans (ih x.2 y.2) (Nat.le_add_right _ _)
  | three s ih => exact Nat.add_le_add_right (ih x.2 y.2) _

private theorem predShift (d : Nat) (f : Nat → Nat) :
    d * f (d-1+1) = d * f d := by
  cases d with
  | zero => rw [Nat.zero_mul,Nat.zero_mul]
  | succ d => rfl

private theorem bridge {x y z u v : Nat} (h : x+y=z) (p : u+z=v+(x+y)) : u=v :=
  cancelEq (p.trans (congrArg (v+·) h))

private theorem layerStep1eq0 (d i D A B C z : Nat)
    (h : z+(d+i)*B = D*B+i*A+d*C) :
    B+z + (d+i)*B = (D+1)*B+i*A+d*C := by
  apply bridge h
  arrange

private theorem layerStep1ne0 (d i D A B C z : Nat)
    (h : z+(d+i)*B = D*B+i*A+d*C) :
    C+z + ((d+1)+i)*B = (D+1)*B+i*A+(d+1)*C := by
  apply bridge h
  arrange

private theorem layerStep2eq0 (d i D A B C z : Nat)
    (h : z+(d+i)*B = D*B+i*A+d*C) :
    B+(B+z) + (d+i)*B = (D+1+1)*B+i*A+d*C := by
  apply bridge h
  arrange

private theorem layerStep2ne0 (d i D A B C z : Nat)
    (h : z+(d+i)*B = D*B+i*A+d*C) :
    C+(A+z) + ((d+1)+(i+1))*B = (D+1+1)*B+(i+1)*A+(d+1)*C := by
  apply bridge h
  arrange

private theorem layerStep2ne1 (d i D A B C z : Nat)
    (h : z+(d+i)*B = D*B+i*A+d*C) :
    A+(C+z) + ((d+1)+(i+1))*B = (D+1+1)*B+(i+1)*A+(d+1)*C := by
  apply bridge h
  arrange

private theorem radial (s : Shape) (x y : Word s) (f : Nat → Nat) :
    let d := dist s x y
    let i := ternary s x y
    total (near s x) (fun z => f (dist s z y)) + (d+i)*f (d+1) =
      deg s * f (d+1) + i*f d + d*f (d-1) := by
  induction s generalizing f with
  | endPt =>
    change 0 + 0*_ = 0*_ + 0*_ + 0*_
    rw [Nat.zero_mul,Nat.zero_mul,Nat.zero_mul]
  | two s ih | three s ih =>
    obtain ⟨u,x⟩ := x
    obtain ⟨v,y⟩ := y
    have e := ih x y f
    have m := ih x y (fun d => f (d+1))
    dsimp only at e m
    rw [predShift] at m
    cases u <;> cases v <;>
      simp only [-eq_self,dist,ternary,near,total,mapSum,deg,Bool.not_false,Bool.not_true,
        diff2,diff3,Nat.add_zero,Nat.succ_sub_one]
    all_goals
      first
      | exact layerStep1eq0 _ _ _ _ _ _ _ e
      | exact layerStep1ne0 _ _ _ _ _ _ _ m
      | exact layerStep2eq0 _ _ _ _ _ _ _ e
      | exact layerStep2ne0 _ _ _ _ _ _ _ m
      | exact layerStep2ne1 _ _ _ _ _ _ _ m

private def Block (p q u v : Nat) := p < u ∨ q < v ∨ (p ≤ u ∧ q ≤ v)

private theorem liftBlock {p q u v : Nat} (h : Block p q u v) (k l : Nat) :
    Block (p+k) (q+l) (u+k) (v+l) := by
  cases h with
  | inl e => exact Or.inl (Nat.add_lt_add_right e k)
  | inr h =>
    cases h with
    | inl e => exact Or.inr (Or.inl (Nat.add_lt_add_right e l))
    | inr e => exact Or.inr (Or.inr ⟨Nat.add_le_add_right e.1 k,Nat.add_le_add_right e.2 l⟩)

private theorem idDist (s : Shape) (x : Word s) : dist s x x = 0 := by
  induction s with
  | endPt => rfl
  | two s ih | three s ih =>
    obtain ⟨i,x⟩ := x
    cases i <;> rw [dist] <;> exact ih x

private theorem triangle (s : Shape) (x y z : Word s) :
    dist s z y ≤ dist s x y + dist s z x := by
  induction s with
  | endPt => exact Nat.le_refl _
  | two s ih | three s ih =>
    obtain ⟨i,x⟩ := x
    obtain ⟨j,y⟩ := y
    obtain ⟨k,z⟩ := z
    simp only [dist]; rw [Nat.add_assoc,Nat.add_left_comm _ (dist s z x),← Nat.add_assoc]
    apply Nat.add_le_add (ih x y z)
    cases i <;> cases j <;> cases k <;> decide

/- In every ternary position where u differs from x, one additional move
   is excluded beyond the inward moves towards v. If they differ in the
   same position, one move goes inward and the other touches both balls. -/
private theorem duo (s : Shape) (x u v : Word s) (f : Word s → Nat)
    (h : ∀ z, dist s z x ≤ 1 →
      Block (dist s z u) (dist s z v) (dist s x u) (dist s x v) → 1 ≤ f z) :
    dist s x v + ternary s x u ≤ total (near s x) f := by
  induction s with
  | endPt => exact Nat.le_refl _
  | two s ih =>
    obtain ⟨i,x⟩ := x
    obtain ⟨j,u⟩ := u
    obtain ⟨k,v⟩ := v
    have t := ih x u v (fun z => f (i,z)) (fun z hz g =>
      h (i,z) (by rw [dist]; cases i <;> exact hz) (liftBlock g (diff2 i j) (diff2 i k)))
    have top : diff2 i k ≤ f (!i,x) := by
      cases i <;> cases k
      · exact Nat.zero_le _
      · exact h _ (by rw [dist]; dsimp; rw [idDist]; decide)
          (Or.inr (Or.inl (Nat.lt_succ_self (dist s x v))))
      · exact h _ (by rw [dist]; dsimp; rw [idDist]; decide)
          (Or.inr (Or.inl (Nat.lt_succ_self (dist s x v))))
      · exact Nat.zero_le _
    rw [near,total,mapSum,dist,ternary,Nat.add_right_comm,Nat.add_comm _ (diff2 _ _)]
    exact Nat.add_le_add top t
  | three s ih =>
    obtain ⟨i,x⟩ := x
    obtain ⟨j,u⟩ := u
    obtain ⟨k,v⟩ := v
    have t := ih x u v (fun z => f (i,z)) (fun z hz g =>
      h (i,z) (by rw [dist]; cases i <;> exact hz) (liftBlock g (diff3 i j) (diff3 i k)))
    have top (l : Digit) (hl : Block (diff3 l j) (diff3 l k) (diff3 i j) (diff3 i k)) :
        1 ≤ f (l,x) := by
      apply h (l,x)
      · rw [dist]; dsimp; rw [idDist]; cases l <;> cases i <;> decide
      · simp only [dist,Nat.add_comm (dist s x u),Nat.add_comm (dist s x v)]
        exact liftBlock hl _ _
    rw [dist,ternary]
    change (dist s x v + diff3 i k) + (ternary s x u + diff3 i j) ≤ _
    rw [Nat.add_assoc,Nat.add_left_comm (diff3 _ _),← Nat.add_assoc,Nat.add_comm]
    cases i <;> rw [near,total,total,mapSum,← Nat.add_assoc (f _) (f _)] <;> apply Nat.add_le_add _ t
    all_goals
      cases j <;> cases k <;>
        first
        | exact Nat.zero_le _
        | exact Nat.add_le_add (top _ (by unfold Block; decide)) (top _ (by unfold Block; decide))
        | exact Nat.le_trans (top _ (by unfold Block; decide)) (Nat.le_add_right _ _)
        | exact Nat.le_trans (top _ (by unfold Block; decide)) (Nat.le_add_left _ _)

/-- A code is a list of centres. Repetitions are allowed. -/
def Covers (s : Shape) (r : Nat) (cs : List (Word s)) : Prop :=
  ∀ x, ∃ u, u ∈ cs ∧ dist s x u ≤ r

private def ball (r d : Nat) := if d ≤ r then 1 else 0
private def hits (s : Shape) (r : Nat) (cs : List (Word s)) (x : Word s) :=
  total cs (fun u => ball r (dist s x u))

private def blocked (s : Shape) (r : Nat) (cs : List (Word s)) (x : Word s) :=
  if hits s r cs x = 1 ∧ total cs (fun u => if dist s x u < r then 1 else 0) = 0
  then 0 else 1

private def extra (s : Shape) (r : Nat) (cs : List (Word s)) (x : Word s) :=
  hits s r cs x - 1

def fee (D r k i : Nat) : Nat := min (k+i) (2 * ((r+i+(r+1)*((D-i)/(r+1)))-D))

private def charge (s : Shape) (r k : Nat) (x u : Word s) :=
  if dist s x u = r then fee (deg s) r k (ternary s x u) else 0

private def test (D r k i : Nat) : Bool :=
  let a := r+i+(r+1)*((D-i)/(r+1))
  decide (fee D r k i ≤ k+i ∧ a < D+(r+1) ∧ fee D r k i + 2*D ≤ 2*a)

def valid (D r k : Nat) := checkTo (test D r k) r

private theorem tariff {D r k i : Nat} (h : valid D r k = true) (hi : i ≤ r) :
    fee D r k i ≤ k+i ∧ ∀ j, D ≤ r+i+(r+1)*j → fee D r k i + 2*D ≤ 2*(r+i+(r+1)*j) := by
  let n := (D-i)/(r+1)
  have H : fee D r k i ≤ k+i ∧ r+i+(r+1)*n < D+(r+1) ∧
      fee D r k i + 2*D ≤ 2*(r+i+(r+1)*n) :=
    of_decide_eq_true (checkElt _ _ _ h hi)
  refine ⟨H.1,fun j hj => Nat.le_trans H.2.2 (Nat.mul_le_mul_left 2
    (Nat.add_le_add_left (Nat.mul_le_mul_left (r+1) ?_) _))⟩
  apply Nat.le_of_not_lt
  intro hjn
  have p := Nat.add_le_add_left (Nat.mul_le_mul_left (r+1) (Nat.succ_le_of_lt hjn)) (r+i)
  rw [Nat.mul_succ,← Nat.add_assoc] at p
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.add_le_add_right hj _) p) H.2.1

private theorem noBall {r d : Nat} (h : r < d) : ball r d = 0 :=
  ite_eq_right (Nat.not_le_of_gt h)

private theorem inBall {r d : Nat} (h : d ≤ r) : ball r d = 1 := ite_eq_left h

private theorem ofBall {r d : Nat} (h : 1 ≤ ball r d) : d ≤ r := by
  apply Nat.le_of_not_lt
  intro e
  rw [noBall e] at h
  exact Nat.not_succ_le_self _ h

variable {s : Shape} {cs : List (Word s)} {r k : Nat}

private theorem positive (h : Covers s r cs) (x : Word s) : 1 ≤ hits s r cs x := by
  obtain ⟨u,hu,g⟩ := h x
  obtain ⟨ds,p⟩ := splitAtMem hu
  unfold hits
  rw [p,inBall g]
  exact Nat.le_add_right _ _

private theorem exactHits (h : Covers s r cs) (x : Word s) :
    extra s r cs x + 1 = hits s r cs x := subBack (positive h x)

/- A boundary centre contributes r+i incident neighbours. Each external
   centre contributes either zero or r+1. -/
private theorem shell (x u : Word s) (d : dist s x u = r) :
    total (near s x) (fun z => ball r (dist s z u)) = r + ternary s x u := by
  have t := radial s x u (ball r)
  dsimp only at t
  rw [d,noBall (Nat.lt_succ_self r),inBall (Nat.le_refl r),inBall (subLe r 1)] at t
  rw [Nat.mul_zero,Nat.add_zero,Nat.mul_zero,Nat.zero_add,Nat.mul_one,Nat.mul_one,
    Nat.add_comm (ternary _ _ _)] at t
  exact t

private theorem outer (x u : Word s) (d : r < dist s x u) :
    ∃ j, total (near s x) (fun z => ball r (dist s z u)) = (r+1)*j := by
  have t := radial s x u (ball r)
  dsimp only at t
  rw [noBall (Nat.lt_trans d (Nat.lt_succ_self _)),noBall d,Nat.mul_zero,Nat.add_zero,
      Nat.mul_zero,Nat.mul_zero,Nat.zero_add] at t
  cases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt d) with
  | inl e =>
    refine ⟨1, t.trans ?_⟩
    rw [← e,Nat.succ_sub_one,inBall (Nat.le_refl _)]
  | inr e =>
    refine ⟨0,t.trans ?_⟩
    have a' : r+1 ≤ dist s x u - 1 := minus e
    rw [noBall a',Nat.mul_zero,Nat.mul_zero]

private theorem outside (x : Word s) (e : hits s r cs x = 0) :
    total cs (charge s r k x) = 0 ∧
    ∃ j, total (near s x) (hits s r cs) = (r+1)*j := by
  induction cs with
  | nil =>
    refine ⟨rfl,0,?_⟩
    exact constant (near s x) 0
  | cons u cs ih =>
    change ball r (dist s x u) + hits s r cs x = 0 at e
    have d : r < dist s x u := by
      apply Nat.lt_of_not_ge
      intro h
      rw [inBall h] at e
      exact Nat.not_succ_le_self 0 (Nat.le_of_add_right_le (Nat.le_of_eq e))
    rw [noBall d,Nat.zero_add] at e
    obtain ⟨g,j,q⟩ := ih e
    obtain ⟨l,v⟩ := outer x u d
    constructor
    · rw [total,g,Nat.add_zero,charge,ite_eq_right (Nat.ne_of_gt d)]
    · refine ⟨l+j,?_⟩
      change total (near s x) (fun z => ball r (dist s z u) + hits s r cs z) = _
      rw [addSum,v,q,Nat.mul_add]

private theorem single (h : Covers s r cs) (ok : valid (deg s) r k = true)
    (x : Word s) (one : hits s r cs x = 1) :
    total cs (charge s r k x) ≤ 2 * total (near s x) (extra s r cs) ∧
    (blocked s r cs x = 0 ∨ total cs (charge s r k x) = 0) := by
  obtain ⟨u,hu,hd⟩ := h x
  obtain ⟨ds,g⟩ := splitAtMem hu
  have e : hits s r ds x = 0 := by
    unfold hits at one ⊢
    rw [g,inBall hd,Nat.add_comm] at one
    exact cancelEq (z := 1) one
  obtain ⟨free,j,w⟩ := outside (k := k) x e
  rw [g,free,Nat.add_zero,charge]
  cases Nat.eq_or_lt_of_le hd with
  | inr p =>
    rw [ite_eq_right (Nat.ne_of_lt p)]
    exact ⟨Nat.zero_le _,Or.inr rfl⟩
  | inl p =>
    rw [ite_eq_left p]
    have identity : total (near s x) (extra s r cs) + deg s =
        r + ternary s x u + (r+1)*j := by
      have a' := same (near s x) (fun z => (exactHits h z).trans
        (g (fun c' => ball r (dist s z c'))))
      change total (near s x) (fun z => extra s r cs z + 1) =
        total (near s x) (fun z => ball r (dist s z u) + hits s r ds z) at a'
      rw [addSum,constant,Nat.mul_one,degree,addSum,shell x u p,w] at a'
      exact a'
    have cert := (tariff ok (Nat.le_trans (subset s x u) hd)).2 j
      (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq identity))
    rw [← identity,Nat.mul_add] at cert
    refine ⟨cancel cert,Or.inl (ite_eq_left ⟨one,?_⟩)⟩
    rw [g,p,ite_eq_right (Nat.lt_irrefl _),Nat.zero_add]
    apply Nat.eq_zero_of_le_zero
    refine Nat.le_trans (m := hits s r ds x) (mono ds ?_) (Nat.le_of_eq e)
    intro v
    cases Nat.lt_or_ge (dist s x v) r with
    | inl f => rw [ite_eq_left f,inBall (Nat.le_of_lt f)]; exact Nat.le_refl _
    | inr f => rw [ite_eq_right (Nat.not_lt_of_ge f)]; exact Nat.zero_le _

private theorem pairCount (x u v : Word s) (hu : dist s x u = r) (hv : dist s x v ≤ r)
    (ds : List (Word s)) (p : ∀ f : Word s → Nat, total cs f = f u + (f v + total ds f)) :
    r + ternary s x u ≤ total (near s x) (blocked s r cs) := by
  have H (z : Word s) (g : Block (dist s z u) (dist s z v) r r) :
      1 ≤ blocked s r cs z := by
    unfold blocked
    apply Nat.le_of_eq
    symm
    apply ite_eq_right
    rintro ⟨h1,h2⟩
    unfold hits at h1
    rw [p] at h1 h2
    cases g with
    | inl a' =>
      rw [ite_eq_left a'] at h2
      exact Nat.not_succ_le_self _ (Nat.le_of_add_right_le (Nat.le_of_eq h2))
    | inr g =>
      cases g with
      | inl b' =>
        rw [ite_eq_left b',Nat.add_comm] at h2
        exact Nat.not_succ_le_self _ (Nat.le_of_add_right_le
          (Nat.le_of_add_right_le (Nat.le_of_eq h2)))
      | inr h' =>
        rw [inBall h'.1,inBall h'.2,← Nat.add_assoc] at h1
        exact Nat.not_succ_le_self 1 (Nat.le_of_add_right_le (Nat.le_of_eq h1))
  cases Nat.eq_or_lt_of_le hv with
  | inl e =>
    conv => lhs; rw [← e]
    apply duo s x u v
    intro z _ g
    rw [hu,e] at g
    exact H z g
  | inr e =>
    conv => lhs; rw [← hu]
    apply duo s x u u
    intro z hz g
    rw [hu] at g
    have w := Nat.le_trans (triangle s x v z)
      (Nat.le_trans (Nat.add_le_add_left hz _) (Nat.succ_le_of_lt e))
    apply H z
    cases g with
    | inl j => exact Or.inl j
    | inr g =>
      cases g with
      | inl j => exact Or.inl j
      | inr a' => exact Or.inr (Or.inr ⟨a'.1,w⟩)

private theorem multi (hr : r ≤ deg s) (ok : valid (deg s) r k = true) (x : Word s)
    (many : 2 ≤ hits s r cs x) :
    total cs (charge s r k x) + 2 * extra s r cs x * r ≤
      2 * extra s r cs x * (k + total (near s x) (blocked s r cs)) := by
  let B := total (near s x) (blocked s r cs)
  have each (u : Word s) (hu : u ∈ cs) (d : dist s x u ≤ r) :
      r ≤ B ∧ (dist s x u = r → r + ternary s x u ≤ B) := by
    obtain ⟨ds,g⟩ := splitAtMem hu
    have l : 1 ≤ hits s r ds x := by
      unfold hits at many
      rw [g,inBall d,Nat.add_comm] at many
      exact Nat.le_of_succ_le_succ many
    obtain ⟨v,hv,hq⟩ := hasTerm l
    obtain ⟨es,w⟩ := splitAtMem hv
    have dv := ofBall hq
    have a' (p : dist s x u = r) : r + ternary s x u ≤ B :=
      pairCount x u v p dv es (fun f => by rw [g,w])
    refine ⟨?_,a'⟩
    cases Nat.eq_or_lt_of_le d with
    | inl p => exact Nat.le_trans (Nat.le_add_right _ _) (a' p)
    | inr p =>
      cases Nat.eq_or_lt_of_le dv with
      | inl q =>
        exact Nat.le_trans (Nat.le_add_right _ _)
          (pairCount x v u q d es (fun f => by rw [g,w,Nat.add_left_comm]))
      | inr q =>
        have rad := radial s x x (ball 1)
        dsimp only at rad
        rw [idDist,Nat.eq_zero_of_le_zero (Nat.le_trans (subset s x x)
          (Nat.le_of_eq (idDist s x))),Nat.zero_add,Nat.zero_mul,Nat.add_zero,Nat.zero_mul,
          Nat.add_zero,inBall (Nat.le_refl 1),Nat.mul_one] at rad
        apply Nat.le_trans hr
        rw [← rad]
        apply mono
        intro z
        cases Nat.lt_or_ge 1 (dist s z x) with
        | inl far => rw [noBall far]; exact Nat.zero_le _
        | inr close =>
          have hu' := Nat.le_trans (triangle s x u z)
            (Nat.le_trans (Nat.add_le_add_left close _) (Nat.succ_le_of_lt p))
          have hv' := Nat.le_trans (triangle s x v z)
            (Nat.le_trans (Nat.add_le_add_left close _) (Nat.succ_le_of_lt q))
          rw [inBall close,blocked,ite_eq_right]
          · exact Nat.le_refl _
          · intro a
            have z1 := a.1
            unfold hits at z1
            rw [g,w,inBall hu',inBall hv',← Nat.add_assoc] at z1
            exact Nat.not_succ_le_self 1 (Nat.le_of_add_right_le (Nat.le_of_eq z1))
  obtain ⟨u,hu,hit⟩ := hasTerm (Nat.le_trans (by decide : 1 ≤ 2) many)
  have hb := (each u hu (ofBall hit)).1
  have hB : r ≤ k+B := Nat.le_trans hb (Nat.le_add_left _ _)
  have L : total cs (charge s r k x) ≤ hits s r cs x * (k+B-r) := by
    unfold hits
    rw [← scaleR]
    apply boundSum
    intro c' hc
    unfold charge
    cases Nat.lt_trichotomy (dist s x c') r with
    | inl p => rw [ite_eq_right (Nat.ne_of_lt p)]; exact Nat.zero_le _
    | inr q =>
      cases q with
      | inr p => rw [ite_eq_right (Nat.ne_of_gt p)]; exact Nat.zero_le _
      | inl p =>
        have d := Nat.le_of_eq p
        rw [ite_eq_left p,inBall d,Nat.one_mul]
        apply minus
        apply Nat.le_trans (Nat.add_le_add_right (tariff ok (Nat.le_trans (subset s x c') d)).1 r)
        rw [Nat.add_assoc,Nat.add_comm _ r]
        exact Nat.add_le_add_left ((each c' hc d).2 p) _
  have e : extra s r cs x + 1 = hits s r cs x := subBack (Nat.le_trans (by decide : 1 ≤ 2) many)
  have ml : hits s r cs x ≤ 2 * extra s r cs x := by
    rw [← e] at many ⊢
    rw [show (2:Nat) = 1+1 from rfl,distrib,Nat.one_mul]
    exact Nat.add_le_add_left (Nat.le_of_succ_le_succ many) _
  apply Nat.le_trans (Nat.add_le_add_right (Nat.le_trans L (Nat.mul_le_mul_right _ ml)) _)
  rw [← Nat.mul_add,subBack hB]
  exact Nat.le_refl _

private theorem localBound (h : Covers s r cs) (hr : r ≤ deg s)
    (ok : valid (deg s) r k = true) (x : Word s) :
    total cs (charge s r k x) + 2 * extra s r cs x * r +
      2 * (blocked s r cs x * total (near s x) (extra s r cs)) ≤
    2 * total (near s x) (extra s r cs) + 2 * extra s r cs x * k +
      2 * (extra s r cs x * total (near s x) (blocked s r cs)) := by
  cases Nat.eq_or_lt_of_le (positive h x) with
  | inl e =>
    obtain ⟨q,g⟩ := single h ok x e.symm
    have z : extra s r cs x = 0 := by unfold extra; rw [← e]
    rw [z,Nat.mul_zero,Nat.zero_mul,Nat.zero_mul,Nat.zero_mul,Nat.mul_zero,
        Nat.add_zero,Nat.add_zero]
    cases g with
    | inl g => rw [g,Nat.zero_mul,Nat.mul_zero,Nat.add_zero]; exact q
    | inr g =>
      have b' : blocked s r cs x ≤ 1 := by
        unfold blocked
        split
        · exact Nat.zero_le _
        · exact Nat.le_refl _
      rw [g,Nat.zero_add]
      exact Nat.mul_le_mul_left _ (Nat.le_trans (Nat.mul_le_mul_right _ b')
        (Nat.le_of_eq (Nat.one_mul _)))
  | inr e =>
    have b' : blocked s r cs x = 1 :=
      ite_eq_right (fun t => Nat.ne_of_gt e t.1)
    have p := multi hr ok x e
    rw [Nat.mul_add,assoc 2 _ (total _ _)] at p
    rw [b',Nat.one_mul,Nat.add_comm _ (2 * total (near s x) (extra s r cs)),Nat.add_assoc
      (2 * total (near s x) (extra s r cs))]
    exact Nat.add_le_add_left p _

private theorem countEdges (s : Shape) (f : Word s → Nat) :
    total (points s) (fun x => total (near s x) f) = total (points s) f * deg s := by
  have g := handshake s (fun _ => 1) f
  have hl := same (points s) (g := fun x => total (near s x) f)
    (fun x => Nat.one_mul (total (near s x) f))
  have hr : total (points s) (fun x => f x * total (near s x) (fun _ => 1)) =
      total (points s) (fun x => f x * deg s) :=
    same _ (fun x => by rw [constant,Nat.mul_one,degree])
  exact hl.symm.trans (g.trans (hr.trans (scaleR _ _ f)))

private theorem accounting (h : Covers s r cs) (hr : r ≤ deg s)
    (ok : valid (deg s) r k = true) :
    total (points s) (fun x => total cs (charge s r k x)) ≤
      (2 * total (points s) (extra s r cs)) * (deg s + k - r) := by
  have p := mono (points s) (localBound h hr ok)
  rw [addSum,addSum,scaleR,scale,scale,handshake,addSum,addSum,scale,countEdges,scaleR,
      scale,scale] at p
  have z := cancel p
  rw [← assoc,← Nat.mul_add] at z
  apply cancel (z := 2 * total (points s) (extra s r cs) * r)
  rw [← Nat.mul_add,subBack (Nat.le_trans hr (Nat.le_add_right _ _))]
  exact z

/- Eliminate one digit at a time. A branch beyond radius r contributes zero. -/
private def step (r l : Nat) (f : Nat → Nat → Nat) (d i : Nat) :=
  if d ≤ r then f d i + l*f (d+1) (i+(l-1)) else 0

private def mass (r : Nat) : Shape → (Nat → Nat → Nat) → Nat
  | endPt, f => f 0 0
  | two s, f => mass r s (step r 1 f)
  | three s, f => mass r s (step r 2 f)

private theorem stepEq {f : Nat → Nat → Nat} (hf : ∀ d i, r < d → f d i = 0)
    (l d i : Nat) : step r l f d i = f d i + l*f (d+1) (i+(l-1)) := by
  unfold step
  cases Nat.lt_or_ge r d with
  | inl g =>
    rw [ite_eq_right (Nat.not_le_of_gt g),hf _ _ g,hf _ _ (Nat.lt_trans g (Nat.lt_succ_self d))]
    rw [Nat.mul_zero]
  | inr g => rw [ite_eq_left g]

private theorem stepZero (r l : Nat) (f : Nat → Nat → Nat) (d i : Nat) (h : r < d) :
    step r l f d i = 0 := ite_eq_right (Nat.not_le_of_gt h)

private theorem integrate (r : Nat) (s : Shape) (u : Word s)
    (f : Nat → Nat → Nat) (hf : ∀ d i, r < d → f d i = 0) :
    total (points s) (fun x => f (dist s x u) (ternary s x u)) = mass r s f := by
  induction s generalizing f with
  | endPt => rfl
  | two s ih =>
    obtain ⟨i,u⟩ := u
    rw [points,appendSum,mapSum,mapSum,← addSum,mass,← ih u _ (stepZero _ _ _)]
    apply same
    intro x
    rw [stepEq hf,Nat.one_mul]
    cases i
    · rfl
    · exact Nat.add_comm _ _
  | three s ih =>
    obtain ⟨i,u⟩ := u
    rw [points,appendSum,appendSum,mapSum,mapSum,mapSum,← addSum,← addSum,
        mass,← ih u _ (stepZero _ _ _)]
    apply same
    intro x
    rw [stepEq hf,show (2:Nat) = 1+1 from rfl,distrib,Nat.one_mul]
    cases i
    · exact Nat.add_assoc _ _ _
    · rw [Nat.add_comm (f _ _) (f _ _)]; exact Nat.add_assoc _ _ _
    · exact Nat.add_comm _ _

def volume (s : Shape) (r : Nat) := mass r s (fun d _ => ball r d)

def weight (s : Shape) (r k : Nat) :=
  mass r s (fun d i => if d = r then fee (deg s) r k i else 0)

private theorem volumeCount (h : Covers s r cs) :
    total (points s) (extra s r cs) + size s = cs.length * volume s r := by
  have g := same (points s) (exactHits h)
  rw [addSum,constant,Nat.mul_one,pointCount] at g
  rw [g]
  unfold hits
  rw [swap,← constant]
  exact same cs (fun u => integrate r s u (fun d _ => ball r d) (fun _ _ e => noBall e))

private theorem weightCount (s : Shape) (r k : Nat) (cs : List (Word s)) :
    total (points s) (fun x => total cs (charge s r k x)) = cs.length * weight s r k := by
  rw [swap,← constant]
  exact same cs (fun u => integrate r s u
    (fun d i => if d = r then fee (deg s) r k i else 0) (fun _ _ e => ite_eq_right (Nat.ne_of_gt e)))

def factor (s : Shape) (r k : Nat) := 2 * (deg s + k - r)

private theorem combine {M V W C E N : Nat} (p : M*W ≤ (2*E)*C) (g : E+N = M*V) :
    M*W + N*(2*C) ≤ M*(V*(2*C)) := by
  rw [← assoc M V,← g,distrib]
  apply Nat.add_le_add_right
  rw [← assoc E,Nat.mul_comm E 2]
  exact p

/-- Total boundary charges are paid for by the excess multiplicities. -/
theorem excess (hr : r ≤ deg s) (ok : valid (deg s) r k = true) (h : Covers s r cs) :
    cs.length * weight s r k + size s * factor s r k ≤
      cs.length * (volume s r * factor s r k) := by
  have p := accounting h hr ok
  rw [weightCount] at p
  exact combine p (volumeCount h)

private theorem threshold {M X Y Z L : Nat}
    (a : M*X + Z ≤ M*Y) (b : X ≤ Y) (c : L*Y < L*X+Z) : L+1 ≤ M := by
  apply Nat.succ_le_of_lt
  apply Nat.lt_of_not_ge
  intro n
  obtain ⟨d,t⟩ := Nat.le.dest n
  rw [← t,distrib,distrib,Nat.add_right_comm _ _ Z] at c
  exact Nat.not_lt_of_ge (Nat.add_le_add a (Nat.mul_le_mul_left _ b)) c

/-- A strict integer comparison at L excludes every list of length at most L. -/
theorem lower (s : Shape) (r k L : Nat) (hr : r ≤ deg s)
    (ok : valid (deg s) r k = true)
    (hw : weight s r k ≤ volume s r * factor s r k)
    (cut : L * (volume s r * factor s r k) < L * weight s r k + size s * factor s r k)
    (cs : List (Word s)) (h : Covers s r cs) : L+1 ≤ cs.length :=
  threshold (excess hr ok h) hw cut

def binary : Nat → Shape
  | 0 => endPt
  | bits+1 => two (binary bits)

def box : Nat → Nat → Shape
  | 0,bits => binary bits
  | t+1,bits => three (box t bits)

def Bound (t b r m : Nat) : Prop :=
  ∀ cs, Covers (box t b) r cs → m ≤ cs.length

#print axioms excess
#print axioms lower

theorem mixed_1_11_3 : Bound 1 11 3 20 :=
  lower (box 1 11) 3 4 19 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms mixed_1_11_3

theorem mixed_2_12_4 : Bound 2 12 4 19 :=
  lower (box 2 12) 4 7 18 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms mixed_2_12_4

theorem mixed_3_11_2 : Bound 3 11 2 380 :=
  lower (box 3 11) 2 1 379 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms mixed_3_11_2

theorem mixed_3_11_3 : Bound 3 11 3 78 :=
  lower (box 3 11) 3 5 77 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms mixed_3_11_3

theorem mixed_4_9_2 : Bound 4 9 2 291 :=
  lower (box 4 9) 2 2 290 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms mixed_4_9_2

theorem mixed_4_9_3 : Bound 4 9 3 59 :=
  lower (box 4 9) 3 5 58 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms mixed_4_9_3

theorem mixed_4_9_4 : Bound 4 9 4 18 :=
  lower (box 4 9) 4 6 17 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms mixed_4_9_4

theorem mixed_4_10_4 : Bound 4 10 4 27 :=
  lower (box 4 10) 4 3 26 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms mixed_4_10_4

theorem mixed_5_4_2 : Bound 5 4 2 43 :=
  lower (box 5 4) 2 2 42 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms mixed_5_4_2

theorem mixed_5_7_4 : Bound 5 7 4 14 :=
  lower (box 5 7) 4 5 13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms mixed_5_7_4

theorem mixed_5_9_3 : Bound 5 9 3 125 :=
  lower (box 5 9) 3 2 124 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms mixed_5_9_3

theorem mixed_6_6_4 : Bound 6 6 4 17 :=
  lower (box 6 6) 4 3 16 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms mixed_6_6_4

theorem mixed_6_7_3 : Bound 6 7 3 97 :=
  lower (box 6 7) 3 2 96 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms mixed_6_7_3

theorem mixed_6_7_4 : Bound 6 7 4 26 :=
  lower (box 6 7) 4 3 25 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms mixed_6_7_4

theorem mixed_6_8_2 : Bound 6 8 2 961 :=
  lower (box 6 8) 2 2 960 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms mixed_6_8_2

theorem mixed_6_8_4 : Bound 6 8 4 39 :=
  lower (box 6 8) 4 1 38 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms mixed_6_8_4

theorem mixed_7_5_3 : Bound 7 5 3 75 :=
  lower (box 7 5) 3 2 74 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms mixed_7_5_3

theorem mixed_7_6_2 : Bound 7 6 2 732 :=
  lower (box 7 6) 2 2 731 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms mixed_7_6_2

theorem mixed_7_6_4 : Bound 7 6 4 31 :=
  lower (box 7 6) 4 1 30 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms mixed_7_6_4

theorem mixed_8_1_2 : Bound 8 1 2 100 :=
  lower (box 8 1) 2 2 99 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms mixed_8_1_2

theorem mixed_8_2_2 : Bound 8 2 2 168 :=
  lower (box 8 2) 2 0 167 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms mixed_8_2_2

theorem mixed_8_3_3 : Bound 8 3 3 58 :=
  lower (box 8 3) 3 2 57 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms mixed_8_3_3

theorem mixed_8_4_2 : Bound 8 4 2 557 :=
  lower (box 8 4) 2 2 556 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms mixed_8_4_2

theorem mixed_8_4_3 : Bound 8 4 3 94 :=
  lower (box 8 4) 3 1 93 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms mixed_8_4_3

theorem mixed_8_6_3 : Bound 8 6 3 277 :=
  lower (box 8 6) 3 4 276 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms mixed_8_6_3

theorem mixed_8_6_4 : Bound 8 6 4 60 :=
  lower (box 8 6) 4 5 59 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms mixed_8_6_4

theorem mixed_9_2_2 : Bound 9 2 2 424 :=
  lower (box 9 2) 2 2 423 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms mixed_9_2_2

theorem mixed_9_2_3 : Bound 9 2 3 73 :=
  lower (box 9 2) 3 1 72 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms mixed_9_2_3

theorem mixed_9_4_3 : Bound 9 4 3 208 :=
  lower (box 9 4) 3 4 207 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms mixed_9_4_3

theorem mixed_9_5_2 : Bound 9 5 2 2504 :=
  lower (box 9 5) 2 2 2503 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms mixed_9_5_2

theorem mixed_9_5_3 : Bound 9 5 3 373 :=
  lower (box 9 5) 3 3 372 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms mixed_9_5_3

theorem mixed_9_5_4 : Bound 9 5 4 78 :=
  lower (box 9 5) 4 4 77 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms mixed_9_5_4

theorem mixed_10_1_2 : Bound 10 1 2 556 :=
  lower (box 10 1) 2 0 555 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms mixed_10_1_2

theorem mixed_10_3_2 : Bound 10 3 2 1900 :=
  lower (box 10 3) 2 2 1899 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms mixed_10_3_2

theorem mixed_10_3_3 : Bound 10 3 3 286 :=
  lower (box 10 3) 3 3 285 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms mixed_10_3_3

theorem mixed_10_3_4 : Bound 10 3 4 59 :=
  lower (box 10 3) 4 4 58 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms mixed_10_3_4

theorem mixed_10_4_2 : Bound 10 4 2 3341 :=
  lower (box 10 4) 2 0 3340 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms mixed_10_4_2

theorem mixed_10_4_3 : Bound 10 4 3 479 :=
  lower (box 10 4) 3 1 478 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms mixed_10_4_3

theorem mixed_10_4_4 : Bound 10 4 4 102 :=
  lower (box 10 4) 4 3 101 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms mixed_10_4_4

theorem mixed_11_1_2 : Bound 11 1 2 1441 :=
  lower (box 11 1) 2 2 1440 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms mixed_11_1_2

theorem mixed_11_1_3 : Bound 11 1 3 220 :=
  lower (box 11 1) 3 3 219 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms mixed_11_1_3

theorem mixed_11_2_2 : Bound 11 2 2 2531 :=
  lower (box 11 2) 2 0 2530 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms mixed_11_2_2

theorem mixed_11_2_3 : Bound 11 2 3 367 :=
  lower (box 11 2) 3 1 366 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms mixed_11_2_3

theorem mixed_11_2_4 : Bound 11 2 4 79 :=
  lower (box 11 2) 4 3 78 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms mixed_11_2_4

theorem mixed_11_3_3 : Bound 11 3 3 617 :=
  lower (box 11 3) 3 0 616 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms mixed_11_3_3

theorem mixed_11_3_4 : Bound 11 3 4 127 :=
  lower (box 11 3) 4 2 126 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms mixed_11_3_4

theorem mixed_12_1_3 : Bound 12 1 3 471 :=
  lower (box 12 1) 3 0 470 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms mixed_12_1_3

theorem mixed_12_1_4 : Bound 12 1 4 99 :=
  lower (box 12 1) 4 2 98 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms mixed_12_1_4

theorem mixed_12_2_2 : Bound 12 2 2 6689 :=
  lower (box 12 2) 2 2 6688 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms mixed_12_2_2

theorem mixed_12_2_3 : Bound 12 2 3 821 :=
  lower (box 12 2) 3 4 820 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms mixed_12_2_3

theorem mixed_12_2_4 : Bound 12 2 4 158 :=
  lower (box 12 2) 4 0 157 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms mixed_12_2_4

theorem mixed_13_1_2 : Bound 13 1 2 9020 :=
  lower (box 13 1) 2 0 9019 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms mixed_13_1_2

theorem mixed_13_1_3 : Bound 13 1 3 1186 :=
  lower (box 13 1) 3 3 1185 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
#print axioms mixed_13_1_3

end Mixed

namespace Uniform

/- A row has a symbol in every column and an integer number of matches
   still needed. The same lower bound must hold for all finite row lists. -/
private def ticks (a b : Nat) := if a=b then 1 else 0
private def indices : Nat → List Nat
  | 0 => []
  | q+1 => q :: indices q

private def sigma (n : Nat) (f : Nat → Nat) := total (indices n) f

private theorem small {x q : Nat} (h : x ∈ indices q) : x < q := by
  induction q with
  | zero => cases h
  | succ q ih =>
    rw [indices] at h
    cases h with
    | head => exact Nat.lt_succ_self _
    | tail _ p => exact Nat.lt_succ_of_lt (ih p)

private theorem sizeRange (n : Nat) : (indices n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [indices,List.length_cons,ih]

private theorem sumsOne (n k : Nat) : sigma n (fun _ => k) = n*k := by
  rw [sigma,constant,sizeRange]

private theorem unitSum (x q : Nat) (h : x < q) : sigma q (fun j => ticks j x) = 1 := by
  induction q with
  | zero => exact False.elim (Nat.not_succ_le_self _ (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) h))
  | succ q ih =>
    rw [sigma,indices,total,Nat.add_comm]
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
    | inl e =>
      subst x
      have u : total (indices q) (fun j => ticks j q) ≤ total (indices q) (fun _ => 0) :=
        boundSum _ _ _ (fun j hj => Nat.le_of_eq (ite_eq_right
          (Nat.ne_of_lt (small hj))))
      rw [constant,Nat.mul_zero] at u
      rw [Nat.eq_zero_of_le_zero u,Nat.zero_add,ticks,ite_eq_left rfl]
    | inr e =>
      change sigma q _ + ticks q x = 1
      rw [ih e,ticks,ite_eq_right (Nat.ne_of_gt e)]

def agreements : Nat → (Nat → Nat) → (Nat → Nat) → Nat
  | 0,_,_ => 0
  | n+1,v,u => ticks (v 0) (u 0) + agreements n (fun i => v (i+1)) (fun i => u (i+1))

private theorem agreeMono (n : Nat) {v w u y : Nat → Nat} (h : ∀ i, v i = u i → w i = y i) :
    agreements n v u ≤ agreements n w y := by
  induction n generalizing v w u y with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [agreements,agreements]
    refine Nat.add_le_add ?_ (ih (fun i => h (i+1)))
    unfold ticks
    cases Nat.decEq (v 0) (u 0) with
    | isTrue e => rw [ite_eq_left e,ite_eq_left (h _ e)]; exact Nat.le_refl _
    | isFalse e => rw [ite_eq_right e]; exact Nat.zero_le _

private theorem agreeNil (n : Nat) {v u : Nat → Nat} (h : ∀ i, v i ≠ u i) :
    agreements n v u = 0 := by
  induction n generalizing v u with
  | zero => rfl
  | succ n ih =>
    rw [agreements,ticks,ite_eq_right (h _),Nat.zero_add]
    exact ih (fun i => h (i+1))

def Universal (q n : Nat) (cs : List α) (u : α → Nat → Nat) (d : α → Nat) :=
  (∀ x i, u x i < q) ∧ ∀ v : Nat → Nat, (∀ i, v i < q) →
    ∃ x, x ∈ cs ∧ d x ≤ agreements n v (u x)

def Score (q n T : Nat) (f : Nat → Nat) : Prop :=
  ∀ {α : Type} (cs : List α) (u : α → Nat → Nat) (d : α → Nat),
    Universal q n cs u d → T ≤ total cs (fun x => f (d x))

def Hard (q n T : Nat) (f : Nat → Nat) : Prop :=
  ∀ {α : Type} (cs : List α) (u : α → Nat → Nat) (d : α → Nat),
    Universal q n cs u d → (∀ x, x ∈ cs → 2 ≤ d x) → T ≤ total cs (fun x => f (d x))

private def avoid (q a x : Nat) := if x=a then q else x
private def compress (q a x : Nat) := if x=q then (if a<q then a else 0) else x

private theorem reduce (q n : Nat) (hq : 0 < q) (cs : List α) (u : α → Nat → Nat)
    (d : α → Nat) (h : Universal (q+1) n cs u d) (x : α) (hx : x ∈ cs) (hd : d x = 1) :
    ∃ ds : List α, (∀ g : α → Nat, total cs g = g x + total ds g) ∧
      ∃ w, Universal q n ds w d := by
  have takeOut : ∃ ds : List α, (∀ g : α → Nat, total cs g = g x + total ds g) ∧
      ∀ y, y ∈ cs → y = x ∨ y ∈ ds := by
    clear h
    induction hx with
    | head ys =>
      refine ⟨ys,fun _ => rfl,?_⟩
      intro y e
      cases e with
      | head => exact Or.inl rfl
      | tail _ g => exact Or.inr g
    | @tail y ys _ ih =>
      obtain ⟨ds,p,z⟩ := ih
      refine ⟨y::ds,fun f => by rw [total,p,total,Nat.add_left_comm],?_⟩
      intro i hi
      cases hi with
      | head => exact Or.inr (.head _)
      | tail _ v =>
        cases z i v with
        | inl e => exact Or.inl e
        | inr e => exact Or.inr (.tail _ e)
  obtain ⟨ds,g,rem⟩ := takeOut
  refine ⟨ds,g,(fun y i => compress q (u x i) (u y i)),?_,?_⟩
  · intro y i
    dsimp only
    unfold compress
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ (h.1 y i)) with
    | inl e =>
      rw [ite_eq_left e]
      cases Nat.lt_or_ge (u x i) q with
      | inl a => rw [ite_eq_left a]; exact a
      | inr a => rw [ite_eq_right (Nat.not_lt_of_ge a)]; exact hq
    | inr e => rw [ite_eq_right (Nat.ne_of_lt e)]; exact e
  intro v hv
  let w := fun i => avoid q (u x i) (v i)
  have hw : ∀ i, w i < q+1 := by
    intro i
    unfold w avoid
    split
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (hv i)
  obtain ⟨y,hy,he⟩ := h.2 w hw
  cases rem y hy with
  | inl e =>
    subst y
    have zero : ∀ i, w i ≠ u x i := by
      intro i
      unfold w avoid
      split
      · rename_i e
        rw [← e]
        exact Nat.ne_of_gt (hv i)
      · assumption
    rw [agreeNil _ zero,hd] at he
    exact False.elim (Nat.not_succ_le_self 0 he)
  | inr e =>
    refine ⟨y,e,Nat.le_trans he (agreeMono n ?_)⟩
    intro i h'
    change v i = compress q (u x i) (u y i)
    rw [← h']
    unfold w avoid compress
    cases Nat.decEq (v i) (u x i) with
    | isTrue z => rw [ite_eq_left z,ite_eq_left rfl,← z,ite_eq_left (hv i)]
    | isFalse z => rw [ite_eq_right z,ite_eq_right (Nat.ne_of_lt (hv i))]

private theorem findSmall (cs : List α) (d : α → Nat) :
    (∀ x, x ∈ cs → 2 ≤ d x) ∨ ∃ x, x ∈ cs ∧ d x < 2 := by
  induction cs with
  | nil => exact Or.inl (fun _ e => nomatch e)
  | cons u cs ih =>
    cases Nat.lt_or_ge (d u) 2 with
    | inl e => exact Or.inr ⟨u,.head _,e⟩
    | inr e =>
      cases ih with
      | inl h =>
        left
        intro x hx
        cases hx with
        | head => exact e
        | tail _ p => exact h _ p
      | inr h =>
        obtain ⟨x,hx,p⟩ := h
        exact Or.inr ⟨x,.tail _ hx,p⟩

private theorem doneScore (q n : Nat) (f : Nat → Nat) : Score q n 0 f :=
  fun _ _ _ _ => Nat.zero_le _

/-- Avoid all symbols of a row needing one match, or use the two-match case. -/
theorem branch {q n T : Nat} {f : Nat → Nat} (h0 : T ≤ f 0)
    (h1 : q = 0 → T ≤ f 1)
    (child : Score q n (T-f 1) f) (hard : Hard (q+1) n T f) :
    Score (q+1) n T f := by
  intro α cs u d h
  cases findSmall cs d with
  | inl e => exact hard cs u d h e
  | inr e =>
    obtain ⟨x,hx,hd⟩ := e
    obtain ⟨es,g⟩ := splitAtMem hx
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hd) with
    | inr z =>
      rw [g,Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ z)]
      exact Nat.le_trans h0 (Nat.le_add_right _ _)
    | inl z =>
      cases Nat.lt_or_ge 0 q with
      | inr p =>
        rw [g,z]
        exact Nat.le_trans (h1 (Nat.eq_zero_of_le_zero p)) (Nat.le_add_right _ _)
      | inl p =>
        obtain ⟨ds,t,w,hw⟩ := reduce q n p cs u d h x hx z
        rw [t,z,Nat.add_comm]
        cases Nat.le_total (f 1) T with
        | inl a =>
          have v := Nat.add_le_add_right (child ds w d hw) (f 1)
          rw [subBack a] at v
          exact v
        | inr a => exact Nat.le_trans a (Nat.le_add_left _ _)

private def next (j k d : Nat) := if j=k then d-1 else d
private def front (j : Nat) (v : Nat → Nat) : Nat → Nat
  | 0 => j
  | i+1 => v i

private theorem fixDigit {q n : Nat} {cs : List α} {u : α → Nat → Nat} {d : α → Nat}
    (h : Universal q (n+1) cs u d) (j : Nat) (hj : j < q) :
    Universal q n cs (fun x i => u x (i+1)) (fun x => next j (u x 0) (d x)) := by
  refine ⟨fun x i => h.1 x _,?_⟩
  intro v hv
  have a : ∀ i, front j v i < q := by
    intro i
    cases i with
    | zero => exact hj
    | succ i => exact hv _
  obtain ⟨x,hx,m⟩ := h.2 _ a
  refine ⟨x,hx,?_⟩
  change d x ≤ ticks j (u x 0) + agreements n v (fun i => u x (i+1)) at m
  change next j (u x 0) (d x) ≤ _
  unfold ticks at m
  unfold next
  cases Nat.decEq j (u x 0) with
  | isFalse e => rw [ite_eq_right e,Nat.zero_add] at m; rw [ite_eq_right e]; exact m
  | isTrue e =>
    rw [ite_eq_left e,Nat.add_comm] at m
    rw [ite_eq_left e]
    cases l : d x with
    | zero => exact Nat.zero_le _
    | succ i => rw [l] at m; exact Nat.le_of_succ_le_succ m

def up (q : Nat) (f : Nat → Nat) (d : Nat) := f (d-1) + q*f d

private theorem oneMove (q a d : Nat) (ha : a < q+1) (f : Nat → Nat) :
    total (indices (q+1)) (fun j => f (next j a d)) = up q f d := by
  have h (j : Nat) :
      f (next j a d) + ticks j a * f d = ticks j a * f (d-1) + f d := by
    unfold next ticks
    cases Nat.decEq j a with
    | isTrue e => rw [ite_eq_left e,ite_eq_left e,Nat.one_mul,Nat.one_mul]
    | isFalse e => rw [ite_eq_right e,ite_eq_right e,Nat.zero_mul,Nat.zero_mul,Nat.zero_add]; rfl
  have t := same (indices (q+1)) h
  rw [addSum,scaleR,addSum,scaleR,constant,sizeRange,Nat.succ_mul] at t
  have l := unitSum _ _ ha
  unfold sigma at l
  rw [l,Nat.one_mul,Nat.one_mul,← Nat.add_assoc] at t
  exact cancelEq t

private theorem liftScore {q n L T : Nat} {g : Nat → Nat} (h : Score (q+1) n T g)
    {cs : List α} {u : α → Nat → Nat} {d : α → Nat}
    (e : Universal (q+1) (n+1) cs u d) (hl : L ≤ (q+1)*T) :
    L ≤ total cs (fun x => up q g (d x)) := by
  have p := boundSum (indices (q+1)) (fun _ => T)
    (fun j => total cs (fun x => g (next j (u x 0) (d x))))
    (fun j hj => h _ _ _ (fixDigit e j (small hj)))
  rw [constant,sizeRange,swap] at p
  apply Nat.le_trans (Nat.le_trans hl p)
  exact Nat.le_of_eq (same cs (fun x => oneMove q (u x 0) (d x) (e.1 _ _) g))

def atCost : List Nat → Nat → Nat
  | [], _ => 0
  | v::_, 0 => v
  | _::vs, i+1 => atCost vs i

private theorem beyond (xs : List Nat) (i : Nat) (h : xs.length ≤ i) : atCost xs i = 0 := by
  induction xs generalizing i with
  | nil => rfl
  | cons a xs ih =>
    cases i with
    | zero => exact False.elim (Nat.not_succ_le_self _
        (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) h))
    | succ i => exact ih i (Nat.le_of_succ_le_succ h)

def fits (q : Nat) (f : Nat → Nat) (g : List Nat) :=
  checkTo (fun i => decide (2 ≤ i → up q (atCost g) i ≤ f i)) g.length

/-- Fix one symbol in turn and sum the lower bounds for the remaining columns. -/
theorem push {q n L T : Nat} {f : Nat → Nat} {g : List Nat}
    (h : Score (q+1) n T (atCost g)) (hl : L ≤ (q+1)*T)
    (ok : fits q f g = true) : Hard (q+1) (n+1) L f := by
  intro α cs u d e hd
  apply Nat.le_trans (liftScore h e hl)
  apply boundSum
  intro x hx
  cases Nat.lt_or_ge g.length (d x) with
  | inr le => exact of_decide_eq_true (checkElt _ _ _ ok le) (hd _ hx)
  | inl lt =>
    rw [up,beyond g _ (minus lt),beyond g _ (Nat.le_of_lt lt),Nat.mul_zero]
    exact Nat.zero_le _

private def mark (d : Nat) := if d=2 then 1 else 0

private def bit (n : Nat) := if n=0 then 0 else 1
private theorem dichotomy (n : Nat) : bit n = 0 ∨ bit n = 1 := by
  unfold bit
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem bitLe (n : Nat) : bit n ≤ n := by
  cases n with
  | zero => exact Nat.le_refl _
  | succ n => rw [bit,ite_eq_right (Nat.ne_of_gt (Nat.succ_pos n))]; exact Nat.succ_le_succ (Nat.zero_le _)

private theorem bitPos {n : Nat} (e : 1 ≤ n) : bit n = 1 := ite_eq_right (Nat.ne_of_gt e)

private def line (cs : List α) (d u : α → Nat) (p : Nat) :=
  total cs (fun x => mark (d x) * ticks p (u x))

private def edge (cs : List α) (d u v : α → Nat) (p q : Nat) :=
  bit (total cs (fun x => mark (d x) * ticks p (u x) * ticks q (v x)))

private theorem flipEdge (cs : List α) (d u v : α → Nat) (p q : Nat) :
    edge cs d u v p q = edge cs d v u q p := by
  apply congrArg bit
  apply same
  intro x
  rw [assoc,assoc,Nat.mul_comm (ticks _ _)]

private theorem edgeCount {s : Nat} (cs : List α) (d u v : α → Nat) (p : Nat)
    (hv : ∀ x, v x < s) :
    sigma s (edge cs d u v p) ≤ line cs d u p ∧ sigma s (edge cs d u v p) ≤ s := by
  constructor
  · apply Nat.le_trans (mono (indices s)
      (f := edge cs d u v p) (g := fun q => total cs
        (fun x => mark (d x) * ticks p (u x) * ticks q (v x))) (fun _ => bitLe _))
    rw [swap]
    apply mono
    intro x
    have h := unitSum _ _ (hv x)
    unfold sigma at h
    rw [scale,h,Nat.mul_one]
    exact Nat.le_refl _
  · conv => rhs; rw [← Nat.mul_one s,← sumsOne]
    apply mono
    intro q
    unfold edge
    cases dichotomy _ with
    | inl e => rw [e]; exact Nat.zero_le _
    | inr e => rw [e]; exact Nat.le_refl _

/- If a triple has any edge, the three bills sum to at least six.
   The product term accounts for repeated coverage at the same vertex. -/
private def bill (x y : Nat) := 3*(x+y)-4*x*y

private theorem billSum (s : Nat) (f g : Nat → Nat)
    (hf : ∀ x, f x = 0 ∨ f x = 1) (hg : ∀ x, g x = 0 ∨ g x = 1) :
    sigma s (fun x => sigma s (fun y => bill (f x) (g y))) +
        4*sigma s f*sigma s g = 3*s*(sigma s f+sigma s g) := by
  have each (x y : Nat) : bill (f x) (g y) + 4*f x*g y = 3*(f x+g y) := by
    cases hf x with
    | inl e | inr e =>
      cases hg y with
      | inl l | inr l => rw [e,l]; rfl
  have inner (x : Nat) :
      sigma s (fun y => bill (f x) (g y)) + 4*f x*sigma s g =
        3*(s*f x + sigma s g) := by
    have p := same (indices s) (each x)
    rw [addSum,scale,scale,addSum,constant,sizeRange] at p
    exact p
  have q := same (indices s) inner
  rw [addSum,scaleR,scale,scale,addSum,scale,constant,sizeRange,← Nat.mul_add,← assoc] at q
  exact q

def vertex (s l b t : Nat) :=
  checkTo (fun a => checkTo (fun c =>
    decide (l*(3*s*(a+c)) ≤ l*(4*a*c) + (2*b*(if a ≤ c then c else a)+t))) s) s

private theorem priceVertex {s l b t : Nat} (ok : vertex s l b t = true)
    (cs : List α) (d u v w : α → Nat) (hv : ∀ x, v x < s) (hw : ∀ x, w x < s) (p : Nat) :
    l*sigma s (fun q => sigma s (fun r =>
      bill (edge cs d u v p q) (edge cs d u w p r))) ≤ 2*b*line cs d u p + t := by
  let a := sigma s (edge cs d u v p)
  let c := sigma s (edge cs d u w p)
  obtain ⟨a1,a2⟩ := edgeCount cs d u v p hv
  obtain ⟨c1,c2⟩ := edgeCount cs d u w p hw
  unfold vertex at ok
  have row := checkElt _ _ _ ok a2
  have e : l*(3*s*(a+c)) ≤ l*(4*a*c) + (2*b*(if a ≤ c then c else a)+t) :=
    of_decide_eq_true (checkElt _ _ _ row c2)
  have m : (if a ≤ c then c else a) ≤ line cs d u p := by
    split
    · exact c1
    · exact a1
  have g := billSum s (edge cs d u v p) (edge cs d u w p)
    (fun _ => dichotomy _) (fun _ => dichotomy _)
  have h := Nat.le_trans e (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left _ m) _) _)
  apply cancel (z := l*(4*a*c))
  rw [Nat.add_comm (2*b*_+t),← Nat.mul_add,g]
  exact h

private def cube (s : Nat) (f : Nat → Nat → Nat → Nat) :=
  sigma s (fun p => sigma s (fun q => sigma s (f p q)))

private theorem cycleSum (s : Nat) (f : Nat → Nat → Nat → Nat) :
    cube s (fun p q r => f q r p) = cube s f := by
  unfold cube sigma
  rw [swap]
  apply same
  intro q
  exact swap _ _ (fun p r => f q r p)

private theorem cubeAdd (s : Nat) (f g : Nat → Nat → Nat → Nat) :
    cube s (fun p q r => f p q r + g p q r) = cube s f + cube s g := by
  unfold cube sigma
  rw [← addSum]
  apply same
  intro p
  rw [← addSum]
  exact same _ (fun q => addSum _ _ _)

private theorem cubeMul (s k : Nat) (f : Nat → Nat → Nat → Nat) :
    cube s (fun p q r => k * f p q r) = k * cube s f := by
  unfold cube sigma
  rw [← scale]
  apply same
  intro p
  rw [← scale]
  exact same _ (fun q => scale _ _ _)

private theorem cubeK (s k : Nat) : cube s (fun _ _ _ => k) = s*(s*(s*k)) := by
  unfold cube sigma
  conv => rhs; rw [← sizeRange s]
  rw [← constant,← constant,← constant]

private def tax (cs : List α) (d u v w : α → Nat) (p q r : Nat) :=
  bill (edge cs d u v p q) (edge cs d u w p r)

private theorem taxSum {s l b t : Nat} (ok : vertex s l b t = true)
    (cs : List α) (d u v w : α → Nat) (hu : ∀ x, u x < s)
    (hv : ∀ x, v x < s) (hw : ∀ x, w x < s) :
    l*cube s (tax cs d u v w) ≤ 2*b*total cs (fun x => mark (d x)) + s*t := by
  have h := mono (indices s) (priceVertex ok cs d u v w hv hw)
  rw [scale,addSum,scale,constant,sizeRange] at h
  have sum : total (indices s) (line cs d u) = total cs (fun x => mark (d x)) := by
    unfold line
    rw [swap]
    apply same
    intro x
    rw [scale]
    exact (congrArg (_ * ·) (unitSum (u x) s (hu x))).trans (Nat.mul_one _)
  rw [sum] at h
  exact h

private def loose (f : Nat → Nat) (d : Nat) := if d=2 then 0 else f d
private def spot (cs : List α) (d u v w : α → Nat) (f : Nat → Nat) (p q r : Nat) :=
  total cs (fun x => loose f (d x) * ticks p (u x) * ticks q (v x) * ticks r (w x))

private theorem massSpot {s : Nat} (cs : List α) (d u v w : α → Nat) (f : Nat → Nat)
    (hu : ∀ x, u x < s) (hv : ∀ x, v x < s) (hw : ∀ x, w x < s) :
    cube s (spot cs d u v w f) = total cs (fun x => loose f (d x)) := by
  unfold cube sigma spot
  have lineSum (j k : Nat) (h : j < s) :
      total (indices s) (fun i => k*ticks i j) = k := by
    rw [scale]
    exact (congrArg (k * ·) (unitSum _ _ h)).trans (Nat.mul_one _)
  have inner (p q : Nat) :
      total (indices s) (fun r => spot cs d u v w f p q r) =
        total cs (fun x => loose f (d x)*ticks p (u x)*ticks q (v x)) := by
    unfold spot
    rw [swap]
    exact same cs (fun x => lineSum _ _ (hw x))
  have mid (p : Nat) :
      total (indices s) (fun q => total (indices s) (fun r => spot cs d u v w f p q r)) =
        total cs (fun x => loose f (d x)*ticks p (u x)) := by
    rw [same (indices s) (inner p),swap]
    exact same cs (fun x => lineSum _ _ (hv x))
  exact (same _ mid).trans ((swap _ _ _).trans (same cs (fun x => lineSum _ _ (hu x))))

private theorem matchEdge {cs : List α} {d u v : α → Nat} {p q : Nat}
    (x : α) (hx : x ∈ cs) (hd : d x = 2) (a : ticks p (u x) = 1) (b : ticks q (v x) = 1) :
    edge cs d u v p q = 1 := by
  obtain ⟨ds,g⟩ := splitAtMem hx
  apply bitPos
  rw [g,a,b,mark,ite_eq_left hd,Nat.mul_one,Nat.mul_one]
  exact Nat.le_add_right _ _

private theorem triangleBill {a b c : Nat} (ha : a = 0 ∨ a = 1)
    (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1)
    (e : a = 1 ∨ b = 1 ∨ c = 1) : 6 ≤ bill a c + bill b a + bill c b := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl
  · rcases e with h|h|h <;> contradiction
  all_goals decide

private theorem tickCases (x y : Nat) : ticks x y = 0 ∨ ticks x y = 1 := by
  unfold ticks
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

private theorem chooseTwo {a b c : Nat} (ha : a = 0 ∨ a = 1)
    (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1) (h : 2 ≤ a+(b+c)) :
    (a = 1 ∧ b = 1) ∨ (b = 1 ∧ c = 1) ∨ (c = 1 ∧ a = 1) := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;>
    first | decide | exact False.elim ((by decide : ¬ 2 ≤ 0+0) h) |
      exact False.elim ((by decide : ¬ 2 ≤ 1) h)

private theorem chooseThree {a b c n : Nat} (ha : a = 0 ∨ a = 1)
    (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1) (m : 3 ≤ n) (h : n ≤ a+(b+c)) :
    n = 3 ∧ a = 1 ∧ b = 1 ∧ c = 1 := by
  have l := Nat.le_trans m h
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;>
    first | exact ⟨Nat.le_antisymm h m,rfl,rfl,rfl⟩ |
      exact False.elim (Nat.not_succ_le_self 2 (Nat.le_trans l (by decide)))

private theorem perTriple {s l : Nat} {cs : List α} {d : α → Nat} {f : Nat → Nat}
    {u : α → Nat → Nat} (h : Universal s 3 cs u d) (hd : ∀ x, x ∈ cs → 2 ≤ d x)
    (hl : l ≤ f 3) {p q r : Nat} (hp : p < s) (hq : q < s) (hr : r < s) :
    let a := fun x => u x 0
    let b := fun x => u x 1
    let c := fun x => u x 2
    l*6 ≤ 6 * spot cs d a b c f p q r +
      l*(tax cs d a b c p q r + tax cs d b c a q r p + tax cs d c a b r p q) := by
  intro a b c
  have bound : ∀ i, front p (front q (fun _ => r)) i < s := by
    intro i
    cases i with
    | zero => exact hp
    | succ i => cases i with
      | zero => exact hq
      | succ i => exact hr
  obtain ⟨x,hx,g⟩ := h.2 _ bound
  change d x ≤ ticks p (a x) + (ticks q (b x) + (ticks r (c x)+0)) at g
  rw [Nat.add_zero] at g
  cases Nat.eq_or_lt_of_le (hd x hx) with
  | inl e =>
    apply Nat.le_trans _ (Nat.le_add_left _ _)
    apply Nat.mul_le_mul_left
    unfold tax
    rw [flipEdge cs d a c,flipEdge cs d b a,flipEdge cs d c b]
    apply triangleBill (dichotomy _) (dichotomy _) (dichotomy _)
    have y := chooseTwo (tickCases _ _) (tickCases _ _) (tickCases _ _) (Nat.le_trans (hd _ hx) g)
    rcases y with y | y | y
    · exact Or.inl (matchEdge x hx e.symm y.1 y.2)
    · exact Or.inr (Or.inl (matchEdge x hx e.symm y.1 y.2))
    · exact Or.inr (Or.inr (matchEdge x hx e.symm y.1 y.2))
  | inr e =>
    obtain ⟨z,ha,hb,hc⟩ := chooseThree (tickCases _ _) (tickCases _ _) (tickCases _ _) e g
    rw [Nat.mul_comm l 6]
    apply Nat.le_trans _ (Nat.le_add_right _ _)
    apply Nat.mul_le_mul_left
    obtain ⟨ds,w⟩ := splitAtMem hx
    unfold spot
    rw [w,ha,hb,hc,Nat.mul_one,Nat.mul_one,Nat.mul_one,loose,z,ite_eq_right (by decide : 3 ≠ 2)]
    exact Nat.le_trans hl (Nat.le_add_right _ _)

private theorem priceTotal (d : α → Nat) (cs : List α) (f : Nat → Nat) :
    total cs (fun x => f (d x)) =
    total cs (fun x => loose f (d x)) + f 2 * total cs (fun x => mark (d x)) := by
  rw [← scale,← addSum]
  apply same
  intro x
  unfold loose mark
  cases Nat.decEq (d x) 2 with
  | isTrue g => rw [g,ite_eq_left rfl,ite_eq_left rfl,Nat.zero_add,Nat.mul_one]
  | isFalse g => rw [ite_eq_right g,ite_eq_right g,Nat.mul_zero]; rfl

private theorem combineTax {P T s l b t B : Nat}
    (floor : 2*T + s*t ≤ 2*l*s*s*s)
    (h : s*(s*(s*(l*6))) ≤ 6*P + (2*b*B+s*t + (2*b*B+s*t) + (2*b*B+s*t))) :
    T ≤ P + b*B := by
  have x := Nat.mul_le_mul_left 3 floor
  have z : 3*(2*l*s*s*s) = s*(s*(s*(l*6))) := by
    rw [show (6:Nat) = 3*2 from rfl]
    arrange
  rw [z] at x
  have v : 6*P + (2*b*B+s*t + (2*b*B+s*t) + (2*b*B+s*t)) =
      6*(P+b*B)+3*(s*t) := by
    rw [show (6:Nat) = (1+1+1)*2 from rfl,show (3:Nat)=1+1+1 from rfl]
    arrange
  rw [v] at h
  have g := Nat.le_trans x h
  rw [Nat.mul_add,← assoc 3 2] at g
  exact Nat.le_of_mul_le_mul_left (c := 6) (cancel g) (by decide)

/-- Charge each covered triple to a single row or to its three vertices. -/
theorem three {s T l t : Nat} {f : Nat → Nat}
    (hl : l ≤ f 3) (floor : 2*T+s*t ≤ 2*l*s*s*s)
    (ok : vertex s l (f 2) t = true) : Hard s 3 T f := by
  intro α cs u d h hd
  let a := fun x => u x 0
  let b := fun x => u x 1
  let c := fun x => u x 2
  let Y := spot cs d a b c f
  let A := tax cs d a b c
  let B := tax cs d b c a
  let C := tax cs d c a b
  have g : cube s (fun _ _ _ => l*6) ≤ cube s (fun p q r =>
      6*Y p q r + l*(A p q r + B q r p + C r p q)) := by
    apply boundSum
    intro p hp
    apply boundSum
    intro q hq
    apply boundSum
    intro r hr
    exact perTriple h hd hl (small hp) (small hq) (small hr)
  have ha : ∀ x, a x < s := fun x => h.1 _ _
  have hb : ∀ x, b x < s := fun x => h.1 _ _
  have hc : ∀ x, c x < s := fun x => h.1 _ _
  have cc : cube s (fun p q r => C r p q) = cube s C :=
    (cycleSum s (fun p q r => C q r p)).trans (cycleSum s C)
  rw [cubeK,cubeAdd,cubeMul,cubeMul,cubeAdd,cubeAdd,cycleSum s B,cc,Nat.mul_add,
    Nat.mul_add l,massSpot cs d a b c f ha hb hc] at g
  rw [priceTotal]
  apply combineTax floor
  exact Nat.le_trans g (Nat.add_le_add_left (Nat.add_le_add
    (Nat.add_le_add (taxSum ok cs d _ _ _ ha hb hc) (taxSum ok cs d _ _ _ hb hc ha))
    (taxSum ok cs d _ _ _ hc ha hb)) _)

def rolled (q : Nat) (f : Nat → Nat) : Nat → Nat → Nat
  | 0 => f
  | p+1 => up q (rolled q f p)

private theorem extend {q n T : Nat} {f : Nat → Nat} (h : Score (q+1) n T f) (p : Nat) :
    Score (q+1) (n+p) ((q+1)^p*T) (rolled q f p) := by
  induction p with
  | zero => rw [Nat.pow_zero,Nat.one_mul]; exact h
  | succ p ih =>
    intro α cs u d g
    rw [Nat.pow_succ,Nat.mul_comm _ (q+1),assoc]
    exact liftScore ih g (Nat.le_refl _)

/-- Only the first n symbols of each sequence enter the covering condition. -/
def Word (q : Nat) := {x : Nat → Nat // ∀ i, x i < q}

def Covers (q n r : Nat) (cs : List (Word q)) :=
  ∀ v : Nat → Nat, (∀ i, v i < q) → ∃ x, x ∈ cs ∧ n-r ≤ agreements n v x.val

def Bound (q n r m : Nat) := ∀ cs, Covers q n r cs → m ≤ cs.length

/-- Restore the remaining prefix by summing over its symbols. -/
theorem finalBound {q n r p T M : Nat} {f : Nat → Nat} (h : Score (q+1) n T f)
    (cut : M*rolled q f p (n+p-r) < (q+1)^p*T) :
    Bound (q+1) (n+p) r (M+1) := by
  intro cs hh
  have e := extend h p cs (fun x => x.val) (fun _ => n+p-r) ⟨fun x => x.property,hh⟩
  rw [constant] at e
  exact Nat.succ_le_of_lt (Nat.lt_of_not_ge (fun l =>
    Nat.not_lt_of_ge (Nat.le_trans e (Nat.mul_le_mul_right _ l)) cut))

#print axioms branch
#print axioms push
#print axioms three
#print axioms finalBound

private theorem row_7_9_r00 : Score 7 3 20408163253 (atCost [20408163253, 5140987693, 856831282, 103858337]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 77893753) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 103858337) (t := 1142441700) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 103858337) (t := 2388741744) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 86239512) (t := 2620568388) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_7_9_r01 : Score 6 3 16513475604 (atCost [16513475604, 5478527289, 960689619, 103858337]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 2884954) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 86819079) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 103858337) (t := 778937524) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 103858337) (t := 1973308396) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_7_9_r02 : Score 5 3 11060912889 (atCost [11060912889, 6418445241, 965882536, 103858337]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 72538557) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 103858337) (t := 768551690) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_7_9_r03 : Score 4 3 2882068852 (atCost [2882068852, 9201199564, 360258607, 60043101]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 60043101) (t := 480344806) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_7_9_r0 : Score 7 4 142857142729 (atCost [142857142729, 43776289142, 10281975386, 1479981305, 103858337]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_7_9_r03 (by decide +kernel) (by decide +kernel)))
  (push row_7_9_r02 (by decide +kernel) (by decide +kernel)))
  (push row_7_9_r01 (by decide +kernel) (by decide +kernel)))
  (push row_7_9_r00 (by decide +kernel) (by decide +kernel)))

private theorem row_7_9_r10 : Score 6 3 17628795064 (atCost [17628795064, 6056363324, 1046356210, 105677512]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 86188569) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 105677512) (t := 654902892) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 105677512) (t := 1732515832) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_7_9_r11 : Score 5 3 11349070171 (atCost [11349070171, 7281408795, 1001683894, 105677512]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 63557209) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 105677512) (t := 744247524) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_7_9_r12 : Score 4 3 1929482832 (atCost [1929482832, 10564588309, 241185354, 40197559]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 40197559) (t := 321580472) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_7_9_r1 : Score 6 4 105772770384 (atCost [105772770384, 49027419593, 11288144374, 1574743770, 105677512]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_7_9_r12 (by decide +kernel) (by decide +kernel)))
  (push row_7_9_r11 (by decide +kernel) (by decide +kernel)))
  (push row_7_9_r10 (by decide +kernel) (by decide +kernel)))

private theorem row_7_9_r20 : Score 5 3 10770929835 (atCost [10770929835, 4862305476, 923222559, 102580284]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 38752552) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 92322256) (t := 2) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 102580284) (t := 820642266) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_7_9_r2 : Score 5 4 53854649175 (atCost [53854649175, 71247358608, 8555195712, 1333543696, 105677512]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_7_9_r20 (by decide +kernel) (by decide +kernel)))

private theorem row_7_9_r : Score 7 5 999999999103 (atCost [999999999103, 365363376838, 105468141463, 19161863224, 2103131330, 105677512]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_7_9_r2 (by decide +kernel) (by decide +kernel)))
  (push row_7_9_r1 (by decide +kernel) (by decide +kernel)))
  (push row_7_9_r0 (by decide +kernel) (by decide +kernel)))

theorem uniform_7_9_4 : Bound 7 9 4 268 :=
  finalBound (p := 4) (r := 4) (M := 267) row_7_9_r (by decide +kernel)
#print axioms uniform_7_9_4

private theorem row_8_7_r0 : Score 8 3 124999999974 (atCost [124999999974, 29215976331, 4068047337, 369822485]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 127126479) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 298816568) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 369822485) (t := 4437869812) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 369822485) (t := 8875739632) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 342085799) (t := 12536982270) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_8_7_r1 : Score 7 3 100961538433 (atCost [100961538433, 31065088757, 4437869822, 369822485]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 121348003) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 310650888) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 360576923) (t := 2662721892) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 369822485) (t := 7396449692) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_8_7_r2 : Score 6 3 68910256404 (atCost [68910256404, 36376150559, 4263231427, 369822485]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 260272847) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 369822485) (t := 3657133452) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_8_7_r3 : Score 5 3 24038461535 (atCost [24038461535, 49450549451, 2060439560, 228937729]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 228937729) (t := 1831501836) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_8_7_r : Score 8 4 999999999792 (atCost [999999999792, 293269230769, 57692307694, 6656804734, 369822485]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_8_7_r3 (by decide +kernel) (by decide +kernel)))
  (push row_8_7_r2 (by decide +kernel) (by decide +kernel)))
  (push row_8_7_r1 (by decide +kernel) (by decide +kernel)))
  (push row_8_7_r0 (by decide +kernel) (by decide +kernel)))

theorem uniform_8_7_3 : Bound 8 7 3 197 :=
  finalBound (p := 3) (r := 3) (M := 196) row_8_7_r (by decide +kernel)
#print axioms uniform_8_7_3

private theorem row_8_10_r000 : Score 8 3 1953125000 (atCost [1953125000, 439865543, 63365215, 6521070]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 3025982) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 5278372) (t := 10507242) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 6521070) (t := 111719060) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 6521070) (t := 206705010) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 5404498) (t := 203494494) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_8_10_r001 : Score 7 3 1615751046 (atCost [1615751046, 464104341, 69886284, 6521070]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 3491220) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 5635183) (t := 6742190) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 6521070) (t := 85634784) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 6069934) (t := 133210376) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_8_10_r002 : Score 6 3 1165919170 (atCost [1165919170, 519072295, 72869950, 6072496]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 1996478) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 5174775) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 6072496) (t := 48579976) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_8_10_r003 : Score 5 3 536154570 (atCost [536154570, 699597622, 45956106, 5106234]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 5106234) (t := 40849872) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_8_10_r00 : Score 8 4 15624999701 (atCost [15624999701, 4314742379, 883422048, 109012705, 6521070]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_8_10_r003 (by decide +kernel) (by decide +kernel)))
  (push row_8_10_r002 (by decide +kernel) (by decide +kernel)))
  (push row_8_10_r001 (by decide +kernel) (by decide +kernel)))
  (push row_8_10_r000 (by decide +kernel) (by decide +kernel)))

private theorem row_8_10_r010 : Score 7 3 1727935637 (atCost [1727935637, 523411256, 73235460, 6785394]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 2464092) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 5448905) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 6785394) (t := 87040224) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 6785394) (t := 171272700) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_8_10_r011 : Score 6 3 1228966146 (atCost [1228966146, 586462646, 75272273, 6785394]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 875639) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 5140028) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 6785394) (t := 78892972) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_8_10_r012 : Score 5 3 530408885 (atCost [530408885, 780969531, 45463621, 5051513]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 5051513) (t := 40412096) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_8_10_r01 : Score 7 4 12095549459 (atCost [12095549459, 4721752624, 962824016, 113947824, 6785394]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_8_10_r012 (by decide +kernel) (by decide +kernel)))
  (push row_8_10_r011 (by decide +kernel) (by decide +kernel)))
  (push row_8_10_r010 (by decide +kernel) (by decide +kernel)))

private theorem row_8_10_r020 : Score 6 3 1231602695 (atCost [1231602695, 447019145, 75491982, 6785394]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 5274444) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 6785394) (t := 25436280) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 6785394) (t := 78014136) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_8_10_r021 : Score 5 3 202662930 (atCost [202662930, 754994615, 17371110, 1930123]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 1930123) (t := 15440978) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_8_10_r02 : Score 6 4 7389616082 (atCost [7389616082, 6376301432, 824479055, 109418952, 6785394]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_8_10_r021 (by decide +kernel) (by decide +kernel)))
  (push row_8_10_r020 (by decide +kernel) (by decide +kernel)))

private theorem row_8_10_r030 : Score 5 3 160261813 (atCost [160261813, 72346766, 13736728, 1526303]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 576603) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1373673) (t := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1526303) (t := 12210422) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_8_10_r03 : Score 5 4 801309065 (atCost [801309065, 9989521999, 127293678, 19841940, 1526303]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_8_10_r030 (by decide +kernel) (by decide +kernel)))

private theorem row_8_10_r0 : Score 8 5 124999997608 (atCost [124999997608, 40331151473, 10498696720, 1646510983, 154660195, 6785394]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_8_10_r03 (by decide +kernel) (by decide +kernel)))
  (push row_8_10_r02 (by decide +kernel) (by decide +kernel)))
  (push row_8_10_r01 (by decide +kernel) (by decide +kernel)))
  (push row_8_10_r00 (by decide +kernel) (by decide +kernel)))

private theorem row_8_10_r100 : Score 7 3 1839637282 (atCost [1839637282, 545826454, 80863178, 6738598]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 3158718) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 5983875) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 6738598) (t := 53908780) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 6738598) (t := 134771952) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_8_10_r101 : Score 6 3 1334242392 (atCost [1334242392, 592996642, 87601777, 6738598]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 2316393) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 5929966) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 6738598) (t := 40431582) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_8_10_r102 : Score 5 3 626689633 (atCost [626689633, 816140508, 53716254, 5968473]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 5968473) (t := 47747796) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_8_10_r10 : Score 7 4 12877460850 (atCost [12877460850, 4872006498, 1031005527, 121294768, 6738598]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_8_10_r102 (by decide +kernel) (by decide +kernel)))
  (push row_8_10_r101 (by decide +kernel) (by decide +kernel)))
  (push row_8_10_r100 (by decide +kernel) (by decide +kernel)))

private theorem row_8_10_r110 : Score 6 3 1185234362 (atCost [1185234362, 427448253, 72375685, 6598462]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 5161529) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 6598462) (t := 26808642) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 6598462) (t := 80011132) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_8_10_r11 : Score 6 4 7111406172 (atCost [7111406172, 7111406263, 789326678, 105367995, 6598462]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_8_10_r110 (by decide +kernel) (by decide +kernel)))

private theorem row_8_10_r1 : Score 7 5 90142225950 (atCost [90142225950, 47473790539, 11058039660, 1758774135, 161726357, 6738598]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_8_10_r11 (by decide +kernel) (by decide +kernel)))
  (push row_8_10_r10 (by decide +kernel) (by decide +kernel)))

private theorem row_8_10_r200 : Score 6 3 1212922172 (atCost [1212922172, 377247454, 71629263, 7958807]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 3006660) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 7162926) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 7958807) (t := 63670456) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 7361897) (t := 125749180) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_8_10_r201 : Score 5 3 872501075 (atCost [872501075, 436250542, 74785807, 8309534]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 6816415) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 8309534) (t := 66476270) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_8_10_r202 : Score 4 3 361869412 (atCost [361869412, 599692738, 45233677, 7538946]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 7538946) (t := 60311566) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_8_10_r20 : Score 6 4 7277533032 (atCost [7277533032, 2915027739, 735393771, 111423299, 8309534]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_8_10_r202 (by decide +kernel) (by decide +kernel)))
  (push row_8_10_r201 (by decide +kernel) (by decide +kernel)))
  (push row_8_10_r200 (by decide +kernel) (by decide +kernel)))

private theorem row_8_10_r2 : Score 6 5 43665198192 (atCost [43665198192, 80862045456, 6591996594, 1292510266, 152970969, 9837395]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_8_10_r20 (by decide +kernel) (by decide +kernel)))

private theorem row_8_10_r : Score 8 6 999999980864 (atCost [999999980864, 369004403164, 113822028513, 22024273601, 2729132348, 202157953, 1000000000000]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_8_10_r2 (by decide +kernel) (by decide +kernel)))
  (push row_8_10_r1 (by decide +kernel) (by decide +kernel)))
  (push row_8_10_r0 (by decide +kernel) (by decide +kernel)))

theorem uniform_8_10_5 : Bound 8 10 5 288 :=
  finalBound (p := 4) (r := 5) (M := 287) row_8_10_r (by decide +kernel)
#print axioms uniform_8_10_5

private theorem row_9_10_r000 : Score 9 3 1371742051 (atCost [1371742051, 258350169, 36212262, 3378010]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 1249864) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2706731) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3378010) (t := 44319512) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3378010) (t := 86747328) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3053721) (t := 112528296) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2432167) (t := 89179470) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_9_10_r001 : Score 8 3 1187437884 (atCost [1187437884, 277537263, 38644429, 3513130]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 1207638) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2838609) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3513130) (t := 42157564) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3513130) (t := 84315126) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3249645) (t := 119095086) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_9_10_r002 : Score 7 3 950475345 (atCost [950475345, 298792527, 41542623, 3513130]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 845278) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2823123) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3353559) (t := 24228642) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3513130) (t := 72722348) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_9_10_r003 : Score 6 3 634525311 (atCost [634525311, 353925319, 38824590, 3513130]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 2244800) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3513130) (t := 41436920) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_9_10_r004 : Score 5 3 192195231 (atCost [192195231, 482152760, 16473877, 1830431]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 1830431) (t := 14643456) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_9_10_r00 : Score 9 4 12345678459 (atCost [12345678459, 2846175715, 548048269, 63236342, 3513130]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_9_10_r004 (by decide +kernel) (by decide +kernel)))
  (push row_9_10_r003 (by decide +kernel) (by decide +kernel)))
  (push row_9_10_r002 (by decide +kernel) (by decide +kernel)))
  (push row_9_10_r001 (by decide +kernel) (by decide +kernel)))
  (push row_9_10_r000 (by decide +kernel) (by decide +kernel)))

private theorem row_9_10_r010 : Score 8 3 1258093056 (atCost [1258093056, 311064186, 40302854, 3645609]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 216193) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2599204) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3284563) (t := 24500308) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3645609) (t := 86689996) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3635307) (t := 150796032) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_9_10_r011 : Score 7 3 998067399 (atCost [998067399, 329493387, 43948463, 3645609]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 149801) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2712645) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3374027) (t := 20071938) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3645609) (t := 72107560) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_9_10_r012 : Score 6 3 651366499 (atCost [651366499, 389632124, 40710408, 3392534]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 2093875) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3392534) (t := 27140272) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_9_10_r013 : Score 5 3 165985275 (atCost [165985275, 536274922, 14227311, 1580812]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 1580812) (t := 12646490) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_9_10_r01 : Score 8 4 10064744404 (atCost [10064744404, 3078272705, 593184166, 65822117, 3645609]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_9_10_r013 (by decide +kernel) (by decide +kernel)))
  (push row_9_10_r012 (by decide +kernel) (by decide +kernel)))
  (push row_9_10_r011 (by decide +kernel) (by decide +kernel)))
  (push row_9_10_r010 (by decide +kernel) (by decide +kernel)))

private theorem row_9_10_r020 : Score 7 3 1018873478 (atCost [1018873478, 308792770, 45434613, 3645609]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 1445237) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3210304) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3645609) (t := 25790262) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3645609) (t := 66162960) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_9_10_r021 : Score 6 3 564992521 (atCost [564992521, 404840271, 35312035, 2942670]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 1281218) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2942670) (t := 23541380) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_9_10_r02 : Score 7 4 7132114293 (atCost [7132114293, 3742159167, 581400448, 67308267, 3645609]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_9_10_r021 (by decide +kernel) (by decide +kernel)))
  (push row_9_10_r020 (by decide +kernel) (by decide +kernel)))

private theorem row_9_10_r030 : Score 6 3 536990196 (atCost [536990196, 178996735, 30685155, 3516007]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 2796824) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3409462) (t := 27275708) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3516007) (t := 74155772) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_9_10_r03 : Score 6 4 3221941176 (atCost [3221941176, 5568449314, 332422510, 48265191, 3516007]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_9_10_r030 (by decide +kernel) (by decide +kernel)))

private theorem row_9_10_r0 : Score 9 5 111111106131 (atCost [111111106131, 30593154580, 7230561867, 1053939005, 91341382, 3645609]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_9_10_r03 (by decide +kernel) (by decide +kernel)))
  (push row_9_10_r02 (by decide +kernel) (by decide +kernel)))
  (push row_9_10_r01 (by decide +kernel) (by decide +kernel)))
  (push row_9_10_r00 (by decide +kernel) (by decide +kernel)))

private theorem row_9_10_r100 : Score 8 3 1328245824 (atCost [1328245824, 337973625, 43082331, 3686853]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 2514600) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3281705) (t := 18849898) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3686853) (t := 78376680) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3678374) (t := 138770406) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_9_10_r101 : Score 7 3 1041888141 (atCost [1041888141, 358934837, 46769184, 3686853]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 2592148) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3352819) (t := 13751840) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3686853) (t := 63629268) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_9_10_r102 : Score 6 3 660077927 (atCost [660077927, 433275589, 41254870, 3437906]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 1814419) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3437906) (t := 27503256) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_9_10_r103 : Score 5 3 125543575 (atCost [125543575, 596506424, 10760879, 1195653]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 1195653) (t := 9565220) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_9_10_r10 : Score 8 4 10625966592 (atCost [10625966592, 3332749605, 639549942, 68890303, 3686853]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_9_10_r103 (by decide +kernel) (by decide +kernel)))
  (push row_9_10_r102 (by decide +kernel) (by decide +kernel)))
  (push row_9_10_r101 (by decide +kernel) (by decide +kernel)))
  (push row_9_10_r100 (by decide +kernel) (by decide +kernel)))

private theorem row_9_10_r110 : Score 7 3 1045658721 (atCost [1045658721, 321005298, 47038512, 3686853]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 1291295) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3229185) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3686853) (t := 23902272) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3686853) (t := 62551956) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_9_10_r111 : Score 6 3 521571678 (atCost [521571678, 440245207, 32598233, 2716519]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 650612) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2716519) (t := 21732142) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_9_10_r11 : Score 7 4 7319611038 (atCost [7319611038, 4190180970, 603236372, 69159631, 3686853]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_9_10_r111 (by decide +kernel) (by decide +kernel)))
  (push row_9_10_r110 (by decide +kernel) (by decide +kernel)))

private theorem row_9_10_r120 : Score 6 3 485189544 (atCost [485189544, 161729853, 27725118, 3176836]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 2527029) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3080569) (t := 24644564) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3176836) (t := 67002344) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_9_10_r12 : Score 6 4 2911137264 (atCost [2911137264, 6307821990, 300355443, 43609300, 3176836]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_9_10_r120 (by decide +kernel) (by decide +kernel)))

private theorem row_9_10_r1 : Score 8 5 85007732301 (atCost [85007732301, 33770455035, 7809599205, 1121782066, 94698276, 3686853]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_9_10_r12 (by decide +kernel) (by decide +kernel)))
  (push row_9_10_r11 (by decide +kernel) (by decide +kernel)))
  (push row_9_10_r10 (by decide +kernel) (by decide +kernel)))

private theorem row_9_10_r200 : Score 7 3 1049923454 (atCost [1049923454, 286342762, 47723794, 3976983]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 2982737) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3976983) (t := 7953970) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3976983) (t := 31815872) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3636099) (t := 56359556) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_9_10_r201 : Score 6 3 796418276 (atCost [796418276, 316674901, 51202125, 4076713]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 2547946) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3837947) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 4076713) (t := 28050566) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_9_10_r202 : Score 5 3 441511135 (atCost [441511135, 415158839, 39381671, 4076713]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 411755) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 4076713) (t := 27231196) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_9_10_r20 : Score 7 4 7349463899 (atCost [7349463899, 2570954243, 572685526, 71585692, 4076713]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_9_10_r202 (by decide +kernel) (by decide +kernel)))
  (push row_9_10_r201 (by decide +kernel) (by decide +kernel)))
  (push row_9_10_r200 (by decide +kernel) (by decide +kernel)))

private theorem row_9_10_r2 : Score 7 5 51446247293 (atCost [51446247293, 52395245094, 6007067399, 1002199678, 96045970, 4076713]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_9_10_r20 (by decide +kernel) (by decide +kernel)))

private theorem row_9_10_r300 : Score 6 3 186044515 (atCost [186044515, 60264055, 10781184, 1197909]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 194532) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1023694) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1197909) (t := 9583266) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1180632) (t := 22990656) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_9_10_r301 : Score 5 3 135455888 (atCost [135455888, 67727952, 11610506, 1290056]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 1058249) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1290056) (t := 10320444) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_9_10_r302 : Score 4 3 59572948 (atCost [59572948, 91830118, 7446619, 1241103]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 1241103) (t := 9928822) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_9_10_r30 : Score 6 4 1116267090 (atCost [1116267090, 438987704, 114169976, 16770731, 1290056]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_9_10_r302 (by decide +kernel) (by decide +kernel)))
  (push row_9_10_r301 (by decide +kernel) (by decide +kernel)))
  (push row_9_10_r300 (by decide +kernel) (by decide +kernel)))

private theorem row_9_10_r3 : Score 6 5 6697602540 (atCost [6697602540, 83388461475, 1009837584, 198023631, 23221012, 19457047]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_9_10_r30 (by decide +kernel) (by decide +kernel)))

private theorem row_9_10_r : Score 9 6 999999955179 (atCost [999999955179, 319938126658, 88437649516, 15662073907, 1784670061, 120506254, 1000000000000]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_9_10_r3 (by decide +kernel) (by decide +kernel)))
  (push row_9_10_r2 (by decide +kernel) (by decide +kernel)))
  (push row_9_10_r1 (by decide +kernel) (by decide +kernel)))
  (push row_9_10_r0 (by decide +kernel) (by decide +kernel)))

theorem uniform_9_10_5 : Bound 9 10 5 493 :=
  finalBound (p := 4) (r := 5) (M := 492) row_9_10_r (by decide +kernel)
#print axioms uniform_9_10_5

private theorem row_10_7_r0 : Score 10 3 99999999927 (atCost [99999999927, 18963983993, 2067585594, 155624722]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 41440640) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 111778074) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 136356899) (t := 1046390974) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 155624722) (t := 4401956412) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 155624722) (t := 7203201408) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 144138135) (t := 8827627008) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_10_7_r1 : Score 9 3 85237883490 (atCost [85237883490, 19786571810, 2223210316, 155624722]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 48732770) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 119806334) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 143344132) (t := 1000656384) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 155624722) (t := 3557136496) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 155624722) (t := 6269453076) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_10_7_r2 : Score 8 3 66785237789 (atCost [66785237789, 21426189418, 2306580703, 155624722]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 20053357) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 110800273) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 139109445) (t := 672997504) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 155624722) (t := 3223654948) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_10_7_r3 : Score 7 3 43060407796 (atCost [43060407796, 26120906344, 1908557999, 155624722]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 78423618) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 155624722) (t := 2948249100) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_10_7_r4 : Score 6 3 11427301023 (atCost [11427301023, 34001222766, 714206314, 59517193]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 59517193) (t := 476137552) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_10_7_r : Score 10 4 999999999244 (atCost [999999999244, 232859048466, 37572254339, 3468208092, 155624722]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_10_7_r4 (by decide +kernel) (by decide +kernel)))
  (push row_10_7_r3 (by decide +kernel) (by decide +kernel)))
  (push row_10_7_r2 (by decide +kernel) (by decide +kernel)))
  (push row_10_7_r1 (by decide +kernel) (by decide +kernel)))
  (push row_10_7_r0 (by decide +kernel) (by decide +kernel)))

theorem uniform_10_7_3 : Bound 10 7 3 454 :=
  finalBound (p := 3) (r := 3) (M := 453) row_10_7_r (by decide +kernel)
#print axioms uniform_10_7_3

private theorem row_11_8_r00 : Score 11 3 8264462679 (atCost [8264462679, 1277354420, 149316463, 10642376]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 4802690) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 8693013) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 10139187) (t := 92198864) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 10642376) (t := 254124228) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 10359318) (t := 409375290) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 8955766) (t := 393731526) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 7584135) (t := 332731092) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_11_8_r01 : Score 10 3 7373843021 (atCost [7373843021, 1398374410, 152460516, 11475523]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 3055768) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 8242340) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 10054744) (t := 77159240) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 11475523) (t := 324593388) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 11475523) (t := 531152802) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 10628520) (t := 650935392) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_11_8_r02 : Score 9 3 6285307673 (atCost [6285307673, 1459030745, 163936039, 11475523]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 3593478) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 8834331) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 10569971) (t := 73786820) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 11475523) (t := 262297684) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 11475523) (t := 462299664) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_11_8_r03 : Score 8 3 4924638554 (atCost [4924638554, 1579933573, 170083640, 11475523]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 1478703) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 8170238) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 10257712) (t := 49625776) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 11475523) (t := 237707280) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_11_8_r04 : Score 7 3 3175206876 (atCost [3175206876, 1863317090, 151200327, 10080022]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 6073564) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 10080022) (t := 80640188) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_11_8_r05 : Score 6 3 842631192 (atCost [842631192, 2507196792, 52664452, 4388704]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 4388704) (t := 35109624) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_11_8_r0 : Score 11 4 90909089469 (atCost [90909089469, 17170660695, 2770519057, 255740223, 11475523]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_11_8_r05 (by decide +kernel) (by decide +kernel)))
  (push row_11_8_r04 (by decide +kernel) (by decide +kernel)))
  (push row_11_8_r03 (by decide +kernel) (by decide +kernel)))
  (push row_11_8_r02 (by decide +kernel) (by decide +kernel)))
  (push row_11_8_r01 (by decide +kernel) (by decide +kernel)))
  (push row_11_8_r00 (by decide +kernel) (by decide +kernel)))

private theorem row_11_8_r10 : Score 10 3 7730889370 (atCost [7730889370, 1453475714, 163497484, 11499887]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 3708087) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 8874938) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 10599904) (t := 75801384) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 11499887) (t := 266001024) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 11499887) (t := 468000858) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 10092732) (t := 472368504) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_11_8_r11 : Score 9 3 6528624441 (atCost [6528624441, 1522831217, 175265231, 11466404]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 3498397) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 9074680) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 10743359) (t := 57717180) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 11466404) (t := 216251396) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 11089280) (t := 345657894) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_11_8_r12 : Score 8 3 5025793404 (atCost [5025793404, 1692158951, 176113445, 11499887]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 7599424) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 10004002) (t := 27925186) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 11499887) (t := 215537180) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_11_8_r13 : Score 7 3 3093581943 (atCost [3093581943, 2116627144, 134720987, 11499887]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 4522939) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 11499887) (t := 243108368) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_11_8_r14 : Score 6 3 517299996 (atCost [517299996, 2763296819, 32331250, 2694271]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 2694271) (t := 21554176) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_11_8_r1 : Score 10 4 77308893596 (atCost [77308893596, 18551273627, 2924953070, 266996467, 11499887]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_11_8_r14 (by decide +kernel) (by decide +kernel)))
  (push row_11_8_r13 (by decide +kernel) (by decide +kernel)))
  (push row_11_8_r12 (by decide +kernel) (by decide +kernel)))
  (push row_11_8_r11 (by decide +kernel) (by decide +kernel)))
  (push row_11_8_r10 (by decide +kernel) (by decide +kernel)))

private theorem row_11_8_r20 : Score 9 3 6742936844 (atCost [6742936844, 1587854828, 177284178, 12075704]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 3132141) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 9163761) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 11077324) (t := 66369956) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 12075704) (t := 256919608) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 12075704) (t := 457833636) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_11_8_r21 : Score 8 3 4982450800 (atCost [4982450800, 1832377807, 167678635, 11977045]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 6100441) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 9411060) (t := 22263010) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 11977045) (t := 287449060) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_11_8_r22 : Score 7 3 2718968805 (atCost [2718968805, 2313263610, 115477440, 10497949]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 1878265) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 10497949) (t := 251950772) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_11_8_r2 : Score 9 4 60686431596 (atCost [60686431596, 20826825218, 3006128252, 273889813, 12075704]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_11_8_r22 (by decide +kernel) (by decide +kernel)))
  (push row_11_8_r21 (by decide +kernel) (by decide +kernel)))
  (push row_11_8_r20 (by decide +kernel) (by decide +kernel)))

private theorem row_11_8_r30 : Score 8 3 4988544205 (atCost [4988544205, 1247136073, 178162296, 11877486]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 9977089) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 11877486) (t := 23754960) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 11877486) (t := 95019876) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 11135144) (t := 178162336) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_11_8_r31 : Score 7 3 1784629700 (atCost [1784629700, 2039501635, 75795085, 6890462]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 6890462) (t := 165371076) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_11_8_r3 : Score 8 4 39908353640 (atCost [39908353640, 27415946221, 2494272145, 261304701, 15598678]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_11_8_r31 (by decide +kernel) (by decide +kernel)))
  (push row_11_8_r30 (by decide +kernel) (by decide +kernel)))

private theorem row_11_8_r40 : Score 7 3 1884811826 (atCost [1884811826, 628270609, 80049923, 7277266]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 5026165) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 6468681) (t := 46897946) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 7277266) (t := 174654402) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_11_8_r4 : Score 7 4 13193682780 (atCost [13193682780, 38224430355, 1108570147, 123713519, 41130322]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_11_8_r40 (by decide +kernel) (by decide +kernel)))

private theorem row_11_8_r : Score 11 5 999999984159 (atCost [999999984159, 226911055134, 44875851265, 5327921287, 370495453, 1000000000000]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_11_8_r4 (by decide +kernel) (by decide +kernel)))
  (push row_11_8_r3 (by decide +kernel) (by decide +kernel)))
  (push row_11_8_r2 (by decide +kernel) (by decide +kernel)))
  (push row_11_8_r1 (by decide +kernel) (by decide +kernel)))
  (push row_11_8_r0 (by decide +kernel) (by decide +kernel)))

theorem uniform_11_8_4 : Bound 11 8 4 376 :=
  finalBound (p := 3) (r := 4) (M := 375) row_11_8_r (by decide +kernel)
#print axioms uniform_11_8_4

private theorem row_12_8_r00 : Score 12 3 6944444371 (atCost [6944444371, 963942800, 103924297, 7695432]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 1574759) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 5374017) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 6653621) (t := 44989004) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 7431127) (t := 179015934) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 7695432) (t := 346078650) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 7163225) (t := 429333224) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 6094513) (t := 387508224) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 5093954) (t := 309651320) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_12_8_r01 : Score 11 3 6288534600 (atCost [6288534600, 1041256723, 106585334, 8198872]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 327955) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 5010422) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 6559097) (t := 36075018) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 7601037) (t := 181741624) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 8198872) (t := 393545872) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 8198872) (t := 590318800) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 6921126) (t := 531542528) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_12_8_r02 : Score 10 3 5501442920 (atCost [5501442920, 1051915256, 117243867, 7925576]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 1934934) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 5989731) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 7261858) (t := 41462870) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 7925576) (t := 165070612) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 7925576) (t := 295159374) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 7086168) (t := 316944990) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_12_8_r03 : Score 9 3 4539442014 (atCost [4539442014, 1134860510, 121531194, 7766048]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 5253984) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 6757156) (t := 13709540) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 7604596) (t := 122242904) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 7766048) (t := 249334884) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_12_8_r04 : Score 8 3 3336940837 (atCost [3336940837, 1325142660, 111709629, 8198872]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 3178961) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 5865301) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 8198872) (t := 215220402) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_12_8_r05 : Score 7 3 1790867815 (atCost [1790867815, 1650749911, 76060025, 6914548]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 648694) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 6914548) (t := 165949170) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_12_8_r0 : Score 12 4 83333332259 (atCost [83333332259, 14159451659, 2107110067, 188574054, 8198872]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_12_8_r05 (by decide +kernel) (by decide +kernel)))
  (push row_12_8_r04 (by decide +kernel) (by decide +kernel)))
  (push row_12_8_r03 (by decide +kernel) (by decide +kernel)))
  (push row_12_8_r02 (by decide +kernel) (by decide +kernel)))
  (push row_12_8_r01 (by decide +kernel) (by decide +kernel)))
  (push row_12_8_r00 (by decide +kernel) (by decide +kernel)))

private theorem row_12_8_r10 : Score 11 3 6589598509 (atCost [6589598509, 1107850351, 112091194, 8317504]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 4862717) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 6540756) (t := 24366340) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 7669731) (t := 165213704) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 8317504) (t := 375458340) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 8317504) (t := 567151152) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 7175697) (t := 538409848) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_12_8_r11 : Score 10 3 5743554416 (atCost [5743554416, 1118040248, 123413560, 7983630]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 1226826) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 5886081) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 7264471) (t := 29222778) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 7983630) (t := 145036160) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 7983630) (t := 265456020) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 7289813) (t := 309251712) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_12_8_r12 : Score 9 3 4709500539 (atCost [4709500539, 1177375158, 131423392, 7444538]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 5450811) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 6865161) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 7444538) (t := 69869472) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 7440888) (t := 158868128) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_12_8_r13 : Score 8 3 3416933282 (atCost [3416933282, 1426979368, 114540417, 8349541]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 2606364) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 5801615) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 8349541) (t := 214507926) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_12_8_r14 : Score 7 3 1755060951 (atCost [1755060951, 1781526675, 74539269, 6776297]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 6776297) (t := 162631120) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_12_8_r1 : Score 11 4 72485583594 (atCost [72485583594, 15050039434, 2228762294, 195266235, 8349541]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_12_8_r14 (by decide +kernel) (by decide +kernel)))
  (push row_12_8_r13 (by decide +kernel) (by decide +kernel)))
  (push row_12_8_r12 (by decide +kernel) (by decide +kernel)))
  (push row_12_8_r11 (by decide +kernel) (by decide +kernel)))
  (push row_12_8_r10 (by decide +kernel) (by decide +kernel)))

private theorem row_12_8_r20 : Score 10 3 5946828587 (atCost [5946828587, 1132147277, 132951850, 8100544]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 2288738) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 6565924) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 7712971) (t := 27189198) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 8100544) (t := 116236120) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 7687454) (t := 175438368) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 6993833) (t := 209400852) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_12_8_r21 : Score 9 3 4787672007 (atCost [4787672007, 1280206021, 131063488, 7709617]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 4384509) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 6493470) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 7346095) (t := 63433648) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 7709617) (t := 185030814) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_12_8_r22 : Score 8 3 3338726474 (atCost [3338726474, 1543931389, 112111790, 8100544]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 1161406) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 5232639) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 8100544) (t := 202188012) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_12_8_r23 : Score 7 3 1475796417 (atCost [1475796417, 1952642249, 62678612, 5698056]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 5698056) (t := 136753368) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_12_8_r2 : Score 10 4 59468285100 (atCost [59468285100, 16379237037, 2328713927, 205856746, 8100544]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_12_8_r23 (by decide +kernel) (by decide +kernel)))
  (push row_12_8_r22 (by decide +kernel) (by decide +kernel)))
  (push row_12_8_r21 (by decide +kernel) (by decide +kernel)))
  (push row_12_8_r20 (by decide +kernel) (by decide +kernel)))

private theorem row_12_8_r30 : Score 9 3 4839805998 (atCost [4839805998, 1031434077, 132235138, 8815676]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 5712558) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 8081036) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 8815676) (t := 70525416) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 8815676) (t := 176313528) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 7836156) (t := 193944828) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_12_8_r31 : Score 8 3 2866889122 (atCost [2866889122, 1413942245, 96481848, 6891561]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 180577) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 4235997) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 6891561) (t := 165397500) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_12_8_r32 : Score 7 3 330281777 (atCost [330281777, 2005150703, 14027413, 1275219]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 1275219) (t := 30605240) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_12_8_r3 : Score 9 4 43558253857 (atCost [43558253857, 20623140881, 2089315182, 202760546, 9500137]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_12_8_r32 (by decide +kernel) (by decide +kernel)))
  (push row_12_8_r31 (by decide +kernel) (by decide +kernel)))
  (push row_12_8_r30 (by decide +kernel) (by decide +kernel)))

private theorem row_12_8_r40 : Score 8 3 2958839344 (atCost [2958839344, 739709846, 105672835, 7044856]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 5917679) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 7044856) (t := 14089722) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 7044856) (t := 56358868) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 6604552) (t := 105672820) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_12_8_r4 : Score 8 4 23670714752 (atCost [23670714752, 26981724493, 1479419692, 154986827, 17682117]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_12_8_r40 (by decide +kernel) (by decide +kernel)))

private theorem row_12_8_r : Score 12 5 999999987108 (atCost [999999987108, 202658569855, 37337662396, 4181424661, 278761646, 1000000000000]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_12_8_r4 (by decide +kernel) (by decide +kernel)))
  (push row_12_8_r3 (by decide +kernel) (by decide +kernel)))
  (push row_12_8_r2 (by decide +kernel) (by decide +kernel)))
  (push row_12_8_r1 (by decide +kernel) (by decide +kernel)))
  (push row_12_8_r0 (by decide +kernel) (by decide +kernel)))

theorem uniform_12_8_4 : Bound 12 8 4 520 :=
  finalBound (p := 3) (r := 4) (M := 519) row_12_8_r (by decide +kernel)
#print axioms uniform_12_8_4

private theorem row_13_8_r00 : Score 13 3 5917159586 (atCost [5917159586, 794842356, 73596514, 4906434]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 1635478) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3347247) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 4030285) (t := 30139512) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 4633855) (t := 142286646) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 4906434) (t := 274760272) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 4715275) (t := 354282888) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 4205515) (t := 357468760) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3632648) (t := 317502780) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_13_8_r01 : Score 12 3 5357826150 (atCost [5357826150, 814468093, 78502949, 4906434]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 2180637) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3747772) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 4395347) (t := 37615964) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 4906434) (t := 147192990) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 4906434) (t := 235508802) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 4715275) (t := 315031408) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 4139804) (t := 299292504) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_13_8_r02 : Score 11 3 4696795565 (atCost [4696795565, 832589280, 84541125, 4793260]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 2471525) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3983786) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 4531842) (t := 30318798) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 4793260) (t := 102815420) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 4742760) (t := 175710690) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 4333951) (t := 194853312) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_13_8_r03 : Score 10 3 3903559050 (atCost [3903559050, 919073273, 84325251, 4906434]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 1052158) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3342097) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 4139317) (t := 13479446) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 4655973) (t := 91048512) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 4906434) (t := 200574990) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_13_8_r04 : Score 9 3 2934047710 (atCost [2934047710, 1035439357, 80320147, 4724715]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 2516528) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3738236) (t := 3842090) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 4724715) (t := 113393208) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_13_8_r05 : Score 8 3 1722158307 (atCost [1722158307, 1272299744, 57957255, 4139804]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 1311541) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 4139804) (t := 99355302) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_13_8_r06 : Score 7 3 164015089 (atCost [164015089, 1636205179, 6965892, 633263]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 633263) (t := 15198318) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_13_8_r0 : Score 13 4 76923074618 (atCost [76923074618, 12629161883, 1678000533, 132473726, 4906434]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_13_8_r06 (by decide +kernel) (by decide +kernel)))
  (push row_13_8_r05 (by decide +kernel) (by decide +kernel)))
  (push row_13_8_r04 (by decide +kernel) (by decide +kernel)))
  (push row_13_8_r03 (by decide +kernel) (by decide +kernel)))
  (push row_13_8_r02 (by decide +kernel) (by decide +kernel)))
  (push row_13_8_r01 (by decide +kernel) (by decide +kernel)))
  (push row_13_8_r00 (by decide +kernel) (by decide +kernel)))

private theorem row_13_8_r10 : Score 12 3 5594048784 (atCost [5594048784, 880929073, 80868243, 5021941]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 1428122) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3467649) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 4236270) (t := 24659394) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 4748042) (t := 113346892) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 5021941) (t := 237950046) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 4999641) (t := 352982256) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 4459305) (t := 351938376) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_13_8_r11 : Score 11 3 4894426772 (atCost [4894426772, 911577910, 85890184, 5021941]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 1558043) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3638820) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 4382654) (t := 21056408) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 4842056) (t := 101908416) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 5021941) (t := 207818400) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 4827960) (t := 278470528) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_13_8_r12 : Score 10 3 4054880388 (atCost [4054880388, 975858647, 88291233, 5021941]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 701138) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3286602) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 4157242) (t := 6336182) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 4729459) (t := 81945296) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 5021941) (t := 193412106) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_13_8_r13 : Score 9 3 3028768013 (atCost [3028768013, 1111376328, 82387928, 4964778]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 2349899) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3744906) (t := 8) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 4964778) (t := 131234460) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_13_8_r14 : Score 8 3 1746127732 (atCost [1746127732, 1378371108, 56015520, 5021941]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 1072177) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 5021941) (t := 206276508) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_13_8_r15 : Score 7 3 97018692 (atCost [97018692, 1745756838, 4120485, 374590]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 374590) (t := 8990190) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_13_8_r1 : Score 12 4 67128585153 (atCost [67128585153, 13289891012, 1770479752, 136109594, 5021941]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_13_8_r15 (by decide +kernel) (by decide +kernel)))
  (push row_13_8_r14 (by decide +kernel) (by decide +kernel)))
  (push row_13_8_r13 (by decide +kernel) (by decide +kernel)))
  (push row_13_8_r12 (by decide +kernel) (by decide +kernel)))
  (push row_13_8_r11 (by decide +kernel) (by decide +kernel)))
  (push row_13_8_r10 (by decide +kernel) (by decide +kernel)))

private theorem row_13_8_r20 : Score 11 3 5050297877 (atCost [5050297877, 913449287, 93165418, 4909276]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 2236350) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 4071431) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 4656627) (t := 18560752) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 4909276) (t := 78991720) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 4792451) (t := 131120436) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 4490544) (t := 168475620) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_13_8_r21 : Score 10 3 4123914267 (atCost [4123914267, 990549336, 94950459, 4635219]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 748690) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3359377) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 4185187) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 4521450) (t := 36171582) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 4635219) (t := 102260940) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_13_8_r22 : Score 9 3 2991667728 (atCost [2991667728, 1194328592, 81346859, 4909276]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 1758049) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3510428) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 4909276) (t := 130487622) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_13_8_r23 : Score 8 3 1576359663 (atCost [1576359663, 1473749498, 53050567, 3789326]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 299155) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3789326) (t := 90943812) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_13_8_r2 : Score 11 4 55553276261 (atCost [55553276261, 14314133591, 1845103467, 142258178, 4909276]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_13_8_r23 (by decide +kernel) (by decide +kernel)))
  (push row_13_8_r22 (by decide +kernel) (by decide +kernel)))
  (push row_13_8_r21 (by decide +kernel) (by decide +kernel)))
  (push row_13_8_r20 (by decide +kernel) (by decide +kernel)))

private theorem row_13_8_r30 : Score 10 3 4166290881 (atCost [4166290881, 807472546, 95675469, 5315304]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 1031426) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 4335189) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 5114976) (t := 3018150) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 5315304) (t := 42522444) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 5195746) (t := 95306756) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 4693295) (t := 105400804) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_13_8_r31 : Score 9 3 2657189476 (atCost [2657189476, 1129862244, 67336190, 5179707]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 1158791) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2983061) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 5179707) (t := 248625944) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_13_8_r32 : Score 8 3 770813056 (atCost [770813056, 1486965994, 25940824, 1852916]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 1852916) (t := 44469984) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_13_8_r3 : Score 10 4 41662907641 (atCost [41662907641, 17748202357, 1668551767, 143513205, 5315304]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_13_8_r32 (by decide +kernel) (by decide +kernel)))
  (push row_13_8_r31 (by decide +kernel) (by decide +kernel)))
  (push row_13_8_r30 (by decide +kernel) (by decide +kernel)))

private theorem row_13_8_r40 : Score 9 3 2742865623 (atCost [2742865623, 669690238, 77744081, 4319116]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 512838) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3397199) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 4091794) (t := 10) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 4319116) (t := 34552956) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 4264991) (t := 81402848) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_13_8_r41 : Score 8 3 281720704 (atCost [281720704, 1225275967, 9480988, 677213]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 677213) (t := 16253088) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_13_8_r4 : Score 9 4 24685790607 (atCost [24685790607, 22432025173, 1291642886, 112297009, 9881742]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_13_8_r41 (by decide +kernel) (by decide +kernel)))
  (push row_13_8_r40 (by decide +kernel) (by decide +kernel)))

private theorem row_13_8_r50 : Score 8 3 433049182 (atCost [433049182, 113960339, 15194712, 1012981]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 729346) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 949669) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1012981) (t := 8103860) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 989239) (t := 18360272) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_13_8_r5 : Score 8 4 3464393456 (atCost [3464393456, 31222904991, 220323323, 22285579, 24152194]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_13_8_r50 (by decide +kernel) (by decide +kernel)))

private theorem row_13_8_r : Score 13 5 999999970034 (atCost [999999970034, 194456969127, 32765168284, 3267685286, 191350945, 1000000000000]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_13_8_r5 (by decide +kernel) (by decide +kernel)))
  (push row_13_8_r4 (by decide +kernel) (by decide +kernel)))
  (push row_13_8_r3 (by decide +kernel) (by decide +kernel)))
  (push row_13_8_r2 (by decide +kernel) (by decide +kernel)))
  (push row_13_8_r1 (by decide +kernel) (by decide +kernel)))
  (push row_13_8_r0 (by decide +kernel) (by decide +kernel)))

theorem uniform_13_8_4 : Bound 13 8 4 706 :=
  finalBound (p := 3) (r := 4) (M := 705) row_13_8_r (by decide +kernel)
#print axioms uniform_13_8_4

private theorem row_14_8_r00 : Score 14 3 5102040440 (atCost [5102040440, 629342700, 56668945, 3159292]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 311570) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2031026) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2597122) (t := 935478) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2969163) (t := 46487216) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3159292) (t := 114924378) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3119390) (t := 170526440) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2925120) (t := 201875320) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2608398) (t := 193531144) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2295928) (t := 171140856) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_14_8_r01 : Score 13 3 4657574149 (atCost [4657574149, 661937657, 58675110, 3255386]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 111160) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1999849) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2632590) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3027529) (t := 43832228) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3255386) (t := 116724924) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3255386) (t := 181676320) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3070915) (t := 218484080) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2746100) (t := 211631920) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_14_8_r02 : Score 12 3 4139029775 (atCost [4139029775, 684803527, 61930496, 3255386]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 139855) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2084584) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2734015) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3078954) (t := 35541784) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3255386) (t := 97192608) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3205727) (t := 147744798) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3037412) (t := 184936320) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_14_8_r03 : Score 11 3 3526204549 (atCost [3526204549, 730696115, 63534287, 3249030]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 1759243) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2605696) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2962309) (t := 21046876) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3176714) (t := 76241108) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3249030) (t := 145137138) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_14_8_r04 : Score 10 3 2790814480 (atCost [2790814480, 795190549, 63427604, 3171380]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 1181466) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2344597) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2826936) (t := 14491592) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3171380) (t := 76113104) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_14_8_r05 : Score 9 3 1892004167 (atCost [1892004167, 951686983, 51794000, 3046706]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 1836557) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3046706) (t := 73120956) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_14_8_r06 : Score 8 3 768491591 (atCost [768491591, 1185000098, 25862698, 1847336]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 1847336) (t := 44336100) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_14_8_r0 : Score 14 4 71428566160 (atCost [71428566160, 10880106450, 1366038985, 97739742, 3255386]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_14_8_r06 (by decide +kernel) (by decide +kernel)))
  (push row_14_8_r05 (by decide +kernel) (by decide +kernel)))
  (push row_14_8_r04 (by decide +kernel) (by decide +kernel)))
  (push row_14_8_r03 (by decide +kernel) (by decide +kernel)))
  (push row_14_8_r02 (by decide +kernel) (by decide +kernel)))
  (push row_14_8_r01 (by decide +kernel) (by decide +kernel)))
  (push row_14_8_r00 (by decide +kernel) (by decide +kernel)))

private theorem row_14_8_r10 : Score 13 3 4844052546 (atCost [4844052546, 700326953, 61318040, 3227053]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 1872114) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2621996) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2981157) (t := 28994284) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3227053) (t := 96787392) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3227053) (t := 154874346) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3126313) (t := 209749792) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2830015) (t := 211299400) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_14_8_r11 : Score 12 3 4297363846 (atCost [4297363846, 739179445, 63360362, 3334756]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 1753547) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2618450) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2995203) (t := 23039426) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3279265) (t := 92051988) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3334756) (t := 160068304) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3271007) (t := 225822672) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_14_8_r12 : Score 11 3 3651224928 (atCost [3651224928, 774345707, 66179772, 3334756]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 1614700) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2594117) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2989912) (t := 17136056) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3236008) (t := 71825744) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3334756) (t := 143151840) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_14_8_r13 : Score 10 3 2875858178 (atCost [2875858178, 853505409, 64737558, 3334756]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 919365) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2282905) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2856577) (t := 13353734) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3334756) (t := 91779516) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_14_8_r14 : Score 9 3 1928187986 (atCost [1928187986, 1013867157, 52784534, 3104973]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 1785783) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3104973) (t := 74519394) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_14_8_r15 : Score 8 3 743599976 (atCost [743599976, 1260968436, 25024999, 1787500]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 1787500) (t := 42900006) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_14_8_r1 : Score 13 4 62972683098 (atCost [62972683098, 11404892057, 1436143433, 100042678, 3334756]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_14_8_r15 (by decide +kernel) (by decide +kernel)))
  (push row_14_8_r14 (by decide +kernel) (by decide +kernel)))
  (push row_14_8_r13 (by decide +kernel) (by decide +kernel)))
  (push row_14_8_r12 (by decide +kernel) (by decide +kernel)))
  (push row_14_8_r11 (by decide +kernel) (by decide +kernel)))
  (push row_14_8_r10 (by decide +kernel) (by decide +kernel)))

private theorem row_14_8_r20 : Score 12 3 4425727360 (atCost [4425727360, 746630496, 67860391, 3281789]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 2019169) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2810948) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3125184) (t := 20538418) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3281789) (t := 69864492) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3272055) (t := 122910564) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3059805) (t := 143602554) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_14_8_r21 : Score 11 3 3717650706 (atCost [3717650706, 779950755, 71314404, 3148775]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 1742997) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2691013) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3007777) (t := 7760042) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3148775) (t := 42214984) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3100626) (t := 74415000) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_14_8_r22 : Score 10 3 2867958878 (atCost [2867958878, 908377391, 64968600, 3281789]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 416405) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2053133) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2727905) (t := 6458050) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3281789) (t := 82766016) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_14_8_r23 : Score 9 3 1829446529 (atCost [1829446529, 1092443059, 50081467, 2945969]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 1439460) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2945969) (t := 70703292) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_14_8_r24 : Score 8 3 531306034 (atCost [531306034, 1367931354, 17880492, 1277178]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 1277178) (t := 30652272) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_14_8_r2 : Score 12 4 53108728253 (atCost [53108728253, 12214570487, 1493094798, 103960070, 3281789]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_14_8_r24 (by decide +kernel) (by decide +kernel)))
  (push row_14_8_r23 (by decide +kernel) (by decide +kernel)))
  (push row_14_8_r22 (by decide +kernel) (by decide +kernel)))
  (push row_14_8_r21 (by decide +kernel) (by decide +kernel)))
  (push row_14_8_r20 (by decide +kernel) (by decide +kernel)))

private theorem row_14_8_r30 : Score 11 3 3768240648 (atCost [3768240648, 700444752, 71737920, 3416091]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 1231561) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2817673) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3255677) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3416091) (t := 27328710) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3402162) (t := 66873168) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3183840) (t := 85354560) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_14_8_r31 : Score 10 3 2699027388 (atCost [2699027388, 895067358, 58084066, 3416091]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 40308) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1775181) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2542071) (t := 10935418) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3416091) (t := 143412708) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_14_8_r32 : Score 9 3 1392211287 (atCost [1392211287, 1135582276, 35280209, 2713862]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 501229) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2713862) (t := 130265358) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_14_8_r3 : Score 11 4 41450647128 (atCost [41450647128, 14460373720, 1417823952, 105898834, 3416091]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_14_8_r32 (by decide +kernel) (by decide +kernel)))
  (push row_14_8_r31 (by decide +kernel) (by decide +kernel)))
  (push row_14_8_r30 (by decide +kernel) (by decide +kernel)))

private theorem row_14_8_r40 : Score 10 3 2746095198 (atCost [2746095198, 538901986, 62560923, 3475607]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 412683) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2733738) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3292680) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3475607) (t := 27804868) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3432053) (t := 65505184) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 3114327) (t := 73646316) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_14_8_r41 : Score 9 3 971099106 (atCost [971099106, 889278026, 26584033, 1563767]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 159807) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1563767) (t := 37530444) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_14_8_r4 : Score 10 4 27460951980 (atCost [27460951980, 18721060584, 1101950294, 93841386, 5135374]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_14_8_r41 (by decide +kernel) (by decide +kernel)))
  (push row_14_8_r40 (by decide +kernel) (by decide +kernel)))

private theorem row_14_8_r50 : Score 9 3 1151381564 (atCost [1151381564, 244738110, 31519302, 2101287]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 1379433) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1931330) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2101287) (t := 16810308) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2095493) (t := 41562232) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1854077) (t := 44497890) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_14_8_r5 : Score 9 4 10362434076 (atCost [10362434076, 24663473011, 496892527, 48329598, 11466269]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_14_8_r50 (by decide +kernel) (by decide +kernel)))

private theorem row_14_8_r : Score 14 5 999992498936 (atCost [999992498936, 181347618662, 28638613265, 2636655631, 140059760, 1000000000000]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_14_8_r5 (by decide +kernel) (by decide +kernel)))
  (push row_14_8_r4 (by decide +kernel) (by decide +kernel)))
  (push row_14_8_r3 (by decide +kernel) (by decide +kernel)))
  (push row_14_8_r2 (by decide +kernel) (by decide +kernel)))
  (push row_14_8_r1 (by decide +kernel) (by decide +kernel)))
  (push row_14_8_r0 (by decide +kernel) (by decide +kernel)))

theorem uniform_14_8_4 : Bound 14 8 4 933 :=
  finalBound (p := 3) (r := 4) (M := 932) row_14_8_r (by decide +kernel)
#print axioms uniform_14_8_4

private theorem row_15_8_r00 : Score 15 3 4444444275 (atCost [4444444275, 509497111, 42534537, 2315742]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 1074249) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1714775) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1993355) (t := 14598676) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2217581) (t := 64124442) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2315742) (t := 122872104) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2276811) (t := 169729368) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2117645) (t := 188771680) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1899861) (t := 182610150) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1672472) (t := 160019830) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_15_8_r01 : Score 14 3 4092912350 (atCost [4092912350, 541049250, 43379337, 2428891]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 890868) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1653549) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1978675) (t := 12175076) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2240483) (t := 62353530) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2428891) (t := 138743504) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2428891) (t := 197718290) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2346815) (t := 246782980) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2095950) (t := 236910630) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_15_8_r02 : Score 13 3 3687298501 (atCost [3687298501, 553699267, 45940114, 2417901]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 1064440) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1794536) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2101271) (t := 13183322) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2314276) (t := 57615060) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2417901) (t := 116059288) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2417901) (t := 174088912) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2247408) (t := 192347180) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_15_8_r03 : Score 12 3 3214082313 (atCost [3214082313, 564836219, 49104038, 2338211]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 1136739) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1864722) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2138170) (t := 8700424) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2296519) (t := 42421824) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2338211) (t := 84165954) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2232002) (t := 107136144) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_15_8_r04 : Score 11 3 2654826794 (atCost [2654826794, 624339754, 48064088, 2428891]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 459090) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1526968) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1931688) (t := 456224) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2227511) (t := 39404792) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2428891) (t := 105095814) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_15_8_r05 : Score 10 3 1983720254 (atCost [1983720254, 713891345, 43454365, 2428891]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 1085816) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1743531) (t := 267820) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2428891) (t := 89034114) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_15_8_r06 : Score 9 3 1163479177 (atCost [1163479177, 869109611, 29483878, 2267991]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 574941) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2267991) (t := 108863608) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_15_8_r07 : Score 8 3 138177532 (atCost [138177532, 1072429196, 4650205, 332158]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 332158) (t := 7971834) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_15_8_r0 : Score 15 4 66666664114 (atCost [66666664114, 9365892345, 1104980637, 74954926, 2428891]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_15_8_r07 (by decide +kernel) (by decide +kernel)))
  (push row_15_8_r06 (by decide +kernel) (by decide +kernel)))
  (push row_15_8_r05 (by decide +kernel) (by decide +kernel)))
  (push row_15_8_r04 (by decide +kernel) (by decide +kernel)))
  (push row_15_8_r03 (by decide +kernel) (by decide +kernel)))
  (push row_15_8_r02 (by decide +kernel) (by decide +kernel)))
  (push row_15_8_r01 (by decide +kernel) (by decide +kernel)))
  (push row_15_8_r00 (by decide +kernel) (by decide +kernel)))

private theorem row_15_8_r10 : Score 14 3 4240986703 (atCost [4240986703, 565668751, 45151010, 2454169]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 820133) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1654247) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1996595) (t := 9527730) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2240191) (t := 52375824) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2412710) (t := 121333920) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2454169) (t := 188525776) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2373405) (t := 236777350) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2143683) (t := 234468460) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_15_8_r11 : Score 13 3 3809415830 (atCost [3809415830, 579579020, 47754406, 2441733]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 967761) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1780314) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2105774) (t := 9779888) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2324148) (t := 50693768) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2441733) (t := 109034310) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2441733) (t := 164912944) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2266986) (t := 180177280) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_15_8_r12 : Score 12 3 3305916634 (atCost [3305916634, 584956577, 51606846, 2313487]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 1111178) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1886896) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2155924) (t := 4582508) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2299722) (t := 32743704) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2313487) (t := 65143818) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2234677) (t := 92600784) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_15_8_r13 : Score 11 3 2710872074 (atCost [2710872074, 658377934, 49425395, 2454169]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 225541) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1436989) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1912368) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2216638) (t := 32828772) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2454169) (t := 101023008) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_15_8_r14 : Score 10 3 1996818784 (atCost [1996818784, 759736402, 43655054, 2454169]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 932317) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1696958) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2454169) (t := 91470012) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_15_8_r15 : Score 9 3 1124086855 (atCost [1124086855, 924746823, 28485633, 2191203]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 389336) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2191203) (t := 105177792) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_15_8_r16 : Score 8 3 33171888 (atCost [33171888, 1144817346, 1116363, 79740]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 79740) (t := 1913748) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_15_8_r1 : Score 14 4 59373812473 (atCost [59373812473, 9851406683, 1152631892, 77055207, 2454169]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_15_8_r16 (by decide +kernel) (by decide +kernel)))
  (push row_15_8_r15 (by decide +kernel) (by decide +kernel)))
  (push row_15_8_r14 (by decide +kernel) (by decide +kernel)))
  (push row_15_8_r13 (by decide +kernel) (by decide +kernel)))
  (push row_15_8_r12 (by decide +kernel) (by decide +kernel)))
  (push row_15_8_r11 (by decide +kernel) (by decide +kernel)))
  (push row_15_8_r10 (by decide +kernel) (by decide +kernel)))

private theorem row_15_8_r20 : Score 13 3 3919921970 (atCost [3919921970, 590310771, 50571244, 2432840]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 1102208) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1891344) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2189559) (t := 8335462) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2369927) (t := 44187432) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2432840) (t := 90692616) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2349457) (t := 121708416) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2205500) (t := 142394048) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_15_8_r21 : Score 12 3 3374112719 (atCost [3374112719, 614958891, 52927891, 2301213]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 872648) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1785698) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2097718) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2261744) (t := 23509812) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2301213) (t := 55229160) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2266526) (t := 90407334) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_15_8_r22 : Score 11 3 2729065295 (atCost [2729065295, 686532394, 51063330, 2372672]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 1307555) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1860083) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2127639) (t := 17021136) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2372672) (t := 77992884) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_15_8_r23 : Score 10 3 1955008863 (atCost [1955008863, 815021580, 42460457, 2432840]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 634699) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1563769) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2432840) (t := 95566218) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_15_8_r24 : Score 9 3 1008939527 (atCost [1008939527, 992624347, 25567668, 1966744]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 31866) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1966744) (t := 94403744) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_15_8_r2 : Score 13 4 50958984031 (atCost [50958984031, 10469632893, 1197165699, 79765324, 2432840]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_15_8_r24 (by decide +kernel) (by decide +kernel)))
  (push row_15_8_r23 (by decide +kernel) (by decide +kernel)))
  (push row_15_8_r22 (by decide +kernel) (by decide +kernel)))
  (push row_15_8_r21 (by decide +kernel) (by decide +kernel)))
  (push row_15_8_r20 (by decide +kernel) (by decide +kernel)))

private theorem row_15_8_r30 : Score 12 3 3428473730 (atCost [3428473730, 575344085, 54730598, 2464945]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 1608611) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2201363) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2400528) (t := 10565204) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2464945) (t := 37431888) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2379591) (t := 57110164) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2250266) (t := 76664292) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_15_8_r31 : Score 11 3 2659750179 (atCost [2659750179, 683257441, 49412323, 2338963]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 1191363) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1773986) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2058847) (t := 16470796) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2338963) (t := 82438068) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_15_8_r32 : Score 10 3 1737281900 (atCost [1737281900, 848211447, 36574358, 2285897]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 79803) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1219576) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2285897) (t := 109723020) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_15_8_r33 : Score 9 3 609820678 (atCost [609820678, 1043828957, 16693964, 981998]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 981998) (t := 23567964) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_15_8_r3 : Score 12 4 41141684760 (atCost [41141684760, 11884433870, 1177380671, 81844999, 2464945]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_15_8_r33 (by decide +kernel) (by decide +kernel)))
  (push row_15_8_r32 (by decide +kernel) (by decide +kernel)))
  (push row_15_8_r31 (by decide +kernel) (by decide +kernel)))
  (push row_15_8_r30 (by decide +kernel) (by decide +kernel)))

private theorem row_15_8_r40 : Score 11 3 2685402116 (atCost [2685402116, 447567039, 54250550, 2704455]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 2072070) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2609720) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2704455) (t := 10494920) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2583360) (t := 20666920) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2401717) (t := 32776368) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 2152800) (t := 32722600) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_15_8_r41 : Score 10 3 1460452579 (atCost [1460452579, 713355154, 30746376, 1921649]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 65903) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1024825) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1921649) (t := 92239216) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_15_8_r4 : Score 11 4 29539421606 (atCost [29539421606, 14934895816, 990072540, 81295100, 2766430]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_15_8_r41 (by decide +kernel) (by decide +kernel)))
  (push row_15_8_r40 (by decide +kernel) (by decide +kernel)))

private theorem row_15_8_r50 : Score 10 3 1561670875 (atCost [1561670875, 312334175, 37858688, 1887301]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 1445992) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1821191) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1887301) (t := 7323868) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1802795) (t := 14422388) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1676036) (t := 22872992) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_15_8_r5 : Score 10 4 15616708750 (atCost [15616708750, 18958059920, 653062367, 54844397, 6012778]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_15_8_r50 (by decide +kernel) (by decide +kernel)))

private theorem row_15_8_r : Score 15 5 999999957103 (atCost [999999957103, 168766582481, 24835621281, 2154349601, 108959404, 1000000000000]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_15_8_r5 (by decide +kernel) (by decide +kernel)))
  (push row_15_8_r4 (by decide +kernel) (by decide +kernel)))
  (push row_15_8_r3 (by decide +kernel) (by decide +kernel)))
  (push row_15_8_r2 (by decide +kernel) (by decide +kernel)))
  (push row_15_8_r1 (by decide +kernel) (by decide +kernel)))
  (push row_15_8_r0 (by decide +kernel) (by decide +kernel)))

theorem uniform_15_8_4 : Bound 15 8 4 1216 :=
  finalBound (p := 3) (r := 4) (M := 1215) row_15_8_r (by decide +kernel)
#print axioms uniform_15_8_4

private theorem row_16_8_r00 : Score 16 3 3906249744 (atCost [3906249744, 427511314, 32750950, 1625414]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 170986) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 949530) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1253321) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1429506) (t := 17664824) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1563437) (t := 56771094) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1625414) (t := 102085136) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1586232) (t := 132497780) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1505279) (t := 154179780) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1363223) (t := 149618550) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1217968) (t := 135318340) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_16_8_r01 : Score 15 3 3604448542 (atCost [3604448542, 449073521, 33550146, 1684430]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 34579) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 900262) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1248296) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1433496) (t := 14883000) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1593181) (t := 56794446) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1684430) (t := 108911152) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1684430) (t := 152983240) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1600923) (t := 176793900) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1450917) (t := 172319490) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_16_8_r02 : Score 14 3 3259532766 (atCost [3259532766, 460726076, 35234576, 1684430]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 100438) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 967142) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1311252) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1483202) (t := 13314704) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1624122) (t := 51700308) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1684430) (t := 95435712) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1652323) (t := 127899496) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1573636) (t := 151217760) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_16_8_r03 : Score 13 3 2861552909 (atCost [2861552909, 461831825, 38078645, 1587793]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 264030) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1078895) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1391256) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1521210) (t := 9030470) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1587532) (t := 31839132) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1587793) (t := 57330870) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1512622) (t := 71027286) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_16_8_r04 : Score 12 3 2397243240 (atCost [2397243240, 515905474, 36624554, 1664752]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 651605) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1165332) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1387760) (t := 4465452) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1552089) (t := 33544108) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1664752) (t := 79908036) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_16_8_r05 : Score 11 3 1848513521 (atCost [1848513521, 583210513, 33556505, 1684430]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 193130) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 935655) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1291303) (t := 5199958) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1684430) (t := 71538630) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_16_8_r06 : Score 10 3 1190038135 (atCost [1190038135, 693294619, 25053438, 1565840]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 681404) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1565840) (t := 75160336) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_16_8_r07 : Score 9 3 385234866 (atCost [385234866, 834408508, 10545882, 620346]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 620346) (t := 14888304) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_16_8_r0 : Score 16 4 62499995904 (atCost [62499995904, 8433269452, 918775568, 57132166, 1684430]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_16_8_r07 (by decide +kernel) (by decide +kernel)))
  (push row_16_8_r06 (by decide +kernel) (by decide +kernel)))
  (push row_16_8_r05 (by decide +kernel) (by decide +kernel)))
  (push row_16_8_r04 (by decide +kernel) (by decide +kernel)))
  (push row_16_8_r03 (by decide +kernel) (by decide +kernel)))
  (push row_16_8_r02 (by decide +kernel) (by decide +kernel)))
  (push row_16_8_r01 (by decide +kernel) (by decide +kernel)))
  (push row_16_8_r00 (by decide +kernel) (by decide +kernel)))

private theorem row_16_8_r10 : Score 15 3 3730475400 (atCost [3730475400, 471038153, 34828592, 1681221]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 846111) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1240393) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1426388) (t := 10220544) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1584045) (t := 47643738) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1681221) (t := 97964768) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1681221) (t := 139268170) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1629834) (t := 173260960) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1491108) (t := 173601880) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_16_8_r11 : Score 14 3 3368797754 (atCost [3368797754, 489996311, 36049395, 1716638]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 837539) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1260379) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1455998) (t := 9437098) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1611771) (t := 44810532) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1714673) (t := 95691592) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1716638) (t := 137331070) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1677263) (t := 176230210) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_16_8_r12 : Score 13 3 2951477221 (atCost [2951477221, 495075217, 38630269, 1644618]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 929886) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1332204) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1499929) (t := 6735486) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1603840) (t := 31524364) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1644618) (t := 64249626) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1611459) (t := 90599680) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_16_8_r13 : Score 12 3 2464603209 (atCost [2464603209, 506848917, 41071775, 1540501]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 853922) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1295002) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1450906) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1521177) (t := 12169432) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1540501) (t := 32897028) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_16_8_r14 : Score 11 3 1889206762 (atCost [1889206762, 615036502, 34360194, 1716638]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 86128) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 904162) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1292456) (t := 3657148) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1716638) (t := 71934192) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_16_8_r15 : Score 10 3 1198731280 (atCost [1198731280, 731510408, 25236448, 1577278]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 640907) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1577278) (t := 75709344) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_16_8_r16 : Score 9 3 354816459 (atCost [354816459, 880933064, 9713173, 571363]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 571363) (t := 13712704) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_16_8_r1 : Score 15 4 55957131000 (atCost [55957131000, 8793964709, 958638448, 58365689, 1716638]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_16_8_r16 (by decide +kernel) (by decide +kernel)))
  (push row_16_8_r15 (by decide +kernel) (by decide +kernel)))
  (push row_16_8_r14 (by decide +kernel) (by decide +kernel)))
  (push row_16_8_r13 (by decide +kernel) (by decide +kernel)))
  (push row_16_8_r12 (by decide +kernel) (by decide +kernel)))
  (push row_16_8_r11 (by decide +kernel) (by decide +kernel)))
  (push row_16_8_r10 (by decide +kernel) (by decide +kernel)))

private theorem row_16_8_r20 : Score 14 3 3462573282 (atCost [3462573282, 503050009, 38046075, 1677575]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 868217) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1299831) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1486342) (t := 7143002) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1611347) (t := 34731952) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1677575) (t := 73687050) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1677575) (t := 111670000) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1586008) (t := 127061810) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_16_8_r21 : Score 13 3 3033050084 (atCost [3033050084, 518951378, 39891467, 1663590]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 856042) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1313093) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1496224) (t := 4005610) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1612605) (t := 27496312) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1663590) (t := 60097398) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1638793) (t := 87288928) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_16_8_r22 : Score 12 3 2531643948 (atCost [2531643948, 567454599, 39108581, 1734159]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 511379) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1137559) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1396735) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1592786) (t := 28328852) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1734159) (t := 77497134) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_16_8_r23 : Score 11 3 1939073169 (atCost [1939073169, 641272260, 35637673, 1734159]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 29798) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 900588) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1307534) (t := 1946558) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1734159) (t := 67107720) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_16_8_r24 : Score 10 3 1227988018 (atCost [1227988018, 764977519, 25852385, 1615774]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 635131) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1615774) (t := 77557146) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_16_8_r25 : Score 9 3 358884366 (atCost [358884366, 924892703, 9094536, 699580]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 699580) (t := 33579872) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_16_8_r2 : Score 14 4 48476025948 (atCost [48476025948, 9049923808, 997648991, 59854550, 1734159]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_16_8_r25 (by decide +kernel) (by decide +kernel)))
  (push row_16_8_r24 (by decide +kernel) (by decide +kernel)))
  (push row_16_8_r23 (by decide +kernel) (by decide +kernel)))
  (push row_16_8_r22 (by decide +kernel) (by decide +kernel)))
  (push row_16_8_r21 (by decide +kernel) (by decide +kernel)))
  (push row_16_8_r20 (by decide +kernel) (by decide +kernel)))

private theorem row_16_8_r30 : Score 13 3 3065509455 (atCost [3065509455, 482937972, 40672913, 1738571]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 489452) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1271133) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1555223) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1680509) (t := 12762678) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1738571) (t := 38982584) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1725844) (t := 66614442) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1625567) (t := 77824788) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_16_8_r31 : Score 12 3 2440739724 (atCost [2440739724, 564670947, 36940180, 1738571]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 355578) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1024317) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1311398) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1534466) (t := 30237336) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1738571) (t := 93918464) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_16_8_r32 : Score 11 3 1702375372 (atCost [1702375372, 675384372, 29562855, 1738571]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 482314) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1026991) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1738571) (t := 111211360) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_16_8_r33 : Score 10 3 816338190 (atCost [816338190, 816338298, 17186069, 1074129]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 1074129) (t := 51558162) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_16_8_r3 : Score 13 4 39851622915 (atCost [39851622915, 10562747852, 971012928, 61535765, 1738571]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_16_8_r33 (by decide +kernel) (by decide +kernel)))
  (push row_16_8_r32 (by decide +kernel) (by decide +kernel)))
  (push row_16_8_r31 (by decide +kernel) (by decide +kernel)))
  (push row_16_8_r30 (by decide +kernel) (by decide +kernel)))

private theorem row_16_8_r40 : Score 12 3 2482139878 (atCost [2482139878, 413690039, 41369004, 1723708]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 1206093) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1615977) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1723708) (t := 3447392) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1723708) (t := 13789640) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1671475) (t := 28415084) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1551338) (t := 33095248) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_16_8_r41 : Score 11 3 1557001548 (atCost [1557001548, 591494778, 27725430, 1459233]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 513048) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 965507) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1459233) (t := 70043166) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_16_8_r42 : Score 10 3 446835670 (atCost [446835670, 784085480, 9407067, 587942]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 587942) (t := 28221256) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_16_8_r4 : Score 12 4 29785678536 (atCost [29785678536, 12658663039, 868749083, 60329797, 2006256]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_16_8_r42 (by decide +kernel) (by decide +kernel)))
  (push row_16_8_r41 (by decide +kernel) (by decide +kernel)))
  (push row_16_8_r40 (by decide +kernel) (by decide +kernel)))

private theorem row_16_8_r50 : Score 11 3 1626324172 (atCost [1626324172, 271054052, 33881756, 1613417]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 1254880) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1580490) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1613417) (t := 3226836) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1546191) (t := 9546038) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1411740) (t := 11293936) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 1271177) (t := 11929508) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_16_8_r51 : Score 10 3 177338066 (atCost [177338066, 576270720, 3733433, 233340]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 233340) (t := 11200376) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_16_8_r5 : Score 11 4 17889565892 (atCost [17889565892, 16116186763, 609871617, 66264447, 1613417]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_16_8_r51 (by decide +kernel) (by decide +kernel)))
  (push row_16_8_r50 (by decide +kernel) (by decide +kernel)))

private theorem row_16_8_r60 : Score 10 3 361422760 (atCost [361422760, 60237150, 9035572, 559345]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (three (l := 481897) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 557751) (t := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 559345) (t := 3183966) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 501976) (t := 4015800) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 439827) (t := 4321796) (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  (three (l := 376482) (t := 3011848) (by decide +kernel) (by decide +kernel) (by decide +kernel)))

private theorem row_16_8_r6 : Score 10 4 3614227600 (atCost [3614227600, 20940887208, 141557302, 14069677, 7592104]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_16_8_r60 (by decide +kernel) (by decide +kernel)))

private theorem row_16_8_r : Score 16 5 999950266616 (atCost [999950266616, 160642951672, 22214902988, 1775758141, 82398621, 1000000000000]) :=
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (branch (by decide +kernel) (by decide +kernel)
  (doneScore _ _ _)
  (push row_16_8_r6 (by decide +kernel) (by decide +kernel)))
  (push row_16_8_r5 (by decide +kernel) (by decide +kernel)))
  (push row_16_8_r4 (by decide +kernel) (by decide +kernel)))
  (push row_16_8_r3 (by decide +kernel) (by decide +kernel)))
  (push row_16_8_r2 (by decide +kernel) (by decide +kernel)))
  (push row_16_8_r1 (by decide +kernel) (by decide +kernel)))
  (push row_16_8_r0 (by decide +kernel) (by decide +kernel)))

theorem uniform_16_8_4 : Bound 16 8 4 1554 :=
  finalBound (p := 3) (r := 4) (M := 1553) row_16_8_r (by decide +kernel)
#print axioms uniform_16_8_4

end Uniform
