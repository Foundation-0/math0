import Init
set_option maxHeartbeats 1000000
def C : Nat → Int → Nat → Int → Int
  | 0, _, j, _ => if j = 0 then 1 else 0
  | a+1, b, j, x => C a b j x + b * (x*C a (b-1) j x +
      match j with | 0 => 0 | i+1 => C a (b-1) i x)
abbrev R (a : Nat) (b : Int) := C a b 0
theorem rook (a : Nat) (b x : Int) :
    R (a+1) b x = R a b x + b*x*R a (b-1) x := by simp [R,C,Int.mul_assoc]
def D : List Int → (Int → Int) → Int → Int
  | [], f, x => f x
  | h::hs, f, x => D hs f (x+2*h) - D hs f x
def S : Nat → (Nat → Int) → Int
  | 0, f => f 0
  | n+1, f => S n f + f (n+1)
variable {a j n : Nat} {b x y t : Int}
theorem der (a : Nat) (b : Int) (j : Nat) (x : Int) :
    ((j:Int)+1)*C (a+1) b (j+1) x = ((a:Int)+1)*b*C a (b-1) j x := by
  induction a generalizing b j with
  | zero => cases j <;> simp [C]
  | succ a ih =>
    have u := ih b j
    have v := ih (b-1) j
    cases j with
    | zero => have w := C.eq_2 (b-1) x a; rw [C.eq_3]; grind only
    | succ j =>
      have w := ih (b-1) j
      have e := C.eq_3 (b-1) x a j
      rw [C.eq_3]; grind only
theorem lin (f g : Nat → Int) (u v : Int) (n : Nat) :
    S n (fun j => u*f j+v*g j) = u*S n f+v*S n g := by
  induction n <;> simp only [S] <;> grind
theorem tay (a : Nat) (b x t : Int) (n : Nat) (h : a ≤ n) :
    S n (fun j => t^j*C a b j x) = R a b (x+t) := by
  induction a generalizing b n with
  | zero =>
    induction n with
    | zero => simp [S,C,R]
    | succ n ih => rw [S, ih (by omega)]; simp [C]
  | succ a ih =>
    cases n with
    | zero => omega
    | succ n =>
      let f := fun j => t^j*C a b j x
      let g := fun j => t^j*C a (b-1) j x
      let z := fun j => match j with | 0 => (0:Int) | k+1 => g k
      have e : S (n+1) z = S n g := by
        clear h
        induction n <;> simp_all only [S,z,Int.zero_add]
      have q : (fun j => t^j*C (a+1) b j x) = fun j =>
          1*f j + b*(x*g j+t*z j) := by
        funext j; cases j <;> simp only [C,f,g,z,Int.pow_succ] <;> grind
      rw [q,lin,lin,e]
      unfold f g
      rw [ih,ih,ih] <;> try omega
      unfold R; rw [C]; grind
variable (l : List Int)
theorem dtay (a n : Nat) (b x t : Int) (h : a ≤ n) :
    S n (fun j => t^j*D l (C a b j) x) = D l (R a b) (x+t) := by
  induction l generalizing x with
  | nil => exact tay a b x t n h
  | cons d l ih =>
    simp only [D]
    rw [show x+t+2*d=x+2*d+t by grind, ← ih, ← ih]
    generalize n = m
    induction m <;> simp only [S] <;> grind
theorem dd (a j : Nat) (b x : Int) :
    ((j:Int)+1)*D l (C a b (j+1)) x = (a:Int)*b*D l (C (a-1) (b-1) j) x := by
  induction l generalizing x with
  | nil => cases a with
    | zero => simp [D,C]
    | succ a => simpa [D] using der a b j x
  | cons d l ih => simp only [D,Int.mul_sub,ih]
def F : Nat → Int
  | 0 => 1
  | k+1 => ((k:Int)+1)*F k
theorem half (k : Nat) : ∃ u : Int, F (2*k+1) = (2*u+1)*2^k*F k := by
  induction k with
  | zero => exact ⟨0,rfl⟩
  | succ k ih =>
    obtain ⟨u,e⟩ := ih
    refine ⟨(k+1:Int)*(2*u+1)+u, ?_⟩
    rw [show 2*(k+1)+1=2*k+1+1+1 by omega,F,F,e,F.eq_2 k,Int.pow_succ]
    grind
theorem den (k : Nat) : ∃ u v : Int, (2*u+1)*2^k = F (k+1)*v := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases z : k = 0
    · subst k; exact ⟨0,1,rfl⟩
    let i := (k-1)/2
    obtain ⟨u,v,e⟩ := ih i (by omega)
    obtain ⟨w,r⟩ := half (i+1)
    rw [show 2*(i+1)=2*i+2 by omega] at r
    rcases show k = 2*i+1 ∨ k = 2*i+2 by omega with h|h <;> rw [h]
    · rw [F] at r
      refine ⟨(2*u+1)*w+u, v*(2*(i:Int)+3), ?_⟩
      rw [show 2*i+1=i+(i+1) by omega,Int.pow_add]
      grind
    · refine ⟨(2*u+1)*w+u, 2*v, ?_⟩
      rw [show 2*i+2=i+(i+1)+1 by omega,Int.pow_succ,Int.pow_add]
      grind
def P (m z r : Int) := ∃ u v : Int, (2*u+1)*z=m*(r+2*v)
def A (a b : Int) : List Int → Int
  | [] => 1
  | h::hs => 2*h*((a-hs.length)*(b-hs.length))*A a b hs
theorem move (a b : Int) :
    a*b*A (a-1) (b-1) l = (a-l.length)*(b-l.length)*A a b l := by
  induction l <;> simp only [A,List.length_cons,List.length_nil] <;> grind
def W (u v : Int) : Nat → Int
  | 0 => 1
  | j+1 => u*v*W (u-1) (v-1) j
def law (l : List Int) := ∀ (a : Nat) (b x : Int),
  P (A a b l) (D l (R a b) (2*x)) (1+((a:Int)-l.length)*(b-l.length)*l.sum)
theorem jet (h : law l) (a j : Nat) (b x : Int) :
    let u := (a:Int)-l.length; let v := b-l.length
    P (W u v j*A a b l) (F j*D l (C a b j) (2*x)) (1+(u-j)*(v-j)*l.sum) := by
  induction j generalizing a b with
  | zero => simpa [R,W,F] using h a b x
  | succ j ih =>
    dsimp only
    obtain ⟨p,q,e⟩ := ih (a-1) (b-1)
    refine ⟨p,q,?_⟩
    have r := dd l a j b (2*x)
    have s := move l a b
    rw [F,W]
    rw [show (2*p+1)*(((j:Int)+1)*F j*D l (C a b (j+1)) (2*x)) =
        (a:Int)*b*((2*p+1)*(F j*D l (C (a-1) (b-1) j) (2*x))) by grind only, e]
    rw [Int.mul_comm (_*_) (W _ _ _), Int.mul_assoc (W _ _ _) _ (A a b l), ← s]
    cases a <;> grind only
theorem even (u : Int) : ∃ w, u*(u-1)=2*w := by
  by_cases h : u%2=0
  · have e : u=2*(u/2) := by omega
    exact ⟨u/2*(u-1),by grind⟩
  · have e : u-1=2*(u/2) := by omega
    exact ⟨u*(u/2),by grind⟩
variable {m z r s : Int}
theorem P.add (h : P m x r) (g : P m y s) : P m (x+y) (r+s) := by
  obtain ⟨u,v,e⟩ := h
  obtain ⟨p,q,f⟩ := g
  exact ⟨u*(2*p+1)+p,v*(2*p+1)+p*r+q*(2*u+1)+u*s,by grind only⟩
theorem P.mod (h : P m x r) (g : 2 ∣ r-s) : P m x s := by
  obtain ⟨u,v,e⟩ := h
  obtain ⟨w,f⟩ := g
  exact ⟨u,v+w,by grind only⟩
theorem term (h : law l) (a : Nat) (b x d : Int) (j : Nat) (p q : Int)
    (e : (2*p+1)*2^j=F (j+1)*q) :
    let u := (a:Int)-l.length-1; let v := b-l.length-1
    P (A a b (d::l)) ((2*d)^(j+1)*D l (C a b (j+1)) (2*x))
      (d^j*q*W u v j*(1+(u-j)*(v-j)*l.sum)) := by
  dsimp only
  obtain ⟨w,t,f⟩ := jet l h a (j+1) b x
  refine ⟨p*(2*w+1)+w,d^j*q*W ((a:Int)-l.length-1) (b-l.length-1) j*t,?_⟩
  rw [Int.pow_succ, Int.mul_pow,A]
  rw [W] at f
  calc
    _ = 2*d*d^j*q*((2*w+1)*(F (j+1)*D l (C a b (j+1)) (2*x))) := by grind only
    _ = _ := by rw [f]; grind only
theorem mixed : law l := by
  induction l with
  | nil =>
    intro a b x
    simp only [A,D,List.sum_nil,Int.mul_zero,Int.add_zero]
    induction a with
    | zero => exact ⟨0,0,rfl⟩
    | succ a ih =>
      obtain ⟨u,v,e⟩ := ih
      refine ⟨u,v+(2*u+1)*b*x*R a (b-1) (2*x),?_⟩
      unfold R at *; rw [C]; grind only
  | cons d l ih =>
    intro a b x
    rw [D, ← dtay l a (a+2) b (2*x) (2*d) (by omega)]
    let u := (a:Int)-l.length-1
    let v := b-l.length-1
    obtain ⟨w,g⟩ := even u
    suffices ∀ n, P (A a b (d::l)) (S (n+2) (fun j => (2*d)^j*D l (C a b j) (2*x))
        - D l (R a b) (2*x)) (1+u*v*(d+l.sum)) by
      simpa [u,v,Int.sub_sub] using this a
    have ac (i j : Int) : i+j-i=j := by omega
    have ar (i j k : Int) : i+j-k=i-k+j := by omega
    intro n
    induction n with
    | zero =>
      have h := (term l ih a b x d 0 0 1 rfl).add (term l ih a b x d 1 0 1 rfl)
      simp only [S,Int.pow_zero,Int.one_mul,R]
      rw [Int.add_assoc, ac]
      apply h.mod
      refine ⟨d*w*v*(v-1)*l.sum,?_⟩
      simp only [W,Int.pow_zero,Int.pow_one]; unfold u v at *; grind only
    | succ n hn =>
      obtain ⟨p,q,e⟩ := den (n+2)
      rw [S,ar]
      apply (hn.add (term l ih a b x d (n+2) p q e)).mod
      rw [ac,W,W]
      exact Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_right
        ⟨w*v*(v-1)*W (u-1-1) (v-1-1) n,by unfold u v at *; grind only⟩)
theorem peel (u y : Int) (e : (2*u+1)*x=2^n*y) : ∃ v, x=2^n*(y+2*v) := by
  induction n generalizing x with
  | zero => exact ⟨-u*x,by grind⟩
  | succ n ih =>
    rw [Int.pow_succ] at e
    have h : x=2*(2^n*y-u*x) := by grind only
    rw [h] at e
    obtain ⟨v,g⟩ := ih (x := 2^n*y-u*x) (by grind)
    exact ⟨v,by rw [h,g,Int.pow_succ]; grind⟩
def B (a : Nat) (b : Int) (x : Int) := D l (R a b) (2*x)
def U (a : Nat) (b : Int) := ((a:Int)-l.length-1)*(b-l.length-1)
def Iso (f : Int → Int) (n : Nat) := ∀ (x t : Int) (k : Nat),
  ∃ v, f (x+2^k*t)-f x=2^(n+k)*(t+2*v)
variable (a : Nat) (b : Int) (o : Int) (e : A a b (1::l)=2^n*(2*o+1))
include e in
theorem slope (x t : Int) (k : Nat) : ∃ v, B l a b (x+2^k*t)-B l a b x =
    2^(n+k)*(t*(1+U l a b*(2^k*t+l.sum))+2*v) := by
  obtain ⟨u,w,h⟩ := mixed ((2^k*t)::l) a b x
  let r := 1+U l a b*(2^k*t+l.sum)
  have g : A a b ((2^k*t)::l)=2^(n+k)*((2*o+1)*t) := by
    rw [Int.pow_add]; rw [A] at e ⊢; grind only
  rw [D,g,Int.mul_assoc] at h
  simp only [List.sum_cons,List.length_cons,Int.natCast_add,Int.natCast_one,← Int.sub_sub] at h
  obtain ⟨v,q⟩ := peel u _ h
  refine ⟨v+t*(o*r+(2*o+1)*w),?_⟩
  unfold B; rw [Int.mul_add,q]; unfold r U; grind only
include e in
theorem sharp : Iso (B l a b) n ↔ 2 ∣ U l a b := by
  constructor
  · intro h
    have g (k : Nat) : 2 ∣ U l a b*(2^k+l.sum) := by
      obtain ⟨v,p⟩ := slope l a b o e 0 1 k
      obtain ⟨w,q⟩ := h 0 1 k
      have r := Int.eq_of_mul_eq_mul_left (Int.pow_ne_zero (by decide : (2:Int) ≠ 0)) (p.symm.trans q)
      exact ⟨w-v,by grind⟩
    have z := Int.dvd_sub (g 1) (g 0)
    rwa [← Int.mul_sub,show (2:Int)^1+l.sum-(2^0+l.sum)=1 by simp; omega,Int.mul_one] at z
  · rintro ⟨w,h⟩ x t k
    obtain ⟨v,p⟩ := slope l a b o e x t k
    exact ⟨v+t*w*(2^k*t+l.sum),by rw [p,h]; grind only⟩
include e in
theorem branch (c : Int) (h : 2 ∣ l.sum) :
    Iso (fun x => B l a b (c+2*x)) (n+1) := by
  intro x t k; dsimp only
  obtain ⟨w,g⟩ := h
  obtain ⟨v,p⟩ := slope l a b o e (c+2*x) t (k+1)
  refine ⟨v+t*U l a b*(2^k*t+w),?_⟩
  rw [show c+2*(x+2^k*t)=c+2*x+2^(k+1)*t by rw [Int.pow_succ]; grind only,
      p,g,Int.pow_succ (2:Int) k,show n+1+k=n+(k+1) by omega]
  grind only
def lift (f : Int → Int) (n : Nat) (y : Int) : Nat → Int
  | 0 => 0
  | k+1 => let x := lift f n y k
           x+2^k*(((y-f x)/2^(n+k))%2)
theorem hensel {f : Int → Int} (h : Iso f n) (g : 2^n ∣ y-f 0) (k : Nat) (z : Int) :
    2^(n+k) ∣ y-f z ↔ 2^k ∣ z-lift f n y k := by
  have nz (i : Nat) : (2:Int)^i ≠ 0 := Int.pow_ne_zero (by decide)
  induction k generalizing z with
  | zero =>
    obtain ⟨v,e⟩ := h 0 z 0
    obtain ⟨w,r⟩ := g
    simp; exact ⟨w-z-2*v,by grind⟩
  | succ k ih =>
    let x := lift f n y k
    let q := (y-f x)/2^(n+k)
    have a : q*2^(n+k)=y-f x := Int.ediv_mul_cancel ((ih x).mpr (by simp [x]))
    rw [lift,← Nat.add_assoc,Int.pow_succ,Int.pow_succ (2:Int) k]
    change _ ↔ _ ∣ z-(x+2^k*(q%2))
    by_cases b : 2^k ∣ z-x
    · obtain ⟨t,c⟩ := b
      obtain ⟨v,e⟩ := h x t k
      rw [show z=x+2^k*t by omega,
          show y-f (x+2^k*t)=2^(n+k)*(q-t-2*v) by grind only,
          show x+2^k*t-(x+2^k*(q%2))=2^k*(t-q%2) by grind only,
          Int.mul_dvd_mul_iff_left (nz _),Int.mul_dvd_mul_iff_left (nz _)]
      omega
    · constructor
      · exact fun d => False.elim (b ((ih z).mp (Int.dvd_trans (Int.dvd_mul_right _ _) d)))
      · rintro ⟨t,c⟩
        exact False.elim (b ⟨2*t+q%2,by grind only⟩)
#print axioms rook
#print axioms mixed
#print axioms slope
#print axioms sharp
#print axioms branch
#print axioms hensel
