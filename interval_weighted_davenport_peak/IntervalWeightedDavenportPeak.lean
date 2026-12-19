import Init
abbrev V (r q : Nat) := Fin r → Fin q
variable {r k n m q : Nat} {A B : Type}
def cons (x : A) (y : Fin k → A) : Fin (k+1) → A := Fin.cases x y
theorem eta (x : Fin (k+1) → A) : cons (x 0) (fun i => x i.succ) = x := by
  funext i; cases i using Fin.cases <;> rfl

structure Count (A : Type) (n : Nat) where
  xs : List A
  size : xs.length = n
  nd : xs.Nodup
  all : ∀ x, x ∈ xs
theorem Count.bound (a : Count A m) (b : Count B n) (f : A → B)
    (h : Function.Injective f) : m ≤ n := by
  have d : (a.xs.map f).Nodup := List.Pairwise.map f (fun _ _ e u => e (h u)) a.nd
  simpa [a.size,b.size] using d.length_le_of_subset (l₂ := b.xs) (fun x _ => b.all x)

def extend (a : Count A n) (f : Fin q → A → B)
    (inj : ∀ i j x y, f i x = f j y → i = j ∧ x = y)
    (sur : ∀ z, ∃ i x, f i x = z) : Count B (q*n) where
  xs := (List.finRange q).flatMap fun i => a.xs.map (f i)
  size := by simp [List.length_flatMap, List.map_const', List.sum_replicate_nat, a.size]
  nd := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun i _ => List.Pairwise.map _ (fun x y e u => e (inj i i x y u).2) a.nd,
      List.Pairwise.imp ?_ (List.nodup_finRange q)⟩
    intro i j h x hx y hy
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hy
    exact fun u => h (inj i j s t u).1
  all := by
    intro z; obtain ⟨i,x,rfl⟩ := sur z
    exact List.mem_flatMap.mpr ⟨i,List.mem_finRange i,List.mem_map.mpr ⟨x,a.all x,rfl⟩⟩
def pairs (q : Nat) (a : Count A n) : Count (Fin q × A) (q*n) :=
  extend a Prod.mk (by simp) (fun z => ⟨z.1,z.2,rfl⟩)
def box (q : Nat) : (r : Nat) → Count (V r q) (q^r)
  | 0 => ⟨[Fin.elim0],rfl,by simp,fun x => List.mem_singleton.mpr (funext fun i => i.elim0)⟩
  | r+1 => by
    rw [Nat.pow_succ,Nat.mul_comm]
    refine extend (box q r) cons ?_ (fun z => ⟨_,_,eta z⟩)
    exact fun _ _ _ _ h => ⟨congrFun h 0,funext fun i => congrFun h i.succ⟩

theorem leastAt (f : A → B) (t : A → Nat) (x : A) :
    ∃ y, f y = f x ∧ ∀ z, f z = f x → t y ≤ t z := by
  by_cases h : ∀ z, f z = f x → t x ≤ t z
  · exact ⟨x,rfl,h⟩
  · obtain ⟨z,hz⟩ := Classical.not_forall.mp h
    have u : f z = f x := by exact Classical.byContradiction fun e => hz fun a => (e a).elim
    have : t z < t x := Nat.lt_of_not_ge (fun e => hz fun _ => e)
    rw [← u]; exact leastAt f t z
termination_by t x

theorem pack (a : Count A k) (b : Count B r) (hq : 0 < q) (hn : q ≤ n)
    (f : Fin n × A → B)
    (gap : ∀ x y, f x = f y → x ≠ y → x.1.val ≤ y.1.val →
      x.1.val + q ≤ y.1.val ∧ y.1.val + q ≤ x.1.val + n) : n*k ≤ n/q*r := by
  let t := fun x : Fin n × A => x.1.val
  let z := fun x => Classical.choose (leastAt f t x)
  have hz (x) : f (z x) = f x ∧ ∀ y, f y = f x → t (z x) ≤ t y :=
    Classical.choose_spec (leastAt f t x)
  have top (x) : (t x - t (z x))/q < n/q := by
    apply (Nat.lt_div_iff_mul_lt hq).mpr
    have u := Nat.div_mul_le_self (t x - t (z x)) q
    by_cases e : z x = x
    · have eq := congrArg t e; omega
    · have v := (gap _ _ (hz x).1 e ((hz x).2 x rfl)).2
      change t x + q ≤ t (z x) + n at v; omega
  apply (pairs n a).bound (pairs (n/q) b) (fun x => (⟨_,top x⟩,f x))
  intro x y h
  have e : f x = f y := congrArg Prod.snd h
  have d : (t x - t (z x))/q = (t y - t (z y))/q := congrArg (fun p => p.1.val) h
  have u := (hz x).2 (z y) ((hz y).1.trans e.symm)
  have v := (hz y).2 (z x) ((hz x).1.trans e)
  have w := (hz x).2 x rfl
  have s := (hz y).2 y rfl
  have l := Nat.div_add_mod (t x - t (z x)) q; rw [d] at l
  have p := Nat.div_add_mod (t y - t (z y)) q
  have c := Nat.mod_lt (t x - t (z x)) hq
  have j := Nat.mod_lt (t y - t (z y)) hq
  apply Classical.byContradiction; intro ne
  rcases Nat.le_total (t x) (t y) with le|le
  · have g : t x + q ≤ t y := (gap _ _ e ne le).1; omega
  · have g : t y + q ≤ t x := (gap _ _ e.symm (Ne.symm ne) le).1; omega

abbrev Cols (k r : Nat) := Fin k → Fin r → Nat
def dot (s : Cols k r) (x : V k q) (i : Fin r) := Fin.foldr k (fun j z => (x j).val * s j i + z) 0
def Free (n q : Nat) (s : Cols k r) :=
  ∀ x y : V k q, (∀ i, dot s x i % n = dot s y i % n) → x = y
def Sharp (n q : Nat) (s : Cols k r) := Free n q s ∧ ∀ w : Cols (k+1) r, ¬ Free n q w
theorem cancelMod {a b c : Nat} (h : (c+a)%n = (c+b)%n) : a%n = b%n := by
  obtain ⟨i,j,e⟩ := Nat.mod_eq_mod_iff.mp h
  exact Nat.mod_eq_mod_iff.mpr ⟨i,j,by omega⟩

theorem orbit (hq : 0 < q) (hn : q ≤ n) (s : Cols (k+1) (r+1))
    (h : Free n q s) : q^k ≤ n/q*n^r := by
  let w : Cols k (r+1) := fun j => s j.succ
  let f := fun (a : Nat) (x : V k q) (i : Fin (r+1)) => (a*s 0 i + dot w x i)%n
  have near (a b) (x y) (e : f a x = f b y) (l : a ≤ b) (u : b < a+q) :
      a = b ∧ x = y := by
    have p := h (cons ⟨0,hq⟩ x) (cons ⟨b-a,by omega⟩ y) (by
      intro i
      simp only [dot, Fin.foldr_succ, cons, Fin.cases_zero, Fin.cases_succ, Nat.zero_mul, Nat.zero_add]
      apply cancelMod (c := a*s 0 i)
      rw [← Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le l]
      exact congrFun e i)
    have d : 0 = b-a := congrArg (fun z => (z 0).val) p
    exact ⟨by omega, funext fun i => congrFun p i.succ⟩
  have pos := Nat.lt_of_lt_of_le hq hn
  have bnd : n*q^k ≤ n/q*n^(r+1) := by
    apply pack (box q k) (box n (r+1)) hq hn (fun x i => ⟨f x.1.val x.2 i,Nat.mod_lt _ pos⟩)
    rintro ⟨a,x⟩ ⟨b,y⟩ he ne le
    have e : f a.val x = f b.val y := funext fun i => congrArg Fin.val (congrFun he i)
    change a.val + q ≤ b.val ∧ b.val + q ≤ a.val + n
    constructor
    · apply Nat.le_of_not_gt; intro u
      obtain ⟨d,g⟩ := near _ _ _ _ e le u
      exact ne (Prod.ext (Fin.ext d) g)
    · have z : f (a.val+n) x = f a.val x := by
        funext i; simp [f,Nat.add_mul,Nat.add_assoc,Nat.add_comm]
      exact Nat.le_of_not_gt fun u => by
        have d := (near _ _ _ _ (e.symm.trans z.symm) (by omega) u).1
        omega
  rw [Nat.pow_succ',Nat.mul_left_comm (n/q)] at bnd
  exact Nat.le_of_mul_le_mul_left bnd pos

def axes (r : Nat) : Cols r r := fun j i => if j = i then 1 else 0
theorem pick (x : V r q) (i : Fin r) : dot (axes r) x i = (x i).val := by
  induction r with
  | zero => exact i.elim0
  | succ r ih =>
    have z : Fin.foldr r (fun _ a => a) 0 = 0 := by
      clear ih x i; induction r <;> simp_all [Fin.foldr_succ]
    cases i using Fin.cases with
    | zero => simp [dot,axes,Fin.foldr_succ,Fin.succ_ne_zero,z]
    | succ i =>
      simpa [dot,axes,Fin.foldr_succ,Fin.succ_inj,Ne.symm (Fin.succ_ne_zero i)]
        using ih (fun j => x j.succ) i
theorem basis (h : q ≤ n) : Free n q (axes r) := by
  intro x y e; funext i
  have lt (z : V r q) := Nat.lt_of_lt_of_le (z i).isLt h
  exact Fin.ext (by simpa only [pick,Nat.mod_eq_of_lt (lt x),Nat.mod_eq_of_lt (lt y)] using e i)
def tower (m r : Nat) : Cols (r+2) (r+1) := cons (fun i => (m-1)*m^i.val) (axes (r+1))

theorem peakFree (hm : 2 ≤ m) (eq : q = (m-1)*m^r) : Free (m*q) q (tower m r) := by
  intro x y h
  let a := fun (z : V (r+2) q) (i : Fin (r+1)) => (z 0).val * ((m-1)*m^i.val)
  have value (z : V (r+2) q) (i) : dot (tower m r) z i = a z i + (z i.succ).val := by
    rw [← pick (fun j => z j.succ) i]
    simp only [dot,tower,cons,Fin.foldr_succ,Fin.cases_zero,Fin.cases_succ,a]
  simp only [value] at h
  have readD (i) (e : a x i % q = a y i % q) :
      x i.succ = y i.succ ∧ a x i % (m*q) = a y i % (m*q) := by
    have d := congrArg (· % q) (h i)
    simp only [Nat.mod_mul_left_mod] at d
    rw [← Nat.mod_add_mod, e, Nat.mod_add_mod] at d
    have u : x i.succ = y i.succ := Fin.ext (by
      simpa only [Nat.mod_eq_of_lt (x i.succ).isLt,Nat.mod_eq_of_lt (y i.succ).isLt] using cancelMod d)
    have v := h i; rw [u,Nat.add_comm (a x i),Nat.add_comm (a y i)] at v
    exact ⟨u,cancelMod v⟩
  have step (i) : x (Fin.succ i) = y i.succ ∧ a x i % (m*q) = a y i % (m*q) := by
    induction i using Fin.reverseInduction with
    | last => apply readD; simp [a,eq]
    | cast i ih =>
      apply readD
      have t (z) : a z i.succ = m * a z i.castSucc := by
        simp only [a,Fin.val_succ,Fin.val_castSucc,Nat.pow_succ]; ac_rfl
      have v := ih.2
      rw [t,t,Nat.mul_mod_mul_left,Nat.mul_mod_mul_left] at v
      exact Nat.eq_of_mul_eq_mul_left (by omega) v
  funext i; cases i using Fin.cases with
  | succ j => exact (step j).1
  | zero =>
    have lt (z : V (r+2) q) : a z 0 < m*q := by
      simp only [a,Fin.val_zero,Nat.pow_zero,Nat.mul_one,Nat.mul_comm m q]
      exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (z 0).isLt (by omega : 0 < m-1))
        (Nat.mul_le_mul_left q (by omega))
    have e := (step 0).2; rw [Nat.mod_eq_of_lt (lt x),Nat.mod_eq_of_lt (lt y)] at e
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by simp; omega : 0 < (m-1)*m^(0 : Fin (r+1)).val) e)

theorem below (hm : 2 ≤ m) (hr : r ≠ 0) (eq : q = (m-1)*m^r)
    (lo : q ≤ n) (hi : n < m*q) : Sharp n q (axes (r+1)) := by
  have hp : 0 < m-1 := by omega
  have hq : 0 < q := eq.symm ▸ Nat.mul_pos hp (Nat.pow_pos (by omega : 0 < m))
  refine ⟨basis lo,fun w h => ?_⟩
  have u : n/q < m := (Nat.div_lt_iff_lt_mul hq).mpr hi
  have v := Nat.le_trans (orbit hq lo w h) (Nat.mul_le_mul_right (n^r) (by omega : n/q ≤ m-1))
  have e := Nat.lt_of_le_of_lt v (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hi hr) hp)
  rw [Nat.mul_pow,← Nat.mul_assoc,← eq, Nat.pow_succ,Nat.mul_comm q] at e; exact (Nat.lt_irrefl _) e

theorem peak (hm : 2 ≤ m) (eq : q = (m-1)*m^r) (room : m^(r+1) < q^2) : Sharp (m*q) q (tower m r) := by
  have hq : 0 < q := eq.symm ▸ Nat.mul_pos (by omega : 0 < m-1) (Nat.pow_pos (by omega : 0 < m))
  refine ⟨peakFree hm eq,fun w h => ?_⟩
  have v := orbit hq (Nat.le_mul_of_pos_left q (by omega : 0 < m)) w h
  rw [Nat.mul_div_cancel _ hq,Nat.mul_pow,← Nat.mul_assoc,← Nat.pow_succ',Nat.pow_add] at v
  exact Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_right room (Nat.pow_pos hq)) (by
    rwa [Nat.mul_comm (q^2)])

theorem linear (s : Cols k r) (x y : V k n) (u v : V k q)
    (e : ∀ j, (m*(x j).val+(u j).val)%n = (m*(y j).val+(v j).val)%n) (i) :
    (m*dot s x i+dot s u i)%n = (m*dot s y i+dot s v i)%n := by
  induction k with
  | zero => simp [dot]
  | succ k ih =>
    have h := ih (fun j => s j.succ) (fun j => x j.succ) (fun j => y j.succ)
      (fun j => u j.succ) (fun j => v j.succ) (fun j => e j.succ)
    unfold dot at *; simp only [Fin.foldr_succ,Nat.mul_add,← Nat.mul_assoc]
    rw [Nat.add_add_add_comm,Nat.add_add_add_comm (m * (y 0).val * s 0 i),
      ← Nat.add_mul,← Nat.add_mul,Nat.add_mod,← Nat.mod_mul_mod,e,h,
      Nat.mod_mul_mod,← Nat.add_mod]

theorem obstruction (hq : 0 < q) (hn : 1 < n) (s : Cols (r+1) r) (h : Free n q s) :
    ∃ z : Fin (r+1) → Nat, (∃ i, z i % n ≠ 0) ∧
      ∀ t, (∃ i, t*z i % n ≠ 0) → ∃ i, q ≤ t*z i % n ∧ t*z i % n + q ≤ n := by
  have bad : ¬Free n n s := fun inj => Nat.not_le_of_gt (Nat.pow_lt_pow_right hn (Nat.lt_succ_self r))
    ((box n (r+1)).bound (box n r) (fun x i => ⟨_,Nat.mod_lt (dot s x i) (by omega)⟩)
      (fun x y e => inj x y fun i => congrArg Fin.val (congrFun e i)))
  unfold Free at bad; obtain ⟨x,b⟩ := Classical.not_forall.mp bad
  obtain ⟨y,b⟩ := Classical.not_forall.mp b
  have e : ∀ i, dot s x i % n = dot s y i % n := Classical.byContradiction fun u => b fun a => (u a).elim
  let z := fun i => (x i).val+n-(y i).val
  have ez (j) : (y j).val + z j = (x j).val+n := by unfold z; omega
  refine ⟨z,?_,?_⟩
  · apply Classical.byContradiction; intro ne; apply b; intro _; funext j
    have u := congrArg (· % n) (ez j)
    have w : z j % n = 0 := Classical.byContradiction fun v => ne ⟨j,v⟩
    rw [← Nat.add_mod_mod,w,Nat.add_zero,Nat.add_mod_right,
      Nat.mod_eq_of_lt (x j).isLt,Nat.mod_eq_of_lt (y j).isLt] at u
    exact Fin.ext u.symm
  rintro t ⟨i,hi⟩; apply Classical.byContradiction; intro no
  have shift (j) : ∃ p : Fin q × Fin q, (t*z j+p.1.val)%n = p.2.val%n := by
    by_cases l : t*z j%n < q
    · exact ⟨(⟨0,hq⟩,⟨_,l⟩),(Nat.mod_mod _ _).symm⟩
    have u := Nat.mod_lt (t*z j) (by omega : 0 < n)
    have v : n - t*z j%n < q := by exact Nat.lt_of_not_ge fun a => no ⟨j,by omega,by omega⟩
    refine ⟨(⟨_,v⟩,⟨0,hq⟩),?_⟩; change (t*z j+(n-t*z j%n))%n = 0%n
    rw [← Nat.mod_add_mod,Nat.add_sub_of_le (Nat.le_of_lt u),Nat.mod_self,Nat.zero_mod]
  obtain ⟨p,g⟩ := Classical.axiomOfChoice shift
  have txy (j) : (t*(x j).val+(p j).1.val)%n = (t*(y j).val+(p j).2.val)%n := by
    have u := Nat.add_mod_eq_add_mod_left (t*(y j).val) (g j)
    rwa [← Nat.add_assoc,← Nat.mul_add,ez,Nat.mul_add,Nat.add_right_comm,
      Nat.add_mul_mod_self_right] at u
  have same := h (fun j => (p j).1) (fun j => (p j).2) (by
    intro j
    have u := linear s x y (fun j => (p j).1) (fun j => (p j).2) txy j
    rw [← Nat.mod_add_mod,← Nat.mul_mod_mod,e,Nat.mul_mod_mod,Nat.mod_add_mod] at u
    exact cancelMod u)
  have l := g i
  have u : (p i).1 = (p i).2 := congrFun same i
  rw [u,Nat.add_comm] at l; exact hi (cancelMod (b := 0) l |>.trans (Nat.zero_mod n))

theorem dip (hr : r+1 < q ∨ ∃ d, 1 < d ∧ d ≤ q ∧ d ∣ n) (eq : n = 2*q+1) : Sharp n q (axes r) := by
  refine ⟨basis (by omega),fun s h => ?_⟩
  have hq : 0 < q := by rcases hr with l|⟨d,u,v,_⟩ <;> omega
  obtain ⟨z,⟨i,u⟩,hit⟩ := obstruction (by omega) (by omega) s h
  have reflect (a : Fin q) (b : Nat) (l : q ≤ b) (w : b+q ≤ n) :
      (2*a.succ.val*b)%n = a.succ.val ∨ (2*a.succ.val*b)%n+a.succ.val = n := by
    let t := a.succ.val
    have t1 : 0 < t := by simp [t,Fin.val_succ]
    have t2 : t ≤ q := by simp [t,Fin.val_succ]; omega
    have e : 2*b = n+1 ∨ 2*b+1 = n := by omega
    change 2*t*b%n = t ∨ 2*t*b%n+t = n
    rw [Nat.mul_comm 2,Nat.mul_assoc]; rcases e with e|e
    · left; rw [e,Nat.mul_add,Nat.mul_one,Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]
    right
    have g : t*(2*b) = n-t+(t-1)*n := by
      have k := congrArg (t * ·) e; rw [Nat.mul_add,Nat.mul_one] at k
      rw [Nat.sub_mul,Nat.one_mul]
      have m := Nat.le_mul_of_pos_left n t1; omega
    rw [g,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]; omega
  have twice (a : Fin q) (t j : Nat) (l : q ≤ t*j%n ∧ t*j%n+q ≤ n) :
      (2*a.succ.val*t*j)%n = a.succ.val ∨ (2*a.succ.val*t*j)%n+a.succ.val = n := by
    have w := reflect a _ l.1 l.2; rwa [Nat.mul_mod_mod,← Nat.mul_assoc] at w
  obtain ⟨j,hj⟩ := hit 1 ⟨i,by simpa using u⟩
  have use (a : Fin q) : a.succ.val*z j%n ≠ 0 := by
    have v := twice a _ _ hj
    rw [Nat.mul_one,Nat.mul_assoc,← Nat.mul_mod_mod] at v
    intro e; rw [e] at v; simp [Fin.val_succ] at v; omega
  obtain ⟨p,hp⟩ := Classical.axiomOfChoice fun a => hit _ ⟨j,use a⟩
  let c (b) : Count (Fin b) b := ⟨_,List.length_finRange,List.nodup_finRange b,List.mem_finRange⟩
  rcases hr with hr|⟨d,hd,le,dv⟩
  · apply Nat.not_le_of_gt hr; apply (c q).bound (c (r+1)) p; intro a b e
    have x := twice a _ _ (hp b)
    have y := twice b _ _ (hp a)
    rw [e,Nat.mul_right_comm 2] at y; simp only [Fin.val_succ] at x y; omega
  let a : Fin q := ⟨d-1,by omega⟩
  have g := twice ⟨0,hq⟩ _ _ (hp a)
  have b : a.succ.val = d := by simp [a]; omega
  simp only [b,Fin.val_succ] at g
  have c := (Nat.dvd_mod_iff dv).mpr (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left d (2*1)) (z (p a)))
  rcases g with e|e
  · rw [e] at c; exact (Nat.ne_of_gt hd) (Nat.eq_one_of_dvd_one c)
  rw [← e] at dv; have := Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_right c).mpr dv); omega
