import Init
set_option maxHeartbeats 2000000

noncomputable def S : List Nat → Rat
  | [] => 0
  | x :: xs => (x : Rat)⁻¹ + S xs

def Hit (l n : Nat) (R : Nat → Prop) : Prop :=
  (∃ a b c d : Nat, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
    a+b+c+d ≤ n ∧ R a ∧ R b ∧ R c ∧ R d ∧ R (a+b+c+d)) ∨
  (∃ y xs, 0 < y ∧ y ≤ n ∧ ¬R y ∧ xs.length = l ∧
    (∀ x ∈ xs, 0 < x ∧ x ≤ n ∧ ¬R x) ∧ S xs = (y : Rat)⁻¹)

def Prime (p : Nat) := 1 < p ∧ ∀ x, 0 < x → x < p → p.Coprime x

theorem unit (x : Nat) (h : 0 < x) : (x : Rat) * (x : Rat)⁻¹ = 1 :=
  Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr h))

theorem bound (m : Nat) (xs : List Nat)
    (h : ∀ x ∈ xs, 0 < x ∧ x ≤ m) : (xs.length : Rat) ≤ m * S xs := by
  induction xs with
  | nil => simp [S]
  | cons x xs ih =>
    obtain ⟨a,b⟩ := h x (by simp)
    have u := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr b)
      (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr a)))
    rw [unit x a] at u
    have v := ih fun z hz => h z (by simp [hz])
    simp only [List.length_cons, S, Rat.natCast_add, Rat.mul_add]
    grind

theorem clearP {p : Nat} (hp : Prime p) (xs : List Nat)
    (h : ∀ x ∈ xs, 0 < x ∧ x ≤ p) :
    ∃ a d : Nat, p.Coprime d ∧
      (p : Rat)*d*S xs = ↑(p*a + d*xs.count p) := by
  induction xs with
  | nil => exact ⟨0,1,Nat.coprime_one_right _,by simp [S]⟩
  | cons x xs ih =>
    obtain ⟨a,d,c,e⟩ := ih fun z hz => h z (by simp [hz])
    obtain ⟨u,v⟩ := h x (by simp)
    have w := unit x u
    by_cases t : x = p
    · subst x
      refine ⟨a,d,c,?_⟩
      simp only [S,List.count_cons,beq_self_eq_true, ↓reduceIte]
      grind
    · refine ⟨a*x+d,d*x,c.mul_right (hp.2 x u (by omega)),?_⟩
      simp [S,t]
      grind

theorem sizeB {y m : Nat} {xs : List Nat} (hy : 0 < y)
    (h : ∀ x ∈ xs, 0 < x ∧ x ≤ m) (e : S xs = (y : Rat)⁻¹) :
    y*xs.length ≤ m := by
  have b := Rat.mul_le_mul_of_nonneg_left (bound m xs h)
    (Rat.natCast_nonneg (a := y))
  rw [e] at b
  apply Rat.natCast_le_natCast.mp
  rw [Rat.natCast_mul]
  have := unit y hy
  grind

def paint (l x : Nat) := x < 4 ∨ 4*l ≤ x ∧ x < 4*l+3

theorem lower (l : Nat) (hl : 13 ≤ l) (hp : Prime (4*l+3)) :
    ¬Hit l (4*l+3) (paint l) := by
  unfold Hit paint
  rintro (⟨a,b,c,d,ha,hb,hc,hd,hs,ra,rb,rc,rd,rs⟩ | ⟨y,xs,hy,_,ry,len,h,e⟩)
  · omega
  have h' : ∀ x ∈ xs, 0 < x ∧ x ≤ 4*l+3 :=
    fun x hx => ⟨(h x hx).1,(h x hx).2.1⟩
  have b := sizeB hy h' e
  rw [len] at b
  have y4 : y = 4 := by
    by_cases k : 5 ≤ y
    · have := Nat.mul_le_mul_right l k
      omega
    omega
  subst y
  let p := 4*l+3
  obtain ⟨a,d,c,t⟩ := clearP hp xs h'
  have eq : p*d = 4*(p*a+d*xs.count p) := by
    apply Rat.natCast_inj.mp
    have := unit 4 (by decide)
    unfold p
    grind
  have dv : p ∣ 4*(d*xs.count p) := by
    rw [Nat.mul_add] at eq
    exact (Nat.dvd_add_iff_right (Nat.dvd_mul_left_of_dvd
      (Nat.dvd_mul_right p a) 4)).mpr (eq ▸ Nat.dvd_mul_right p d)
  have dc := c.dvd_of_dvd_mul_left ((hp.2 4 (by omega) (by omega)).dvd_of_dvd_mul_left dv)
  have no : p ∉ xs := by
    intro z
    have := Nat.le_of_dvd (List.count_pos_iff.mpr z) dc
    have := List.count_le_length (a := p) (l := xs)
    omega
  have := sizeB (m := 4*l-1) (by decide : 0 < 4) (fun x hx => by
    have := h x hx
    have : x ≠ p := fun a => no (a ▸ hx)
    omega) e
  omega

theorem reps (r x : Nat) (L : List Nat) :
    S (List.replicate r x ++ L) = r * (x : Rat)⁻¹ + S L := by
  induction r with
  | zero => simp; grind
  | succ r ih =>
    rw [List.replicate_succ,List.cons_append,S,ih]
    grind

theorem force {l n : Nat} {R : Nat → Prop} (H : ¬Hit l n R)
    (y a u b v c w : Nat)
    (h : 0 < y ∧ y ≤ n ∧ 0 < u ∧ u ≤ n ∧ 0 < v ∧ v ≤ n ∧
         0 < w ∧ w ≤ n ∧ a+b+c = l)
    (e : y*(a*v*w+b*u*w+c*u*v) = u*v*w)
    (Y : ¬R y) (U : ¬R u) (V : ¬R v) : R w := by
  apply Classical.byContradiction
  intro W
  obtain ⟨hy,ny,hu,nu,hv,nv,hw,nw,hl⟩ := h
  apply H
  right
  refine ⟨y,List.replicate a u ++ (List.replicate b v ++ (List.replicate c w ++ [])),
    hy,ny,Y,by simp; omega,?_,?_⟩
  · intro x hx
    simp only [List.mem_append,List.mem_replicate,List.not_mem_nil] at hx
    grind
  · rw [reps,reps,reps,S]
    have A := unit y hy
    have B := unit u hu
    have C := unit v hv
    have D := unit w hw
    have E := congrArg (fun z : Nat => (z : Rat)) e
    grind

theorem upper (l : Nat) (hl : 13 ≤ l) (odd : l % 2 = 1)
    (R : Nat → Prop) : Hit l (4*l+4) R := by
  apply Classical.byContradiction
  intro H
  have red (a b c d z : Nat)
      (h : 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a+b+c+d=z ∧ z ≤ 4*l+4)
      (A : R a) (B : R b) (C : R c) (D : R d) : ¬R z := by
    obtain ⟨p,q,r,s,rfl,u⟩ := h
    exact fun Z => H (.inl ⟨a,b,c,d,p,q,r,s,u,A,B,C,D,Z⟩)
  have jump (y a u m : Nat)
      (h : 0 < y ∧ y ≤ 4*l+4 ∧ 0 < u ∧ u ≤ 4*l+4 ∧
        0 < m*(l-a) ∧ m*(l-a) ≤ 4*l+4 ∧ a < l)
      (e : y*(a*m+u) = u*m) (Y : ¬R y) (U : ¬R u) : R (m*(l-a)) := by
    apply force H y a u 0 u (l-a) _ (by omega) _ Y U U
    have := congrArg (fun z => z*u*(l-a)) e
    grind
  have := red l l l l (4*l) (by omega)
  have := red 4 4 4 4 16 (by omega)
  have := red (4*(l-12)) 4 4 4 (4*(l-9)) (by omega)
  have := red 2 2 4 4 12 (by omega)
  have := red 3 3 3 3 12 (by omega)
  have := red 12 4 4 4 24 (by omega)
  have := red (4*(l-5)) 4 4 4 (4*(l-2)) (by omega)
  have := red 1 1 1 1 4 (by omega)
  have := red (4*(l-2)) 6 1 1 (4*l) (by omega)
  have := red (4*(l-6)) 8 8 8 (4*l) (by omega)
  have := red 6 6 6 6 24 (by omega)
  have := red (3*(l-1)) 1 1 1 (3*l) (by omega)
  have := red (3*(l-2)) 1 1 1 (3*(l-1)) (by omega)
  have := red (4*l) 1 1 2 (4*l+4) (by omega)
  have := red (4*l-4) 1 1 2 (4*l) (by omega)
  have := jump 1 0 1 1 (by omega) rfl
  have := jump 4 0 4 4 (by omega) rfl
  have := jump 1 12 16 4 (by omega) rfl
  have := jump 1 9 12 4 (by omega) rfl
  have := force H 1 1 2 4 16 (l-5) (4*(l-5)) (by omega) (by omega)
  have := jump 3 2 24 4 (by omega) rfl
  have := jump 2 2 8 4 (by omega) rfl
  have := jump 2 6 24 4 (by omega) rfl
  have := jump 2 1 6 3 (by omega) rfl
  have := jump 3 0 3 3 (by omega) rfl
  have := jump 2 2 12 3 (by omega) rfl
  have eq : l = 2*(l/2)+1 := by omega
  have := force H 4 (l/2+1) (4*l+4) 0 4 (l/2) (4*l-4) (by omega)
    (by have e : 4*l-4 = 8*(l/2) := by omega
        rw [e,eq]; grind)
  clear red jump H
  simp only [Nat.sub_zero,Nat.one_mul] at *
  grind -ring -lia +splitImp (splits := 30) only

theorem exact4 (l : Nat) (hl : 13 ≤ l) (odd : l % 2 = 1)
    (hp : Prime (4*l+3)) :
    (∀ R, Hit l (4*l+4) R) ∧ ∀ n, n < 4*l+4 → ∃ R, ¬Hit l n R := by
  refine ⟨upper l hl odd, fun n hn => ⟨paint l, fun h => lower l hl hp ?_⟩⟩
  rcases h with ⟨a,b,c,d,p,q,r,s,t,u⟩ | ⟨y,xs,p,q,r,s,t,u⟩
  · exact .inl ⟨a,b,c,d,p,q,r,s,by omega,u⟩
  · exact .inr ⟨y,xs,p,by omega,r,s,fun x hx =>
      ⟨(t x hx).1, Nat.le_trans (t x hx).2.1 (by omega), (t x hx).2.2⟩,u⟩
