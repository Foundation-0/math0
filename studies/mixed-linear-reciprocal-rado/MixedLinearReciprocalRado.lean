import Init

namespace Mixed

inductive Sum (P : Nat → Prop) : Nat → Nat → Prop where
  | nil : Sum P 0 0
  | cons {x m s} : P x → Sum P m s → Sum P (m+1) (s+x)

def W (B : Nat → Prop) (d w : Nat) := ∃ x, B x ∧ x*w = d

structure Avoid (k l n : Nat) where
  R : Nat → Prop
  B : Nat → Prop
  cover : ∀ x, 0 < x → x ≤ n → R x ∨ B x
  disjoint : ∀ x, R x → B x → False
  bounded : ∀ x, R x ∨ B x → 0 < x ∧ x ≤ n
  red : ∀ {y}, R y → Sum R k y → False
  blue : ∀ {b d u}, B b → 0 < d → b*u = d → Sum (W B d) l u → False

def Sharp (k l n : Nat) :=
  Nonempty (Avoid k l (n-1)) ∧ ¬ Nonempty (Avoid k l n)

variable {P : Nat → Prop} {m l n x y z s t : Nat}

theorem copies (h : P x) (j : Nat) : Sum P j (j*x) := by
  induction j with
  | zero => simpa using (Sum.nil (P := P))
  | succ j ih => rw [Nat.succ_mul]; exact .cons h ih

theorem join (h : Sum P m s) (g : Sum P l t) : Sum P (m+l) (s+t) := by
  induction g with
  | nil => exact h
  | cons hx _ ih => rw [← Nat.add_assoc, ← Nat.add_assoc]; exact .cons hx ih

theorem fill (hp : ∀ i, 1 ≤ i → i ≤ m → P i)
    (hm : 1 ≤ m) (lo : t ≤ s) (hi : s ≤ t*m) : Sum P t s := by
  induction t generalizing s with
  | zero => simp at hi; subst s; exact .nil
  | succ t ih =>
    rw [Nat.succ_mul] at hi
    have := Nat.mul_le_mul_left t hm
    by_cases h : s ≤ t*m+1
    · have a := ih (s := s-1) (by omega) (by omega)
      simpa [Nat.sub_add_cancel (show 1 ≤ s by omega)] using Sum.cons (hp 1 (by omega) hm) a
    · have a := ih (s := t*m) (by omega) (by omega)
      simpa [Nat.add_sub_of_le (show t*m ≤ s by omega)] using
        Sum.cons (hp (s-t*m) (by omega) (by omega)) a

theorem band {k l : Nat} (h : Sum (fun i => (1 ≤ i ∧ (i ≤ m ∨ k*l ≤ i)) ∧ i < k*l+m) t s) :
    t ≤ s ∧ (s ≤ t*m ∨ k*l+t ≤ s+1) := by
  induction h with
  | nil => simp
  | cons hx _ ih => rw [Nat.succ_mul]; omega

theorem heavy {k l b d : Nat} (hb : k ≤ b) (hd : 0 < d)
    (h : Sum (W (fun i => k ≤ i ∧ i < k*l) d) t s) :
    t*d ≤ l*b*s ∧ (0 < t → t*d < l*b*s) := by
  induction h with
  | nil => simp
  | @cons w t s hw _ ih =>
    obtain ⟨i, ⟨_, hi⟩, he⟩ := hw
    have hw' : 0 < w := by
      apply Nat.pos_of_ne_zero; intro h0; rw [h0, Nat.mul_zero] at he; omega
    have hx : i < l*b := by
      rw [Nat.mul_comm l]; exact Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_right l hb)
    have := Nat.mul_lt_mul_of_pos_right hx hw'
    rw [Nat.succ_mul, Nat.mul_add]; omega

theorem lower (hm : 1 ≤ m) (hl : m < l) :
    Nonempty (Avoid (m+1) l ((m+1)*l+m-1)) := by
  let k := m+1
  refine ⟨⟨fun i => (1 ≤ i ∧ (i ≤ m ∨ k*l ≤ i)) ∧ i < k*l+m,
    fun i => k ≤ i ∧ i < k*l, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i hi hn
    change (1 ≤ i ∧ (i ≤ m ∨ k*l ≤ i)) ∧ i < k*l+m ∨ k ≤ i ∧ i < k*l
    unfold k; omega
  · intro x hr hb; unfold k at *; omega
  · intro x hx; unfold k at *; omega
  · intro y hy hs
    have hh := band hs
    have := Nat.mul_lt_mul_of_pos_left hl (show 0 < m+1 by omega)
    unfold k at *; omega
  · intro b d u hb hd he hs
    have h := (heavy hb.1 hd hs).2 (by omega)
    rw [Nat.mul_assoc, he] at h
    exact Nat.lt_irrefl _ h

variable (A : Avoid (m+1) l n)

theorem forceR (hx : 0 < x) (hn : x ≤ n) (h : A.B x → False) : A.R x :=
  (A.cover x hx hn).resolve_right h

theorem forceB (hx : 0 < x) (hn : x ≤ n) (h : A.R x → False) : A.B x :=
  (A.cover x hx hn).resolve_left h

theorem center (hx : 0 < x) (hl : 0 < l) (hn : x*l ≤ n) (hb : A.B x) : A.R (x*l) := by
  apply forceR A (Nat.mul_pos hx hl) hn
  intro h
  exact A.blue hb (Nat.mul_pos hx hl) (show x*(l*1) = x*l by simp)
    (copies (P := W A.B (x*l)) (x := 1) ⟨x*l, h, by simp⟩ l)

theorem sides {d L H : Nat} (hs : Sum A.R m d) (hc : A.R (L+d))
    (hh : H = L+d+d) (hp : 0 < L) (hn : H ≤ n) : A.B L ∧ A.B H := by
  constructor
  · apply forceB A hp (by omega)
    intro h
    exact A.red hc (by rw [Nat.add_comm L]; exact .cons h hs)
  · apply forceB A (by omega) hn
    intro h
    apply A.red h
    rw [hh, Nat.add_comm (L+d)]
    exact .cons hc hs

theorem splitBan {b p v f r e d : Nat}
    (hb : A.B b) (hp : A.B p) (pos : 0 < p) (hf : 0 < f)
    (hs : Sum A.R m d) (bp : b*(r+v) = p) (vf : v*f = 2*p)
    (de : 2*d = f*e) (len : r+e < l) (par : l%2 = (r+e)%2)
    (room : f*l + 2*d ≤ 2*n) : False := by
  let a := (l-(r+e))/2
  have ha : 0 < a := by unfold a; omega
  have hl : r+(2*a+e) = l := by unfold a; omega
  let L := f*a
  let H := f*(a+e)
  have hh : H = L+d+d := by unfold H L; grind
  have hL : 0 < L := Nat.mul_pos hf ha
  have hn : H ≤ n := by
    have h : 2*H ≤ f*l+2*d := by
      have h1 := Nat.mul_le_mul_left f (show 2*a+e ≤ l by omega)
      unfold H; grind
    omega
  have hc : A.R (L+d) := by
    apply forceR A (by omega) (by omega)
    intro h
    have eq : b*(r*(L+d)+(2*a+e)*p) = p*(L+d) := by
      have h1 : 2*((2*a+e)*p) = 2*(v*(L+d)) := by unfold L; grind
      have h2 : (2*a+e)*p = v*(L+d) := by omega
      rw [h2, ← Nat.add_mul, ← Nat.mul_assoc, bp]
    apply A.blue hb (Nat.mul_pos pos (by omega)) eq
    conv => arg 2; rw [← hl]
    exact join (copies ⟨p,hp,rfl⟩ r) (copies ⟨L+d,h,Nat.mul_comm _ _⟩ (2*a+e))
  obtain ⟨bl,bh⟩ := sides A hs hc hh hL hn
  have eq : b*(r*(L*H)+(a*(p*H)+(a+e)*(p*L))) = p*(L*H) := by
    have h1 : a*(p*H)+(a+e)*(p*L) = v*(L*H) := by unfold L H; grind
    rw [h1, ← Nat.add_mul, ← Nat.mul_assoc, bp]
  apply A.blue hb (Nat.mul_pos pos (Nat.mul_pos hL (by omega))) eq
  conv => arg 2; rw [show l = r+(a+(a+e)) by omega]
  exact join (copies ⟨p,hp,rfl⟩ r)
    (join (copies ⟨L,bl,by grind⟩ a) (copies ⟨H,bh,by grind⟩ (a+e)))

variable (hm : 3 ≤ m) (hl : (m+1)*(m+1) ≤ l) (hn : (m+1)*l ≤ n)

theorem room {f d : Nat} (hn : (m+1)*l ≤ n) (hf : f ≤ 2*m) (hd : d ≤ l) :
    f*l + 2*d ≤ 2*n := by
  have := Nat.mul_le_mul_right l hf
  rw [Nat.succ_mul] at hn
  rw [Nat.mul_assoc] at this
  omega

include hn in
theorem plain {b d e : Nat} (bb : A.B b) (hb : 0 < b) (bm : b ≤ m)
    (hs : Sum A.R m d) (de : d = b*e) (hd : d ≤ l)
    (he : e < l) (par : l%2 = e%2) : False := by
  apply splitBan A (v := 1) (f := 2*b) (r := 0) (e := e) bb bb hb (by omega) hs
  · simp
  · simp
  · rw [de, Nat.mul_assoc]
  · omega
  · omega
  · exact room hn (by omega) hd

include hm hl in
theorem big : 5*m+1 ≤ l ∧ m*(m+1)+m < l := by
  have h := Nat.mul_le_mul_right m hm
  rw [Nat.succ_mul, Nat.mul_succ] at hl
  rw [Nat.mul_succ]
  omega

include hm hl hn in
theorem first : A.R 1 := by
  obtain ⟨h7,hq⟩ := big hm hl
  have hln := hn
  rw [Nat.succ_mul] at hln
  apply forceR A (by omega) (by omega)
  intro b
  have r := center A (by decide) (by omega) (by omega) b
  rw [Nat.one_mul] at r
  have rk : A.R (m+1) := by
    apply forceR A (by omega) (by omega)
    intro bk
    exact A.red (center A (by omega) (by omega) hn bk) (copies r (m+1))
  have sm := copies rk m
  have pe : m*(m+1)%2 = 0 := by
    have : m*(m+1)%2 = (m%2 * ((m+1)%2))%2 := Nat.mul_mod _ _ _
    rw [this]
    by_cases h : m%2 = 0
    · simp [h]
    · simp [show (m+1)%2 = 0 by omega]
  by_cases even : l%2 = 0
  · exact plain A hn b (by decide) (by omega) sm (Nat.one_mul _).symm
      (by omega) (by omega) (by omega)
  have alt : ∀ c, 0 < c → c ≤ 2*m → (m+1)%2 ≠ c%2 → A.B c := by
    intro c hc hcm hpar
    apply forceB A hc (by omega)
    intro rc
    have eq : m*(m+1) = (m-1)*(m+1)+(m+1) := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ m by omega)]
    have s : Sum A.R m ((m-1)*(m+1)+c) := by
      simpa [Nat.sub_add_cancel (show 1 ≤ m by omega)] using Sum.cons rc (copies rk (m-1))
    exact plain A hn b (by decide) (by omega) s (Nat.one_mul _).symm
      (by omega) (by omega) (by omega)
  by_cases h : m%2 = 0
  · exact splitBan A (v := 2) (f := 2*m) (r := 2*m-2) (e := m+1)
      b (alt (2*m) (by omega) (by omega) (by omega)) (by omega) (by omega) sm
      (by omega) (by omega) (by rw [Nat.mul_assoc]) (by omega) (by omega)
      (room hn (by omega) (by omega))
  · exact splitBan A (v := 2) (f := m) (r := m-2) (e := 2*(m+1))
      b (alt m (by omega) (by omega) (by omega)) (by omega) (by omega) sm
      (by omega) (by omega) (by grind) (by omega) (by omega)
      (room hn (by omega) (by omega))

include hm hl hn in
theorem second (one : A.R 1) : A.R 2 := by
  obtain ⟨h7,hq⟩ := big hm hl
  have hln := hn
  rw [Nat.succ_mul] at hln
  apply forceR A (by omega) (by omega)
  intro b
  have sm : Sum A.R m m := by simpa using copies one m
  by_cases small : m = 3 ∧ l%2 = 1
  · have c : A.B 12 := by
      apply forceB A (by decide) (by omega)
      intro rc
      have s : Sum A.R m 14 := by
        have a := Sum.cons rc (copies one 2)
        simpa [small.1] using a
      exact plain A hn (e := 7) b (by decide) (by omega) s rfl
        (by omega) (by omega) (by omega)
    exact splitBan A (v := 4) (f := 6) (r := 2) (e := 1)
      b c (by decide) (by decide) sm rfl rfl (by omega)
      (by omega) (by omega) (room hn (by omega) (by omega))
  have c : A.B (2*m) := by
    apply forceB A (by omega) (by omega)
    intro rc
    have bad : ∀ j, j ≤ 3 → (m = 3 → j = 1) → ((m-j)+j*(2*m))%4 = (2*l)%4 → False := by
      intro j hj hj3 he
      have sm : Sum A.R m ((m-j)+j*(2*m)) := by
        simpa [Nat.sub_add_cancel (show j ≤ m by omega)] using join (copies one (m-j)) (copies rc j)
      have bd : (m-j)+j*(2*m) ≤ l := by
        by_cases u : m = 3
        · rw [hj3 u]; omega
        · have hh := Nat.mul_le_mul_right (m-1) (show 4 ≤ m by omega)
          rw [Nat.mul_sub m, Nat.mul_one] at hh
          have h := Nat.mul_le_mul_left (2*m-1) hj
          have eq : j*(2*m) = (2*m-1)*j+j := by
            rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega), Nat.mul_comm]
          rw [Nat.mul_succ] at hq
          omega
      exact plain A hn (e := ((m-j)+j*(2*m))/2) b (by omega) (by omega) sm
        (by omega) (by omega) (by omega) (by omega)
    rcases (show m%4 = 0 ∨ m%4 = 1 ∨ m%4 = 2 ∨ m%4 = 3 by omega) with h|h|h|h <;>
      by_cases hl' : l%2 = 0
    · exact bad 0 (by decide) (by omega) (by omega)
    · exact bad 2 (by decide) (by omega) (by omega)
    · exact bad 3 (by decide) (by omega) (by omega)
    · exact bad 1 (by decide) (by omega) (by omega)
    · exact bad 2 (by decide) (by omega) (by omega)
    · exact bad 0 (by decide) (by omega) (by omega)
    · exact bad 1 (by decide) (by omega) (by omega)
    · exact bad 3 (by decide) (by omega) (by omega)
  by_cases o : (l+m)%2 = 1
  · exact splitBan A (v := 2) (f := 2*m) (r := m-2) (e := 1)
      b c (by omega) (by omega) sm (by omega) (by omega) (by omega)
      (by omega) (by omega) (room hn (by omega) (by omega))
  · exact splitBan A (v := 4) (f := m) (r := m-4) (e := 2)
      b c (by omega) (by omega) sm (by omega) (by omega) (by omega)
      (by omega) (by omega) (room hn (by omega) (by omega))

include hm hl hn in
theorem initial : ∀ b, 1 ≤ b → b ≤ m → A.R b := by
  have r := first A hm hl hn
  have s := second A hm hl hn r
  obtain ⟨h7,hq⟩ := big hm hl
  have hln := hn
  rw [Nat.succ_mul] at hln
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro hb hbm
    by_cases h : b ≤ 2
    · rcases (show b = 1 ∨ b = 2 by omega) with h1 | h2
      · exact h1 ▸ r
      · exact h2 ▸ s
    apply forceR A hb (by omega)
    intro bb
    let e := (m+2)/3 + ((l+(m+2)/3)%2)
    by_cases exc : m = 4 ∧ l%2 = 1
    · have four : A.R 4 := by
        apply forceR A (by decide) (by omega)
        intro h4
        have st : Sum A.R m 4 := by simpa [exc.1] using copies r 4
        exact plain A hn (e := 1) h4 (by decide) (by omega) st rfl
          (by omega) (by omega) (by omega)
      have hb3 : b = 3 := by
        by_cases eq : b = 4
        · exact False.elim (A.disjoint b (eq ▸ four) bb)
        omega
      have st : Sum A.R m 9 := by
        simpa [exc.1] using Sum.cons four (Sum.cons r (copies s 2))
      exact plain A hn (e := 3) bb hb hbm st (by omega) (by omega) (by omega) (by omega)
    have he : m ≤ 3*e ∧ 3*e ≤ 2*m ∧ e ≤ m ∧ l%2 = e%2 := by unfold e; omega
    have lo : m ≤ b*e := by
      have := Nat.mul_le_mul_right e (show 3 ≤ b by omega)
      omega
    have hi : b*e ≤ m*(b-1) := by
      have h1 := Nat.mul_le_mul_right b he.2.1
      have h2 := Nat.mul_le_mul_left m (show 3 ≤ b by omega)
      rw [Nat.mul_sub, Nat.mul_one]
      rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm e b] at h1
      rw [Nat.mul_comm m 3] at h2
      omega
    have sm := fill (P := A.R) (m := b-1)
      (fun i h1 h2 => ih i (by omega) h1 (by omega)) (by omega) lo hi
    have := Nat.mul_le_mul hbm (show e ≤ m+1 by omega)
    exact plain A hn bb hb hbm sm rfl (by omega) (by omega) he.2.2.2

include A hm hl in
theorem finish {q a t : Nat} (ht : 1 ≤ t) (tm : t < m)
    (hq : m ≤ q) (qm : q ≤ m*m) (endpt : (m+1)*l+q ≤ n)
    (bal : ((m+1)*t+q)*a + q*t = q*l) : False := by
  have hn : (m+1)*l ≤ n := by omega
  have rr := initial A hm hl hn
  obtain ⟨h7,_⟩ := big hm hl
  have hln := hn
  rw [Nat.succ_mul] at hln
  have bk := forceB A (x := m+1) (by omega) (by omega) (fun h =>
    A.red h (by simpa using copies (rr 1 (by omega) (by omega)) (m+1)))
  have rc := center A (by omega) (by omega) hn bk
  have sp : Sum A.R m ((m+1)*t) := by
    apply fill rr (by omega)
    · have := Nat.mul_le_mul_left (m+1) ht; omega
    · have h := Nat.mul_le_mul_left (m+1) (show t+1 ≤ m by omega)
      rw [Nat.mul_succ, Nat.succ_mul m m] at h
      omega
  have sq := fill rr (by omega) hq qm
  let L := (m+1)*(l-t)
  let H := (m+1)*l+q
  have hL : 0 < L := Nat.mul_pos (by omega) (by omega)
  have hH : 0 < H := by unfold H; omega
  have add : L+(m+1)*t = (m+1)*l := by
    unfold L; rw [← Nat.mul_add, Nat.sub_add_cancel (show t ≤ l by omega)]
  have bl := forceB A hL (by omega) (fun h =>
    A.red rc (by rw [← add, Nat.add_comm L]; exact .cons h sp))
  have bh := forceB A hH endpt (fun h =>
    A.red h (by unfold H; rw [Nat.add_comm _ q]; exact .cons rc sq))
  have al : a ≤ l := by
    apply Nat.le_of_mul_le_mul_left (c := q) _ (by omega)
    rw [Nat.add_mul] at bal
    omega
  have eq : (m+1)*(a*H+(l-a)*L) = L*H := by
    have ee := Nat.sub_add_cancel al
    unfold H; grind
  apply A.blue bk (Nat.mul_pos hL hH) eq
  conv => arg 2; rw [← Nat.add_sub_of_le al]
  exact join (copies ⟨L,bl,rfl⟩ a) (copies ⟨H,bh,Nat.mul_comm _ _⟩ (l-a))

include hm hl in
theorem sharp {t : Nat} (ht : 1 ≤ t) (tm : t < m)
    (div : (m+1)*t+m ∣ m*(l-t)) :
    Sharp (m+1) l ((m+1)*l+m) := by
  have h := (big hm hl).1
  obtain ⟨a, ha⟩ := div
  have bal : ((m+1)*t+m)*a + m*t = m*l := by
    rw [← ha, ← Nat.mul_add, Nat.sub_add_cancel (show t ≤ l by omega)]
  refine ⟨lower (by omega) (by omega), ?_⟩
  rintro ⟨C⟩
  have mm := Nat.mul_le_mul_right m (show 1 ≤ m by omega)
  exact finish C hm hl (q := m) ht tm (by omega) (by omega) (by omega) bal

include hm hl in
theorem near :
    ¬ Nonempty (Avoid (m+1) l ((m+1)*l+(m+1)*(2-l%2))) := by
  rintro ⟨C⟩
  have h := (big hm hl).1
  let t := 2-l%2
  have ht : 1 ≤ t ∧ t ≤ 2 := by unfold t; omega
  have eq : 2*((l-t)/2)+t = l := by unfold t; omega
  have mm := Nat.mul_le_mul_right m hm
  have bound : 2*(m+1) ≤ m*m := by omega
  exact finish C hm hl (t := t) (q := (m+1)*t) (a := (l-t)/2)
    ht.1 (by omega)
    (by have := Nat.mul_le_mul_left (m+1) ht.1; omega)
    (by have := Nat.mul_le_mul_left (m+1) ht.2; omega)
    (Nat.le_refl _) (by grind)

include hm hl in
theorem progression (j : Nat) (hj : l = 1+(2*m+1)*j) :
    Sharp (m+1) l ((m+1)*l+m) := by
  apply sharp hm hl (t := 1) (by decide) (by omega)
  refine ⟨m*j, ?_⟩
  have eq : l-1 = (2*m+1)*j := by omega
  rw [eq]; grind

#print axioms lower
#print axioms initial
#print axioms finish
#print axioms sharp
#print axioms near
#print axioms progression

end Mixed
