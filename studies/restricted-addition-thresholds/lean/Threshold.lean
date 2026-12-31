import Init

/-! Exact ordinary and distinct orders for growing blocks of a finite coin system. -/
namespace Threshold

abbrev Row := List Nat

def Pay (D : Row) (k y : Nat) : Prop :=
  ∃ l : Row, l ⊆ D ∧ l.length ≤ k ∧ l.sum = y

def Complete (b : Nat) : Row → Prop
  | [] => True
  | d :: ds => 0 < d ∧ d ∉ ds ∧ d < b + ds.sum ∧ Complete b ds

structure System (D : Row) (t b : Nat) : Prop where
  bp : 1 < b
  tp : 0 < t
  unit : 1 ∈ D
  fills : Complete b D
  cover : ∀ y, y < b + D.sum → Pay D t y
  hard : ∀ k, k < t → ¬ Pay D k (b + D.sum - 1)

theorem mem_le {u : Nat} {l : Row} (h : u ∈ l) : u ≤ l.sum := by
  obtain ⟨p,q,e⟩ := List.mem_iff_append.mp h
  rw [e, List.sum_append, List.sum_cons]
  omega

theorem sum_bound {l : Row} {w : Nat} (h : ∀ i ∈ l, i ≤ w) : l.sum ≤ l.length * w := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.sum_cons, List.length_cons, Nat.succ_mul]
    have := h a (by simp)
    have := ih (by intro i hi; exact h i (by simp [hi]))
    omega

theorem shift_sum (l : Row) (x X : Nat) :
    (l.map (fun d => x + d * X)).sum = l.length * x + l.sum * X := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.sum_cons, List.length_cons,
      Nat.succ_mul, Nat.add_mul]
    omega

theorem erase_sum {u : Nat} {l : Row} (h : u ∈ l) :
    l.sum = u + (l.erase u).sum := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases e : a = u
    · subst a; simp
    · have ha : ¬ (a == u) = true := by simp [e]
      rw [List.erase_cons_tail ha, List.sum_cons, List.sum_cons]
      have := ih (by simp [Ne.symm e] at h; exact h)
      omega

/-- Isolate the large entries. The other j entries cost at most j extra units. -/
theorem split_rows {D l : Row} {x X : Nat}
    (h : ∀ a ∈ l, a ≤ x+X ∨ ∃ c ∈ D, a = x+c*X) :
    ∃ (p : Row) (j : Nat), p ⊆ D ∧ p.length+j = l.length ∧
      p.sum * X ≤ l.sum ∧ l.sum ≤ l.length*x + (p.sum+j)*X := by
  induction l with
  | nil => exact ⟨[],0,by simp,by simp,by simp,by simp⟩
  | cons a l ih =>
    obtain ⟨p,j,sub,len,lo,hi⟩ := ih (by intro u hu; exact h u (by simp [hu]))
    rcases h a (by simp) with sm | ⟨c,hc,rfl⟩
    · refine ⟨p,j+1,sub,by simp; omega,by simp; omega,?_⟩
      rw [List.length_cons, Nat.succ_mul, ← Nat.add_assoc, Nat.add_mul, List.sum_cons]
      simp only [Nat.one_mul]
      omega
    · refine ⟨c::p,j,?_,by simp; omega,?_,?_⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact hc
        · exact sub hu
      · rw [List.sum_cons, Nat.add_mul, List.sum_cons]; omega
      · rw [List.length_cons, Nat.succ_mul, List.sum_cons, List.sum_cons,
          Nat.add_assoc c, Nat.add_mul c]
        omega

/-- The same projection certifies the last difficult amount after scaling and
    the ordinary gaps before a new block. -/
theorem project {D l : Row} {x X m t : Nat} (one : 1 ∈ D)
    (bad : ∀ k, k < t → ¬ Pay D k m)
    (h : ∀ a ∈ l, a ≤ x+X ∨ ∃ c ∈ D, a = x+c*X)
    (len : l.length ≤ t) (lo : l.length*x+m*X < l.sum) (hi : l.sum < (m+1)*X) :
    False := by
  obtain ⟨p,j,sub,n,u,v⟩ := split_rows h
  have up : p.sum < m+1 := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt u hi)
  have dn : m < p.sum+j := Nat.lt_of_mul_lt_mul_right (by omega : m*X < (p.sum+j)*X)
  apply bad (p.length + (m-p.sum)) (by omega)
  refine ⟨p ++ List.replicate (m-p.sum) 1, ?_, by simp, ?_⟩
  · intro a ha
    rcases List.mem_append.mp ha with hp | hr
    · exact sub hp
    · rw [(List.mem_replicate.mp hr).2]; exact one
  · rw [List.sum_append, List.sum_replicate_nat, Nat.mul_one]; omega

def seed : Row := [46,38,14,7,5,4,3,2,1]

theorem small_pay (n y : Nat) (h : y ≤ 5*n) : Pay seed n y := by
  induction n generalizing y with
  | zero => exact ⟨[],by simp,by simp,by simp; omega⟩
  | succ n ih =>
    by_cases z : y = 0
    · exact ⟨[],by simp,by simp,by simp [z]⟩
    obtain ⟨p,s,k,e⟩ := ih (y-min 5 y) (by omega)
    have hm : min 5 y ∈ seed := by simp [seed]; omega
    refine ⟨min 5 y :: p, ?_, by simp; omega, by rw [List.sum_cons,e]; omega⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl | h'
    · exact hm
    · exact s h'

set_option maxHeartbeats 1200000 in
theorem seed_cover (y : Nat) (h : y < 146) : Pay seed 4 y := by
  have tile : ∀ (p : Row), p ⊆ seed → p.length ≤ 4 →
      p.sum ≤ y → y ≤ p.sum + 5*(4-p.length) → Pay seed 4 y := by
    intro p s k lo hi
    obtain ⟨q,r,u,v⟩ := small_pay (4-p.length) (y-p.sum) (by omega)
    refine ⟨p++q, ?_, by rw [List.length_append]; omega, by rw [List.sum_append,v]; omega⟩
    intro i hi'
    exact (List.mem_append.mp hi').elim (fun a => s a) (fun a => r a)
  by_cases h20 : y ≤ 20
  · exact tile [] (by decide) (by decide) (by simp) (by simp; omega)
  by_cases h31 : y ≤ 31
  · exact tile [7, 14] (by decide) (by decide) (by simp; omega) (by simp; omega)
  by_cases h38 : y ≤ 38
  · exact tile [14, 14] (by decide) (by decide) (by simp; omega) (by simp; omega)
  by_cases h53 : y ≤ 53
  · exact tile [38] (by decide) (by decide) (by simp; omega) (by simp; omega)
  by_cases h63 : y ≤ 63
  · exact tile [7, 46] (by decide) (by decide) (by simp; omega) (by simp; omega)
  by_cases h70 : y ≤ 70
  · exact tile [14, 46] (by decide) (by decide) (by simp; omega) (by simp; omega)
  by_cases h72 : y ≤ 72
  · exact tile [7, 14, 46] (by decide) (by decide) (by simp; omega) (by simp; omega)
  by_cases h73 : y ≤ 73
  · exact tile [7, 14, 14, 38] (by decide) (by decide) (by simp; omega) (by simp; omega)
  by_cases h79 : y ≤ 79
  · exact tile [14, 14, 46] (by decide) (by decide) (by simp; omega) (by simp; omega)
  by_cases h86 : y ≤ 86
  · exact tile [38, 38] (by decide) (by decide) (by simp; omega) (by simp; omega)
  by_cases h94 : y ≤ 94
  · exact tile [38, 46] (by decide) (by decide) (by simp; omega) (by simp; omega)
  by_cases h102 : y ≤ 102
  · exact tile [46, 46] (by decide) (by decide) (by simp; omega) (by simp; omega)
  by_cases h104 : y ≤ 104
  · exact tile [7, 46, 46] (by decide) (by decide) (by simp; omega) (by simp; omega)
  by_cases h105 : y ≤ 105
  · exact tile [7, 14, 38, 46] (by decide) (by decide) (by simp; omega) (by simp; omega)
  by_cases h111 : y ≤ 111
  · exact tile [14, 46, 46] (by decide) (by decide) (by simp; omega) (by simp; omega)
  by_cases h112 : y ≤ 112
  · exact tile [14, 14, 38, 46] (by decide) (by decide) (by simp; omega) (by simp; omega)
  by_cases h113 : y ≤ 113
  · exact tile [7, 14, 46, 46] (by decide) (by decide) (by simp; omega) (by simp; omega)
  by_cases h119 : y ≤ 119
  · exact tile [38, 38, 38] (by decide) (by decide) (by simp; omega) (by simp; omega)
  by_cases h120 : y ≤ 120
  · exact tile [14, 14, 46, 46] (by decide) (by decide) (by simp; omega) (by simp; omega)
  by_cases h121 : y ≤ 121
  · exact tile [7, 38, 38, 38] (by decide) (by decide) (by simp; omega) (by simp; omega)
  by_cases h127 : y ≤ 127
  · exact tile [38, 38, 46] (by decide) (by decide) (by simp; omega) (by simp; omega)
  by_cases h128 : y ≤ 128
  · exact tile [14, 38, 38, 38] (by decide) (by decide) (by simp; omega) (by simp; omega)
  by_cases h129 : y ≤ 129
  · exact tile [7, 38, 38, 46] (by decide) (by decide) (by simp; omega) (by simp; omega)
  by_cases h135 : y ≤ 135
  · exact tile [38, 46, 46] (by decide) (by decide) (by simp; omega) (by simp; omega)
  by_cases h136 : y ≤ 136
  · exact tile [14, 38, 38, 46] (by decide) (by decide) (by simp; omega) (by simp; omega)
  by_cases h137 : y ≤ 137
  · exact tile [7, 38, 46, 46] (by decide) (by decide) (by simp; omega) (by simp; omega)
  by_cases h143 : y ≤ 143
  · exact tile [46, 46, 46] (by decide) (by decide) (by simp; omega) (by simp; omega)
  by_cases h144 : y ≤ 144
  · exact tile [14, 38, 46, 46] (by decide) (by decide) (by simp; omega) (by simp; omega)
  exact tile [7, 46, 46, 46] (by decide) (by decide) (by simp; omega) (by simp; omega)

theorem base : System seed 4 26 where
  bp := by decide
  tp := by decide
  unit := by decide
  fills := by simp [seed, Complete]
  cover := seed_cover
  hard := by
    rintro k hk ⟨l,s,n,e⟩
    change l.sum = 145 at e
    have := sum_bound (l := l) (w := 46) (by
      intro i hi
      have := s hi
      simp [seed] at this
      omega)
    omega

def digits : Nat → Row
  | 0 => []
  | n+1 => (n+1) :: digits n

theorem digit_mem (a n : Nat) : a ∈ digits n ↔ 0 < a ∧ a ≤ n := by
  induction n with
  | zero => simp [digits]; omega
  | succ n ih => rw [digits,List.mem_cons,ih]; omega

theorem digit_len (n : Nat) : (digits n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [digits,ih]

theorem digit_sum (n : Nat) : 2*(digits n).sum = n*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [digits,List.sum_cons,Nat.mul_add,ih]
    grind

def tri (n : Nat) := n*(n+1)/2

theorem twice (n : Nat) : 2 * tri n = n*(n+1) := by
  unfold tri
  rw [← digit_sum, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

theorem total (n : Nat) : (digits n).sum = tri n := by
  have := twice n
  have := digit_sum n
  omega

theorem tri_ge (n : Nat) : n ≤ tri n := by
  have := twice n
  by_cases hn : n = 0
  · omega
  have := Nat.mul_le_mul_left n (by omega : 2 ≤ n+1)
  omega

theorem complete_digits (b n : Nat) (hb : 1 < b) : Complete b (digits n) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [digits,Complete,digit_mem,total]
    exact ⟨by omega,by omega,by have := tri_ge n; omega,ih⟩

def stretch (r : Nat) (D : Row) := D.map (fun d => d*r) ++ digits (r-1)

theorem stretch_mem (c r : Nat) (D : Row) (hr : 1 < r) :
    c ∈ stretch r D ↔ (∃ d ∈ D, d*r=c) ∨ (0 < c ∧ c < r) := by
  simp only [stretch,List.mem_append,List.mem_map,digit_mem]
  rw [show c ≤ r-1 ↔ c < r by omega]

theorem stretch_sum (r : Nat) (D : Row) :
    (stretch r D).sum = D.sum*r + tri (r-1) := by
  have h := shift_sum D 0 r
  simp only [Nat.zero_add,Nat.mul_zero] at h
  rw [stretch,List.sum_append,h,total]

theorem stretch_complete {r b a : Nat} {D : Row} (hr : 1 < r) (ha : 1 < a)
    (budget : a + tri (r-1) = b*r) (ok : Complete b D) :
    Complete a (stretch r D) := by
  induction D with
  | nil => exact complete_digits _ _ ha
  | cons c ds ih =>
    rw [Complete] at ok
    obtain ⟨p,absent,small,tail⟩ := ok
    change Complete a (c*r :: stretch r ds)
    rw [Complete,stretch_mem _ _ _ hr,stretch_sum]
    refine ⟨Nat.mul_pos p (by omega), ?_, ?_, ih tail⟩
    · rintro (⟨d,hd,e⟩|h)
      · have : d = c := Nat.eq_of_mul_eq_mul_right (by omega : 0 < r) e
        exact absent (this ▸ hd)
      · have := Nat.mul_le_mul_right r p
        simp only [Nat.one_mul] at this
        omega
    · have := Nat.mul_lt_mul_of_pos_right small (by omega : 0 < r)
      rw [Nat.add_mul] at this
      omega

/-- A general one-place lift. The equality specifies the entire new budget. -/
theorem lift {D : Row} {t b r a : Nat} (sys : System D t b)
    (hr : 1 < r) (ha : 1 < a) (budget : a + tri (r-1) = b*r) :
    System (stretch r D) (t+1) a := by
  have width : a + (stretch r D).sum = (b+D.sum)*r := by
    rw [stretch_sum,Nat.add_mul]; omega
  have rp : 0 < r := by omega
  refine ⟨ha,by omega,(stretch_mem 1 r D hr).mpr (.inr ⟨by decide,hr⟩),
    stretch_complete hr ha budget sys.fills,?_,?_⟩
  · intro y hy
    rw [width] at hy
    obtain ⟨p,hp,np,ep⟩ := sys.cover (y/r) ((Nat.div_lt_iff_lt_mul rp).mpr hy)
    have sub : p.map (fun i => i*r) ⊆ stretch r D := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
      exact (stretch_mem _ r D hr).mpr (.inl ⟨j,hp hj,rfl⟩)
    have e := shift_sum p 0 r
    simp only [Nat.zero_add,Nat.mul_zero,ep] at e
    have := Nat.mod_add_div y r
    rw [Nat.mul_comm r] at this
    by_cases h : y%r = 0
    · exact ⟨_, sub, by rw [List.length_map]; omega, by omega⟩
    refine ⟨y%r :: p.map (fun i => i*r), ?_, by simp; omega, by rw [List.sum_cons,e]; omega⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl | u
    · exact (stretch_mem _ r D hr).mpr (.inr ⟨by omega,Nat.mod_lt _ rp⟩)
    · exact sub u
  · rintro k hk ⟨l,s,n,e⟩
    rw [width] at e
    have bp := sys.bp
    have step : (b+D.sum)*r = (b+D.sum-1)*r + r := by
      rw [← Nat.succ_mul, show (b+D.sum-1).succ = b+D.sum by omega]
    apply project (l:=l) (x:=0) (X:=r) sys.unit sys.hard _ (by omega)
    · rw [Nat.mul_zero]; omega
    · rw [Nat.sub_add_cancel (by omega)]; omega
    · intro u hu
      rcases (stretch_mem _ r D hr).mp (s hu) with ⟨d,hd,rfl⟩ | h
      · exact .inr ⟨d,hd,by simp⟩
      · exact .inl (by omega)

theorem optimal {D : Row} {t b : Nat} (s : System D t b) :
    System (stretch (b+1) D) (t+1) (tri b) := by
  have := s.bp
  exact lift s (by omega) (by have := tri_ge b; omega)
    (by rw [Nat.add_sub_cancel]; have := twice b; omega)


/-- No other positive integer radix has a larger surplus. -/
theorem maximal {r b a : Nat} (hr : 0 < r) (budget : a+tri (r-1) = b*r) :
    a ≤ tri b := by
  have ht := twice (r-1)
  rw [Nat.sub_add_cancel hr] at ht
  have hb := twice b
  by_cases h : b < r
  · obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le (show b+1 ≤ r by omega)
    rw [e] at budget ht
    rw [show b+1+j-1 = b+j by omega] at ht
    have gap : 2*a+j*(j+1)=2*tri b := by grind
    omega
  · obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le (show r ≤ b by omega)
    have prod : (r-1)*r + r = r*r := by rw [← Nat.succ_mul,show (r-1).succ = r by omega]
    have gap : 2*a+j*(j+1)=2*tri b := by grind
    omega

/-! Exact distinct coverage inside one block. -/

theorem add_row (p : Row) (x : Nat) :
    (p.map (x + ·)).sum = p.length*x + p.sum := by
  simpa using shift_sum p x 1

theorem add_nodup {p : Row} (x : Nat) (nd : p.Nodup) :
    (p.map (x + ·)).Nodup := by
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp (fun h e => h (Nat.add_left_cancel e)) nd

theorem range_bound (b : Nat) : (List.range b).sum ≤ b*b := by
  have h := sum_bound (l:=List.range b) (w:=b) (by
    intro i h; exact Nat.le_of_lt (List.mem_range.mp h))
  simpa using h

/-- B consecutive offsets with one optional skipped place realize every
    interior amount. Only a quadratic margin at either endpoint is used. -/
theorem dense {b n X y : Nat} (hb : 0 < b) (lo : b*n+b*b ≤ y)
    (hi : y+b*b < b*X) :
    ∃ p : Row, p.Nodup ∧ p.length = b ∧ p.sum = y ∧ ∀ u ∈ p, n ≤ u ∧ u < X := by
  let s := (List.range b).sum
  let q := (y-s)/b
  let r := (y-s)%b
  have h : b*q + r = y-s := Nat.div_add_mod (y-s) b
  have hr : r < b := Nat.mod_lt _ hb
  have hs : s ≤ b*b := range_bound b
  have lq : n ≤ q := by
    by_cases hf : n ≤ q
    · exact hf
    have e := Nat.mul_le_mul_left b (by omega : q+1 ≤ n)
    rw [Nat.mul_succ] at e
    omega
  have uq : q+b < X := Nat.lt_of_mul_lt_mul_left
    (by rw [Nat.mul_add]; omega : b*(q+b) < b*X)
  let w := (List.range (b+1)).erase (b-r)
  have hm : b-r ∈ List.range (b+1) := List.mem_range.mpr (by omega)
  have len : w.length = b := by
    unfold w
    rw [List.length_erase_of_mem hm, List.length_range]; omega
  have sw : w.sum = s+r := by
    have e : (List.range (b+1)).sum = b-r + w.sum := erase_sum hm
    rw [List.range_succ,List.sum_append,List.sum_cons,List.sum_nil] at e
    unfold s; omega
  refine ⟨w.map (q+·), add_nodup _ (List.nodup_range.erase _),
    by rw [List.length_map,len], by rw [add_row,len,sw]; omega, ?_⟩
  intro u hu
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
  have : i < b+1 := List.mem_range.mp (List.mem_of_mem_erase hi)
  omega

theorem positive_coins {l : Row} (ok : Complete b l) : ∀ c ∈ l, 0 < c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    intro c h
    rw [Complete] at ok
    rcases List.mem_cons.mp h with rfl | u
    · exact ok.1
    · exact ih ok.2.2.2 _ u

def offset (n X : Nat) (D : Row) (a : Nat) : Prop :=
  a < D.length ∨ (n ≤ a ∧ a < X) ∨ ∃ d ∈ D, a = d*X

/-- Each denomination contributes one of two distinct offsets. The small
    alternative is its index in the reversed list. -/
theorem join {b n X : Nat} (hb : 0 < b) (wide : b*n+b*b+n*n+b*b < X)
    (D : Row) (len : D.length ≤ n) (ok : Complete b D)
    (y : Nat) (lo : b*n+b*b+(List.range D.length).sum ≤ y)
    (hi : y+b*b < (b+D.sum)*X) :
    ∃ p : Row, p.Nodup ∧ p.length = b+D.length ∧ p.sum = y ∧
      ∀ a ∈ p, offset n X D a := by
  induction D generalizing y with
  | nil =>
    simp only [List.length_nil, List.range_zero, List.sum_nil, Nat.add_zero] at lo hi ⊢
    obtain ⟨p,a,c,e,s⟩ := dense hb lo hi
    exact ⟨p,a,c,e,fun u hu => .inr (.inl (s u hu))⟩
  | cons d ds ih =>
    rw [Complete] at ok
    obtain ⟨pd,nd,small,rest⟩ := ok
    rw [List.length_cons] at len lo
    rw [List.range_succ,List.sum_append,List.sum_cons,List.sum_nil] at lo
    rw [List.sum_cons, show b+(d+ds.sum) = d+(b+ds.sum) by omega,Nat.add_mul] at hi
    have xp : 0 < X := by omega
    have nx : n < X := by
      have := Nat.mul_le_mul_right n hb
      rw [Nat.one_mul] at this
      omega
    have smallX : X ≤ d*X := by simpa using Nat.mul_le_mul_right X pd
    have use : ∃ z, (z = ds.length ∨ z = d*X) ∧
          z+(b*n+b*b+(List.range ds.length).sum) ≤ y ∧
          y+b*b < z+(b+ds.sum)*X := by
      by_cases e : y+b*b < ds.length+(b+ds.sum)*X
      · exact ⟨_,.inl rfl,by omega,e⟩
      have bound := Nat.le_trans (range_bound ds.length)
        (Nat.mul_le_mul (by omega : ds.length ≤ n) (by omega : ds.length ≤ n))
      have step := Nat.mul_le_mul_right X small
      rw [Nat.succ_mul] at step
      exact ⟨_,.inr rfl,by omega,hi⟩
    obtain ⟨z,hz,lz,hiz⟩ := use
    obtain ⟨p,hp,lp,sp,hp'⟩ := ih (by omega) rest (y-z) (by omega) (by omega)
    have outside : z ∉ p := by
      intro e
      rcases hp' z e with h | h | ⟨c,hc,ec⟩
      · omega
      · omega
      · have big : X ≤ c*X := by
          have cp : 0 < c := positive_coins rest _ hc
          simpa using Nat.mul_le_mul_right X cp
        have : d = c := Nat.eq_of_mul_eq_mul_right xp (by omega)
        exact nd (this.symm ▸ hc)
    refine ⟨z::p,List.nodup_cons.mpr ⟨outside,hp⟩,by simp; omega,
      by rw [List.sum_cons,sp]; omega,?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | h
    · rcases hz with e | e
      · exact .inl (by rw [List.length_cons]; omega)
      · exact .inr (.inr ⟨d,by simp,e⟩)
    · rcases hp' _ h with j | u | ⟨c,hc,e⟩
      · exact .inl (by rw [List.length_cons]; omega)
      · exact .inr (.inl u)
      · exact .inr (.inr ⟨c,by simp [hc],e⟩)

/-! Growing blocks. The ratio is constant for each fixed system. -/

def Exact (A : Nat → Prop) (k y : Nat) : Prop :=
  ∃ l : Row, l.length = k ∧ l.sum = y ∧ ∀ u ∈ l, A u

def Distinct (A : Nat → Prop) (k y : Nat) : Prop :=
  ∃ l : Row, l.Nodup ∧ l.length = k ∧ l.sum = y ∧ ∀ u ∈ l, A u

def Cofinite (P : Nat → Prop) : Prop := ∃ N, ∀ y, N ≤ y → P y

/-- Even the union of all arities below k misses arbitrarily late closed intervals. -/
def Holes (P : Nat → Nat → Prop) (k : Nat) : Prop :=
  ∀ N w, ∃ s, N ≤ s ∧ ∀ y, s ≤ y → y ≤ s+w → ∀ j, j < k → ¬ P j y

def block (D : Row) (x X a : Nat) := (x ≤ a ∧ a < x+X) ∨ ∃ c ∈ D, a=x+c*X

def start (b n t : Nat) := 2+b+n+t+b*n+b*b+n*n+b*b+tri (b+n-1)
def width (b n t x : Nat) := (b+n+t+2)*x

def scale (D : Row) (t b : Nat) : Nat → Nat
  | 0 => start b D.length t
  | i+1 => (b+D.sum)*width b D.length t (scale D t b i)

def basis (D : Row) (t b a : Nat) : Prop :=
  (0 < a ∧ a < start b D.length t) ∨
  ∃ i, block D (scale D t b i) (width b D.length t (scale D t b i)) a

variable {D : Row} {t b : Nat}

theorem large_width {n x : Nat} :
    width b n t x = (b+n)*x + t*x + 2*x := by
  unfold width
  rw [Nat.add_mul, Nat.add_mul]

theorem scale_bound (sys : System D t b) (i : Nat) :
    start b D.length t + i ≤ scale D t b i := by
  induction i with
  | zero => simp [scale]
  | succ i ih =>
    rw [scale,large_width]
    have hb := sys.bp
    have m := Nat.mul_le_mul_right ((b+D.length)*scale D t b i + t*scale D t b i +
      2*scale D t b i) (by omega : 1 ≤ b+D.sum)
    rw [Nat.one_mul] at m
    unfold start at *
    omega

theorem grow (sys : System D t b) (i : Nat) :
    scale D t b i < scale D t b (i+1) := by
  have lb := scale_bound sys i
  have hb := sys.bp
  rw [scale,large_width]
  have m := Nat.mul_le_mul_right ((b+D.length)*scale D t b i + t*scale D t b i +
    2*scale D t b i) (by omega : 1 ≤ b+D.sum)
  rw [Nat.one_mul] at m
  unfold start at lb
  omega

theorem mono (sys : System D t b) {i j : Nat} (le : i ≤ j) :
    scale D t b i ≤ scale D t b j := by
  induction j with
  | zero => rw [show i = 0 by omega]; exact Nat.le_refl _
  | succ j ih =>
    by_cases h : i = j+1
    · rw [h]; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_of_lt (grow sys j))

theorem locate (sys : System D t b) (y : Nat) (hy : start b D.length t ≤ y) :
    ∃ i, scale D t b i ≤ y ∧ y < scale D t b (i+1) := by
  suffices ∀ j, y < scale D t b j → ∃ i, scale D t b i ≤ y ∧ y < scale D t b (i+1)
    from this (y+1) (by have := scale_bound sys (y+1); omega)
  intro j
  induction j with
  | zero => simp [scale]; omega
  | succ j ih =>
    intro h
    by_cases e : y < scale D t b j
    · exact ih e
    · exact ⟨j,by omega,h⟩

theorem positive (sys : System D t b) {a : Nat} (u : basis D t b a) : 0 < a := by
  rcases u with h | ⟨i,h⟩
  · exact h.1
  have := scale_bound sys i
  unfold start at this
  rcases h with h | ⟨c,_,e⟩ <;> omega

/-- All terms below the next scale are small or a single current spike. -/
theorem classify (sys : System D t b) (i : Nat) {a : Nat} (u : basis D t b a)
    (h : a < scale D t b (i+1)) :
    a ≤ scale D t b i + width b D.length t (scale D t b i) ∨
      ∃ c ∈ D, a = scale D t b i + c*width b D.length t (scale D t b i) := by
  rcases u with v | ⟨j,v⟩
  · exact .inl (by have := scale_bound sys i; omega)
  have l : scale D t b j ≤ a := by
    rcases v with v | ⟨c,_,e⟩ <;> omega
  have lt : j ≤ i := by
    by_cases e : j ≤ i
    · exact e
    · have := mono sys (by omega : i+1 ≤ j); omega
  by_cases eq : j = i
  · subst j
    rcases v with v | v
    · exact .inl (by omega)
    · exact .inr v
  have bound : a < scale D t b (j+1) := by
    let x := scale D t b j
    let X := width b D.length t x
    have lb := scale_bound sys j
    have big : x < X := by
      unfold X x; rw [large_width]; unfold start at lb; omega
    have bp := sys.bp
    change a < (b+D.sum)*X
    change block D x X a at v
    rcases v with v | ⟨c,hc,e⟩
    · have := Nat.mul_le_mul_right X (by omega : 2 ≤ b+D.sum)
      omega
    · have := Nat.mul_le_mul_right X (by have := mem_le hc; omega : c+1 ≤ b+D.sum)
      rw [Nat.succ_mul] at this
      omega
  have := mono sys (by omega : j+1 ≤ i)
  exact .inl (by omega)

/-- Agreement from N onward permits arbitrary finite edits below N. -/
def Tail (D : Row) (t b N : Nat) (A : Nat → Prop) : Prop :=
  ∀ u, N ≤ u → (basis D t b u ↔ A u)

variable {A : Nat → Prop} {N : Nat}

theorem late (sys : System D t b) (M y : Nat) (hy : scale D t b M ≤ y) :
    ∃ i, M ≤ scale D t b i ∧ scale D t b i ≤ y ∧ y < scale D t b (i+1) := by
  obtain ⟨i,l,u⟩ := locate sys y (by have := scale_bound sys M; omega)
  refine ⟨i,?_,l,u⟩
  have ll := scale_bound sys i
  by_cases h : i < M
  · have := mono sys (show i+1 ≤ M from h); omega
  · omega

theorem anchor (sys : System D t b) (tail : Tail D t b N A) {k : Nat}
    (hk : k < b + D.length) : A (scale D t b N + k) := by
  have := scale_bound sys N
  apply (tail _ (by omega)).mp
  refine .inr ⟨N,.inl ⟨by omega,?_⟩⟩
  rw [large_width]
  unfold start at this
  omega

theorem ordinary (sys : System D t b) (tail : Tail D t b N A) :
    Cofinite (Exact A (t+1)) := by
  let u := scale D t b N
  let pad := t*u
  have mem : A u := by
    have bp := sys.bp
    simpa [u] using anchor sys tail (k:=0) (by omega)
  refine ⟨scale D t b (N+pad) + pad, ?_⟩
  intro y hy
  obtain ⟨i,later,le,lt⟩ := late sys (N+pad) (y-pad) (by omega)
  let x := scale D t b i
  let X := width b D.length t x
  change x ≤ y-pad at le
  change y-pad < (b+D.sum)*X at lt
  have lb : start b D.length t ≤ x := Nat.le_trans (Nat.le_add_right _ i) (scale_bound sys i)
  have big : X = (b+D.length)*x+t*x+2*x := large_width
  have xp : 0 < x := by unfold start at lb; omega
  have Xp : 0 < X := by omega
  have tx : pad ≤ t*x := by
    have up : u ≤ pad := by simpa [pad] using Nat.mul_le_mul_right u sys.tp
    exact Nat.mul_le_mul_left t (by omega : u ≤ x)
  have small : ∀ a, x ≤ a → a < x+X → A a :=
    fun _ l v => (tail _ (by omega)).mp (.inr ⟨i,.inl ⟨l,v⟩⟩)
  by_cases early : y < (t+1)*x
  · rw [Nat.succ_mul] at early
    refine ⟨(y-pad)::List.replicate t u, by simp,
      by rw [List.sum_cons,List.sum_replicate_nat]; unfold pad at *; omega,?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | h
    · exact small _ le (by omega)
    · rw [(List.mem_replicate.mp h).2]
      exact mem
  rw [Nat.succ_mul] at early
  let z := y-(t*x+x)
  have lz : z < (b+D.sum)*X := by unfold z; omega
  obtain ⟨p,s,n,e⟩ := sys.cover (z/X) ((Nat.div_lt_iff_lt_mul Xp).mpr lz)
  let q := p ++ List.replicate (t-p.length) 0
  have nq : q.length = t := by unfold q; simp; omega
  have eq : q.sum = z/X := by unfold q; simp [List.sum_replicate_nat,e]
  refine ⟨(x+z%X)::q.map (fun c => x+c*X), by simp [nq], ?_, ?_⟩
  · rw [List.sum_cons,shift_sum,nq,eq]
    have h := Nat.mod_add_div z X
    rw [Nat.mul_comm X] at h
    unfold z at *
    omega
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | h
    · exact small _ (by omega) (by have := Nat.mod_lt z Xp; omega)
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h
    rcases List.mem_append.mp hc with hp | h0
    · exact (tail _ (by omega)).mp (.inr ⟨i,.inr ⟨c,s hp,rfl⟩⟩)
    · rw [(List.mem_replicate.mp h0).2,Nat.zero_mul,Nat.add_zero]
      exact small x (by omega) (by omega)

theorem restricted (sys : System D t b) (tail : Tail D t b N A) :
    Cofinite (Distinct A (b+D.length)) := by
  let T := b+D.length
  let pad := (List.range (T-1)).map (scale D t b N + ·)
  have pl : pad.length = T-1 := by simp [pad]
  have pn : pad.Nodup := add_nodup _ List.nodup_range
  have bp := sys.bp
  have tp : 1 < T := by unfold T; omega
  refine ⟨scale D t b (N+pad.sum+b*b+1) + pad.sum, ?_⟩
  intro y hy
  obtain ⟨i,later,le,lt⟩ := late sys (N+pad.sum+b*b+1) (y-pad.sum) (by omega)
  let x := scale D t b i
  let X := width b D.length t x
  change x ≤ y-pad.sum at le
  change y-pad.sum < (b+D.sum)*X at lt
  have lb : start b D.length t ≤ x := Nat.le_trans (Nat.le_add_right _ i) (scale_bound sys i)
  have big : X = T*x+t*x+2*x := large_width
  have tx : x ≤ T*x := by simpa using Nat.mul_le_mul_right x (Nat.le_of_lt tp)
  have psmall : ∀ a ∈ pad, A a ∧ a < x := by
    intro a ha
    refine ⟨?_, by have := mem_le ha; omega⟩
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
    have h := List.mem_range.mp hj
    apply anchor sys tail
    unfold T at h
    omega
  have early : pad.sum+b*b < x := by omega
  have wide : b*D.length+b*b+D.length*D.length+b*b < x := by unfold start at lb; omega
  have nx : D.length < X := by unfold start at lb; omega
  have small : ∀ a, x ≤ a → a < x+X → A a :=
    fun _ l v => (tail _ (by omega)).mp (.inr ⟨i,.inl ⟨l,v⟩⟩)
  by_cases edge : y-pad.sum < x+X
  · refine ⟨(y-pad.sum)::pad,List.nodup_cons.mpr ⟨?_,pn⟩,?_,
      by rw [List.sum_cons]; omega,?_⟩
    · intro h; have := psmall _ h; omega
    · rw [List.length_cons,pl]; change T-1+1 = T; omega
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | v
      · exact small _ le edge
      · exact (psmall _ v).1
  have lower := range_bound D.length
  obtain ⟨p,nd,np,ep,hp⟩ := join (b:=b) (n:=D.length) (X:=X) (by omega)
    (by omega) D (Nat.le_refl _) sys.fills (y-T*x) (by omega) (by omega)
  refine ⟨p.map (x+·), add_nodup _ nd, by rw [List.length_map,np],?_,?_⟩
  · rw [add_row,np,ep]; change T*x+(y-T*x)=y; omega
  · intro a ha
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
    rcases hp u hu with h | h | ⟨c,hc,e⟩
    · exact small _ (by omega) (by omega)
    · exact small _ (by omega) (by omega)
    · exact (tail _ (by omega)).mp (.inr ⟨i,.inr ⟨c,hc,by rw [e]⟩⟩)

/-- Debit each exceptional entry only once, and charge only its excess over
    the ordinary ceiling x+X. -/
theorem debit {l : Row} {x X : Nat} (nd : l.Nodup)
    (pos : ∀ c ∈ D, 0 < c)
    (h : ∀ a ∈ l, a ≤ x+X ∨ ∃ c ∈ D, a=x+c*X) :
    l.sum + D.length*X ≤ l.length*(x+X) + D.sum*X := by
  induction l generalizing D with
  | nil =>
    simp only [List.sum_nil,List.length_nil,Nat.zero_mul,Nat.zero_add]
    apply Nat.mul_le_mul_right
    clear h
    induction D with
    | nil => simp
    | cons c ds ih =>
      have := pos c (by simp)
      have := ih (by intro j hj; exact pos j (by simp [hj]))
      rw [List.length_cons,List.sum_cons]; omega
  | cons a l ih =>
    rw [List.nodup_cons] at nd
    rw [List.sum_cons,List.length_cons,Nat.succ_mul]
    rcases h a (by simp) with sm | ⟨c,hc,e⟩
    · have := ih nd.2 pos (by intro u hu; exact h u (by simp [hu]))
      omega
    · have hh : ∀ u ∈ l, u ≤ x+X ∨ ∃ d ∈ D.erase c, u=x+d*X := by
        intro u hu
        rcases h u (by simp [hu]) with small | ⟨d,hd,v⟩
        · exact .inl small
        have ne : d ≠ c := by
          intro eq; subst d
          exact nd.1 (by rw [e,← v]; exact hu)
        exact .inr ⟨d,(List.mem_erase_of_ne ne).mpr hd,v⟩
      have p : ∀ d ∈ D.erase c, 0 < d := fun d hd => pos d (List.mem_of_mem_erase hd)
      have rem := ih nd.2 p hh
      have n : D.length = (D.erase c).length+1 := by
        have := List.length_pos_of_mem hc
        rw [List.length_erase_of_mem hc]; omega
      rw [n,Nat.succ_mul,erase_sum hc,Nat.add_mul]
      omega

theorem ordinary_holes (sys : System D t b) (tail : Tail D t b N A) : Holes (Exact A) (t+1) := by
  intro M w
  let i := N+M+w+1
  let x := scale D t b i
  let X := width b D.length t x
  let m := b+D.sum-1
  have bp := sys.bp
  have lb : start b D.length t + i ≤ x := scale_bound sys i
  have big : X = (b+D.length)*x+t*x+2*x := large_width
  have xl : N+M+w < x := by unfold i at lb; omega
  have tx : x ≤ t*x := by simpa using Nat.mul_le_mul_right x sys.tp
  refine ⟨t*x+m*X+1,by omega,?_⟩
  rintro y low high j hj ⟨l,len,e,mem⟩
  have top : l.sum < (m+1)*X := by rw [Nat.succ_mul]; omega
  have next : (m+1)*X = scale D t b (i+1) := by
    rw [show m+1=b+D.sum by unfold m; omega]; rfl
  have lim := Nat.mul_le_mul_right x (by omega : l.length ≤ t)
  apply project (m:=m) (l:=l) (x:=x) (X:=X) sys.unit sys.hard _ (by omega) (by omega) top
  intro a ha
  by_cases lateA : N ≤ a
  · exact classify sys i ((tail _ lateA).mpr (mem a ha)) (by rw [← next]; exact Nat.lt_of_le_of_lt (mem_le ha) top)
  · exact .inl (by omega)

theorem restricted_holes (sys : System D t b) (tail : Tail D t b N A) :
    Holes (Distinct A) (b+D.length) := by
  intro M w
  let i := N+M+w+1
  let x := scale D t b i
  let X := width b D.length t x
  let T := b+D.length
  have lb : start b D.length t + i ≤ x := scale_bound sys i
  have big : X = T*x+t*x+2*x := large_width
  have xl : N+M+w < x := by unfold i at lb; omega
  have bp := sys.bp
  have xp : x ≤ X := by omega
  have next : scale D t b (i+1) = b*X+D.sum*X := Nat.add_mul _ _ _
  have tall := Nat.mul_le_mul_right X (Nat.le_of_lt bp)
  rw [Nat.one_mul] at tall
  refine ⟨b*X+D.sum*X-(w+1),by omega,?_⟩
  rintro y low high j hj ⟨l,nd,len,e,mem⟩
  have lim := debit (x:=x) (X:=X) nd (positive_coins sys.fills)
    (by
      intro a ha
      have := mem_le ha
      by_cases lateA : N ≤ a
      · exact classify sys i ((tail _ lateA).mpr (mem a ha)) (by omega)
      · exact .inl (by omega))
  have c := Nat.mul_le_mul_right (x+X) (show l.length+1 ≤ T by omega)
  rw [Nat.succ_mul,Nat.mul_add T,show T*X=b*X+D.length*X from Nat.add_mul _ _ _] at c
  omega

/-! Transfer, iteration, comparison, and concrete instances. -/

/-- The same set realizes both orders, with simultaneous gaps even when all
    the shorter lengths are pooled. -/
def Realizes (A : Nat → Prop) (h k : Nat) : Prop :=
  (∀ a, A a → 0 < a) ∧
  Cofinite (Exact A h) ∧ Holes (Exact A) h ∧
  Cofinite (Distinct A k) ∧ Holes (Distinct A) k

theorem robust (sys : System D t b) (tail : Tail D t b N A)
    (pos : ∀ a, A a → 0 < a) : Realizes A (t+1) (b+D.length) :=
  ⟨pos, ordinary sys tail, ordinary_holes sys tail, restricted sys tail, restricted_holes sys tail⟩

theorem transfer (sys : System D t b) :
    Realizes (basis D t b) (t+1) (b+D.length) :=
  robust sys (N:=0) (fun _ _ => Iff.rfl) (fun _ => positive sys)

def surplus : Nat → Nat
  | 0 => 26
  | m+1 => tri (surplus m)

def threshold : Nat → Nat
  | 0 => 35
  | m+1 => threshold m + surplus (m+1)

def coins : Nat → Row
  | 0 => seed
  | m+1 => stretch (surplus m+1) (coins m)

theorem valid (m : Nat) : System (coins m) (4+m) (surplus m) := by
  induction m with
  | zero => exact base
  | succ m ih => exact optimal ih

theorem count (m : Nat) : threshold m = surplus m + (coins m).length := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [threshold,ih,coins,stretch,List.length_append,List.length_map,digit_len,
      Nat.add_sub_cancel]
    omega

theorem large (m : Nat) : 2*13^(2^m) ≤ surplus m := by
  induction m with
  | zero => decide
  | succ m ih =>
    have sq := Nat.mul_le_mul ih ih
    rw [Nat.mul_mul_mul_comm, ← Nat.pow_two (13^(2^m))] at sq
    have u := twice (surplus m)
    rw [Nat.mul_succ] at u
    rw [surplus,Nat.pow_succ 2 m,Nat.pow_mul]
    omega

theorem improvement (m : Nat) : 2^(2^m+m)+1 < threshold m := by
  have lt : m < 2^m := Nat.lt_two_pow_self
  have first := Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : 2^m+m ≤ 2*(2^m))
  rw [Nat.pow_mul] at first
  have second := Nat.pow_lt_pow_left (by decide : 2^2 < 13)
    (Nat.ne_of_gt (Nat.two_pow_pos m))
  have := large m
  have pos := Nat.two_pow_pos (2^m+m)
  rw [count]
  omega

theorem family (m : Nat) :
    Realizes (basis (coins m) (4+m) (surplus m)) (5+m) (threshold m) ∧
    2*13^(2^m) ≤ threshold m ∧ 2^(2^m+m)+1 < threshold m := by
  refine ⟨?_,by rw [count]; have := large m; omega,improvement m⟩
  rw [count,show 5+m=4+m+1 by omega]
  exact transfer (valid m)

theorem all_larger (sys : System D t b) (tail : Tail D t b N A) (m : Nat) :
    Cofinite (Distinct A (b+D.length+m)) := by
  induction m generalizing A N with
  | zero => exact restricted sys tail
  | succ m ih =>
    let a := scale D t b N
    have ha : A a := by
      have := sys.bp
      simpa [a] using anchor sys tail (k:=0) (by omega)
    have next : Tail D t b (N+a+1) (fun x => A x ∧ x ≠ a) := by
      intro x hx
      rw [tail x (by omega)]
      exact ⟨fun h => ⟨h,by omega⟩,And.left⟩
    obtain ⟨M,cov⟩ := ih next
    refine ⟨M+a,?_⟩
    intro y hy
    obtain ⟨p,nd,len,sum,mem⟩ := cov (y-a) (by omega)
    refine ⟨a::p,List.nodup_cons.mpr ⟨fun h => (mem a h).2 rfl,nd⟩,
      by rw [List.length_cons,len]; omega,by rw [List.sum_cons,sum]; omega,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | u
    · exact ha
    · exact (mem x u).1

def BoundedGaps (P : Nat → Prop) : Prop :=
  ∃ M w, ∀ s, M ≤ s → ∃ y, s ≤ y ∧ y ≤ s+w ∧ P y

theorem spectrum (sys : System D t b) (tail : Tail D t b N A) (k : Nat) :
    (Cofinite (Distinct A k) ↔ b+D.length ≤ k) ∧
    (BoundedGaps (Distinct A k) ↔ b+D.length ≤ k) := by
  have up : b+D.length ≤ k → Cofinite (Distinct A k) := by
    intro h
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
    exact all_larger sys tail m
  have mid : Cofinite (Distinct A k) → BoundedGaps (Distinct A k) := by
    rintro ⟨M,f⟩
    exact ⟨M,0,fun y hy => ⟨y,by omega,by omega,f y hy⟩⟩
  have dn : BoundedGaps (Distinct A k) → b+D.length ≤ k := by
    rintro ⟨M,w,f⟩
    obtain ⟨s,hs,gap⟩ := restricted_holes sys tail M w
    obtain ⟨y,l,u,p⟩ := f s hs
    have : ¬ k < b+D.length := fun e => gap y l u k e p
    omega
  exact ⟨⟨fun h => dn (mid h),up⟩,⟨dn,fun h => mid (up h)⟩⟩

theorem stable_family (m : Nat) (tail : Tail (coins m) (4+m) (surplus m) N A)
    (pos : ∀ a, A a → 0 < a) :
    Realizes A (5+m) (threshold m) ∧
    ∀ k, (Cofinite (Distinct A k) ↔ threshold m ≤ k) ∧
      (BoundedGaps (Distinct A k) ↔ threshold m ≤ k) := by
  rw [count,show 5+m=4+m+1 by omega]
  exact ⟨robust (valid m) tail pos,spectrum (valid m) tail⟩

theorem orderFive : Realizes (basis seed 4 26) 5 35 := transfer base

theorem orderEight :
    Realizes (basis (coins 3) 7 1908167976) 8 1908230138 := (family 3).1

def AtMost (P : Nat → Nat → Prop) (k : Nat) : Prop :=
  Cofinite (fun y => ∃ j, j ≤ k ∧ P j y)

theorem shorter {P : Nat → Nat → Prop} {k : Nat}
    (h : Cofinite (P k)) : AtMost P k := by
  obtain ⟨N,u⟩ := h
  exact ⟨N,fun y hy => ⟨k,Nat.le_refl _,u y hy⟩⟩

theorem forced {P : Nat → Nat → Prop} {r k : Nat}
    (h : Holes P k) (f : AtMost P r) : k ≤ r := by
  obtain ⟨N,u⟩ := f
  obtain ⟨s,lo,bad⟩ := h N 0
  obtain ⟨j,e,p⟩ := u s lo
  have : ¬j < k := fun lt => bad s (by omega) (by omega) j lt p
  omega

/-- Any uniform upper bound on finite restricted order in terms of ordinary
    order (both allowing shorter rows) must dominate this sequence. -/
theorem restricted_bound (f : Nat → Nat)
    (bound : ∀ (A : Nat → Prop) (h : Nat), AtMost (Exact A) h →
      (∃ k, AtMost (Distinct A) k) → AtMost (Distinct A) (f h)) (m : Nat) :
    threshold m ≤ f (5+m) := by
  obtain ⟨_,o,_,r,h⟩ := (family m).1
  exact forced h (bound _ _ (shorter o) ⟨_,shorter r⟩)

/-- Start from a given surplus and threshold. Each step records any positive
    radix whose resulting surplus is nonnegative. -/
inductive Path (B K : Nat) : Nat → Nat → Nat → Prop where
  | start : Path B K 0 B K
  | step {m b k a r : Nat} : Path B K m b k → 0 < r →
      a + tri (r-1) = b*r → Path B K (m+1) a (k + a + (r-1) - b)

theorem tri_succ (b : Nat) : tri (b+1) = tri b + (b+1) := by
  rw [← total, digits,List.sum_cons,total,Nat.add_comm]

theorem tri_mono {a b : Nat} (le : a ≤ b) : tri a ≤ tri b := by
  have h : a*(a+1) ≤ b*(b+1) := Nat.mul_le_mul le (Nat.succ_le_succ le)
  have := twice a
  have := twice b
  omega

theorem path_bound {B K m a k : Nat} (p : Path B K m a k)
    (hb : B ≤ 26) (hk : K ≤ 35) :
    a ≤ surplus m ∧ k + (35-K) ≤ threshold m := by
  induction p with
  | start => exact ⟨hb,by rw [threshold]; omega⟩
  | @step m b k a r _ hr eq ih =>
    have h := tri_mono ih.1
    have a1 := maximal hr eq
    have a2 := maximal (a:=a+r) (b:=b+1) hr
      (by rw [Nat.succ_mul]; omega)
    rw [tri_succ] at a2
    rw [threshold,surplus]
    omega

theorem attained (m : Nat) : Path 26 35 m (surplus m) (threshold m) := by
  induction m with
  | zero => exact .start
  | succ m ih =>
    have h := twice (surplus m)
    have p := Path.step (r:=surplus m + 1) (a:=tri (surplus m)) ih (by omega)
      (by rw [Nat.add_sub_cancel]; omega)
    rw [threshold,surplus]
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel] at p
    exact p

#print axioms base
#print axioms lift
#print axioms robust
#print axioms transfer
#print axioms family
#print axioms stable_family
#print axioms orderFive
#print axioms orderEight
#print axioms restricted_bound
#print axioms path_bound
#print axioms attained
end Threshold
