import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/- The unit-slope sequence and original targets follow Mathoverflow/487169.lean
   (The Formal Conjectures Authors, Apache-2.0). -/
namespace Mathoverflow487169

def word {R : Type} [CommRing R] (c : R) : ℕ → R
  | 0 => 0
  | 1 => 1
  | n + 2 => c * (n + 1 : R) * word c (n + 1) + word c n

def Least {X : Type} (f : ℕ → X) (t : ℕ) :=
  IsLeast {p : ℕ | 0 < p ∧ Function.Periodic f p} t

section
variable {R : Type} [CommRing R] (c : R)

private lemma mirror (s : R) (h j k : ℕ) (hz : 2*s*c*h = 0)
    (hc : s*c*h*word c h = 0) (hj : j + k = h) :
    s * word c (h + j) = s * word c k ∧
    s * word c (h + j + 1) = s * word c (k + 1) - c * k * (s * word c k) := by
  induction j generalizing k with
  | zero =>
    have : k = h := by omega
    subst k
    simp only [Nat.add_zero]
    exact ⟨trivial, by linear_combination hc⟩
  | succ j ih =>
    obtain ⟨e,f⟩ := ih (k+1) (by omega)
    rw [show k + 1 + 1 = k + 2 by omega, word, Nat.cast_add, Nat.cast_one] at f
    have g : s * word c (h+j+1) = s * word c k := by linear_combination f
    refine ⟨g, ?_⟩
    rw [show h + j.succ + 1 = h+j+2 by omega, word, Nat.cast_add]
    have r : (j : R) + 1 + k = h := by
      simpa using congrArg (fun i : ℕ => (i : R)) hj
    linear_combination (c * (h + j + 1 : R)) * g + e +
      (word c k) * hz + (s*c*word c k) * r

private lemma propagate (t : ℕ) (h : c*t = 0) (h0 : word c t = 0)
    (h1 : word c (t+1) = 1) : Function.Periodic (word c) t := by
  have pair (i : ℕ) :
      word c (i+t) = word c i ∧ word c (i+t+1) = word c (i+1) := by
    induction i with
    | zero => simp [word, h0, h1]
    | succ i ih =>
      rw [show i.succ+t = i+t+1 by omega]
      refine ⟨ih.2, ?_⟩
      rw [show i+t+1+1 = i+t+2 by omega, show i.succ+1 = i+2 by omega,
        word, word.eq_3 c i, ih.2, ih.1, Nat.cast_add]
      linear_combination word c (i+1) * h
  exact fun i => (pair i).1

private lemma reflectPeriod (h : ℕ) (hz : 2*c*h = 0) (hc : c*h*word c h = 0) :
    Function.Periodic (word c) (2*h) := by
  obtain ⟨e,f⟩ := mirror c 1 h h 0 (by simpa) (by simpa) (by omega)
  rw [two_mul]
  apply propagate
  · rw [Nat.cast_add]; linear_combination hz
  · simpa [word] using e
  · simpa [word] using f

private lemma necessary (p : ℕ) (hp : Function.Periodic (word c) p) : c*p = 0 := by
  have e (i : ℕ) : word c (p+i) = word c i := by rw [add_comm]; exact hp i
  have z := e 2
  rw [word, e 1, show word c p = 0 by simpa [word] using e 0] at z
  simp [word] at z
  linear_combination z

-- The two adjacent even terms, followed by one more forward step.
private lemma adjacent (L : ℕ) (hL : 0 < L) (h : c*L = 0) (p : ℕ) (hp : 0 < p)
    (per : Function.Periodic (fun n => word c (2*n)) p) :
    word c (2*p) = 0 ∧ 2*c*(2*p : R) = 0 ∧ c^3*(2*p : R) = 0 ∧
    c * word c (2*p+1) = c - c*(2*p : R) := by
  have eq (i : ℕ) : word c (2*(i+p)) = word c (2*i) := per i
  have mid : word c (2*p) = 0 := by simpa [word] using eq 0
  have hi : word c (2*p+2) = c := by
    rw [show 2*p+2 = 2*(1+p) by omega, eq]; norm_num [word]
  have next : word c (2*p+4) = c*3*(c*2*c+1)+c := by
    rw [show 2*p+4 = 2*(2+p) by omega, eq]; norm_num [word]
  have neighbor : word c (2*p+1) = word c (2*p-1) := by
    have s := word.eq_3 c (2*p-1)
    simp only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.reduceAdd] at s
    rw [show 2*p-1+2 = 2*p+1 by omega, show 2*p-1+1 = 2*p by omega, mid] at s
    simpa using s
  have hi' := hi
  rw [word, mid, add_zero, Nat.cast_mul, Nat.cast_ofNat] at hi'
  have step := word.eq_3 c (2*p-2)
  simp only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.reduceAdd] at step
  rw [show 2*p-2+2 = 2*p by omega, show 2*p-2+1 = 2*p-1 by omega,
    mid, ← neighbor] at step
  have coef : ((2*p-2 : ℕ) : R) + 1 = 2*p-1 := by
    have z := congrArg (fun i : ℕ => (i : R)) (show 2*p-2+2 = 2*p by omega)
    push_cast at z
    linear_combination z
  rw [coef] at step
  have lo : word c (2*p-2) = c := by
    have hh : c * (↑(2*L : ℕ) : R) = 0 := by push_cast; linear_combination 2*h
    have per' := reflectPeriod c (2*L) (by linear_combination 2*hh)
      (by rw [hh, zero_mul])
    have e := (mirror c 1 (2*L) (2*L-2) 2 (by linear_combination 2*hh)
      (by linear_combination word c (2*L) * hh) (by omega)).1
    rw [← per' (2*p-2), show 2*p-2+2*(2*L) = 2*(2*L-1+p) by omega, eq,
      show 2*(2*L-1) = 2*L+(2*L-2) by omega]
    simpa [word] using e
  rw [lo] at step
  have dx : 2*c*(2*p : R) = 0 := by
    linear_combination (1-2*(p:R))*hi' - (2*(p:R)+1)*step
  have y : c * word c (2*p+1) = c - c*(2*p : R) := by
    linear_combination (1-2*(p:R))*hi' + ((p:R)*word c (2*p+1))*dx
  rw [word, word.eq_3 c (2*p+1), hi] at next
  push_cast at next
  refine ⟨mid,dx,?_,y⟩
  linear_combination next - (2*(p:R)+3)*y - (c^2*((p:R)+2)-p-1)*dx
end

private def b (c : ℤ) : ℕ → ℤ
  | 0 => 0
  | i+1 => b c i + (2*i+1 : ℤ) * word c (2*i+1)

private lemma evenWord (c : ℤ) (i : ℕ) :
    word c (2*i) = c * b c i := by
  induction i with
  | zero => simp [word,b]
  | succ i ih =>
    rw [Nat.mul_succ, word, ih, b]
    push_cast
    ring

private lemma castWord (c : ℤ) (N i : ℕ) :
    ((word c i : ℤ) : ZMod N) = word (c : ZMod N) i := by
  induction i using Nat.twoStepInduction with
  | zero => simp [word]
  | one => simp [word]
  | more i ih ih' => simp only [word, Int.cast_add, Int.cast_mul, Int.cast_one,
      Int.cast_natCast, ih, ih']

private def b4 (c i : ZMod 4) : ZMod 4 :=
  if i = 0 then 0 else if i = 2 then 2*c else 1

private def y4 (c i : ZMod 4) : ZMod 4 :=
  if i = 1 ∨ i = 2 then 1+2*c else 1

private lemma table4 (c : ℤ) (i : ℕ) :
    (b c i : ZMod 4) = b4 c i ∧ ((word c (2*i+1) : ℤ) : ZMod 4) = y4 c i := by
  induction i with
  | zero => simp [word, b, b4, y4, show (0 : ZMod 4) ≠ 2 by decide, show (0 : ZMod 4) ≠ 1 by decide]
  | succ i ih =>
    have rule : ∀ x j : ZMod 4,
        b4 x j + (2*j+1)*y4 x j = b4 x (j+1) ∧
        x*(2*j+1+1)*(x*b4 x (j+1)) + y4 x j = y4 x (j+1) := by decide
    have eb : (b c (i+1) : ZMod 4) = b4 c (i+1) := by
      rw [b]; push_cast; rw [ih.1, ih.2]; exact (rule _ _).1
    refine ⟨by simpa using eb, ?_⟩
    rw [show 2*i.succ+1 = 2*i+1+2 by omega, word,
      show 2*i+1+1 = 2*(i+1) by omega, evenWord]
    push_cast
    rw [ih.2, eb]
    exact (rule _ _).2

private lemma binary (c : ℤ) (i : ℕ) :
    (2 ∣ b c i ↔ 2 ∣ i) ∧ (4 ∣ b c i → ¬ 2 ∣ c → 4 ∣ i) := by
  have rule : ∀ x j : ZMod 4,
      (2*b4 x j = 0 ↔ 2*j = 0) ∧ (b4 x j = 0 → 2*x ≠ 0 → j = 0) := by decide
  have eq (z : ℤ) : 2 ∣ z ↔ 2*(z : ZMod 4) = 0 := by
    rw [← show ((2*z : ℤ) : ZMod 4) = 2*(z : ZMod 4) by push_cast; rfl,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    norm_num
    omega
  rw [eq, ← Int.natCast_dvd_natCast (m:=2) (n:=i), Nat.cast_ofNat, eq, eq c,
    ← ZMod.natCast_eq_zero_iff, ← show ((4 : ℕ) : ℤ) = 4 by decide,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_natCast, (table4 c i).1]
  exact rule _ _

private lemma order (c : ℤ) (N : ℕ) (h : 0 < N) :
    addOrderOf (c : ZMod N) = N / N.gcd c.natAbs := by
  rcases Int.natAbs_eq c with e | e
  · rw [show (c : ZMod N) = (c.natAbs : ZMod N) by simpa only [Int.cast_neg, Int.cast_natCast] using congrArg (fun i : ℤ => (i : ZMod N)) e,
      ZMod.addOrderOf_coe _ h.ne']
  · rw [show (c : ZMod N) = -(c.natAbs : ZMod N) by simpa only [Int.cast_neg, Int.cast_natCast] using congrArg (fun i : ℤ => (i : ZMod N)) e,
      addOrderOf_neg, ZMod.addOrderOf_coe _ h.ne']

private lemma kill {R : Type} [CommRing R] (x : R) (i : ℕ) :
    addOrderOf x ∣ i ↔ x*i = 0 := by
  rw [addOrderOf_dvd_iff_nsmul_eq_zero, nsmul_eq_mul, mul_comm]

private lemma evenNecessary (c : ℤ) (N L : ℕ) (hL : 0 < L)
    (ho : addOrderOf (c : ZMod N) = L) (p : ℕ) (hp : 0 < p)
    (per : Function.Periodic (fun n => word (c : ZMod N) (2*n)) p) :
    L ∣ 2*p ∧ (2 ∣ L → 2 ∣ p) ∧ (4 ∣ L → ¬ 2 ∣ c → 4 ∣ p) := by
  let x := (c : ZMod N)
  have h : x*L = 0 := (kill x L).mp (dvd_of_eq ho)
  obtain ⟨m,d,g,y⟩ := adjacent x L hL h p hp per
  have db : (L : ℤ) ∣ b c p := by
    rw [← ho, addOrderOf_dvd_iff_zsmul_eq_zero, zsmul_eq_mul, mul_comm,
      ← Int.cast_mul, ← evenWord, castWord]
    exact m
  have e (he : 2 ∣ L) : 2 ∣ p :=
    (binary c p).1.mp (dvd_trans (by exact_mod_cast he : (2 : ℤ) ∣ L) db)
  refine ⟨?_, e, fun hf => (binary c p).2 (dvd_trans (by exact_mod_cast hf : (4 : ℤ) ∣ L) db)⟩
  have four : L ∣ 2*(2*p) := by
    rw [← ho, kill]; push_cast; change x * _ = _
    linear_combination d
  by_cases he : 2 ∣ L
  · rw [← ho, kill]; push_cast
    change x * (2*p : ZMod N) = 0
    rcases Int.even_or_odd c with ⟨k,hk⟩ | ⟨k,hk⟩
    · have ex : x = 2*k := by dsimp [x]; rw [hk]; push_cast; ring
      obtain ⟨i,hi⟩ := e he
      have ax : word x p = x * (b c i : ZMod N) := by
        rw [hi]; dsimp [x]; rw [← castWord, evenWord, Int.cast_mul]
      have hz : 2*x*x*p = 0 := by
        linear_combination (k : ZMod N)*d + (2*x*p)*ex
      have hc : x*x*p*word x p = 0 := by
        rw [ax]
        linear_combination (k : ZMod N)*(b c i : ZMod N)*hz +
          (x*x*p*(b c i : ZMod N))*ex
      have r := (mirror x x p p 0 hz hc (by omega)).2
      rw [← two_mul] at r
      simp only [word, Nat.cast_zero, mul_zero, sub_zero, mul_one] at r
      linear_combination y - r
    · have ex : x = 2*k+1 := by dsimp [x]; rw [hk]; push_cast; ring
      linear_combination g - ((k : ZMod N)*(x+1))*d - (x+1)*x*(2*p : ZMod N)*ex
  · exact (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega)) : Nat.Coprime L 2).dvd_of_dvd_mul_left four

private lemma short (c : ℤ) (N L : ℕ) (ho : addOrderOf (c : ZMod N) = L)
    (hs : (if 2 ∣ c then 4 else 8 : ℕ) ∣ L) :
    Function.Periodic (word (c : ZMod N)) L := by
  have hf : 4 ∣ L := by split at hs <;> omega
  obtain ⟨i,rfl⟩ := hf
  let x := (c : ZMod N)
  have hz : x * (↑(4*i : ℕ) : ZMod N) = 0 := (kill x _).mp (dvd_of_eq ho)
  push_cast at hz
  have h : 2 ∣ c * b c i := by
    by_cases he : 2 ∣ c
    · exact dvd_mul_of_dvd_left he _
    · simp only [if_neg he] at hs
      exact dvd_mul_of_dvd_right ((binary c i).1.mpr (by omega)) _
  obtain ⟨z,hz'⟩ := h
  rw [show 4*i = 2*(2*i) by omega]
  apply reflectPeriod
  · push_cast; change 2*x*_ = _; linear_combination hz
  · rw [← castWord, evenWord, hz']
    push_cast
    change x * _ * _ = _
    linear_combination (z : ZMod N)*hz

private lemma lower {L p : ℕ} (_hl : 0 < L) (hp : 0 < p) (hd : L ∣ p) :
    p = L ∨ 2*L ≤ p := by
  obtain ⟨k,rfl⟩ := hd
  match k with
  | 0 => simp at hp
  | 1 => simp
  | k+2 => right; rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)

def threshold (c : ℤ) : ℕ := if 2 ∣ c then 4 else 8

/-- The complete classification for every integral slope, including zero. -/
theorem integer_slope (c : ℤ) (N : ℕ) (hN : 0 < N) :
    let L := N / N.gcd c.natAbs
    let w := word (c : ZMod N)
    Least w (if (if 2 ∣ L then threshold c ∣ L else w L = 0 ∧ w (L+1) = 1)
      then L else 2*L) ∧
    Least (fun i => w (2*i)) (if threshold c ∣ L then L/2 else L) := by
  intro L w
  let x := (c : ZMod N)
  have ho : addOrderOf x = L := order c N hN
  have hL : 0 < L := by
    have : NeZero N := ⟨hN.ne'⟩
    rw [← ho]; exact addOrderOf_pos _
  have hx := (kill x L).mp (dvd_of_eq ho)
  have twice : Function.Periodic w (2*L) :=
    reflectPeriod x L (by linear_combination 2*hx) (by rw [hx, zero_mul])
  have half (t : ℕ) (h : Function.Periodic w (2*t)) :
      Function.Periodic (fun i => w (2*i)) t := by
    intro i; dsimp; rw [mul_add]; exact h _
  have cond (p : ℕ) (hp : 0 < p) (per : Function.Periodic (fun i => w (2*i)) p) :
      L ≤ 2*p ∧ (2*p = L → threshold c ∣ L) ∧ (2*p ≠ L → L ≤ p) := by
    obtain ⟨d,e,f⟩ := evenNecessary c N L hL ho p hp per
    refine ⟨Nat.le_of_dvd (by omega) d, ?_, ?_⟩
    · intro r
      have k := e (by omega)
      unfold threshold
      split
      · omega
      · rename_i h; have := f (by omega) h; omega
    · intro r; have := (lower hL (by omega) d).resolve_left r; omega
  constructor
  · have dv (p : ℕ) (hp : Function.Periodic w p) : L ∣ p := by
      rw [← ho, kill]; exact necessary x p hp
    by_cases ht : (if 2 ∣ L then threshold c ∣ L else w L = 0 ∧ w (L+1) = 1)
    · rw [if_pos ht]
      have h := ht
      refine ⟨⟨hL, ?_⟩, fun p hp => Nat.le_of_dvd hp.1 (dv p hp.2)⟩
      split at h
      · exact short c N L ho h
      · exact propagate x L hx h.1 h.2
    · rw [if_neg ht]
      have h := ht
      refine ⟨⟨by omega, twice⟩, ?_⟩
      rintro p ⟨hp,per⟩
      rcases lower hL hp (dv p per) with r | r
      · rw [r] at per; exfalso; apply h
        split
        · rename_i h2
          have e : 2*(L/2) = L := Nat.mul_div_cancel' h2
          exact (cond _ (by omega) (half _ (by rw [e]; exact per))).2.1 e
        · have e (i : ℕ) : w (L+i) = w i := by rw [add_comm]; exact per i
          exact ⟨by simpa [w,word] using e 0, by simpa [w,word] using e 1⟩
      · exact r
  · split
    · rename_i h
      have h2 : 2 ∣ L := by unfold threshold at h; split at h <;> omega
      refine ⟨⟨by omega, half _ ?_⟩, ?_⟩
      · rw [Nat.mul_div_cancel' h2]; exact short c N L ho h
      · rintro p ⟨hp,per⟩; have := (cond p hp per).1; omega
    · rename_i h
      refine ⟨⟨hL,half L twice⟩, ?_⟩
      rintro p ⟨hp,per⟩
      obtain ⟨_,e,f⟩ := cond p hp per
      exact f (mt e h)

def a : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n+2 => (n+1)*a (n+1) + a n

private lemma unitWord (N i : ℕ) : (a i : ZMod N) = word 1 i := by
  induction i using Nat.twoStepInduction with
  | zero => simp [a,word]
  | one => simp [a,word]
  | more i ih ih' => simp [a,word,ih,ih']

private lemma transport (N t : ℕ) (f : ℕ → ℕ) :
    Least (fun i => word (1 : ZMod N) (f i)) t →
    Least (fun i => a (f i) % N) t := by
  simp only [Least, Function.Periodic, ← unitWord, ZMod.natCast_eq_natCast_iff']
  exact fun h => h

theorem mathoverflow_487169 : ∀ N : ℕ, 0 < N →
    IsLeast {p : ℕ | 0 < p ∧ Function.Periodic (fun n => a n % N) p} N ∨
    IsLeast {p : ℕ | 0 < p ∧ Function.Periodic (fun n => a n % N) p} (2*N) := by
  intro N h
  have r := (integer_slope 1 N h).1
  simp only [Int.natAbs_one, Nat.gcd_one_right, Nat.div_one, Int.cast_one] at r
  split_ifs at r
  all_goals first | exact Or.inl (transport N N id r) | exact Or.inr (transport N (2*N) id r)

theorem even_period (N : ℕ) (h : 0 < N) :
    IsLeast {p : ℕ | 0 < p ∧ Function.Periodic (fun n => a (2*n) % N) p}
      (if 8 ∣ N then N/2 else N) := by
  apply transport N _ (fun i => 2*i)
  simpa [threshold] using (integer_slope 1 N h).2

theorem mathoverflow_487169.variants.even_indices : ∀ N : ℕ, 0 < N → Odd N →
    IsLeast {p : ℕ | 0 < p ∧ Function.Periodic (fun n => a (2*n) % N) p} N := by
  rintro N h ⟨k,hk⟩
  simpa [show ¬8 ∣ N by omega] using even_period N h

theorem full_period_of_eight_dvd (N : ℕ) (hN : 0 < N) (h8 : 8 ∣ N) :
    Function.Periodic (fun n => a n % N) N := by
  have h := (integer_slope 1 N hN).1
  have h2 : 2 ∣ N := by omega
  have r : Least (word (1 : ZMod N)) N := by simpa [threshold, h8, h2] using h
  exact (transport N N id r).1.2

theorem even_indices_dvd_half_of_eight_dvd (N : ℕ) (hN : 0 < N) (h8 : 8 ∣ N) :
    Function.Periodic (fun n => a (2 * n) % N) (N / 2) := by
  simpa [h8] using (even_period N hN).1.2

end Mathoverflow487169
