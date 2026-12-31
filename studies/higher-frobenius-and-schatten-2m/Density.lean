import Frobenius

/-! An exact count by removing one residue at a time. Coefficients are enumerated
independently of the recurrence. The triangular change of variables is synthetic division. -/
namespace Higher

abbrev Fn := Int → Int

def periodic (p : Nat) (F : Fn) := ∀ x y, Mod p x y → F x = F y

def respects (p : Nat) (F : Fn → Int) :=
  ∀ f g, (∀ x, Mod p (f x) (g x)) → F f = F g

theorem shift_sum {p : Nat} (hp : 0 < p) (F : Fn) (h : periodic p F) (u : Int) :
    sumI p (fun i => F (i+u)) = sumI p (fun i => F i) := by
  have roll : ∀ n (g : Nat → Int), sumI n (fun i => g (i+1)) + g 0 = sumI n g + g n := by
    intro n g
    induction n with
    | zero => rfl
    | succ n ih => simp only [sumI]; omega
  obtain ⟨r,hrp,hr⟩ := residue hp u
  rw [sumI_congr (g := fun i => F (i+(r:Int)))
    (fun i _ => h _ _ ((Mod.refl ..).add hr))]
  clear hr hrp
  induction r with
  | zero => simp
  | succ r ih =>
    have e := roll p (fun i => F ((i:Int)+r))
    have hp' : F ((p:Int)+r) = F (0+r) := h _ _ ⟨1,by omega⟩
    simp only [Int.natCast_succ,Int.natCast_zero,hp'] at e
    rw [← ih]
    have eq : ∀ i : Nat, (i:Int)+(↑(r+1:Nat):Int) = i+1+(r:Int) :=
      fun i => by omega
    simp only [eq]
    omega

theorem sum_constI (n : Nat) (u : Int) : sumI n (fun _ => u) = n*u := by
  induction n with
  | zero => simp [sumI]
  | succ n ih => simp only [sumI,ih,Int.natCast_succ,Int.add_mul,Int.one_mul]

theorem one_residue {p : Nat} (hp : 0 < p) (u c : Int) :
    sumI p (fun i => if (p:Int) ∣ i+u then c else 0) = c := by
  let F : Fn := fun t => if (p:Int) ∣ t then c else 0
  have he : periodic p F := by
    intro x y h
    unfold F
    simp only [h.dvd]
  rw [shift_sum hp F he u]
  suffices ∀ n, 0 < n → n ≤ p → sumI n (fun i => F i) = c from this p hp (Nat.le_refl _)
  intro n hn hnp
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp [sumI,F]
    | succ n =>
      have hnd : ¬ (p:Int) ∣ ((n+1:Nat):Int) :=
        fun h => by have := Nat.le_of_dvd (Nat.succ_pos n) (Int.ofNat_dvd.mp h); omega
      rw [sumI,ih (by omega) (by omega)]
      unfold F
      simp only [hnd, ↓reduceIte, Int.add_zero]

/-- Sum over all p^n coefficient strings, lowest degree first. -/
def strings (p : Nat) : Nat → (Poly → Int) → Int
  | 0, F => F []
  | n+1, F => strings p n (fun q => sumI p (fun i => F (i::q)))

theorem strings_const (p n : Nat) (c : Int) :
    strings p n (fun _ => c) = (p:Int)^n*c := by
  induction n generalizing c with
  | zero => simp [strings]
  | succ n ih => simp only [strings,sum_constI,ih,Int.pow_succ,Int.mul_assoc]

theorem strings_add (p n : Nat) (f g : Poly → Int) :
    strings p n (fun q => f q + g q) = strings p n f + strings p n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [strings,sumI_add,ih]

def safe (p : Nat) : Nat → Fn → Int
  | 0, _ => 1
  | s+1, f => if (p:Int) ∣ f s then 0 else safe p s f

theorem safe_congr {p s : Nat} {f g : Fn}
    (H : ∀ i : Nat, i < s → ((p:Int) ∣ f i ↔ (p:Int) ∣ g i)) :
    safe p s f = safe p s g := by
  induction s with
  | zero => rfl
  | succ s ih =>
    simp only [safe,H s (by omega),ih (fun i hi => H i (by omega))]

theorem safe_respects (p s : Nat) : respects p (safe p s) :=
  fun _ _ h => safe_congr (fun i _ => (h i).dvd)

theorem safe_iff (p s : Nat) (f : Fn) :
    safe p s f = 1 ↔ ∀ i : Nat, i < s → ¬ (p:Int) ∣ f i := by
  induction s with
  | zero => simp [safe]
  | succ s ih =>
    rw [safe]
    split
    · rename_i h
      exact iff_of_false (by decide) (fun H => H s (by omega) h)
    · rename_i h
      rw [ih]
      constructor
      · intro H i hi
        by_cases e : i = s
        · subst i; exact h
        · exact H i (by omega)
      · exact fun H i hi => H i (by omega)

def quotient (r : Int) (q : Poly) : Fn := eval (divDiffPoly (0::q) r)

theorem quotient_step (r a : Int) (q : Poly) (x : Int) :
    quotient r (a::q) x = a + r*eval q r + x*quotient r q x := by
  have H := eval_divDiffPoly (0::q) r x
  simp only [eval,Int.zero_add] at H
  change x * eval q x - r * eval q r = (x-r)*quotient r q x at H
  have K : quotient r (a::q) x = a+x*eval q x+r*quotient r q x := by
    unfold quotient
    simp only [divDiffPoly,eval_add,eval_scale,eval]
  rw [K]
  grind

theorem quotient_uniform {p : Nat} (hp : 0 < p) (r : Int) (n : Nat) (F : Fn → Int)
    (hf : respects p F) :
    strings p n (fun q => F (quotient r q)) = strings p n (fun q => F (eval q)) := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    let G : Fn → Int := fun f => sumI p (fun i => F (fun x => i+x*f x))
    have hg : respects p G := by
      intro f g h
      exact sumI_congr (fun i _ => hf _ _ (fun x =>
        (Mod.refl p (i:Int)).add ((Mod.refl p x).mul (h x))))
    rw [strings,strings]
    change _ = strings p n (fun q => G (eval q))
    rw [← ih G hg]
    apply congrArg (strings p n)
    funext q
    have hs : periodic p (fun u => F (fun x => u+x*quotient r q x)) :=
      fun _ _ h => hf _ _ (fun _ => h.add (Mod.refl ..))
    simp only [show ∀ a, quotient r (a::q) = fun x => a+r*eval q r + x*quotient r q x
      from fun a => funext (quotient_step r a q)]
    exact shift_sum hp _ hs (r*eval q r)


theorem root_removed {p s : Nat} (hp : IsPrime p) (hs : s < p) (q : Poly) (a : Int)
    (ha : (p:Int) ∣ a+(s:Int)*eval q s) :
    safe p s (eval (a::q)) = safe p s (quotient s q) := by
  apply safe_congr
  intro i hi
  have hdiff : Mod p (eval (a::q) i) (((i:Int)-s)*quotient s q i) := by
    have h : eval (a::q) i - eval (a::q) s = ((i:Int)-s)*quotient s q i :=
      eval_divDiffPoly _ _ _
    rw [← h]
    unfold Mod
    rw [show ∀ u v : Int, u-(u-v) = v by intros; omega]
    exact ha
  rw [hdiff.dvd]
  have hnd : ¬ (p:Int) ∣ (i:Int)-s := by
    rintro ⟨z,hz⟩
    by_cases h : 0 ≤ z
    · have := Int.mul_nonneg (Int.natCast_nonneg p) h; omega
    · have := Int.mul_le_mul_of_nonneg_left (show z ≤ -1 by omega) (Int.natCast_nonneg p)
      omega
  exact ⟨fun h => (prime_dvd_mul_int hp h).resolve_left hnd, Int.dvd_mul_of_dvd_right⟩

def avoid (p n s : Nat) := strings p n (fun q => safe p s (eval q))

theorem delete_residue {p s : Nat} (hp : IsPrime p) (hs : s < p) (n : Nat) :
    avoid p (n+1) s = avoid p (n+1) (s+1) + avoid p n s := by
  unfold avoid
  rw [strings,strings,← quotient_uniform (prime_pos hp) s n _ (safe_respects p s),
    ← strings_add]
  apply congrArg (strings p n)
  funext q
  rw [← one_residue (prime_pos hp) ((s:Int)*eval q s) (safe p s (quotient s q)),
    ← sumI_add]
  apply sumI_congr
  intro i _
  by_cases h : (p:Int) ∣ (i:Int)+s*eval q s
  · have H : (p:Int) ∣ eval ((i:Int)::q) s := h
    rw [safe]
    simp only [h,H,↓reduceIte,Int.zero_add,root_removed hp hs q i h]
  · have H : ¬ (p:Int) ∣ eval ((i:Int)::q) s := h
    rw [safe]
    simp only [h,H,↓reduceIte,Int.add_zero]

def number (p : Nat) : Nat → Nat → Int
  | n, 0 => (p:Int)^n
  | 0, _+1 => 0
  | n+1, s+1 => number p (n+1) s - number p n s

theorem avoid_exact {p s : Nat} (hp : IsPrime p) (hs : s ≤ p) (n : Nat) :
    avoid p n s = number p n s := by
  induction s generalizing n with
  | zero => simp [avoid,safe,strings_const,number]
  | succ s ih =>
    cases n with
    | zero => simp [avoid,safe,strings,eval,number]
    | succ n =>
      have e := delete_residue hp hs n
      rw [ih (by omega) (n+1), ih (by omega) n] at e
      rw [number]; omega

theorem saturated (p n s : Nat) (h : s ≤ n) :
    number p n s = ((p:Int)-1)^s * (p:Int)^(n-s) := by
  induction s generalizing n with
  | zero => simp [number]
  | succ s ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [number,ih _ (by omega),ih _ (by omega),show n+1-s = n-s+1 by omega,
        show n+1-(s+1) = n-s by omega,Int.pow_succ,Int.pow_succ]
      grind

theorem translate_constant {p : Nat} (hp : 0 < p) (n : Nat) (F : Fn → Int)
    (hf : respects p F) (c : Int) :
    strings p (n+1) (fun q => F (fun x => eval q x + c)) =
    strings p (n+1) (fun q => F (eval q)) := by
  rw [strings,strings]
  apply congrArg (strings p n)
  funext q
  have hs : periodic p (fun u => F (fun x => u+x*eval q x)) :=
    fun _ _ h => hf _ _ (fun _ => h.add (Mod.refl ..))
  simp only [eval,show ∀ a b : Int, a+b+c = a+c+b by intros; omega]
  exact shift_sum hp _ hs c

/-- Free coefficients of the Frobenius tower H, in the order H₀,...,Hₖ.
The constant derivative c translates the linear coefficient of the reduced polynomial. -/
def fixedSlope (p k : Nat) (c : Int) :=
  strings p (k+1) (fun q => safe p p (fun x => eval q x + c*x))

theorem slope_count {p k : Nat} (hp : IsPrime p) (hk : 1 ≤ k) (c : Int) :
    fixedSlope p k c = number p (k+1) p := by
  cases k with
  | zero => omega
  | succ k =>
    rw [← avoid_exact hp (Nat.le_refl _)]
    unfold fixedSlope avoid
    rw [strings]
    let F : Fn → Int := fun f => sumI p (fun i => safe p p (fun x => i+x*f x))
    have hF : respects p F := by
      intro f g h
      exact sumI_congr (fun i _ => safe_respects p p _ _ (fun x =>
        (Mod.refl p (i:Int)).add ((Mod.refl p x).mul (h x))))
    change _ = strings p (k+1) (fun q => F (eval q))
    rw [← translate_constant (prime_pos hp) k F hF c]
    apply congrArg (strings p (k+1))
    funext q
    apply sumI_congr
    intro i _
    apply congrArg (safe p p)
    funext x
    simp only [eval]
    grind

def classes (p k : Nat) := sumI (p-1) (fun i => fixedSlope p k ((i:Int)+1))

theorem density {p k : Nat} (hp : IsPrime p) (hk : 1 ≤ k) :
    classes p k = ((p:Int)-1) * number p (k+1) p := by
  unfold classes
  simp only [slope_count hp hk,sum_constI]
  rw [show ((p-1:Nat):Int) = (p:Int)-1 by have := hp.1; omega]

theorem large_density {p k : Nat} (hp : IsPrime p) (hk : 1 ≤ k) (h : p ≤ k+1) :
    classes p k = ((p:Int)-1)^(p+1) * (p:Int)^(k+1-p) := by
  rw [density hp hk,saturated p (k+1) p h,Int.pow_succ]
  grind


theorem sum_head (n : Nat) (f : Coeff) :
    sumI (n+1) f = f 0 + sumI n (fun i => f (i+1)) := by
  induction n with
  | zero => simp [sumI]
  | succ n ih => rw [sumI,ih,sumI,Int.add_assoc]

def signedSum (s : Nat) (f : Coeff) :=
  sumI (s+1) (fun i => (binom s i:Int)*signPow i*f i)

theorem pascal (s : Nat) (f : Coeff) :
    signedSum (s+1) f = signedSum s f - signedSum s (fun i => f (i+1)) := by
  let g : Coeff := fun i => (binom s i:Int)*signPow i*f i
  have hz : g (s+1) = 0 := by
    simp [g,binom_eq_zero_of_lt (Nat.lt_succ_self s)]
  have he : sumI (s+1) g = g 0 + sumI (s+1) (fun i => g (i+1)) := by
    have h := sum_head (s+1) g
    rw [sumI,hz,Int.add_zero] at h
    exact h
  have hstep : ∀ i, (binom (s+1) (i+1):Int)*signPow (i+1)*f (i+1) =
      g (i+1) + (-1)*((binom s i:Int)*signPow i*f (i+1)) := by
    intro i
    simp only [g,binom,signPow_succ,Int.natCast_add]
    grind
  unfold signedSum
  rw [sum_head (s+1)]
  simp only [hstep,sumI_add,sumI_mul_left]
  rw [show binom (s+1) 0 = binom s 0 by simp [binom]]
  change g 0 + _ = sumI (s+1) g - _
  rw [he]
  omega

theorem inclusion_exclusion (p n s : Nat) :
    number p n s = signedSum s (fun j => (p:Int)^(n-j)) := by
  induction s generalizing n with
  | zero => simp [number,signedSum,sumI,signPow,binom]
  | succ s ih =>
    rw [pascal]
    cases n with
    | zero => simp [number]
    | succ n =>
      rw [number,ih,ih]
      simp only [Nat.succ_sub_succ_eq_sub]

theorem density_formula {p k : Nat} (hp : IsPrime p) (hk : 1 ≤ k) :
    classes p k = ((p:Int)-1) *
      sumI (p+1) (fun j => (binom p j:Int)*signPow j*(p:Int)^(k+1-j)) := by
  rw [density hp hk,inclusion_exclusion]; rfl

end Higher
