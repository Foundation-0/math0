import Init

def W (a : Int) : Prop :=
  a = 1 ∨ a = -1 ∨ a = 4 ∨ a = -4 ∨ a = 5 ∨ a = -5

def Hit : List Int → Int → Prop
  | [], _ => False
  | x :: xs, z => Hit xs z ∨ ∃ a, W a ∧ (z = a*x ∨ Hit xs (z-a*x))

def ZeroSum (n : Nat) (xs : List Int) : Prop :=
  ∃ z, Hit xs z ∧ (n : Int) ∣ z

theorem clash (n : Nat) (f : Nat → Int)
    (h : ∀ i, i ≤ n → 0 ≤ f i ∧ f i < (n : Int)) :
    ∃ i j, i < j ∧ j ≤ n ∧ f i = f j := by
  induction n generalizing f with
  | zero => have := h 0 (by omega); omega
  | succ n ih =>
    by_cases e : ∃ i, i ≤ n ∧ f i = f (n+1)
    · obtain ⟨i, hi, eq⟩ := e
      exact ⟨i, n+1, by omega, by omega, eq⟩
    have ne (i) (hi : i ≤ n) : f i ≠ f (n+1) := fun a => e ⟨i, hi, a⟩
    let g := fun i => if f i < f (n+1) then f i else f i - 1
    have b (i) (hi : i ≤ n) : 0 ≤ g i ∧ g i < (n : Int) := by
      have := h i (by omega)
      have := ne i hi
      have := h (n+1) (by omega)
      unfold g
      split <;> omega
    obtain ⟨i,j,u,v,w⟩ := ih g b
    refine ⟨i,j,u,by omega,?_⟩
    have := ne i (by omega)
    have := ne j v
    unfold g at w
    split at w <;> split at w <;> omega

def digit (i : Nat) : Int := if i%3 = 0 then 0 else if i%3 = 1 then 1 else 5

def codeSum : List Int → Nat → Int
  | [], _ => 0
  | x :: xs, i => digit i*x + codeSum xs (i/3)

theorem diff (xs : List Int) (i j : Nat)
    (u : i < 3^xs.length) (v : j < 3^xs.length) (ne : i ≠ j) :
    Hit xs (codeSum xs i - codeSum xs j) := by
  induction xs generalizing i j with
  | nil => simp at u v; omega
  | cons x xs ih =>
    simp only [List.length_cons, Nat.pow_succ] at u v
    rw [codeSum, codeSum, Hit]
    by_cases e : digit i = digit j
    · have h : i/3 ≠ j/3 := by
        unfold digit at e
        split at e <;> repeat first | omega | split at e
      left
      rw [e, Int.add_sub_add_left]
      exact ih _ _ (by omega) (by omega) h
    · have a : W (digit i - digit j) := by
        unfold W digit at *
        split <;> repeat first | omega | split
      refine Or.inr ⟨_, a, ?_⟩
      rw [Int.sub_mul]
      by_cases h : i/3 = j/3
      · left; rw [h]; omega
      · right
        have t := ih (i/3) (j/3) (by omega) (by omega) h
        exact (show ∀ z, z = codeSum xs (i/3) - codeSum xs (j/3) → Hit xs z
          from fun _ eq => eq.symm ▸ t) _ (by omega)

theorem upper (n : Nat) (hn : 0 < n) (xs : List Int)
    (small : n < 3^xs.length) : ZeroSum n xs := by
  obtain ⟨i,j,u,v,w⟩ := clash n (fun i => codeSum xs i % (n : Int))
    (fun i _ => ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩)
  refine ⟨_, diff xs i j (by omega) (by omega) (by omega), ?_⟩
  exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, w]; simp)

def tower : Nat → List Int
  | 0 => []
  | k+1 => 1 :: (tower k).map (3 * ·)

def radius : Nat → Int
  | 0 => 0
  | k+1 => 5 + 3 * radius k

theorem scale (xs : List Int) (z : Int) :
    Hit (xs.map (3 * ·)) z ↔ ∃ t, z = 3*t ∧ Hit xs t := by
  induction xs generalizing z with
  | nil => simp [Hit]
  | cons x xs ih =>
    rw [List.map_cons, Hit, ih]
    constructor
    · rintro (⟨t,rfl,h⟩ | ⟨a,w,h⟩)
      · exact ⟨_,rfl,Or.inl h⟩
      rw [Int.mul_left_comm a] at h
      rcases h with e | h
      · exact ⟨_,e,Or.inr ⟨a,w,Or.inl rfl⟩⟩
      obtain ⟨t,e,p⟩ := (ih _).mp h
      exact ⟨a*x+t, by omega, Or.inr ⟨a,w,Or.inr (by rw [show a*x+t-a*x = t by omega]; exact p)⟩⟩
    · rintro ⟨t,rfl,h⟩
      rw [Hit] at h
      rcases h with p | ⟨a,w,p⟩
      · exact Or.inl ⟨_,rfl,p⟩
      refine Or.inr ⟨a,w,?_⟩
      rw [Int.mul_left_comm a]
      rcases p with e | p
      · exact Or.inl (by rw [e])
      exact Or.inr ((ih _).mpr ⟨_,by rw [Int.mul_sub],p⟩)

theorem step (k : Nat) (z : Int) :
    Hit (tower (k+1)) z ↔
    (∃ t, z = 3*t ∧ Hit (tower k) t) ∨
    ∃ a, W a ∧ (z = a ∨ ∃ t, z-a = 3*t ∧ Hit (tower k) t) := by
  simp only [tower, Hit, scale, Int.mul_one]

theorem rad (k : Nat) : radius k = 0 ∨ (5 ≤ radius k ∧ radius k % 3 = 2) := by
  induction k with
  | zero => simp [radius]
  | succ k ih => rw [radius]; omega

theorem bounds (k : Nat) (z : Int) (h : Hit (tower k) z) :
    z ≠ 0 ∧ -radius k ≤ z ∧ z ≤ radius k := by
  induction k generalizing z with
  | zero => simp [tower, Hit] at h
  | succ k ih =>
    rw [radius]
    rcases (step k z).mp h with ⟨t,e,p⟩ | ⟨a,w,e|⟨t,e,p⟩⟩
    · have := ih t p; omega
    · have r : 0 ≤ radius k := by have := rad k; omega
      unfold W at w; omega
    · have := ih t p; unfold W at w; omega

def Usable (m t : Int) := 0 ≤ t ∧ t ≤ m ∧ t ≠ 2 ∧ (t = 0 ∨ t % 3 ≠ 0)

theorem chooseDigit (m n : Int) (hm : m = 0 ∨ (5 ≤ m ∧ m % 3 = 2))
    (hn : Usable (5+3*m) n) (nz : n ≠ 0) :
    ∃ t, Usable m t ∧ W (n-3*t) := by
  unfold Usable at *
  by_cases h : n%3 = 1
  · by_cases g : n/3 = 3
    · exact ⟨5, by unfold W; omega⟩
    by_cases b : n/3 > m ∨ n/3 = 2 ∨ (n/3 % 3 = 0 ∧ n/3 ≠ 0)
    · exact ⟨n/3-1, by unfold W; omega⟩
    exact ⟨n/3, by unfold W; omega⟩
  · by_cases b : n/3 + 1 > m ∨ n/3 = 1
    · exact ⟨n/3-1, by unfold W; omega⟩
    by_cases g : (n/3+1)%3 = 0
    · exact ⟨n/3+2, by unfold W; omega⟩
    exact ⟨n/3+1, by unfold W; omega⟩

theorem cover (k : Nat) (n : Int) (h : Usable (radius k) n) (nz : n ≠ 0) :
    Hit (tower k) n := by
  induction k generalizing n with
  | zero => unfold Usable at h; rw [radius] at h; omega
  | succ k ih =>
    rw [radius] at h
    obtain ⟨t,p,w⟩ := chooseDigit _ _ (rad k) h nz
    apply (step k _).mpr
    refine Or.inr ⟨_,w,?_⟩
    by_cases e : t = 0
    · exact Or.inl (by omega)
    exact Or.inr ⟨t,by omega,ih t p e⟩

theorem peel (k n : Nat) :
    ZeroSum (3*n) (tower (k+1)) ↔ ZeroSum n (tower k) := by
  unfold ZeroSum
  rw [Int.natCast_mul]
  constructor
  · rintro ⟨z,h,d⟩
    have m : (3 : Int) ∣ z := Int.dvd_trans (Int.dvd_mul_right 3 _) d
    rw [Int.dvd_iff_emod_eq_zero] at m
    rcases (step k z).mp h with ⟨t,rfl,p⟩ | ⟨a,w,e|⟨t,e,p⟩⟩
    · exact ⟨t,p,(Int.mul_dvd_mul_iff_left (by decide : (3 : Int) ≠ 0)).mp d⟩
    · unfold W at w; omega
    · unfold W at w; omega
  · rintro ⟨z,h,d⟩
    exact ⟨3*z,(step k _).mpr (Or.inl ⟨z,rfl,h⟩),Int.mul_dvd_mul_left 3 d⟩

theorem liftFree (j t m : Nat) :
    (¬ ZeroSum (3^j*m) (tower (t+j))) ↔ ¬ ZeroSum m (tower t) := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.pow_succ', Nat.mul_assoc, ← Nat.add_assoc, peel]; exact ih

theorem outside (t m : Nat) (lt : radius t < (m : Int)) :
    ¬ ZeroSum m (tower t) := by
  rintro ⟨z,h,d⟩
  have a := bounds t z h
  exact a.1 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d (by omega))

theorem spectrum (j t m : Nat) (pos : 0 < m) (stop : m % 3 ≠ 0 ∨ t = 0) :
    (¬ ZeroSum (3^j*m) (tower (t+j))) ↔ radius t < (m : Int) := by
  rw [liftFree]
  refine ⟨fun free => ?_, outside t m⟩
  apply Classical.byContradiction
  intro le
  have nz : t ≠ 0 := by
    intro e
    rw [e, radius] at le
    omega
  by_cases b : m = 2
  · cases t with
    | zero => contradiction
    | succ k =>
      subst m
      exact free ⟨4,(step k 4).mpr (Or.inr ⟨4,by unfold W; omega,Or.inl rfl⟩),by decide⟩
  exact free ⟨m,cover t m (by unfold Usable; omega) (by omega),Int.dvd_refl _⟩

theorem size (k : Nat) : (tower k).length = k := by
  induction k <;> simp_all [tower]

theorem formula (t : Nat) : 2 * radius t + 5 = 5 * (↑(3^t : Nat) : Int) := by
  induction t with
  | zero => simp [radius]
  | succ t ih => rw [radius, Nat.pow_succ, Int.natCast_mul]; omega

theorem units (n : Nat) (h : Nat.Coprime 10 n) (a : Int) (w : W a) :
    Nat.Coprime a.natAbs n := by
  obtain ⟨u,v⟩ := (Nat.coprime_mul_iff_left (m:=2) (n:=5)).mp h
  have s := Nat.coprime_one_left n
  have r := u.mul_left u
  rcases w with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact s | exact r | exact v

def SharpAt (n k : Nat) : Prop :=
  (∀ a, W a → Nat.Coprime a.natAbs n) ∧
  (∀ xs : List Int, k < xs.length → ZeroSum n xs) ∧
  (tower k).length = k ∧ ¬ ZeroSum n (tower k)

theorem sharp (j t m : Nat) (cop : Nat.Coprime 10 m)
    (lo : radius t < (m : Int)) (hi : m < 3^(t+1)) :
    SharpAt (3^j*m) (t+j) := by
  have pos : 0 < m := by have := rad t; omega
  have p : 0 < 3^j := Nat.pow_pos (by decide)
  refine ⟨units _ (((show Nat.Coprime 10 3 by decide).pow_right j).mul_right cop),
    ?_, size _, ?_⟩
  · intro xs h
    apply upper _ (Nat.mul_pos p pos)
    have e : 3^j*m < 3^(t+j+1) := by
      rw [Nat.add_right_comm t j 1, Nat.add_comm (t+1), Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_left hi p
    exact Nat.lt_of_lt_of_le e (Nat.pow_le_pow_right (by decide) h)
  · exact (liftFree j t m).mpr (outside t m lo)

theorem family (j t : Nat) (ht : 3 ≤ t) :
    SharpAt (3^j * (3^(t+1)-10)) (t+j) := by
  have a : 27 ≤ 3^t := Nat.pow_le_pow_right (by decide : (3:Nat) > 0) ht
  have b : 3^(t+1) = 3^t * 3 := Nat.pow_succ 3 t
  apply sharp
  · have e := (show Nat.Coprime 10 3 by decide).pow_right (t+1)
    unfold Nat.Coprime at *
    rw [← Nat.gcd_add_mul_left_right 10 _ 1, Nat.mul_one, Nat.sub_add_cancel (by omega)]
    exact e
  · have := formula t; omega
  · omega
