import Init

abbrev Col := Nat → Bool
abbrev Mat := List Col
def s (b : Bool) : Int := if b then 1 else -1
def g (A : Mat) (i j : Nat) : Int :=
  match A with
  | [] => 0
  | v :: B => s (v i) * s (v j) + g B i j
def p (A : Mat) (i : Nat) : Int :=
  match A with
  | [] => 1
  | v :: B => s (v i) * p B i
def S : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n+1, f => S n f + f n
def E (A : Mat) (r : Nat) :=
  S r fun i => S i fun j => g A i j ^ 2

theorem signP (A : Mat) (i : Nat) : p A i = 1 ∨ p A i = -1 := by
  induction A with
  | nil => simp [p]
  | cons v B ih => cases h : v i <;> simp [p,h,s] <;> omega

theorem residue (A : Mat) (i j : Nat) :
    ∃ z : Int, g A i j = A.length - 1 + p A i * p A j + 4*z := by
  induction A with
  | nil => exact ⟨0, by simp [p,g]⟩
  | cons v B ih =>
    obtain ⟨z,h⟩ := ih
    have hi := signP B i
    have hj := signP B j
    cases a : v i <;> cases b : v j <;>
      (first | exact ⟨z,by simp [g,p,s,a,b,h]; grind⟩
             | exact ⟨if p B i = p B j then z else z-1, by simp [g,p,s,a,b,h]; grind⟩)

def Good (x y : Int) := ∃ k : Int, 0 ≤ k ∧ x = y + 16*k

theorem pair (A : Mat) (w : Nat) (hw : A.length = 4*w+2) (i j : Nat) :
    Good (g A i j ^ 2) (2 + 2*p A i*p A j) := by
  obtain ⟨z,h⟩ := residue A i j
  rw [hw] at h
  have hi := signP A i
  have hj := signP A j
  let u : Int := w + z
  have hu : 0 ≤ u^2 := Int.sq_nonneg u
  have hv : 0 ≤ u*(u+1) := by
    by_cases e : 0 ≤ u
    · exact Int.mul_nonneg e (by omega)
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  by_cases e : p A i = p A j
  · exact ⟨u*(u+1),hv,by unfold u; grind⟩
  · exact ⟨u^2,hu,by unfold u; grind⟩

theorem universal (A : Mat) (w : Nat) (hw : A.length = 4*w+2) (r : Nat) :
    Good (E A r + 2*r) ((r : Int)^2 + S r (p A) ^ 2) := by
  induction r with
  | zero => exact ⟨0, by decide, by simp [E,S]⟩
  | succ n ih =>
    have row (m : Nat) : Good (S m fun j => g A n j ^ 2)
        (2*m + 2*p A n*S m (p A)) := by
      induction m with
      | zero => exact ⟨0, by decide, by simp [S]⟩
      | succ l il =>
        obtain ⟨k,hk,he⟩ := il
        obtain ⟨t,ht,hf⟩ := pair A w hw n l
        exact ⟨k+t, by omega, by simp only [S,he,hf]; grind⟩
    obtain ⟨k,hk,he⟩ := ih
    obtain ⟨t,ht,hf⟩ := row n
    have hp := signP A n
    unfold E at *
    exact ⟨k+t, by omega, by simp only [S,hf]; grind⟩

theorem cat (A B : Mat) (i j : Nat) :
    g (A ++ B) i j = g A i j + g B i j := by
  induction A <;> simp_all [g, Int.add_assoc]

def flipAt (f : Nat → Nat) (v : Col) : Col :=
  fun i => if f i % 2 = 0 then v i else !(v i)
def tail : Nat → (Nat → Nat) → Col → Mat
  | 0, _, _ => []
  | k+1, f, v =>
    let T := tail k (fun i => f i / 2) v
    T ++ (v :: T).map (flipAt f)

theorem size (k : Nat) (f : Nat → Nat) (v : Col) :
    (tail k f v).length + 1 = 2^k := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    simp only [tail,List.length_append,List.length_map,List.length_cons,Nat.pow_succ]
    have := ih (fun i => f i / 2)
    omega

theorem orth (k : Nat) (f : Nat → Nat) (v : Col) (i j : Nat)
    (hi : f i < 2^k) (hj : f j < 2^k) (hne : f i ≠ f j) :
    g (v :: tail k f v) i j = 0 := by
  induction k generalizing f with
  | zero => simp at hi hj; omega
  | succ k ih =>
    let T := tail k (fun a => f a / 2) v
    let d (a : Nat) : Int := if f a % 2 = 0 then 1 else -1
    have mapG (A : Mat) :
        g (A.map (flipAt f)) i j = d i*d j*g A i j := by
      induction A with
      | nil => simp [g]
      | cons u A ha =>
        have hh (a : Nat) : s (flipAt f u a) = d a * s (u a) := by
          cases h : u a <;> simp [flipAt,d,h,s] <;> grind
        simp only [List.map_cons,g,hh,ha]
        grind
    change g ((v :: T) ++ (v :: T).map (flipAt f)) i j = 0
    rw [cat,mapG]
    by_cases e : f i / 2 = f j / 2
    · have hd : d i*d j = -1 := by unfold d; split <;> split <;> omega
      rw [hd]; grind
    · rw [Nat.pow_succ] at hi hj
      have hz : g (v :: T) i j = 0 :=
        ih (fun a => f a / 2) (by omega) (by omega) e
      simp [hz]

def block (k m : Nat) (v : Col) : Mat :=
  (fun i => if i = m then !(v i) else v i) :: tail k id v
def cut (q : Nat) : Col := fun i => decide (q ≤ i)
def alt (m t : Nat) : Col := fun i => decide (i = m ∨ i < t)
def make (k m q t : Nat) : Mat :=
  cut 0 :: cut q :: (block k m (cut 0) ++ block k m (alt m t))

theorem width (k m q t : Nat) : (make k m q t).length = 2^k * 2 + 2 := by
  simp only [make,block,List.length_cons,List.length_append,size]
  omega

theorem gram (k m q t i j : Nat) (hm : m < 2^k) (hq : q ≤ m)
    (ht : t ≤ q) (hi : i ≤ m) (hj : j < i) :
    g (make k m q t) i j ^ 2 =
    (if (i < q ↔ j < q) then 4 else 0) +
    (if i = m ∧ j < t then 16 else 0) := by
  have hb (v : Col) : g (block k m v) i j =
      if i = m then -2*s (v i)*s (v j) else 0 := by
    have h := orth k id v i j (by simp; omega) (by simp; omega) (by simp; omega)
    simp only [block,g,ite_eq_right (show j ≠ m by omega)] at *
    cases a : v i <;> simp [a,s] at h ⊢ <;> split <;> simp <;> grind
  simp only [make,g,cat,hb,cut,alt,s,decide_eq_true_eq]
  grind

theorem attained (k m q t : Nat) (hm : m < 2^k) (hq : q ≤ m) (ht : t ≤ q) :
    E (make k m q t) (m+1) + 2*((m:Int)+1) =
    ((m:Int)+1)^2 + ((m:Int)+1-2*q)^2 + 16*t := by
  let A := make k m q t
  have row (i l : Nat) (hi : i ≤ m) (hl : l ≤ i) :
      (S l fun j => g A i j ^ 2) =
      (if i < q then 4*(l:Int) else 4*((l:Int)-↑(min l q))) +
      (if i = m then 16*((min l t : Nat) : Int) else 0) := by
    induction l with
    | zero => simp [S]
    | succ l ih =>
      rw [S,ih (by omega),gram k m q t i l hm hq ht hi hl]
      simp only [Nat.min_def]
      grind
  have total (r : Nat) (hr : r ≤ m+1) :
      E A r + 2*r = (r:Int)^2 + ((r:Int)-2*↑(min r q))^2 +
      (if m < r then 16*(t:Int) else 0) := by
    induction r with
    | zero => simp [E,S]
    | succ r ih =>
      have h := ih (by omega)
      unfold E at h ⊢
      rw [S,row r r (by omega) (by omega)]
      clear row ih
      by_cases e : r < q
      · rw [Nat.min_eq_left e]
        rw [Nat.min_eq_left (Nat.le_of_lt e)] at h
        grind
      · have a : q ≤ r := by omega
        rw [Nat.min_eq_right a,Nat.min_eq_right (show q ≤ r+1 by omega),
            Nat.min_eq_right (show t ≤ r by omega)]
        rw [Nat.min_eq_right a] at h
        grind
  simpa [Nat.min_eq_right (show q ≤ m+1 by omega),A] using total (m+1) (by omega)

theorem modSq (d : Int) : d^2%4 = d%2 := by
  let z := d/2
  have hz : d = 2*z ∨ d = 2*z+1 := by unfold z; omega
  rcases hz with a | a
  · have : d^2 = 4*z^2 := by grind
    omega
  · have : d^2 = 4*(z^2+z)+1 := by grind
    omega

theorem obstruction (A : Mat) (w b : Nat) (h : A.length = 4*w+2) :
    ∃ x : Int, 0 ≤ x ∧ (x%4 = 0 ∨ x%4 = 1) ∧
      E A (2*b) + 4*b = 4*(b:Int)^2 + 4*x := by
  have parity (r : Nat) : S r (p A) % 2 = (r:Int)%2 := by
    induction r with
    | zero => rfl
    | succ r ih => rw [S]; have := signP A r; omega
  obtain ⟨u,hu,he⟩ := universal A w h (2*b)
  let d := S (2*b) (p A) / 2
  have hd : S (2*b) (p A) = 2*d := by
    have := parity (2*b)
    unfold d
    omega
  refine ⟨d^2+4*u,by have := Int.sq_nonneg d; omega,?_,by rw [hd] at he; grind⟩
  have := modSq d
  omega

theorem cover (b d : Nat) (x : Int) (hx : 0 ≤ x)
    (hr : x%4 = (d:Int)^2%4) (hu : x ≤ (d:Int)^2 + 4*(b+d)) :
    ∃ a t : Nat, a ≤ d ∧ t ≤ b+a ∧ x = (a:Int)^2+4*t := by
  by_cases h : (d:Int)^2 ≤ x
  · exact ⟨d, ((x-(d:Int)^2)/4).toNat, by omega, by omega, by omega⟩
  · match d with
    | 0 => simp at h; omega
    | 1 => simp at h hr; omega
    | d+2 =>
      have e : ((d:Int)+2)^2 = (d:Int)^2 + 4*(d+1) := by grind
      simp only [Int.natCast_add,Int.cast_ofNat_Int] at h hr
      obtain ⟨a,t,ha,ht,he⟩ := cover b d x hx (by omega) (by omega)
      exact ⟨a,t,by omega,ht,he⟩

theorem realize (k b : Nat) (hb : 2 ≤ b) (hk : 2*b ≤ 2^k)
    (x : Int) (hx : 0 ≤ x) (hr : x%4 = 0 ∨ x%4 = 1)
    (hu : x ≤ (b:Int)^2 + 4*b - 4) :
    ∃ A : Mat, A.length = 2^k*2+2 ∧ E A (2*b) + 4*b = 4*(b:Int)^2 + 4*x := by
  let c := b-2
  have eb : (b:Int) = c+2 := by unfold c; omega
  have hc := modSq c
  have limits : ∃ d : Nat, d < b ∧ x%4 = (d:Int)^2%4 ∧
      x ≤ (d:Int)^2+4*(b+d) := by
    have e : (b:Int)^2+4*b-4 = (c:Int)^2+4*(b+c) := by grind
    by_cases h : x%4 = (c:Int)^2%4
    · exact ⟨c,by omega,h,by omega⟩
    · have a : (↑(c+1 : Nat) : Int)^2 = (c:Int)^2+2*c+1 := by grind
      have := modSq (↑(c+1 : Nat))
      exact ⟨c+1,by omega,by omega,by omega⟩
  obtain ⟨d,hd,h1,h2⟩ := limits
  obtain ⟨a,t,ha,ht,he⟩ := cover b d x hx h1 h2
  let m := 2*b-1
  have em : m+1 = 2*b := by unfold m; omega
  refine ⟨make k m (b+a) t,width ..,?_⟩
  have h := attained k m (b+a) t (by omega) (by omega) ht
  rw [em] at h
  have : (m:Int)+1 = 2*(b:Int) := by omega
  grind
