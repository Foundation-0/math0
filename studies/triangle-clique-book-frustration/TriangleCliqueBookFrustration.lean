import Init

def H : Nat → Nat
  | 0 => 0
  | n+1 => H n + n/2

theorem square (n : Nat) : H (n+1) = n*n/4 := by
  match n with
  | 0 | 1 => decide
  | n+2 =>
    have := square n
    rw [H, H, Nat.add_mul, Nat.mul_add]
    omega

def T : Nat → Nat
  | 0 => 0
  | n+1 => T n + n

theorem bal (a b : Nat) : H (a+b) ≤ T a + T b := by
  match a,b with
  | 0,0 => decide
  | a+1,0 => have := bal a 0; simp [H,T] at *; omega
  | 0,b+1 => have := bal 0 b; simp [H,T] at *; omega
  | a+1,b+1 =>
    have := bal a (b+1)
    have h := bal (a+1) b
    rw [Nat.add_succ, H, T, T]
    rw [T, show a+(b+1) = a+1+b by omega] at this
    rw [T] at h
    omega
termination_by a+b

abbrev F := Nat → Nat → Bool
def Z : F := fun _ _ => false
def cnt (r : Nat → Bool) (b : Bool) : List Bool → Nat
  | [] => 0
  | x::l => cnt r b l + ((x ^^ r l.length) == b).toNat

def go (f : F) : Nat → List Bool → Nat
  | 0,_ => 0
  | n+1,l => min (cnt (f l.length) false l + go f n (false::l))
                   (cnt (f l.length) true l + go f n (true::l))

theorem both (r : Nat → Bool) (l : List Bool) :
    cnt r false l + cnt r true l = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => cases h : x ^^ r l.length <;> simp [cnt,h] <;> omega

theorem more (f : F) (n : Nat) (l : List Bool) :
    go f (n+1) l ≤ go f n l + (l.length+n)/2 := by
  induction n generalizing l with
  | zero => have := both (f l.length) l; simp [go]; omega
  | succ n ih =>
    have a := ih (false::l)
    have b := ih (true::l)
    simp only [List.length_cons] at a b
    rw [go, go.eq_2 f l n]
    omega

theorem lower (n : Nat) (l : List Bool) :
    H (l.length+n) ≤ go Z n l + T (cnt (Z 0) false l) + T (cnt (Z 0) true l) := by
  induction n generalizing l with
  | zero =>
    simp only [Nat.add_zero, go, Nat.zero_add]
    exact (both (Z 0) l) ▸ bal (cnt (Z 0) false l) (cnt (Z 0) true l)
  | succ n ih =>
    have a := ih (false::l)
    have b := ih (true::l)
    simp [cnt,Z,T,Nat.add_right_comm l.length 1 n] at a b
    rw [go, show Z l.length = Z 0 from rfl]
    simp only [Nat.add_assoc] at a b ⊢
    omega

abbrev S := Bool × Bool
abbrev A : S := (false,false)
abbrev B : S := (false,true)
abbrev C : S := (true,false)
abbrev D : S := (true,true)
def bd (r s : S) := [s.1 ^^ r.1, s.2 ^^ r.2, false]
def tot (v : S → Nat) := v A + v B + v C + v D
def p (n : Nat) (f : F) (r s : S) := go f n (bd r s)

set_option maxHeartbeats 4000000
theorem small (f : F) : tot (p 1 f A) = 3 ∧ tot (p 2 f A) ≤ 10 := by
  simp [tot,p,bd,go,cnt]
  generalize f 3 0 = a, f 3 1 = b, f 3 2 = c, f 4 0 = d,
    f 4 1 = e, f 4 2 = g, f 4 3 = h
  decide +revert

def w : Nat → Nat
  | 0 => 0
  | 1 => 3
  | n+2 => 4 * H (3+(n+2)) - 6

theorem big (k : Nat) : 4 ≤ H (3+(k+2)) := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.add_succ 3 (k+2), H]; omega

theorem step (n : Nat) (f : F) (r : S) : tot (p n f r) ≤ w n := by
  have hs : tot (p 1 f r) = 3 ∧ tot (p 2 f r) ≤ 10 := by
    have h := small f
    rcases r with ⟨_|_,_|_⟩ <;> simp [tot,p,bd] at * <;> constructor <;> omega
  match n with
  | 0 => exact Nat.le_refl 0
  | 1 => exact Nat.le_of_eq hs.1
  | 2 => exact hs.2
  | k+3 =>
    have h := step (k+2) f r
    have u (s : S) := more f (k+2) (bd r s)
    have a := u A
    have b := u B
    have c := u C
    have d := u D
    simp only [tot,p,w] at h ⊢
    simp only [bd,List.length_cons,List.length_nil] at a b c d h ⊢
    have := big k
    rw [Nat.add_succ 3 (k+2), H, show k+3 = k+2+1 from rfl]
    omega

def tri (r : S) (b : Bool) (s : S) : Nat :=
  if r = s then (if b then 3 else 0) else (if b then 1 else 2)

inductive Book : List Nat → (S → Nat) → Prop
  | base (r b) : Book [] (tri r b)
  | add {l v} (n f r) : Book l v → Book (n::l) (fun s => v s + p n f r s)

def W : List Nat → Nat
  | [] => 6
  | n::l => w n + W l

theorem upper {l v} (h : Book l v) : tot v ≤ W l := by
  induction h with
  | base r b => rcases r with ⟨x,y⟩; decide +revert
  | add n f r _ ih =>
    have := step n f r
    simp only [tot,W] at *
    omega

theorem gain (k : Nat) (r s : S) :
    H (3+(k+2)) ≤ p (k+2) Z r s + (if r = s then 3 else 1) := by
  have h := lower (k+2) (bd r s)
  rcases r with ⟨_|_,_|_⟩ <;> rcases s with ⟨_|_,_|_⟩ <;>
    simp [p,bd,cnt,Z,T] at h ⊢ <;> omega

theorem one (r s : S) : p 1 Z r s = if r = s then 0 else 1 := by
  rcases r with ⟨x,y⟩; rcases s with ⟨a,b⟩; decide +revert

def thick (l : List Nat) := l.map (· + 2)
def need (w : Nat) (s : S) := if s = A then w-3*(w/4) else w/4

theorem heavy (l : List Nat) :
    ∃ v, Book (thick l) v ∧ ∀ s, need (W (thick l)) s ≤ v s := by
  match l with
  | [] => refine ⟨_, .base A true, ?_⟩; rintro ⟨x,y⟩; decide +revert
  | [i] =>
    refine ⟨_, .add _ Z A (.base A true), ?_⟩
    intro s
    have a := gain i A s
    have := big i
    rcases s with ⟨_|_,_|_⟩ <;> simp [thick, W,w,need,tri] at a ⊢ <;> omega
  | [i,j] =>
    refine ⟨_, .add _ Z B (.add _ Z C (.base D false)), ?_⟩
    intro s
    have a := gain i B s
    have b := gain j C s
    have := big i
    have u := big j
    rcases s with ⟨_|_,_|_⟩ <;> simp [thick,W,w,need,tri] at a b ⊢ <;> omega
  | [i,j,k] =>
    refine ⟨_, .add _ Z A (.add _ Z B (.add _ Z C (.base D false))), ?_⟩
    intro s
    have a := gain i A s
    have b := gain j B s
    have c := gain k C s
    have := big i
    have u := big j
    have t := big k
    rcases s with ⟨_|_,_|_⟩ <;> simp [thick,W,w,need,tri] at a b c ⊢ <;> omega
  | i::j::k::m::l =>
    obtain ⟨v,h,hv⟩ := heavy l
    refine ⟨_, .add _ Z A (.add _ Z B (.add _ Z C (.add _ Z D h))), ?_⟩
    intro s
    have a := gain i A s
    have b := gain j B s
    have c := gain k C s
    have d := gain m D s
    have := big i
    have u := big j
    have t := big k
    have y := big m
    specialize hv s
    rcases s with ⟨_|_,_|_⟩ <;> simp [thick,W,w,need] at a b c d hv ⊢ <;> omega

def sizes (n : Nat) (l : List Nat) := List.replicate n 1 ++ thick l

local macro "fill " h:ident : tactic =>
  `(tactic| (intro s; specialize $h s
             rcases s with ⟨_|_,_|_⟩ <;> simp [sizes,W,w,one,need] at $h ⊢ <;> omega))

theorem sharp (n : Nat) (l : List Nat) :
    ∃ v, Book (sizes n l) v ∧ ∀ s, W (sizes n l)/4 ≤ v s := by
  obtain ⟨v,h,hv⟩ := heavy l
  match n with
  | 0 => refine ⟨_, h, ?_⟩; fill hv
  | 1 => refine ⟨_, .add 1 Z A h, ?_⟩; fill hv
  | 2 =>
    by_cases e : W (thick l)%4 < 2
    · refine ⟨_, .add 1 Z A (.add 1 Z B h), ?_⟩; fill hv
    · refine ⟨_, .add 1 Z A (.add 1 Z A h), ?_⟩; fill hv
  | 3 =>
    by_cases e : W (thick l)%4 < 3
    · refine ⟨_, .add 1 Z A (.add 1 Z B (.add 1 Z C h)), ?_⟩; fill hv
    · refine ⟨_, .add 1 Z A (.add 1 Z A (.add 1 Z A h)), ?_⟩; fill hv
  | n+4 =>
    obtain ⟨u,g,gu⟩ := sharp n l
    refine ⟨_, .add 1 Z A (.add 1 Z B (.add 1 Z C (.add 1 Z D g))), fun s => ?_⟩
    specialize gu s
    rcases s with ⟨_|_,_|_⟩ <;>
      simp [sizes,List.replicate_succ,W,w,one] at gu ⊢ <;> omega

theorem exactBook (n : Nat) (l : List Nat) :
    (∀ v, Book (sizes n l) v → ∃ s, v s ≤ W (sizes n l)/4) ∧
    (∃ v, Book (sizes n l) v ∧ ∀ s, W (sizes n l)/4 ≤ v s) := by
  refine ⟨fun v h => ?_, sharp n l⟩
  have := upper h
  unfold tot at this
  by_cases a : v A ≤ W (sizes n l)/4
  · exact ⟨A,a⟩
  by_cases b : v B ≤ W (sizes n l)/4
  · exact ⟨B,b⟩
  by_cases c : v C ≤ W (sizes n l)/4
  · exact ⟨C,c⟩
  exact ⟨D,by omega⟩
