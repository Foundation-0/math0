import Init
set_option maxHeartbeats 4000000
namespace Triangular

def t (i : Nat) : Int := ((i * (i+1) / 2 : Nat) : Int)

def P (u : Int) : Nat → Int
  | 0 => 1
  | i+1 => P u i * (u - t i)

def U (u v : Int) : Nat → Int
  | 0 => 0
  | i+1 => P u i + U u v i * (v - t i)

def V (u v w : Int) : Nat → Int
  | 0 => 0
  | i+1 => U u v i + V u v w i * (w - t i)

def ev (c : Nat → Int) (x : Int) (f : Nat → Int) : Nat → Int
  | 0 => 0
  | i+1 => ev c x f i + c (i+1) * (f (i+1) * x^i)

theorem linear (c f g h : Nat → Int) (x d : Int)
    (e : ∀ i, f i - g i = d * h i) (n : Nat) :
    ev c x f n - ev c x g n = d * ev c x h n := by
  induction n with
  | zero => simp [ev]
  | succ i ih =>
    simp only [ev]
    have hi := e (i+1)
    grind only

theorem first (c : Nat → Int) (x u v : Int) (n : Nat) :
    ev c x (P u) n - ev c x (P v) n = (u-v) * ev c x (U u v) n := by
  apply linear
  intro i
  induction i with
  | zero => simp [P, U]
  | succ i ih =>
    simp only [P, U]
    grind only

theorem second (c : Nat → Int) (x u v w : Int) (n : Nat) :
    ev c x (U u v) n - ev c x (U u w) n = (v-w) * ev c x (V u v w) n := by
  apply linear
  intro i
  induction i with
  | zero => simp [U, V]
  | succ i ih =>
    simp only [U, V]
    grind only

def C (a b : Int) : Prop := a % 4 = b % 4

theorem C.add {a b d e : Int} (h : C a b) (k : C d e) : C (a+d) (b+e) := by
  unfold C at *
  rw [Int.add_emod, Int.add_emod b e, h, k]

theorem C.mul {a b d e : Int} (h : C a b) (k : C d e) : C (a*d) (b*e) := by
  unfold C at *
  rw [Int.mul_emod, Int.mul_emod b e, h, k]

theorem C.shift {a b : Int} (h : C a b) (r : Int) : C (a-r) (b-r) := by
  unfold C at *
  omega

theorem pc {a b : Int} (h : C a b) (i : Nat) : C (P a i) (P b i) := by
  induction i with
  | zero => rfl
  | succ i ih => exact ih.mul (h.shift (t i))

theorem uc {a b d e : Int} (h : C a b) (k : C d e) (i : Nat) :
    C (U a d i) (U b e i) := by
  induction i with
  | zero => rfl
  | succ i ih => exact (pc h i).add (ih.mul (k.shift (t i)))

theorem vc {a b d e r s : Int} (h : C a b) (k : C d e) (l : C r s) (i : Nat) :
    C (V a d r i) (V b e s i) := by
  induction i with
  | zero => rfl
  | succ i ih => exact (uc h k i).add (ih.mul (l.shift (t i)))

theorem ec (c : Nat → Int) {x y : Int} {f g : Nat → Int}
    (h : C x y) (k : ∀ i, C (f i) (g i)) (n : Nat) :
    C (ev c x f n) (ev c y g n) := by
  have hp (i : Nat) : C (x^i) (y^i) := by
    induction i with
    | zero => simp [C]
    | succ i ih =>
      rw [Int.pow_succ, Int.pow_succ]
      exact ih.mul h
  induction n with
  | zero => rfl
  | succ i ih =>
    have hr : C (c (i+1)) (c (i+1)) := rfl
    exact ih.add (hr.mul ((k (i+1)).mul (hp i)))

def Same (u v w x : Int) : Prop :=
  u%2 = v%2 ∧ v%2 = w%2 ∧ x%2 = 1

def Law (c : Nat → Int) (n : Nat) : Prop :=
  ∀ u v w x : Int, Same u v w x →
    ev c x (U u v) n % 4 = (x-1)%4 ∧ ev c x (V u v w) n % 4 = 2

def Good (c : Nat → Int) : Prop :=
  c 1 % 4 = c 2 % 4 ∧ c 2 % 2 = 1 ∧ c 3 % 4 = 2 ∧
  (c 2 + c 4) % 4 = 0 ∧ c 5 % 4 = 2 ∧ c 6 % 2 = 0 ∧ c 7 % 2 = 0

def rep (u : Int) : Fin 4 := ⟨(u%4).toNat, by omega⟩
def z (i : Fin 4) : Int := i.val

theorem reduced (u : Int) : C u (z (rep u)) := by
  unfold C z rep
  dsimp
  omega

theorem ztail (u v w : Int) (a : u%2 = v%2) (b : v%2 = w%2) (k : Nat) :
    P u (8+k)%4 = 0 ∧ U u v (8+k)%4 = 0 ∧ V u v w (8+k)%4 = 0 := by
  induction k with
  | zero =>
    have tab : ∀ i j l : Fin 4, z i%2 = z j%2 → z j%2 = z l%2 →
        P (z i) 8%4 = 0 ∧ U (z i) (z j) 8%4 = 0 ∧
        V (z i) (z j) (z l) 8%4 = 0 := by
      decide +kernel
    have h := reduced u
    have g := reduced v
    have f := reduced w
    have ha := pc h 8
    have hb := uc h g 8
    have hc := vc h g f 8
    unfold C at *
    rw [Nat.add_zero, ha, hb, hc]
    apply tab <;> omega
  | succ k ih =>
    obtain ⟨hp, hu, hv⟩ := ih
    have az {r : Int} (h : r%4 = 0) (s : Int) : (r*s)%4 = 0 := by
      rw [Int.mul_emod, h, Int.zero_mul]; rfl
    have bz {r s : Int} (h : r%4 = 0) (g : s%4 = 0) : (r+s)%4 = 0 := by
      rw [Int.add_emod, h, g]; rfl
    exact ⟨az hp (u-t (8+k)), bz hp (az hu (v-t (8+k))),
           bz hu (az hv (w-t (8+k)))⟩

theorem cut (c f : Nat → Int) (x : Int)
    (h : ∀ k, f (8+k)%4 = 0) (n : Nat) :
    ev c x f (7+n)%4 = ev c x f 7%4 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hz : f (7+n+1)%4 = 0 := by rw [show 7+n+1 = 8+n by omega, h]
    rw [Nat.add_succ, ev, Int.add_emod, ih, Int.mul_emod,
        Int.mul_emod (f _), hz]
    simp

theorem short (c : Nat → Int) (n : Nat) : Law c (7+n) ↔ Law c 7 := by
  unfold Law
  apply forall_congr'
  intro u
  apply forall_congr'
  intro v
  apply forall_congr'
  intro w
  apply forall_congr'
  intro x
  apply imp_congr_right
  intro a
  have h := ztail u v w a.1 a.2.1
  rw [cut c (U u v) x (fun k => (h k).2.1) n,
      cut c (V u v w) x (fun k => (h k).2.2) n]

def low (c : Nat → Int) (x : Int) (f : Nat → Int) : Nat → Int
  | 0 => 0
  | i+1 => low c x f i + c (i+1) * ((f (i+1) * x^i)%4)

theorem lower (c f : Nat → Int) (x : Int) (n : Nat) :
    ev c x f n%4 = low c x f n%4 := by
  induction n with
  | zero => rfl
  | succ i ih =>
    have e : C (c (i+1)) (c (i+1)) := rfl
    have h (a : Int) : C a (a%4) := (Int.emod_emod a 4).symm
    exact C.add ih (e.mul (h _))

def dot (c : Nat → Int) (a b d e f g h : Int) : Int :=
  (0 + c 1*a + c 2*b + c 3*d + c 4*e + c 5*f + c 6*g + c 7*h)%4

theorem necessary (c : Nat → Int) (h : Law c 7) : Good c := by
  have a := (h 1 3 1 1 (by unfold Same; decide)).1
  have b := (h 1 3 1 3 (by unfold Same; decide)).1
  have d := (h 0 2 0 1 (by unfold Same; decide)).1
  have e := (h 0 0 0 1 (by unfold Same; decide)).2
  have f := (h 1 1 1 1 (by unfold Same; decide)).2
  have g := (h 1 1 3 1 (by unfold Same; decide)).2
  have k := (h 0 0 2 1 (by unfold Same; decide)).2
  simp only [lower] at a b d e f g k
  change dot c 1 3 0 0 0 0 0 = 0 at a
  change dot c 1 1 0 0 0 0 0 = 2 at b
  change dot c 1 1 3 0 0 0 0 = 0 at d
  change dot c 0 1 0 3 0 0 0 = 2 at e
  change dot c 0 1 3 3 3 0 0 = 2 at f
  change dot c 0 1 1 3 1 2 0 = 2 at g
  change dot c 0 1 2 3 2 2 2 = 2 at k
  unfold dot at a b d e f g k
  unfold Good
  omega

def pattern (i j k : Fin 2) : Nat → Int
  | 1 | 2 => 1 + 2*(i.val : Int)
  | 3 | 5 => 2
  | 4 => 3 - 2*(i.val : Int)
  | 6 => 2*(j.val : Int)
  | 7 => 2*(k.val : Int)
  | _ => 0

theorem covers (c : Nat → Int) (h : Good c) :
    ∃ i j k : Fin 2, ∀ r : Nat, 1 ≤ r → r ≤ 7 → C (c r) (pattern i j k r) := by
  unfold Good at h
  let bit (b : Int) : Fin 2 := ⟨(b%4).toNat / 2, by omega⟩
  refine ⟨bit (c 2), bit (c 6), bit (c 7), ?_⟩
  intro r hr hs
  have q : r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 := by omega
  rcases q with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [C, pattern, bit] <;> omega

theorem coeff {c d : Nat → Int} (h : ∀ r : Nat, 1 ≤ r → r ≤ 7 → C (c r) (d r))
    (x : Int) (f : Nat → Int) (n : Nat) (hn : n ≤ 7) :
    C (ev c x f n) (ev d x f n) := by
  induction n with
  | zero => rfl
  | succ i ih =>
    have e : C (f (i+1) * x^i) (f (i+1) * x^i) := rfl
    exact (ih (by omega)).add ((h (i+1) (by omega) hn).mul e)

theorem small : ∀ i j k : Fin 2, ∀ a b d x : Fin 4,
    z a%2 = z b%2 → z b%2 = z d%2 → z x%2 = 1 →
    ev (pattern i j k) (z x) (U (z a) (z b)) 7%4 = (z x-1)%4 ∧
    ev (pattern i j k) (z x) (V (z a) (z b) (z d)) 7%4 = 2 := by
  decide +kernel

theorem sufficient (c : Nat → Int) (h : Good c) : Law c 7 := by
  obtain ⟨i,j,k,g⟩ := covers c h
  intro a b d x s
  have ha := reduced a
  have hb := reduced b
  have hd := reduced d
  have hx := reduced x
  have f := coeff g x (U a b) 7 (by decide)
  have l := coeff g x (V a b d) 7 (by decide)
  have m := ec (pattern i j k) hx (uc ha hb) 7
  have r := ec (pattern i j k) hx (vc ha hb hd) 7
  have q := small i j k (rep a) (rep b) (rep d) (rep x)
  unfold Same at s
  unfold C at *
  have y := q (by omega) (by omega) (by omega)
  rw [f, l, m, r, y.1, y.2]
  omega

theorem classification (c : Nat → Int) (n : Nat) : Law c (7+n) ↔ Good c := by
  rw [short]
  exact ⟨necessary c, sufficient c⟩

def hit (f : Int → Int) (y : Int) (k : Nat) (z : Int) : Prop :=
  ∃ m : Int, f z - y = 4 * (2^k * m)

theorem cancel (k : Nat) (d b m : Int) (h : d*(1+2*b) = 2^k*m) :
    ∃ t : Int, d = 2^k*t := by
  induction k generalizing m with
  | zero => exact ⟨d, by simp⟩
  | succ k ih =>
    rw [Int.pow_succ] at h
    obtain ⟨t, ht⟩ := ih (2*m) (by grind only)
    refine ⟨m-t*b, ?_⟩
    rw [Int.pow_succ]
    grind only

theorem lifting (f : Int → Int) (y : Int) (start : (f 0-y)%4 = 0)
    (step : ∀ z r, ∃ b : Int, f z-f r = 4*((z-r)*(1+2*b))) (k : Nat) :
    ∃ r : Int, ∀ z : Int, hit f y k z ↔ ∃ t : Int, z-r = 2^k*t := by
  have root (i : Nat) : ∃ r, hit f y i r := by
    induction i with
    | zero =>
      refine ⟨0, (f 0-y)/4, ?_⟩
      simp only [Int.pow_zero, Int.one_mul]
      omega
    | succ i ih =>
      obtain ⟨r,q,hq⟩ := ih
      obtain ⟨b,hb⟩ := step (r+2^i*q) r
      refine ⟨r+2^i*q, q+q*b, ?_⟩
      rw [Int.pow_succ]
      grind only
  obtain ⟨r,q,hq⟩ := root k
  refine ⟨r, ?_⟩
  intro z
  obtain ⟨b,hb⟩ := step z r
  constructor
  · rintro ⟨m,hm⟩
    apply cancel k (z-r) b (m-q)
    grind only
  · rintro ⟨t,ht⟩
    exact ⟨q+t*(1+2*b), by grind only⟩

theorem fibres (c : Nat → Int) (n : Nat) (h : Good c) (u x y : Int)
    (hx : x%2 = 1) (hy : y%4 = (x-1)%4) (k : Nat) :
    ∃ r : Int, ∀ z : Int,
      hit (fun a => ev c x (U u (u+2*a)) (7+n)) y k z ↔
      ∃ t : Int, z-r = 2^k*t := by
  have law := (classification c n).2 h
  apply lifting
  · have h0 := (law u (u+2*0) u x (by unfold Same; omega)).1
    change (ev c x (U u (u+2*0)) (7+n) - y)%4 = 0
    omega
  · intro z r
    let b := ev c x (V u (u+2*z) (u+2*r)) (7+n)
    have hb : b%4 = 2 :=
      (law u (u+2*z) (u+2*r) x (by unfold Same; omega)).2
    have e : b = 2 + 4*(b/4) := by omega
    refine ⟨b/4, ?_⟩
    change ev c x (U u (u+2*z)) (7+n) - ev c x (U u (u+2*r)) (7+n) = _
    rw [second]
    change ((u+2*z)-(u+2*r))*b = _
    grind only

end Triangular
