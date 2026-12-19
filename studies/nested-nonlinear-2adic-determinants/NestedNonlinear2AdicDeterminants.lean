import Init

abbrev MapZ := Int → Int
inductive P : MapZ → Prop where
  | c (a : Int) : P (fun _ => a)
  | x : P (fun x => x)
  | add {f g} : P f → P g → P (fun x => f x + g x)
  | mul {f g} : P f → P g → P (fun x => f x * g x)

theorem subP {f g : MapZ} (a : P f) (b : P g) : P (fun x => f (g x)) := by
  induction a with
  | c z => exact .c z
  | x => exact b
  | add _ _ i j => exact i.add j
  | mul _ _ i j => exact i.mul j

theorem diff {p u v : MapZ} (h : P p) (a : P u) (b : P v) :
    ∃ q, P q ∧ ∀ x, p (u x) = p (v x) + (u x - v x) * q x := by
  induction h with
  | c z => exact ⟨_, .c 0, by intro x; grind⟩
  | x => exact ⟨_, .c 1, by intro x; grind⟩
  | add _ _ i j =>
    obtain ⟨_, r, e⟩ := i
    obtain ⟨_, s, d⟩ := j
    exact ⟨_, r.add s, by intro x; grind⟩
  | @mul f g hf hg i j =>
    obtain ⟨_, r, e⟩ := i
    obtain ⟨_, s, d⟩ := j
    exact ⟨_, (r.mul (subP hg a)).add ((subP hf b).mul s), by intro x; grind⟩

def B (x : Int) := 1 + x + x*x
def H (p : MapZ) (x : Int) := B x + 2*p x
def F (t : Int) (p : MapZ) (x : Int) := x + 4*t*H p x
theorem hp {p} (h : P p) : P (H p) :=
  (((P.c 1).add .x).add (P.x.mul .x)).add ((P.c 2).mul h)
theorem fp (t) {p} (h : P p) : P (F t p) :=
  P.x.add ((P.c (4*t)).mul (hp h))

theorem delta {p q} (a : P p) (b : P q) (t : Int) :
    ∃ r, P r ∧ ∀ x, H p (F t q x) = H p x + 4*t*H r x := by
  obtain ⟨r, c, e⟩ := diff a (fp t b) P.x
  refine ⟨_, b.add (((P.x.add ((P.c (2*t)).mul (hp b))).add c).mul (hp b)), ?_⟩
  intro x
  unfold F H B at *
  grind

def it (f : MapZ) : Nat → MapZ
  | 0 => fun x => x
  | n+1 => fun x => f (it f n x)

theorem plus (f : MapZ) (n m : Nat) (x : Int) :
    it f (n+m) x = it f m (it f n x) := by
  induction m with
  | zero => rfl
  | succ m i => simp [it, i]

def Good (f : MapZ) (n : Nat) (t : Int) :=
  ∃ p, P p ∧ ∀ x, it f n x = F t p x

theorem twice {f n t} (h : Good f n t) : Good f (n+n) (t*2) := by
  obtain ⟨p,a,e⟩ := h
  obtain ⟨r,b,d⟩ := delta a a t
  refine ⟨_, a.add ((P.c t).mul (hp b)), ?_⟩
  intro x
  rw [plus, e, e, F, d]
  unfold F H
  grind

abbrev Gap := Nat × Nat
def len (u : Gap) := (2*u.1+1) * 2^u.2
def wt (u : Gap) : Int := 2^u.2

theorem lift {p} (a : P p) (u : Gap) : Good (F 1 p) (len u) (wt u) := by
  obtain ⟨k,e⟩ := u
  change Good (F 1 p) ((2*k+1)*2^e) (2^e)
  induction e with
  | succ e i =>
    rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_two, Int.pow_succ]
    exact twice i
  | zero =>
    simp only [Nat.pow_zero, Nat.mul_one, Int.pow_zero]
    have one : Good (F 1 p) 1 1 := ⟨_,a,fun _ => rfl⟩
    induction k with
    | zero => exact one
    | succ k i =>
      obtain ⟨q,b,g⟩ := i
      obtain ⟨s,c,j⟩ := twice one
      obtain ⟨r,d,h⟩ := delta c b 1
      refine ⟨_, (b.add (hp c)).add ((P.c 4).mul (hp d)), ?_⟩
      intro x
      rw [show 2*(k+1)+1 = (2*k+1)+(1+1) by omega, plus, j, g, F, h]
      unfold F H
      grind

inductive Tree where
  | leaf (p : MapZ) (h : P p) (u : Gap)
  | fork (l r : Tree)

def D : Tree → MapZ
  | .leaf p _ u => fun x => it (F 1 p) (len u) x - x
  | .fork l r => fun x => D l (x + D r x) - D l x

def cost : Tree → Nat
  | .leaf _ _ u => 2 + u.2
  | .fork l r => cost l + cost r

theorem norm (T : Tree) :
    ∃ t p, P p ∧ (2:Int)^cost T = 4*t ∧ ∀ x, D T x = 4*t*H p x := by
  induction T with
  | leaf p a u =>
    obtain ⟨q,b,g⟩ := lift a u
    refine ⟨wt u,q,b,?_,?_⟩
    · rw [cost, Int.pow_add]; rfl
    · intro x; simp only [D, g, F]; grind
  | fork l r i j =>
    obtain ⟨t,p,a,e,g⟩ := i
    obtain ⟨s,q,b,h,k⟩ := j
    obtain ⟨w,c,d⟩ := delta a b s
    refine ⟨4*t*s,w,c,?_,?_⟩
    · rw [cost, Int.pow_add, e, h]; grind
    · intro x
      simp only [D, g, k]
      unfold F at d
      grind

def det (T : Tree) (a b c : Int) :=
  (b-a)*(D T c - D T a) - (c-a)*(D T b - D T a)

theorem sharp (T : Tree) (a b c : Int) :
    ∃ z : Int, det T a b c = 2^cost T * (b-a)*(c-a)*(c-b)*(1+2*z) := by
  obtain ⟨t,p,h,e,g⟩ := norm T
  obtain ⟨q,j,d⟩ := diff h P.x (.c a)
  obtain ⟨r,_,f⟩ := diff j P.x (.c b)
  refine ⟨r c, ?_⟩
  unfold det
  rw [g, g, g, e]
  unfold H B
  grind

theorem gap {p} (a : P p) (u : Gap) (x : Int) :
    ∃ k : Int, it (F 1 p) (len u) x - x = 4*wt u*(1+2*k) := by
  obtain ⟨q,b,h⟩ := lift a u
  rw [h, F]
  unfold H B
  have : (x*x)%2 = x%2 := by
    rw [Int.mul_emod]
    have : x%2 = 0 ∨ x%2 = 1 := by omega
    grind
  have : x + x*x = 2*((x + x*x)/2) := by omega
  exact ⟨(x+x*x)/2 + q x, by grind⟩

theorem orbit (T : Tree) {p} (h : P p) (x : Int) (u v w : Gap)
    (s : len u + len v = len w) :
    ∃ z : Int, det T x (it (F 1 p) (len u) x) (it (F 1 p) (len w) x) =
      2^(cost T + 6 + u.2 + w.2 + v.2)*(1+2*z) := by
  obtain ⟨r,e⟩ := sharp T x (it (F 1 p) (len u) x) (it (F 1 p) (len w) x)
  obtain ⟨a,i⟩ := gap h u x
  obtain ⟨b,j⟩ := gap h w x
  obtain ⟨c,k⟩ := gap h v (it (F 1 p) (len u) x)
  rw [← plus, s] at k
  rw [e,i,j,k]
  simp only [Int.pow_add, wt]
  refine ⟨a*(1+2*b)*(1+2*c)*(1+2*r)+b*(1+2*c)*(1+2*r)+c*(1+2*r)+r, ?_⟩
  grind

def small (x : Int) := x + 2*B x
def bad (x : Int) := small (small x) - x
example : 2*(bad 4-bad 0)-4*(bad 2-bad 0) = 2^7*51 := by decide
