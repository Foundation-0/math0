import Init

abbrev Pt := Int × Int
def z (b : Int) (p : Pt) := b - p.1 - p.2
def Hits (b : Int) (s : List Int) (p : List Pt) :=
  s ⊆ p.map Prod.fst ∧ s ⊆ p.map Prod.snd ∧ s ⊆ p.map (z b)

def w (b x : Int) := max 0 (min b (b-x))
def cost (b : Int) (s : List Int) := (s.map (w b)).sum

theorem mono (b : Int) {s t : List Int} (nd : s.Nodup) (h : s ⊆ t) :
    cost b s ≤ cost b t := by
  unfold cost
  induction s generalizing t with
  | nil =>
    clear h
    induction t with
    | nil => exact Int.le_refl _
    | cons x t ih => simp [w] at *; omega
  | cons x s ih =>
    obtain ⟨hx,hs⟩ := List.cons_subset.mp h
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp nd
    have he := ih hd (t := t.erase x) (by
      intro y hy
      exact (List.mem_erase_of_ne (by grind : y ≠ x)).mpr (hs hy))
    have eq : ∀ {u v : List Int}, u.Perm v → u.sum = v.sum := by
      intro u v e
      induction e <;> simp_all only [List.sum_cons] <;> omega
    rw [eq ((List.perm_cons_erase hx).map (w b))]
    simpa using he

theorem lower {b : Int} (hb : 0 < b) {s : List Int} (nd : s.Nodup)
    {p : List Pt} (h : Hits b s p) : 3 * cost b s ≤ 2*b*p.length := by
  have cap : cost b (p.map Prod.fst) + cost b (p.map Prod.snd) +
      cost b (p.map (z b)) ≤ 2*b*p.length := by
    clear h
    induction p with
    | nil => simp [cost]
    | cons a p ih =>
      simp only [cost, List.map_cons, List.sum_cons, List.length_cons,
        Int.natCast_add, Int.natCast_one, Int.mul_add, Int.mul_one] at *
      unfold w z at *
      omega
  have := mono b nd h.1
  have := mono b nd h.2.1
  have := mono b nd h.2.2
  omega

def Good (b : Int) (s : List Int) (k : Nat) :=
  s.Nodup ∧ cost b s = 2*b*k ∧ ∃ p, Hits b s p ∧ p.length = 3*k

theorem step {b : Int} {s : List Int} {k : Nat} (g : Good b s k)
    (x y : Int) {t : List Int} (sub : t ⊆ [x,y,b-x-y])
    (nd : (t ++ s).Nodup) (c : cost b t = 2*b) :
    Good b (t ++ s) (k+1) := by
  obtain ⟨_,eq,p,⟨h₁,h₂,h₃⟩,len⟩ := g
  let u := b-x-y
  refine ⟨nd, ?_, (x,y)::(y,u)::(u,x)::p, ?_, by simp; omega⟩
  · simp [cost, List.sum_append, Int.mul_add] at c eq ⊢
    omega
  · have e : b-y-u = x := by dsimp [u]; omega
    have f : b-u-x = y := by dsimp [u]; omega
    simp only [Hits, List.append_subset, List.map_cons, z, e, f]
    simp only [List.subset_def, List.mem_cons, List.not_mem_nil] at *
    grind

def core (b : Int) : Nat → List Int
  | 0 => []
  | i+1 => [2*(i:Int)+1,2*(i:Int)+2,b-4*i-3] ++ core b i

def levels (b : Int) (n : Nat) : Nat → List Int
  | 0 => core b n
  | j+1 => [-2*(j:Int)-1,-2*(j:Int)-2] ++ levels b n j

theorem base (b : Int) (n : Nat) (h : 6*(n:Int) ≤ b) :
    Good b (core b n) n ∧
    ∀ a ∈ core b n, 0 < a ∧ (a ≤ 2*(n:Int) ∨ b-4*n < a) := by
  induction n with
  | zero => simp [core, Good, cost, Hits]
  | succ i ih =>
    obtain ⟨g,r⟩ := ih (by omega)
    rw [core]
    constructor
    · apply step g (2*i+1) (2*i+2)
      · simp [List.cons_subset]; omega
      · have := g.1
        simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons]
        grind
      · simp [cost,w]; omega
    · simp only [List.mem_append,List.mem_cons,List.not_mem_nil]
      grind

theorem family (b : Int) (n m : Nat) (h : 6*(n:Int) ≤ b) :
    Good b (levels b n m) (n+m) ∧
    ∀ a ∈ levels b n m, -2*(m:Int) ≤ a := by
  induction m with
  | zero =>
    obtain ⟨g,r⟩ := base b n h
    simp only [levels, Nat.add_zero]
    exact ⟨g, by intro a ha; have := r a ha; omega⟩
  | succ j ih =>
    obtain ⟨g,r⟩ := ih
    rw [levels]
    constructor
    · apply step g (-2*j-1) (-2*j-2)
      · simp [List.cons_subset]
      · have := g.1
        simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons]
        grind
      · simp [cost,w]; omega
    · simp only [List.mem_append,List.mem_cons,List.not_mem_nil]
      grind

theorem sharp (b : Int) (n m : Nat) (hb : 0 < b) (h : 6*(n:Int) ≤ b) :
    (∀ p, Hits b (levels b n m) p → 3*(n+m) ≤ p.length) ∧
    ∃ p, Hits b (levels b n m) p ∧ p.length = 3*(n+m) := by
  obtain ⟨nd,eq,sol⟩ := (family b n m h).1
  refine ⟨fun p hp => ?_, sol⟩
  have l := lower hb nd hp
  rw [eq, ← Int.mul_assoc, Int.mul_comm 3, Int.mul_assoc] at l
  have := Int.le_of_mul_le_mul_left l (by omega)
  omega
