import Init
set_option maxHeartbeats 0
set_option maxRecDepth 8000
abbrev I := Fin 16
abbrev S := Fin 64
abbrev V := I → Nat
def U : List I := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
def N (i : I) : List I := [1,2,4,8,15].map fun j => Fin.ofNat 16 (i.val ^^^ j)
def wt : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x => x%2 + wt n (x/2)
def P (j i : I) := let w := wt 4 (j.val ^^^ i.val); min w (5-w)
def B (s : S) (i : I) :=
  let x := i.val
  let a := x%2
  let b := x/2%2
  let c := x/4%2
  let d := x/8
  wt 4 x + wt 6 (s.val ^^^ ((a^^^b)+2*(a^^^c)+4*(b^^^c)+8*(a^^^d)+16*(b^^^d)+32*(c^^^d)))
def C (s : S) : List I → V
  | [] => B s
  | j::p => fun i => P j i + C s p i
def sm (l : List I) (f : V) := (l.map f).sum
def D (j i : I) : Nat := if i = j then 1 else 0

theorem add (l : List I) (f g : V) :
    sm l (fun i => f i + g i) = sm l f + sm l g := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [sm, List.map_cons, List.sum_cons] at *; omega

theorem con (l : List I) (t : Nat) : sm l (fun _ => t) = l.length*t := by
  induction l with
  | nil => simp [sm]
  | cons i l ih =>
    simp only [sm, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul] at *
    omega

theorem avg (s : S) (p : List I) : sm U (C s p) = 80 + 25*p.length := by
  induction p with
  | nil => exact (show ∀ a : S, sm U (B a) = 80 by decide +kernel) s
  | cons j p ih =>
    rw [C, add, ih, List.length_cons, (show ∀ a : I, sm U (P a) = 25 by decide +kernel) j]
    omega

theorem localSum (s : S) (p : List I) (i : I) :
    sm (N i) (C s p) + 3*sm p (D i) = 20 + B s i + 8*p.length := by
  induction p with
  | nil =>
    exact (show ∀ a : S, ∀ x : I, sm (N x) (B a) + 3*sm [] (D x) =
      20 + B a x + 8*([ ] : List I).length by decide +kernel) s i
  | cons j p ih =>
    rw [C, add, List.length_cons]
    have h := (show ∀ x y : I, sm (N x) (P y) + 3*D x y = 8 by decide +kernel) i j
    simp only [sm, List.map_cons, List.sum_cons] at *
    omega

def pick (f : V) := (U.find? fun i => f i % 3 != 0).getD 0
def near (i j : I) := (0x8116 >>> (i.val ^^^ j.val))%2
def step (f : V) (j : I) : V := fun i => f i + 2 * near i j
def reject : Nat → V → Bool
  | 0, f => f (pick f) % 3 != 0
  | n+1, f => f (pick f) % 3 != 0 &&
      (N (pick f)).all fun j => reject n (step f j)

theorem hit (l : List I) (d : V) (h : sm l d ≠ 0) : ∃ j ∈ l, d j > 0 := by
  induction l with
  | nil => exact False.elim (h rfl)
  | cons i l ih =>
    by_cases e : d i = 0
    · obtain ⟨j,a,b⟩ := ih (by simpa [sm,e] using h)
      exact ⟨j,List.mem_cons_of_mem _ a,b⟩
    · exact ⟨i,by simp,by omega⟩

theorem sound (n : Nat) (f d : V) (a : sm U d ≤ n)
    (b : ∀ i, sm (N i) d % 3 = f i % 3) (h : reject n f = true) : False := by
  induction n generalizing f d <;> (
    rw [reject] at h
    have ne : f (pick f) % 3 ≠ 0 := by simp only [Bool.and_eq_true, bne_iff_ne] at h; first | exact h | exact h.1
    obtain ⟨j,hj,hp⟩ := hit (N (pick f)) d (by have := b (pick f); omega)
    let g : V := fun i => d i - D j i
    have eq (l : List I) : sm l d = sm l g + sm l (D j) := by
      rw [← add]
      congr 1
      funext i
      by_cases e : i = j
      · subst i; simp [g,D]; omega
      · simp [g,D,e]
    rw [eq, (show ∀ x : I, sm U (D x) = 1 by decide +kernel) j] at a
    try omega)
  rename_i n ih
  apply ih (step f j) g (by omega) _ (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 j hj)
  intro i
  have t := b i
  rw [eq] at t
  unfold step
  rw [show near i j = sm (N i) (D j) from
    (show ∀ x y : I, near x y = sm (N x) (D y) by decide +kernel) i j]
  omega

theorem cert : ∀ s : S, reject 3 (fun i => B s i + 1) = true ∧
    ((∀ i, B s i ≥ 3) → reject 4 (B s) = true) := by decide +kernel

def F (m : Nat) := (80+25*m)/16 -
  (if m%16 = 0 ∨ m%16 = 11 ∨ m = 4 ∨ m = 9 then 1 else 0)

theorem rigid (s : S) (p : List I) (t : Nat) (h : ∀ i, t ≤ C s p i) :
    ∃ d : V, sm U d + 16*t = 80 + 25*p.length ∧
    ∀ i, sm (N i) d + 5*t + 3*sm p (D i) = 20 + B s i + 8*p.length := by
  let d : V := fun i => C s p i - t
  have e (l : List I) : sm l (C s p) = sm l d + l.length*t := by
    rw [← con, ← add]
    congr 1
    funext i
    exact (Nat.sub_add_cancel (h i)).symm
  refine ⟨d, ?_, fun i => ?_⟩
  · have a := avg s p
    rw [e, show U.length = 16 from rfl] at a
    exact a
  · have a := localSum s p i
    rw [e, show (N i).length = 5 from rfl] at a
    exact a

theorem upper (s : S) (p : List I) (t : Nat) (h : ∀ i, t ≤ C s p i) :
    t ≤ F p.length := by
  obtain ⟨d,a,b⟩ := rigid s p t h
  unfold F
  split
  · rename_i bad
    by_cases ht : t < (80+25*p.length)/16
    · omega
    by_cases z : p.length = 4 ∨ p.length = 9
    · have q : ∀ i, B s i ≥ 3 := by intro i; have := b i; omega
      apply False.elim (sound 4 (B s) d (by omega) _ ((cert s).2 q))
      intro i
      have := b i
      have e : 5*t = 20 + 8*p.length + 3 := by omega
      have r : B s i = sm (N i) d + 3*(sm p (D i)+1) := by omega
      rw [r,Nat.add_mul_mod_self_left]
    · apply False.elim (sound 3 (fun i => B s i + 1) d (by omega) _ (cert s).1)
      intro i
      have := b i
      omega
  · omega

theorem one (s : S) (p : List I) (t : Nat) (h : ∀ i, t ≤ C s p i)
    (e : 80 + 25*p.length = 16*t + 1) : s = 0 ∧ p.length ≥ 25 := by
  obtain ⟨d,a,b⟩ := rigid s p t h
  have u : ∀ i, sm (N i) d % 3 = B s i % 3 := by
    intro i
    have := b i
    have r : sm (N i) d + 3*(sm p (D i)+1) = B s i + 3*(p.length/16) := by omega
    have v := congrArg (fun x => x%3) r
    simpa only [Nat.add_mul_mod_self_left] using v
  have z : s = 0 := by
    apply Classical.byContradiction
    intro hs
    exact sound 1 (B s) d (by omega) u
      ((show ∀ y : S, y ≠ 0 → reject 1 (B y) = true by decide +kernel) s hs)
  subst s
  have v := b 0
  rw [show B 0 0 = 0 from rfl] at v
  exact ⟨rfl,by omega⟩

def seed : Nat → S × List I
  | 0 => (63,[])
  | 1 => (63,[15])
  | 2 => (63,[15,15])
  | 3 => (63,[15,15,15])
  | 4 => (31,[7,9,15,15])
  | 5 => (25,[5,6,11,11,15])
  | 6 => (63,[0,7,11,13,15,15])
  | 7 => (31,[4,6,7,11,15,15,15])
  | 8 => (63,[1,3,4,6,13,15,15,15])
  | 9 => (45,[3,6,6,11,12,13,15,15,15])
  | 10 => (43,[3,3,4,6,8,10,13,13,15,15])
  | 11 => (43,[2,3,3,4,5,6,13,13,15,15,15])
  | 12 => (49,[0,1,2,5,7,11,11,12,12,13,14,14])
  | 13 => (1,[3,5,6,7,7,9,10,11,11,12,12,13,14])
  | 14 => (60,[0,1,4,6,6,9,10,11,13,13,14,14,15,15])
  | 15 => (7,[0,3,5,6,7,7,7,8,9,10,11,12,13,14,15])
  | 20 => (0,[3,3,5,5,6,6,7,7,9,9,10,10,11,11,12,12,13,13,14,14])
  | 25 => (0,[1,2,3,3,4,5,5,6,6,7,7,8,9,9,10,10,11,11,12,12,13,13,14,14,15])
  | _ => (0,[])

theorem base : ∀ m : Fin 26, (m.val < 16 ∨ m.val = 20 ∨ m.val = 25) →
    (seed m.val).2.length = m.val ∧
    ∀ i, F m.val ≤ C (seed m.val).1 (seed m.val).2 i := by decide +kernel

theorem block (s : S) (p : List I) (i : I) : C s (U ++ p) i = 25 + C s p i := by
  have aux (l : List I) : C s (l ++ p) i = sm l (fun j => P j i) + C s p i := by
    induction l with
    | nil => simp [sm]
    | cons j l ih => simp only [List.cons_append,C,ih,sm,List.map_cons,List.sum_cons,Nat.add_assoc]
  rw [aux, (show ∀ x : I, sm U (fun j => P j x) = 25 by decide +kernel) i]

theorem lower (m : Nat) : ∃ s p, List.length p = m ∧ ∀ i, F m ≤ C s p i := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h : m < 16 ∨ m = 20 ∨ m = 25
    · exact ⟨_,_,base ⟨m,by omega⟩ h⟩
    obtain ⟨s,p,e,b⟩ := ih (m-16) (by omega)
    refine ⟨s,U ++ p,?_,fun i => ?_⟩
    · rw [List.length_append,e,show U.length = 16 from rfl]; omega
    · rw [block]
      have a := b i
      unfold F at *
      split at a <;> split <;> omega
