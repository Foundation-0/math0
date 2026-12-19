-- TripartiteFrustration.lean
import Init
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

-- Even triples, normalized pages and switching costs
abbrev X := Fin 4
abbrev P := X × Bool × Bool
def e (x y : X) := (x == y).toNat
def row (z x : X) (u : Bool) := if u then 1 + 2*e z x else 2 - 2*e z x
def page (p : P) (x : X) (u v : Bool) :=
  let d := row p.1 x false + (p.2.1 ^^ u).toNat + (p.2.2 ^^ v).toNat
  min d (5-d)
def S (l : List P) (f : P → Nat) := (l.map f).sum
def C (z w : X) (l : List P) (x : X) (u v : Bool) :=
  row z x u + row w x v + S l (fun p => page p x u v)
def bit (i : Bool) (p : P) := (if i then p.2.1 else p.2.2).toNat
def N (l : List P) (x : X) := S l (fun p => e p.1 x)
def H (l : List P) (i : Bool) := S l (bit i)
def G (l : List P) (i : Bool) (x : X) := S l (fun p => e p.1 x * bit i p)
def sum4 (f : X → Nat) := f 0 + f 1 + f 2 + f 3
variable (z w : X) (l : List P) (t : Nat)

-- Sums over the four switches and over pairs of switches
theorem mass : sum4 (N l) = l.length := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have h : ∀ a : X, sum4 (e a) = 1 := by decide +kernel
    have := h p.1
    simp only [sum4,N,S,List.map_cons,List.sum_cons,List.length_cons] at *
    omega
theorem localCount (x : X) (i : Bool) :
    G l i x ≤ N l x ∧
    C z w l x true true + C z w l x i (!i) + 3*G l i x =
      5 + 3*l.length + 4*e (if i then z else w) x + H l i ∧
    C z w l x false false + C z w l x true false +
      C z w l x false true + C z w l x true true + 3*N l x = 12 + 7*l.length := by
  induction l with
  | nil => revert z w x i; decide +kernel
  | cons p l ih =>
    have h : ∀ (a : X) (b c : Bool) (y : X) (j : Bool),
        let q : P := (a,b,c)
        let f := page q y
        e a y * bit j q ≤ e a y ∧
        f true true + f j (!j) + 3*(e a y * bit j q) = 3 + bit j q ∧
        f false false + f true false + f false true + f true true + 3*e a y = 7 := by
      decide +kernel
    obtain ⟨a,b,c⟩ := p
    have := h a b c x i
    simp only [C,G,H,N,S,List.map_cons,List.sum_cons,List.length_cons] at *
    omega
theorem diagonal :
    sum4 (fun x => C z w l x true true) ≤ 12 + 5*l.length + 2*(H l true + H l false) := by
  induction l with
  | nil => revert z w; decide +kernel
  | cons p l ih =>
    have h : ∀ (a : X) (b c : Bool), sum4 (fun x => page (a,b,c) x true true)
        ≤ 5 + 2*(bit true (a,b,c) + bit false (a,b,c)) := by decide +kernel
    obtain ⟨a,b,c⟩ := p
    have := h a b c
    simp only [sum4,C,H,S,List.map_cons,List.sum_cons,List.length_cons] at *
    omega
theorem order4 (f : X → Nat) (a : X) :
    ∃ b c d : X, e a b = 0 ∧ sum4 f = f a + f b + f c + f d ∧
      f c ≤ f b ∧ f d ≤ f b := by
  have aux (x y z : X) (h : e a x = 0 ∧ e a y = 0 ∧ e a z = 0)
      (s : sum4 f = f a + f x + f y + f z) :
      ∃ b c d : X, e a b = 0 ∧ sum4 f = f a + f b + f c + f d ∧
        f c ≤ f b ∧ f d ≤ f b := by
    by_cases hx : f y ≤ f x ∧ f z ≤ f x
    · exact ⟨x,y,z,h.1,s,hx⟩
    by_cases hy : f z ≤ f y
    · exact ⟨y,x,z,h.2.1,by omega,by omega,hy⟩
    exact ⟨z,x,y,h.2.2,by omega,by omega,by omega⟩
  have ha : ∀ i : X, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases ha a with rfl|rfl|rfl|rfl
  · exact aux 1 2 3 (by decide) rfl
  · exact aux 0 2 3 (by decide) (by unfold sum4; omega)
  · exact aux 0 1 3 (by decide) (by unfold sum4; omega)
  · exact aux 0 1 2 (by decide) (by unfold sum4; omega)

def Safe := ∀ x u v, t ≤ C z w l x u v
theorem bounds (s : Safe z w l t) (i : Bool) :
    4*t + 3*((l.length+3)/4) ≤ 12 + 7*l.length ∧
    (l.length % 16 = 0 → 4*t + 3*((l.length+3)/4) < 12 + 7*l.length) ∧
    (l.length = 6 → 12 ≤ t → H l i = 1) := by
  let a := if i then z else w
  have h (x : X) :
      G l i x ≤ N l x ∧
      2*t + 3*G l i x ≤ 5 + 3*l.length + 4*e a x + H l i ∧
      5 + 3*l.length + 4*e a x + H l i + 2*t + 3*N l x ≤
        12 + 7*l.length + 3*G l i x := by
    have r := localCount z w l x i
    have h₁ := s x true true
    have h₂ := s x false false
    have h₃ := s x true false
    have h₄ := s x false true
    unfold a
    cases i <;> simp only [Bool.not_true,Bool.not_false] at * <;> omega
  obtain ⟨b,c,d,hb,hs,hc,hd⟩ := order4 (N l) a
  rw [mass] at hs
  have ha : e a a = 1 := by simp [e]
  have A := h a
  have B := h b
  rw [ha] at A
  rw [hb] at B
  have big : (l.length+3)/4 ≤ N l a ∨ (l.length+3)/4 ≤ N l b := by omega
  refine ⟨by rcases big with h₀|h₀ <;> omega, ?_, ?_⟩
  · intro he
    apply Nat.lt_of_not_ge
    intro hf
    have hn : N l a = N l b := by omega
    omega
  · intro hm ht
    have h₁ : H l i ≤ 3 := by omega
    have h₂ : N l b = 2 := by omega
    omega

def value (m : Nat) :=
  min (1+2*m) ((12+7*m-3*((m+3)/4)-(if m%16 = 0 ∨ m = 6 then 1 else 0))/4)
theorem upper (s : Safe z w l t) : t ≤ value l.length := by
  have small : t ≤ 1+2*l.length := by
    have h (x : X) (u v : Bool) : S l (fun p => page p x u v) ≤ 2*l.length := by
      clear s
      induction l with
      | nil => exact Nat.le_refl 0
      | cons p l ih =>
        have hp : page p x u v ≤ 2 := by unfold page; dsimp; omega
        simp only [S,List.map_cons,List.sum_cons,List.length_cons] at *
        omega
    have core : ∀ a b : X, ∃ v : Bool, row a a false + row b a v ≤ 1 := by decide
    obtain ⟨v,hv⟩ := core z w
    exact Nat.le_trans (s z false v) (Nat.add_le_add hv (h z false v))
  have A := bounds z w l t s true
  have six (hm : l.length = 6) : t < 12 := by
    apply Nat.lt_of_not_ge
    intro ht
    have r := diagonal z w l
    rw [A.2.2 hm ht,(bounds z w l t s false).2.2 hm ht] at r
    dsimp only [sum4] at r
    have := s 0 true true
    have := s 1 true true
    have := s 2 true true
    have := s 3 true true
    omega
  unfold value
  split <;> omega
def formula (m : Nat) :=
  (48+25*m)/16 - (if m%16 = 0 ∨ m%16 = 2 ∨ m%16 = 9 ∨ m%16 = 13 then 1 else 0)
    - (if m = 0 ∨ m = 1 ∨ m = 6 then 1 else 0)
theorem step (m : Nat) (h : ¬m < 23) : value m = value (m-16) + 25 := by
  unfold value; split <;> split <;> omega
theorem residue (m : Nat) : value m = formula m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h : m < 23
    · exact (show ∀ n : Fin 23, value n.val = formula n.val by decide +kernel) ⟨m,h⟩
    rw [step m h, ih (m-16) (by omega)]
    unfold formula
    rw [show (m-16)%16 = m%16 by omega]
    split <;> split <;> split <;> omega

-- Matching signings
def decode (n : Nat) : P := (⟨n%4,by omega⟩, n.testBit 2, n.testBit 3)
def seeds : List (List Nat) :=
  [[],[2],[2,3],[2,3,4],[2,3,4,9],[1,2,4,4,6],
   [0,2,2,3,3,4],[1,2,3,4,4,6,7],[1,2,3,4,4,6,7,13],
   [0,1,2,2,3,4,4,5,6],[0,1,2,2,3,4,4,5,6,9],
   [1,2,3,5,6,7,9,10,11,12,12],[0,1,2,2,3,3,4,4,5,6,7,9],
   [0,1,2,2,2,3,3,4,4,5,6,6,7],[0,1,1,2,2,3,4,4,4,5,6,6,7,13],
   [0,1,2,2,3,3,4,4,5,6,8,9,9,10,15],
   [0,0,1,1,2,2,2,3,4,4,4,5,5,6,6,9],
   [0,1,2,2,3,3,4,4,5,6,6,7,9,9,10,12,15],
   [0,0,1,1,2,2,2,3,3,4,4,4,5,5,6,6,7,9],
   [0,1,1,2,2,3,3,4,4,4,5,6,6,7,8,9,10,13,15],
   [0,1,2,2,3,3,4,4,5,6,7,8,9,9,10,11,12,13,14,15],
   [0,0,1,1,2,2,2,3,3,4,4,4,5,5,6,6,8,9,9,10,15],
   [0,1,2,2,3,3,4,4,5,6,6,7,7,9,9,10,11,12,12,13,14,15]]
def base (n : Nat) := (seeds[n]?.getD []).map decode
def block := (List.range 16).map decode
theorem lower (m : Nat) : ∃ w l, List.length l = m ∧ Safe 0 w l (value m) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h : m < 23
    · have small : ∀ n : Fin 23, (base n.val).length = n.val ∧
          Safe 0 (if n.val = 11 then 0 else 1) (base n.val) (value n.val) := by
        unfold Safe
        decide +kernel
      exact ⟨_,_,small ⟨m,h⟩⟩
    obtain ⟨w,l,hl,hs⟩ := ih (m-16) (by omega)
    refine ⟨w,block ++ l,?_,?_⟩
    · rw [List.length_append,show block.length = 16 by decide]; omega
    intro x u v
    have add : ∀ y a b, S block (fun p => page p y a b) = 25 := by decide +kernel
    have eqn := step m h
    have hx := hs x u v
    have hb := add x u v
    simp only [C,S,List.map_append,List.sum_append] at hx hb ⊢
    omega

-- Arbitrary signs, with independent minimization at each page
abbrev B := X × Bool
abbrev R := P × Bool
def edges (z : B) (u : Bool) :=
  let a := z.1.val.testBit 0
  let b := z.1.val.testBit 1
  let c := z.2 ^^ u
  (a ^^ c, b ^^ c, a ^^ b ^^ c)
theorem allTriples : ∀ i j k : Bool, ∃ z : X, ∃ h, edges (z,h) false = (i,j,k) := by
  decide +kernel
def dist (z x : B) (u : Bool) :=
  let a := edges z u
  let b := edges x false
  (a.1 ^^ b.1).toNat + (a.2.1 ^^ b.2.1).toNat + (a.2.2 ^^ b.2.2).toNat
def leaf (r : R) (x : B) (u v : Bool) :=
  let f (k : Bool) := dist (r.1.1,r.2) x k + (r.1.2.1 ^^ u ^^ k).toNat +
    (r.1.2.2 ^^ v ^^ k).toNat
  min (f false) (f true)
def cost (a b : B) (rs : List R) (x : B) (u v : Bool) :=
  dist a x u + dist b x v + (rs.map (fun r => leaf r x u v)).sum
def norm (a b : Bool) (r : R) : P :=
  (r.1.1, r.1.2.1 ^^ r.2 ^^ a, r.1.2.2 ^^ r.2 ^^ b)
theorem reduceCost (a b x : B) (rs : List R) (u v : Bool) :
    cost a b rs x u v = C a.1 b.1 (rs.map (norm a.2 b.2)) x.1
      (u ^^ x.2 ^^ a.2) (v ^^ x.2 ^^ b.2) := by
  have d (y : B) (i : Bool) : dist y x i = row y.1 x.1 (i ^^ x.2 ^^ y.2) := by
    obtain ⟨z,s⟩ := y
    obtain ⟨w,h⟩ := x
    revert z s w h i
    decide +kernel
  have p (r : R) : leaf r x u v = page (norm a.2 b.2 r) x.1
      (u ^^ x.2 ^^ a.2) (v ^^ x.2 ^^ b.2) := by
    unfold leaf page
    dsimp only [norm]
    rw [d,d]
    generalize r.1.1 = y, x.1 = z, r.1.2.1 = i, r.1.2.2 = j, r.2 = k,
      x.2 = g, a.2 = s, b.2 = h
    unfold row
    have en : e y z = 0 ∨ e y z = 1 := by unfold e; cases y == z <;> decide
    generalize e y z = n at *
    rcases en with rfl|rfl <;> revert i j k u v g s h <;> decide +kernel
  simp only [cost,C,S,d,List.map_map,Function.comp_def,p]
def feasible (m t : Nat) :=
  ∃ (a b : B) (rs : List R), rs.length = m ∧ ∀ x u v, t ≤ cost a b rs x u v
theorem tripartite (m t : Nat) : feasible m t ↔ t ≤ formula m := by
  rw [← residue]
  constructor
  · rintro ⟨a,b,rs,rfl,h⟩
    have hs : Safe a.1 b.1 (rs.map (norm a.2 b.2)) t := by
      intro x u v
      have hh := h (x,false) (u ^^ a.2) (v ^^ b.2)
      simpa only [reduceCost,Bool.xor_false,Bool.xor_assoc,Bool.xor_self] using hh
    simpa only [List.length_map] using upper _ _ _ _ hs
  · intro ht
    obtain ⟨y,L,hl,hs⟩ := lower m
    refine ⟨(0,false),(y,false),L.map (fun p => (p,false)),by simp [hl],?_⟩
    intro x u v
    have hL : (L.map (fun p => (p,false))).map (norm false false) = L := by
      have he : (norm false false ∘ fun p => (p,false)) = id := by
        funext p
        simp [norm]
      rw [List.map_map,he,List.map_id]
    rw [reduceCost]
    simp only [hL,Bool.xor_false]
    exact Nat.le_trans ht (hs _ _ _)
#print axioms tripartite
