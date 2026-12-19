import Init
set_option maxHeartbeats 1200000
namespace Poles
abbrev Q := Rat
abbrev Data := Q → Nat → Nat → Nat → Q
structure I where
  p : Q
  n : Nat
  u : Nat
def I.s (i : I) : I := ⟨i.p,i.n+1,i.u⟩
def H (R : Data) (i j : I) : Q :=
  if i.p = j.p then R i.p (i.n+j.n) i.u j.u else 0

inductive Span {X Y : Type} (g : X → Y → Q) : (Y → Q) → Prop
  | row (x : X) : Span g (g x)
  | zero : Span g (fun _ => 0)
  | lin {v w} (a b : Q) : Span g v → Span g w →
      Span g (fun j => a*v j + b*w j)

def Fits {X Y : Type} (K : X → Y → Q) (r : Nat) :=
  ∃ g : Fin r → Y → Q, ∀ x, Span g (K x)

variable {Z : Type} {R : Data} {L r : Nat}
theorem pull {X Y : Type} {K : Z → Z → Q} (h : Fits K r)
    (f : X → Z) (g : Y → Z) : Fits (fun i j => K (f i) (g j)) r := by
  obtain ⟨b,hb⟩ := h
  refine ⟨fun k j => b k (g j), ?_⟩
  have aux (v : Z → Q) (hv : Span b v) :
      Span (fun k j => b k (g j)) (fun j => v (g j)) := by
    induction hv with
    | row x => exact .row x
    | zero => exact .zero
    | lin a c _ _ ih ik => exact .lin a c ih ik
  exact fun i => aux _ (hb (f i))

structure Jet (Z : Type) (R : Data) (L : Nat) where
  d : Q → Z → Z → Q
  e : Z → Z → Q
  sym : ∀ p x y, d p x y = d p y x
  es : ∀ x y, e x y = e y x
  aff : ∀ p q x y, d p x y - d q x y = (p-q)*e x y
  v : I → Z
  w : Q → Nat → Nat → Z
  b : Q → Nat → Z → Q
  c : Q → Nat → Z → Q
  tail : ∀ (i : I) z, L ≤ i.n → e (v i) z = 0
  neg : ∀ (i : I) z, d i.p (v i) z = -e (v i.s) z
  reg : ∀ p u n z, d p (w p u (n+2)) z = -e (w p u (n+1)) z
  constEq : ∀ p u z, b p u z = d p (w p u 0) z + e (v ⟨p,0,u⟩) z
  linEq : ∀ p u z, c p u z = d p (w p u 1) z + e (w p u 0) z
  out : ∀ (j : I) u, R j.p j.n u j.u = b j.p u (v j) + c j.p u (v j.s)

variable (J : Jet Z R L)
theorem moveD (j : I) (z : Z) : J.d j.p z (J.v j) = -J.e z (J.v j.s) := by
  rw [J.sym, J.neg, J.es]

theorem regular (t : Nat) (j : I) (h : L ≤ j.n+t) (u n : Nat) :
    J.e (J.w j.p u (n+1)) (J.v j) = 0 := by
  induction t generalizing j n with
  | zero => rw [J.es, J.tail j _ (by omega)]
  | succ t ih =>
    have a := J.reg j.p u n (J.v j)
    rw [moveD J j] at a
    have b := ih j.s (by simp only [I.s]; omega) (n+1)
    change J.e (J.w j.p u (n+2)) (J.v j.s) = 0 at b
    rw [b] at a
    grind only

theorem apart (t : Nat) (i j : I) (h : 2*L ≤ i.n+j.n+t) (ne : i.p ≠ j.p) :
    J.e (J.v i) (J.v j) = 0 := by
  induction t generalizing i j with
  | zero =>
    by_cases a : L ≤ i.n
    · exact J.tail i _ a
    · rw [J.es, J.tail j _ (by omega)]
  | succ t ih =>
    have a := ih i.s j (by simp only [I.s]; omega) ne
    have b := ih i j.s (by simp only [I.s]; omega) ne
    have c := J.aff i.p j.p (J.v i) (J.v j)
    rw [J.neg, moveD J j, a, b] at c
    grind

theorem gram (i j : I) : J.e (J.v i) (J.v j) = H R i j := by
  unfold H
  split
  next eq =>
    obtain ⟨p,n,u⟩ := i
    change p = j.p at eq
    subst p
    change J.e (J.v ⟨j.p,n,u⟩) (J.v j) = R j.p (n+j.n) u j.u
    induction n generalizing j with
    | zero =>
      rw [Nat.zero_add, J.out, J.constEq, J.linEq, moveD J j]
      have a := moveD J j.s (J.w j.p u 1)
      have b := regular J L j.s.s (by omega) u 0
      change J.e (J.w j.p u 1) (J.v j.s.s) = 0 at b
      rw [b] at a
      change J.d j.p _ _ = _ at a
      rw [a]
      grind only
    | succ n ih =>
      have a := J.neg ⟨j.p,n,u⟩ (J.v j)
      change J.d j.p _ _ = -J.e (J.v ⟨j.p,n+1,u⟩) (J.v j) at a
      have b := ih j.s
      change J.e (J.v ⟨j.p,n,u⟩) (J.v j.s) = R j.p (n+j.s.n) u j.u at b
      rw [moveD J j, b] at a
      rw [show n+1+j.n = n+j.s.n by simp only [I.s]; omega]
      grind only
  next ne => exact apart J (2*L) i j (by omega) ne

theorem obstruction (h : Fits J.e r) : Fits (H R) r := by
  rw [show H R = fun i j => J.e (J.v i) (J.v j) from
    funext fun i => funext fun j => (gram J i j).symm]
  exact pull h J.v J.v

abbrev V := I → Q
def D (x : Q) (v : V) (j : I) := (x-j.p)*v j - v j.s
def W (R : Data) (x : Q) : Nat → I → V
  | 0, _ => fun _ => 0
  | n+1, i => fun j => (x-i.p)⁻¹ * H R i j + (x-i.p)⁻¹ * W R x n i.s j

theorem inside (x : Q) (n : Nat) (i : I) : Span (H R) (W R x n i) := by
  induction n generalizing i with
  | zero => exact .zero
  | succ n ih => exact .lin _ _ (.row i) (ih i.s)

theorem bal (x : Q) (i j : I) :
    D x (H R i) j = (x-i.p)*H R i j - H R i.s j := by
  by_cases h : i.p = j.p
  · simp only [D,H,I.s,h,show i.n+1+j.n = i.n+(j.n+1) by omega]
  · simp [D,H,I.s,h]

def Sym (R : Data) := ∀ p n u v, R p n u v = R p n v u
theorem symH (s : Sym R) (i j : I) : H R i j = H R j i := by
  by_cases h : i.p = j.p
  · simp only [H,h,Nat.add_comm i.n j.n]
    exact s _ _ _ _
  · simp [H,h,Ne.symm h]

theorem symmetric (s : Sym R) (x : Q) (i j : I) :
    D x (H R i) j = D x (H R j) i := by
  rw [bal, symH s i j, symH s i.s j]
  rfl

def Bound (R : Data) (L : Nat) := ∀ p n u v, L ≤ n → R p n u v = 0
def Off (R : Data) (x : Q) := ∀ n u v, R x n u v = 0

theorem solve (b : Bound R L) {x : Q} (o : Off R x)
    (n : Nat) (i : I) (h : L ≤ i.n+n) (j : I) :
    D x (W R x n i) j = H R i j := by
  induction n generalizing i with
  | zero => simp [D,W,H,Rat.sub_self,b i.p (i.n+j.n) i.u j.u (by omega)]
  | succ n ih =>
    have a := ih i.s (by simp only [I.s]; omega)
    have c := bal (R := R) x i j
    unfold D at a c ⊢
    simp only [W]
    by_cases e : x = i.p
    · subst x
      unfold Off at o
      simp [H,o,Rat.sub_self,Rat.add_zero]
    · have m := Rat.inv_mul_cancel (x-i.p) (by grind)
      grind only

theorem kernel (b : Bound R L) {x : Q} (o : Off R x) {v : V}
    (hv : Span (H R) v) (z : ∀ j, D x v j = 0) : ∀ j, v j = 0 := by
  have stop (j : I) (h : L ≤ j.n ∨ x = j.p) : v j = 0 := by
    clear z
    induction hv with
    | zero => rfl
    | lin a c _ _ ih ik => simp only [ih,ik,Rat.mul_zero,Rat.zero_add]
    | row i =>
      unfold H
      split
      next e =>
        rcases h with h | h
        · exact b _ _ _ _ (by omega)
        · rw [e,← h]; exact o _ _ _
      next => rfl
  have aux (n : Nat) (j : I) (h : L ≤ j.n+n) : v j = 0 := by
    induction n generalizing j with
    | zero => exact stop j (.inl (by omega))
    | succ n ih =>
      by_cases e : x = j.p
      · exact stop j (.inr e)
      have a := z j
      unfold D at a
      rw [ih j.s (by simp only [I.s]; omega)] at a
      grind
  exact fun j => aux L j (by omega)


theorem absent (b : Bound R L) (i : I) (h : L ≤ i.n) (j : I) :
    H R i j = 0 := by
  simp [H,b i.p (i.n+j.n) i.u j.u (by omega)]

-- At each pole use its projected input. Other summands are regular there.
def localModel (s : Sym R) (b : Bound R L) : Jet I R L where
  d x i := D x (H R i)
  e := H R
  sym := symmetric s
  es := symH s
  aff := by intros; unfold D; grind only
  v := id
  w p u _ := ⟨p,L,u⟩
  b p u := H R ⟨p,0,u⟩
  c _ _ _ := 0
  tail := fun i j h => absent b i h j
  neg := by
    intro i j
    change D i.p (H R i) j = -H R i.s j
    rw [bal]
    grind only
  reg := by
    intro p u n z
    simp [D,Rat.sub_self,absent b (⟨p,L,u⟩ : I) (Nat.le_refl L)]
  constEq := by
    intro p u z
    simp [D,Rat.sub_self,absent b (⟨p,L,u⟩ : I) (Nat.le_refl L),Rat.zero_add]
  linEq := by
    intro p u z
    simp [D,Rat.sub_self,absent b (⟨p,L,u⟩ : I) (Nat.le_refl L),Rat.zero_add]
  out := by
    intro j u
    simp [H,Rat.add_zero]

def Budget (R : Data) (r : Nat) :=
  ∃ (Z : Type) (l : Nat) (A : Jet Z R l), Fits A.e r

theorem exact_budget (s : Sym R) (b : Bound R L) :
    Budget R r ↔ Fits (H R) r := by
  constructor
  · rintro ⟨_,_,A,h⟩
    exact obstruction A h
  · exact fun h => ⟨I,L,localModel s b,h⟩

def layer (R : Data) (p : Q) (t : Nat) : Data :=
  fun q n u v => if q = p then R q (n+t) u v else 0

def shift (p : Q) (t : Nat) (v : V) : V :=
  fun j => if j.p = p then v ⟨j.p,j.n+t,j.u⟩ else 0

theorem successive (p : Q) (t : Nat) (v : V) :
    shift p (t+1) v = shift p 1 (shift p t v) := by
  funext j
  by_cases h : j.p = p
  · simp [shift,h,show j.n+(t+1) = j.n+1+t by omega]
  · simp [shift,h]

theorem layer_row (p : Q) (t : Nat) (i : I) :
    H (layer R p t) i = shift p t (H R i) := by
  funext j
  by_cases h : i.p = j.p
  · simp [H,layer,shift,h,Nat.add_assoc]
  · simp [H,shift,h]

theorem profile (s : Sym R) (b : Bound R L) (p : Q) (t : Nat) :
    Budget (layer R p t) r ↔
    Fits (fun i => shift p t (H R i)) r := by
  have hs : Sym (layer R p t) := by
    intro q n u v
    unfold layer
    rw [s q (n+t) u v]
  have hb : Bound (layer R p t) L := by
    intro q n u v h
    simp [layer,b q (n+t) u v (by omega)]
  rw [exact_budget hs hb]
  exact Iff.of_eq (congrArg (fun K : I → V => Fits K r)
    (funext fun i => layer_row (R := R) p t i))

theorem dimension (h : Fits (H R) r) :
    ∃ g : Fin r → V, ∀ v, Span (H R) v → Span g v := by
  obtain ⟨g,hg⟩ := h
  refine ⟨g,?_⟩
  intro v hv
  induction hv with
  | row i => exact hg i
  | zero => exact .zero
  | lin a b _ _ ih ik => exact .lin a b ih ik

theorem closed (x : Q) {v : V} (hv : Span (H R) v) :
    Span (H R) (D x v) := by
  induction hv with
  | row i =>
    have eq : D x (H R i) = fun j =>
        (x-i.p)*H R i j + (-1)*H R i.s j := by
      funext j
      rw [bal]
      grind only
    rw [eq]
    exact .lin _ _ (.row i) (.row i.s)
  | zero =>
    have eq : D x (fun _ => 0) = fun _ => 0 := by
      funext j
      simp [D,Rat.sub_self]
    rw [eq]
    exact .zero
  | @lin f g a b _ _ ih ik =>
    have eq : D x (fun j => a*f j+b*g j) =
        fun j => a*D x f j + b*D x g j := by
      funext j
      unfold D
      grind only
    rw [eq]
    exact .lin a b ih ik

def input (R : Data) (u : Nat) : List Q → V
  | [] => fun _ => 0
  | p::ps => fun j => H R ⟨p,0,u⟩ j + input R u ps j

def lift (R : Data) (x : Q) (L u : Nat) : List Q → V
  | [] => fun _ => 0
  | p::ps => fun j => W R x L ⟨p,0,u⟩ j + lift R x L u ps j

def readout (v : V) (w : Nat) : List Q → Q
  | [] => 0
  | p::ps => v ⟨p,0,w⟩ + readout v w ps

def part (R : Data) (x p : Q) (u w : Nat) : Nat → Nat → Q
  | 0, _ => 0
  | t+1, n => (x-p)⁻¹ * R p n u w + (x-p)⁻¹ * part R x p u w t (n+1)

def response (R : Data) (x : Q) (L u w : Nat) : List Q → Q
  | [] => 0
  | p::ps => part R x p u w L 0 + response R x L u w ps

theorem entry (R : Data) (x p q : Q) (u w t n : Nat) :
    W R x t ⟨p,n,u⟩ ⟨q,0,w⟩ =
      if p = q then part R x p u w t n else 0 := by
  induction t generalizing n with
  | zero => simp [W,part]
  | succ t ih =>
    by_cases e : p = q
    · subst q
      simp [W,I.s,H,ih,part]
    · simp [W,I.s,H,e,ih,Rat.add_zero]

theorem atPole (R : Data) (x q : Q) (t u w : Nat)
    (ps : List Q) (nd : ps.Nodup) :
    lift R x t u ps ⟨q,0,w⟩ =
      if q ∈ ps then part R x q u w t 0 else 0 := by
  induction ps with
  | nil => simp [lift]
  | cons p ps ih =>
    obtain ⟨hp,hs⟩ := List.nodup_cons.mp nd
    simp only [lift,entry,ih hs,List.mem_cons]
    by_cases e : p = q
    · subst p
      simp [hp,Rat.add_zero]
    · simp [e,Ne.symm e,Rat.zero_add]

theorem schur (b : Bound R L) {x : Q} (o : Off R x)
    (u w : Nat) (ps : List Q) (nd : ps.Nodup) :
    Span (H R) (lift R x L u ps) ∧
    D x (lift R x L u ps) = input R u ps ∧
    readout (lift R x L u ps) w ps = response R x L u w ps := by
  have state (l : List Q) : Span (H R) (lift R x L u l) := by
    induction l with
    | nil => exact .zero
    | cons p l ih =>
      have a := Span.lin 1 1 (inside (R := R) x L ⟨p,0,u⟩) ih
      simpa only [Rat.one_mul,lift] using a
  have eqn (l : List Q) (j : I) : D x (lift R x L u l) j = input R u l j := by
    induction l with
    | nil => simp [D,lift,input,Rat.sub_self]
    | cons p l ih =>
      have a := solve b o L ⟨p,0,u⟩ (by simp) j
      unfold D at a ih ⊢
      simp only [lift,input]
      grind only
  have value (l : List Q) (sub : ∀ p ∈ l, p ∈ ps) :
      readout (lift R x L u ps) w l = response R x L u w l := by
    induction l with
    | nil => rfl
    | cons p l ih =>
      rw [readout,response,atPole R x p L u w ps nd,
        ite_eq_left (sub p (by simp)),ih (fun q h => sub q (List.mem_cons_of_mem _ h))]
  exact ⟨state ps,funext (eqn ps),value ps (fun _ h => h)⟩


abbrev Vec (r : Nat) := Fin r → Q

def sum (c f : Vec r) : List (Fin r) → Q
  | [] => 0
  | i::is => c i * f i + sum c f is

def dot (c f : Vec r) := sum c f (List.finRange r)

def expand (R : Data) (a : Fin r → I) (c : Vec r) : V :=
  fun j => dot c (fun i => H R (a i) j)

structure Basis (R : Data) (a : Fin r → I) : Prop where
  range : ∀ v, Span (H R) v ↔ ∃ c, expand R a c = v
  free : ∀ c, (∀ j, expand R a c j = 0) → ∀ i, c i = 0

def matrix (R : Data) (a : Fin r → I) (x : Q) (i j : Fin r) :=
  D x (H R (a i)) (a j)

theorem act (R : Data) (a : Fin r → I) (x : Q) (c : Vec r) (j : I) :
    D x (expand R a c) j = dot c (fun i => D x (H R (a i)) j) := by
  unfold D expand dot
  generalize List.finRange r = l
  induction l with
  | nil => simp [sum,Rat.sub_self]
  | cons i l ih =>
    simp only [sum]
    grind only

theorem detect {a : Fin r → I} (s : Sym R) (f : Basis R a)
    {v : V} (h : Span (H R) v) (z : ∀ i, v (a i) = 0) (j : I) :
    v j = 0 := by
  obtain ⟨c,hc⟩ := (f.range _).mp (.row j)
  have eq : v j = dot c (fun i => v (a i)) := by
    clear z
    induction h with
    | zero =>
      unfold dot
      generalize List.finRange r = l
      induction l with
      | nil => rfl
      | cons i l ih => simp [sum,← ih,Rat.zero_add]
    | row k =>
      rw [symH s k j,← hc]
      unfold expand
      exact congrArg (dot c) (funext fun i => symH s (a i) k)
    | @lin u w b d _ _ hu hw =>
      dsimp only
      rw [hu,hw]
      unfold dot
      generalize List.finRange r = l
      induction l with
      | nil => simp [sum,Rat.add_zero]
      | cons i l ih =>
        simp only [sum]
        grind only
  rw [eq]
  unfold dot
  generalize List.finRange r = l
  induction l with
  | nil => rfl
  | cons i l ih => rw [sum,ih,z,Rat.mul_zero,Rat.zero_add]

theorem nonsingular {a : Fin r → I} (s : Sym R) (f : Basis R a)
    (b : Bound R L) {x : Q} (o : Off R x) (c : Vec r)
    (z : ∀ j, dot c (fun i => matrix R a x i j) = 0) :
    ∀ i, c i = 0 := by
  have h := (f.range (expand R a c)).mpr ⟨c,rfl⟩
  apply f.free
  apply kernel b o h
  apply detect s f (closed x h)
  intro j
  rw [act]
  exact z j

theorem observe (s : Sym R) (a : Fin r → I) (c : Vec r)
    (u : Nat) (ps : List Q) :
    readout (expand R a c) u ps = dot c (fun i => input R u ps (a i)) := by
  unfold expand dot
  generalize List.finRange r = l
  induction l with
  | nil =>
    induction ps with
    | nil => rfl
    | cons p ps ih => simp [readout,sum] at ih ⊢; rw [ih,Rat.zero_add]
  | cons i l ih =>
    simp only [sum]
    rw [← ih]
    clear ih
    induction ps with
    | nil => simp [input,readout,Rat.add_zero]
    | cons p ps ih =>
      simp only [readout,input]
      rw [symH s (a i) ⟨p,0,u⟩]
      grind only

theorem realization {a : Fin r → I} (s : Sym R) (f : Basis R a)
    (b : Bound R L) {x : Q} (o : Off R x)
    (ps : List Q) (nd : ps.Nodup) (u : Nat) :
    (∀ i j, matrix R a x i j = matrix R a x j i) ∧
    ∃ c : Vec r, (∀ j, dot c (fun i => matrix R a x i j) =
      input R u ps (a j)) ∧
      ∀ w, dot c (fun i => input R w ps (a i)) = response R x L u w ps := by
  obtain ⟨h,e,_⟩ := schur b o u u ps nd
  obtain ⟨c,hc⟩ := (f.range _).mp h
  refine ⟨fun i j => symmetric s x (a i) (a j),c,?_,?_⟩
  · intro j
    unfold matrix
    rw [← act,hc,e]
  · intro w
    rw [← observe s,hc]
    exact (schur b o u w ps nd).2.2

end Poles
