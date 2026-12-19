import Init
set_option maxHeartbeats 1000000
namespace Ports
abbrev Q := Rat
abbrev R := List Q
def C : R → (Q → Q) → Q → Q
  | [], _, _ => 0
  | p::ps, f, x => f p / (x-p) + C ps f x

def Grid (s p : R) :=
  s.Nodup ∧ p.Nodup ∧ s.length = p.length ∧ ∀ x ∈ s, x ∉ p

theorem frac (a b t x z : Q) (h : b ≠ t) (h1 : x ≠ t) (h2 : x ≠ b) :
    (x-a)*(z/(x-t))/(x-b) =
    ((t-a)*z/(t-b))/(x-t) + (b-a)*(z/(b-t))/(x-b) := by grind

theorem interp (s p : R) (g : Grid s p) :
    ∃ F : (Q → Q) → Q → Q, ∀ f, ∀ x ∈ s, C p (F f) x = f x := by
  induction s generalizing p with
  | nil => exact ⟨id, by simp⟩
  | cons a s ih =>
    obtain ⟨hs,hp,hl,hd⟩ := g
    cases p with
    | nil => simp at hl
    | cons b p =>
      simp only [List.nodup_cons, List.length_cons, Nat.succ.injEq] at hs hp hl
      simp only [List.mem_cons, not_or] at hd
      obtain ⟨G,H⟩ := ih p ⟨hs.2,hp.2,hl,fun x h => (hd x (.inr h)).2⟩
      let Rf := fun (f : Q → Q) x => ((x-b)*f x - (a-b)*f a)/(x-a)
      refine ⟨fun f t => if t = b then (a-b)*f a + (b-a)*C p (G (Rf f)) b
                else (t-a)*G (Rf f) t/(t-b), ?_⟩
      intro f
      let v := G (Rf f)
      let w := fun t => (t-a)*v t/(t-b)
      let u := fun t => if t = b then (a-b)*f a + (b-a)*C p v b else w t
      have decomp (l : R) (h : b ∉ l) (x : Q) (hx : x ∉ l) (hxb : x ≠ b) :
          C l u x + (b-a)*C l v b/(x-b) = (x-a)*C l v x/(x-b) := by
        induction l with
        | nil => simp [C, Rat.div_def, Rat.add_zero]
        | cons t l il =>
          simp only [List.mem_cons, not_or] at h hx
          have e := il h.2 hx.2
          have ht := h.1
          have xt := hx.1
          have hut : u t = (t-a)*v t/(t-b) := by
            dsimp [u, w]
            split
            · exact False.elim (ht (Eq.symm ‹_›))
            · rfl
          simp only [C, hut]
          have E := frac a b t x (v t) ht xt hxb
          grind only
      intro x hx
      change C (b::p) u x = f x
      obtain ⟨xb,xp⟩ := hd x (List.mem_cons.mp hx)
      have E := decomp p hp.1 x xp xb
      have hub : u b = (a-b)*f a + (b-a)*C p v b := by
        dsimp [u]
        split
        · rfl
        · contradiction
      rw [C, hub]
      rcases List.mem_cons.mp hx with rfl | h
      · grind only
      · have Hx : C p v x = ((x-b)*f x - (a-b)*f a)/(x-a) := H (Rf f) x h
        have xa : x ≠ a := by exact fun e => hs.1 (e ▸ h)
        grind only

abbrev Mat (I : Type) := I → I → Q
def Sym {I} (M : Q → Mat I) := ∀ p i j, M p i j = M p j i
def layer {I} (p : R) (N : Q → Mat I) (x : Q) (i j : I) :=
  C p (fun t => N t i j) x
def atom {I} (w : Q → Q) (u : Q → I → Q) (t : Q) (i j : I) :=
  w t * u t i * u t j

inductive Fit {I : Type} (s : R) : List R → (Q → Mat I) → Prop
  | nil {M} (h : ∀ x ∈ s, ∀ i j, M x i j = 0) : Fit s [] M
  | step {p ps M N} (w : Q → Q) (u : Q → I → Q)
      (tail : Fit s ps N)
      (h : ∀ x ∈ s, ∀ i j, M x i j = layer p (atom w u) x i j + N x i j) :
      Fit s (p::ps) M

variable {I J : Type}
def mix (T : J → (I → Q) → Q) (M : Mat I) (i j : J) :=
  T i (fun a => T j (M a))

theorem changeBasis (T : J → (I → Q) → Q)
    (lin : ∀ i (f g : I → Q) (a : Q), T i (fun k => a*f k + g k) = a*T i f + T i g)
    {s ps M} (h : Fit s ps M) :
    Fit s ps (fun x => mix T (M x)) := by
  have zero (i) : T i (fun _ => 0) = 0 := by
    have e := lin i (fun _ => 0) (fun _ => 0) 1
    simp only [Rat.one_mul, Rat.add_zero] at e
    grind only
  have add (i) (f g : I → Q) : T i (fun k => f k + g k) = T i f + T i g := by
    simpa only [Rat.one_mul] using lin i f g 1
  have mul (i) (f : I → Q) (a : Q) : T i (fun k => a*f k) = a*T i f := by
    simpa only [zero, Rat.add_zero] using lin i f (fun _ => 0) a
  have move (i) (p : R) (x) (f : Q → I → Q) :
      T i (fun k => C p (fun t => f t k) x) = C p (fun t => T i (f t)) x := by
    induction p with
    | nil => exact zero i
    | cons b p ih =>
      have d (z : Q) : z / (x-b) = (x-b)⁻¹*z := Rat.mul_comm _ _
      simp only [C, d, add, mul, ih]
  induction h with
  | nil h =>
    apply Fit.nil
    intro x hx i j
    simp only [mix, show _ = (fun _ _ => (0:Q)) from funext (fun i => funext (h x hx i)), zero]
  | @step p ps M N w u tail h ih =>
    refine Fit.step w (fun t i => T i (u t)) ih ?_
    intro x hx i j
    have he : M x = fun a b => layer p (atom w u) x a b + N x a b :=
      funext (fun a => funext (h x hx a))
    have factor (t : Q) (a : I) : w t * u t a * T j (u t) = (w t * T j (u t)) * u t a := by grind only
    have swap (t : Q) : w t * T j (u t) * T i (u t) = w t * T i (u t) * T j (u t) := by grind only
    simp only [he, mix, layer, atom, add, move, mul, factor, swap]

def sh (j : I) (r : Q) : Option I → (Option I → Q) → Q
  | none, f => r*f (some j) + f none
  | some i, f => f (some i)

def shear (j : I) (r : Q) (N : Q → Mat (Option I)) (p : Q) :=
  mix (sh j r) (N p)

def Good (l : R) (N : Q → Mat (Option I)) :=
  ∀ p ∈ l, N p none none = 0 → ∀ i j, N p i j = 0

def Often (P : Nat → Prop) := ∀ k : Nat, ∃ n : Nat, k ≤ n ∧ P n

theorem avoid {P} (hP : Often P) (a b c : Q) (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    Often (fun n => P n ∧ (n:Q)*(n*c+b)+a ≠ 0) := by
  intro m
  obtain ⟨i, mi, pi⟩ := hP m
  obtain ⟨j, ij, pj⟩ := hP (i+1)
  obtain ⟨k, jk, pk⟩ := hP (j+1)
  by_cases hi : (i:Q)*(i*c+b)+a = 0
  · by_cases hj : (j:Q)*(j*c+b)+a = 0
    · refine ⟨k,by omega,pk,?_⟩
      have x : (i:Q) ≠ j := fun eq => by have := Rat.natCast_inj.mp eq; omega
      have y : (j:Q) ≠ k := fun eq => by have := Rat.natCast_inj.mp eq; omega
      have z : (i:Q) ≠ k := fun eq => by have := Rat.natCast_inj.mp eq; omega
      grind
    · exact ⟨j,by omega,pj,hj⟩
  · exact ⟨i,mi,pi,hi⟩

theorem keep (l : R) (N : Q → Mat (Option I)) (h : Good l N) (j : I) :
    Often (fun n => Good l (shear j n N)) := by
  induction l with
  | nil => exact fun k => ⟨k,Nat.le_refl k,by simp [Good]⟩
  | cons p l ih =>
    have K := ih (fun t ht => h t (by simp [ht]))
    intro m
    by_cases e : N p none none = 0
    · have Z := h p (by simp) e
      obtain ⟨n,hn,gn⟩ := K m
      refine ⟨n,hn,fun t ht => ?_⟩
      rcases List.mem_cons.mp ht with rfl | ht
      · intro _ i b
        cases i <;> cases b <;> simp [shear, mix, sh, Z, Rat.add_zero]
      · exact gn t ht
    · obtain ⟨n,hn,gn,hm⟩ := avoid K (N p none none)
        (N p (some j) none + N p none (some j)) (N p (some j) (some j)) (.inl e) m
      refine ⟨n,hn,fun t ht => ?_⟩
      rcases List.mem_cons.mp ht with rfl | ht
      · intro E
        exfalso
        apply hm
        simp only [shear, mix, sh] at E
        grind only
      · exact gn t ht

theorem pivot (L : List (Option I)) (allL : ∀ i, i ∈ L) (W : (Q → Mat (Option I)) → Prop)
    (back : ∀ N j r, W (shear j r N) → W N) (l : R)
    (finish : ∀ N, Sym N → Good l N → W N) :
    ∀ N, Sym N → W N := by
  have sy (N : Q → Mat (Option I)) (h : Sym N) (j r) : Sym (shear j r N) := by
    intro p a b
    cases a <;> cases b <;> simp only [shear,mix,sh] <;> grind [Sym]
  induction l with
  | nil => exact fun N h => finish N h (by simp [Good])
  | cons p l ih =>
    apply ih
    intro N h g
    have done' (A : Q → Mat (Option I)) (sA : Sym A) (gA : Good l A)
        (j : I) (nz : A p none (some j) ≠ 0) : W A := by
      obtain ⟨n,_,gn,hm⟩ := avoid (keep l A gA j) (A p none none) (A p (some j) none + A p none (some j))
        (A p (some j) (some j)) (.inr (.inl (by rw [sA p (some j) none]; grind only))) 0
      apply back A j n
      apply finish _ (sy A sA _ _)
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · intro E
        exfalso
        apply hm
        simp only [shear, mix, sh] at E
        grind only
      · exact gn t ht
    by_cases z : ∃ i ∈ L, ∃ j ∈ L, N p i j ≠ 0
    case neg =>
      apply finish _ h
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact fun _ i j => Decidable.byContradiction (fun ne => z ⟨i,allL i,j,allL j,ne⟩)
      · exact g t ht
    by_cases b : N p none none = 0
    · obtain ⟨i,_,j,_,hj⟩ := z
      cases i with
      | none =>
        cases j with
        | none => contradiction
        | some j => exact done' N h g j hj
      | some i =>
        cases j with
        | none => exact done' N h g i (by rw [h]; exact hj)
        | some j =>
          obtain ⟨n,_,gn,hm⟩ := avoid (keep l N g i) (N p none (some j)) (N p (some i) (some j)) 0 (.inr (.inl hj)) 0
          apply back N i n
          apply done' _ (sy N h _ _) gn j
          simpa only [shear,mix,sh,Rat.mul_zero,Rat.zero_add] using hm
    · apply finish _ h
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact fun e => False.elim (b e)
      · exact g t ht

def D : Nat → Type
  | 0 => Empty
  | n+1 => Option (D n)

theorem enumD (n : Nat) : ∃ l : List (D n), ∀ i, i ∈ l := by
  induction n with
  | zero => exact ⟨[],fun i => nomatch (i : Empty)⟩
  | succ n ih =>
    obtain ⟨l,h⟩ := ih
    change ∃ l' : List (Option (D n)), ∀ i : Option (D n), i ∈ l'
    refine ⟨none :: l.map some,?_⟩
    intro i
    cases i <;> simp [h]

theorem peel (L : List (Option I)) (allL : ∀ i, i ∈ L) (s p : R) (ps : List R)
    (recFit : ∀ M : Q → Mat I, Sym M → Fit s ps M) (N : Q → Mat (Option I)) (h : Sym N) :
    Fit s (p::ps) (layer p N) := by
  refine pivot L allL (fun A => Fit s (p::ps) (layer p A)) ?_ p ?_ N h
  · intro A j r ha
    have u := changeBasis (sh j (-r)) (by
      intro i f g a
      cases i <;> simp only [sh] <;> grind only) ha
    have rev : (fun x => mix (sh j (-r)) (layer p (shear j r A) x)) = layer p A := by
      funext x i k
      clear ha u
      induction p with
      | nil => cases i <;> cases k <;> simp [mix,sh,layer,C,Rat.add_zero]
      | cons b l ih =>
        cases i <;> cases k <;> simp only [mix,sh,layer,C,shear] at ih ⊢ <;> grind only
    rw [rev] at u
    exact u
  · intro A sy g
    let w := fun t => (A t none none)⁻¹
    let u := fun t => A t none
    let B := fun t (i j : I) =>
      A t (some i) (some j) - atom w u t (some i) (some j)
    have sb : Sym B := by
      intro t i j
      simp only [B, atom]
      rw [sy t (some i) (some j)]
      grind only
    let pad : Option I → (I → Q) → Q := fun i f => match i with
      | none => 0
      | some a => f a
    have r := changeBasis pad (by
      intro i f v a
      cases i <;> simp [pad,Rat.add_zero]) (recFit (layer p B) (by
        intro x i j
        unfold layer
        rw [show (fun t => B t i j) = (fun t => B t j i) from funext (fun t => sb t i j)]))
    refine Fit.step w u r ?_
    intro x _ i j
    have eq (t) (ht : t ∈ p) :
        A t i j = atom w u t i j + mix pad (B t) i j := by
      by_cases e : A t none none = 0
      · have z := g t ht e
        cases i <;> cases j <;> simp [mix,pad,B,atom,u,z,Rat.add_zero,Rat.sub_self]
      · cases i <;> cases j <;> simp only [mix,pad,B,atom,u,w] <;> grind [Sym]
    have aux (l : R) (hl : ∀ t ∈ l, t ∈ p) :
        layer l A x i j = layer l (atom w u) x i j + mix pad (layer l B x) i j := by
      induction l with
      | nil => cases i <;> cases j <;> simp [mix,pad,layer,C,Rat.add_zero]
      | cons t l ih =>
        have E := eq t (hl t (by simp))
        have H := ih (fun b hb => hl b (by simp [hb]))
        cases i <;> cases j <;> simp only [layer,C,mix,pad] at E H ⊢ <;> grind only
    exact aux p (fun _ e => e)

theorem synthesis (s : R) (ps : List R) (hg : ∀ p ∈ ps, Grid s p)
    (M : Q → Mat (D ps.length)) (h : Sym M) : Fit s ps M := by
  induction ps with
  | nil =>
    apply Fit.nil
    intro x _ i
    exact nomatch (i : Empty)
  | cons p ps ih =>
    have g := hg p (by simp)
    obtain ⟨F,hF⟩ := interp s p g
    let A := fun t i j => F (fun x => M x i j) t
    have sy : Sym A := by
      intro t i j
      unfold A
      rw [show (fun x => M x i j) = (fun x => M x j i) from funext (fun x => h x i j)]
    obtain ⟨L,allL⟩ := enumD (ps.length+1)
    have u := peel L allL s p ps (I := D ps.length)
      (ih (fun t ht => hg t (by simp [ht]))) A sy
    cases u with
    | step w v tail e =>
      apply Fit.step w v tail
      intro x hx i j
      exact (hF (fun y => M y i j) x hx).symm.trans (e x hx i j)

def chord {I} (Y : Q → Mat I) (a b x : Q) (i j : I) :=
  Y a i j + (x-a)*((Y b i j - Y a i j)/(b-a))

theorem upper (s : R) (ps : List R) (g : ∀ p ∈ ps, Grid s p)
    (a b : Q) (ab : a ≠ b) (ha : a ∉ s) (hb : b ∉ s)
    (Y : Q → Mat (D ps.length)) (sy : Sym Y) :
    ∃ M, Fit s ps M ∧ ∀ x ∈ a::b::s, ∀ i j,
      Y x i j = chord Y a b x i j + (x-a)*(x-b)*M x i j := by
  let M := fun x i j => (Y x i j - chord Y a b x i j)/((x-a)*(x-b))
  refine ⟨M, synthesis s ps g M ?_, ?_⟩
  · intro x i j
    simp only [M,chord,sy x i j,sy a i j,sy b i j]
  · intro x hx i j
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · unfold M chord
      grind only
    · unfold M chord
      grind only
    · have xa : x ≠ a := fun e => ha (e ▸ hx)
      have xb : x ≠ b := fun e => hb (e ▸ hx)
      unfold M
      grind

/-- Algebraic identity behind one "Schur-complement cell": a rational term
`(x-a)(x-b) w u v/(x-p)` equals an affine term minus `(c u)(c v)/(c (x-p))` with `c = -w(p-a)(p-b)`,
and the denominator `c (x-p)` is nonzero. Pure field arithmetic over `Rat`; no graph, vertex or
Kirchhoff matrix is defined in this file, the "interior vertex" reading is only an interpretation
(oracle-checked in `verify_multicontrast_schur.py`). -/
theorem cell (a b p x w u v : Q) (ha : p ≠ a) (hb : p ≠ b) (h : x ≠ p) (hw : w ≠ 0) :
    -(w*(p-a)*(p-b))*(x-p) ≠ 0 ∧
    (x-a)*(x-b)*(w*u*v/(x-p)) =
    (x+p-a-b)*w*u*v - (-(w*(p-a)*(p-b))*u)*(-(w*(p-a)*(p-b))*v) /
      (-(w*(p-a)*(p-b))*(x-p)) := by
  refine ⟨by grind, ?_⟩
  have e (z : Q) : z*u*(z*v)/(z*(x-p)) = z*u*v/(x-p) := by
    by_cases hz : z = 0 <;> grind
  rw [e]
  grind

abbrev V := Nat → Q
abbrev Idx := Q × Nat
def axpy (t : Q) (v w : V) : V := fun j => t*v j + w j
def Lin (f : V → Q) := ∀ t v w, f (axpy t v w) = t*f v + f w

theorem count (n : Nat) (l : List Idx) (nd : l.Nodup) (v : Idx → V)
    (supp : ∀ i ∈ l, ∀ j, n ≤ j → v i j = 0)
    (sel : ∀ i ∈ l, ∃ f, Lin f ∧ f (v i) = 1 ∧ ∀ k ∈ l, i ≠ k → f (v k) = 0) :
    l.length ≤ n := by
  induction n generalizing l v with
  | zero =>
    cases l with
    | nil => exact Nat.le_refl _
    | cons i l =>
      obtain ⟨f,hf,h1,_⟩ := sel i (by simp)
      have e : axpy 1 (v i) (v i) = v i := by
        funext j
        simp [axpy,supp i (by simp) j (Nat.zero_le j),Rat.add_zero]
      have h := hf 1 (v i) (v i)
      rw [e,h1] at h
      grind only
  | succ n ih =>
    by_cases e : ∃ i ∈ l, v i n ≠ 0
    · obtain ⟨i,hi,hn⟩ := e
      let w := fun k => axpy (-(v k n)/v i n) (v i) (v k)
      have b := ih (l.erase i) (nd.erase i) w (by
        intro k hk j hj
        have kl := List.mem_of_mem_erase hk
        unfold w axpy
        by_cases eq : n = j
        · subst j
          rw [Rat.div_mul_cancel hn, Rat.neg_add_cancel]
        · rw [supp i hi j (by omega), supp k kl j (by omega), Rat.mul_zero, Rat.add_zero])
        (by
          intro k hk
          have kl := List.mem_of_mem_erase hk
          obtain ⟨f,hf,h1,h0⟩ := sel k kl
          have z := h0 i hi (fun E => nd.not_mem_erase (E ▸ hk))
          refine ⟨f,hf,?_,?_⟩
          all_goals unfold Lin at hf
          · simp only [w,hf,z,Rat.mul_zero,Rat.zero_add,h1]
          · intro j hj ne
            simp only [w,hf,z,Rat.mul_zero,Rat.zero_add,h0 j (List.mem_of_mem_erase hj) ne])
      rw [List.length_erase_of_mem hi] at b
      omega
    · refine Nat.le.step (ih l nd v ?_ sel)
      intro i hi j hj
      by_cases h : n = j
      · subst j
        exact Decidable.byContradiction (fun z => e ⟨i,hi,z⟩)
      · exact supp i hi j (by omega)

def gridRows (s : R) (d : Nat) : List Idx :=
  s.flatMap (fun t => (List.range d).map (fun j => (t,j)))

theorem rows (s : R) (d : Nat) (h : s.Nodup) :
    (gridRows s d).Nodup ∧ (gridRows s d).length = s.length*d := by
  induction s with
  | nil => simp [gridRows]
  | cons a s ih =>
    obtain ⟨ha,hs⟩ := List.nodup_cons.mp h
    obtain ⟨nd,len⟩ := ih hs
    change (((List.range d).map (fun j => (a,j))) ++ gridRows s d).Nodup ∧ _
    constructor
    · apply List.nodup_append.mpr
      refine ⟨List.Pairwise.map _ (fun i j ne eq => ne (congrArg Prod.snd eq))
        List.nodup_range, nd, ?_⟩
      simp only [gridRows,List.mem_map,List.mem_flatMap]
      grind
    · simp [gridRows] at len ⊢
      rw [len,Nat.add_mul]
      omega

/-- Abstract rank bound. For arbitrary linear maps `A, B` on coordinate vectors, lifts `v i` supported
on the first `d + r` coordinates, pinned to the standard basis on the first `d` coordinates and
satisfying `A (v i) = (b - t) B (v i)` (`i = (t, j)`), plus the regularity hypothesis `reg`, one
has `s.length * d ≤ d + r`. Nothing here refers to a graph or Kirchhoff pencil; the connection
`r = number of interior vertices` is an interpretation made in the README. -/
theorem lower (d r : Nat) (s : R) (nd : s.Nodup) (b : Q) (hb : b ∉ s)
    (v : Idx → V) (A B : V → V)
    (reg : ∀ f, Lin f → ∃ g, Lin g ∧ Lin (fun u => g (B u)) ∧
      ∀ u : V, (∀ j, d+r ≤ j → u j = 0) → g (A u) = f u)
    (supp : ∀ i ∈ gridRows s d, ∀ j, d+r ≤ j → v i j = 0)
    (pin : ∀ i ∈ gridRows s d, ∀ j, j < d → v i j = if j = i.2 then 1 else 0)
    (ker : ∀ i ∈ gridRows s d, A (v i) = axpy (b-i.1) (B (v i)) (fun _ => 0)) :
    s.length*d ≤ d+r := by
  obtain ⟨hn,hl⟩ := rows s d nd
  rw [← hl]
  apply count _ _ hn v supp
  intro i hi
  have mem : i.1 ∈ s ∧ i.2 < d := by
    simp only [gridRows,List.mem_flatMap,List.mem_map,List.mem_range] at hi
    grind
  have bi : b ≠ i.1 := fun e => hb (e.symm ▸ mem.1)
  have sep (l : List Idx) :
      ∃ f, Lin f ∧ f (v i) = 1 ∧
        ∀ k ∈ gridRows s d, (i.2 ≠ k.2 ∨ (k ∈ l ∧ i ≠ k)) → f (v k) = 0 := by
    induction l with
    | nil =>
      refine ⟨fun u => u i.2, fun _ _ _ => rfl, by simp [pin i hi _ mem.2], ?_⟩
      intro k hk ne
      simp at ne
      simp [pin k hk _ mem.2,ne]
    | cons a l ih =>
      obtain ⟨f,hf,one,z⟩ := ih
      by_cases e : i.1 = a.1
      · refine ⟨f,hf,one,fun k hk h => z k hk ?_⟩
        simp only [List.mem_cons] at h
        grind
      obtain ⟨g,hg,hB,hA⟩ := reg f hf
      let F := fun u => (b-i.1)/(i.1-a.1) * ((b-a.1)*g (B u)-f u)
      have rel (k) (hk : k ∈ gridRows s d) : f (v k) = (b-k.1)*g (B (v k)) := by
        have h := hA (v k) (supp k hk)
        have zz := hg 1 (fun _ => 0) (fun _ => 0)
        have E : axpy 1 (fun _ => 0) (fun _ => 0) = fun _ => 0 :=
          funext (fun _ => by simp [axpy,Rat.add_zero])
        rw [E] at zz
        rw [ker k hk,hg] at h
        grind only
      refine ⟨F, ?_, ?_, ?_⟩
      · intro t u w
        have H := hB t u w
        unfold F
        rw [hf]
        grind only
      · have h := rel i hi
        unfold F
        grind only
      · intro k hk H
        have h := rel k hk
        by_cases ka : k.1 = a.1
        · unfold F
          grind only
        have hk' : k.1 ∈ s := by
          simp only [gridRows,List.mem_flatMap,List.mem_map] at hk
          grind
        have bk : b ≠ k.1 := fun u => hb (u.symm ▸ hk')
        have Z := z k hk (by simp only [List.mem_cons] at H; grind only)
        unfold F
        grind
  obtain ⟨f,hf,h1,h0⟩ := sep (gridRows s d)
  exact ⟨f,hf,h1,fun k hk ne => h0 k hk (.inr ⟨hk,ne⟩)⟩

/-! ### Arithmetic equivalences used in the vertex-count / pole-threshold statements

The two theorems below are *purely arithmetic* equivalences about natural numbers. They do not
mention graphs, vertices or networks; the graph-level statements are only oracle-checked. -/

/-- Arithmetic only: `(m-1)(k-1) ≤ (k-1) + r ↔ k + (k-1)(m-2) ≤ k + r`. Not a graph-level vertex
count theorem. -/
theorem vertex_count_arith (k m r : Nat) (hk : 2 ≤ k) (hm : 2 ≤ m) :
    (m - 1) * (k - 1) ≤ (k - 1) + r ↔ k + (k - 1) * (m - 2) ≤ k + r := by
  have _ : 1 ≤ k := by omega
  have hmul : (m - 1) * (k - 1) = (k - 1) + (k - 1) * (m - 2) := by
    have : m - 1 = 1 + (m - 2) := by omega
    rw [this, Nat.add_mul, Nat.one_mul, Nat.mul_comm]
  omega

def distinct : R → R
  | [] => []
  | a :: l => if a ∈ l then distinct l else a :: distinct l

theorem mem_distinct (l : R) (x : Q) : x ∈ distinct l ↔ x ∈ l := by
  induction l with
  | nil => simp [distinct]
  | cons a l ih =>
    unfold distinct
    split
    · constructor
      · intro hx; exact List.mem_cons_of_mem a (ih.mp hx)
      · intro hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ih.mpr ‹_›
        · exact ih.mpr hx
    · simp only [List.mem_cons, ih]

theorem distinct_nodup (l : R) : (distinct l).Nodup := by
  induction l with
  | nil => simp [distinct]
  | cons a l ih =>
    unfold distinct
    split
    · exact ih
    · exact List.nodup_cons.mpr ⟨fun h => ‹a ∉ l› ((mem_distinct l a).mp h), ih⟩

def cap (d : Nat) (poles : R) : Nat :=
  ((distinct poles).map (fun p => min (poles.count p) d)).sum

def expandFrom (f : Q → Nat) : R → R
  | [] => []
  | a :: l => List.replicate (f a) a ++ expandFrom f l

def expand (d : Nat) (poles : R) : R :=
  expandFrom (fun p => min (poles.count p) d) (distinct poles)

theorem expandFrom_length (f : Q → Nat) (l : R) :
    (expandFrom f l).length = (l.map f).sum := by
  induction l with
  | nil => simp [expandFrom]
  | cons a l ih => simp [expandFrom, ih]

theorem expand_length (d : Nat) (poles : R) :
    (expand d poles).length = cap d poles :=
  expandFrom_length _ _

theorem mem_expandFrom (f : Q → Nat) (l : R) (x : Q) :
    x ∈ expandFrom f l → x ∈ l := by
  induction l with
  | nil => simp [expandFrom]
  | cons a l ih =>
    simp only [expandFrom, List.mem_append, List.mem_replicate, List.mem_cons]
    intro h
    rcases h with ⟨_, rfl⟩ | h
    · exact .inl rfl
    · exact .inr (ih h)

theorem expand_mem (d : Nat) (poles : R) (x : Q) (hx : x ∈ expand d poles) :
    x ∈ poles :=
  (mem_distinct poles x).mp (mem_expandFrom _ _ _ hx)

theorem count_expandFrom (f : Q → Nat) (l : R) (nd : l.Nodup) (t : Q) :
    (expandFrom f l).count t = if t ∈ l then f t else 0 := by
  induction l with
  | nil => simp [expandFrom]
  | cons a l ih =>
    obtain ⟨ha, hnd⟩ := List.nodup_cons.mp nd
    simp only [expandFrom, List.count_append, List.count_replicate, ih hnd]
    by_cases hta : a = t
    · subst hta
      simp [ha]
    · have hbeq : (a == t) = false := beq_false_of_ne hta
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, List.mem_cons]
      have hne : t ≠ a := Ne.symm hta
      simp [hne]

theorem expand_count_le (d : Nat) (poles : R) (t : Q) :
    (expand d poles).count t ≤ poles.count t := by
  unfold expand
  rw [count_expandFrom _ _ (distinct_nodup poles) t]
  split
  · exact Nat.min_le_left _ _
  · exact Nat.zero_le _

def Grouped (d : Nat) (h : R) : Prop :=
  ∀ i j, i < j → j < h.length → h.getD i 0 = h.getD j 0 → j - i < d

private theorem getD_append_left (l₁ l₂ : R) (i : Nat) (hi : i < l₁.length) :
    (l₁ ++ l₂).getD i 0 = l₁.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem getD_append_right (l₁ l₂ : R) (i : Nat) (hi : l₁.length ≤ i) :
    (l₁ ++ l₂).getD i 0 = l₂.getD (i - l₁.length) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

private theorem getD_mem (l : R) (i : Nat) (hi : i < l.length) :
    l.getD i 0 ∈ l := by
  have h : l.getD i 0 = l[i] := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  rw [h]
  exact List.getElem_mem hi

private theorem getD_replicate (n : Nat) (a : Q) (i : Nat) (hi : i < n) :
    (List.replicate n a).getD i 0 = a := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, hi, ↓reduceIte, Option.getD_some]

theorem expandFrom_grouped (d : Nat) (f : Q → Nat) (hf : ∀ x, f x ≤ d)
    (l : R) (nd : l.Nodup) : Grouped d (expandFrom f l) := by
  induction l with
  | nil =>
    intro i j _ hj
    simp [expandFrom] at hj
  | cons a l ih =>
    obtain ⟨ha, hnd⟩ := List.nodup_cons.mp nd
    have ih' := ih hnd
    intro i j hij hj heq
    simp only [expandFrom, List.length_append, List.length_replicate] at hj
    simp only [expandFrom] at heq
    by_cases hja : j < f a
    · have := hf a
      omega
    · by_cases hia : i < f a
      · rw [getD_append_left _ _ i (by simp [hia]), getD_replicate _ _ i hia] at heq
        rw [getD_append_right _ _ j (by simp; omega)] at heq
        have hmem : (expandFrom f l).getD (j - (List.replicate (f a) a).length) 0 ∈ expandFrom f l :=
          getD_mem _ _ (by simp; omega)
        rw [← heq] at hmem
        exact False.elim (ha (mem_expandFrom f l a hmem))
      · rw [getD_append_right _ _ i (by simp; omega),
            getD_append_right _ _ j (by simp; omega)] at heq
        simp only [List.length_replicate] at heq
        have hlt := ih' (i - f a) (j - f a) (by omega) (by omega) heq
        omega

theorem expand_grouped (d : Nat) (poles : R) : Grouped d (expand d poles) :=
  expandFrom_grouped d _ (fun _ => Nat.min_le_right _ _) (distinct poles) (distinct_nodup poles)

def stride (d q : Nat) (h : R) (j : Nat) : R :=
  (List.range q).map (fun t => h.getD (j + t * d) 0)

def bankList (d q : Nat) (poles : R) : List R :=
  (List.range d).map (fun j => stride d q (expand d poles) j)

theorem bankList_length (d q : Nat) (poles : R) :
    (bankList d q poles).length = d := by
  simp [bankList]

theorem stride_grid (d : Nat) (s poles : R) (hs : s.Nodup)
    (hdisj : ∀ x ∈ s, x ∉ poles) (hcap : d * s.length ≤ cap d poles)
    (j : Nat) (hj : j < d) :
    Grid s (stride d s.length (expand d poles) j) := by
  have hlen : d * s.length ≤ (expand d poles).length := by
    rw [expand_length]; exact hcap
  refine ⟨hs, ?_, ?_, ?_⟩
  · unfold stride
    have hpw : (List.range s.length).Pairwise (fun t₁ t₂ =>
        (expand d poles).getD (j + t₁ * d) 0 ≠ (expand d poles).getD (j + t₂ * d) 0) := by
      apply List.Pairwise.imp_of_mem _ List.nodup_range
      intro t₁ t₂ ht₁ ht₂ hne heq
      simp only [List.mem_range] at ht₁ ht₂
      have hgrp := expand_grouped d poles
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have hbd : j + t₂ * d < (expand d poles).length := by
          have h1 : (t₂ + 1) * d ≤ s.length * d := Nat.mul_le_mul_right d ht₂
          rw [Nat.add_mul, Nat.one_mul] at h1
          rw [Nat.mul_comm] at hlen
          omega
        have hdiff := hgrp (j + t₁ * d) (j + t₂ * d) (by
          have : t₁ * d < t₂ * d := Nat.mul_lt_mul_of_pos_right hlt (by omega)
          omega) hbd heq
        have : d ≤ (t₂ - t₁) * d := by
          have h1 : 1 ≤ t₂ - t₁ := by omega
          simpa [Nat.one_mul] using Nat.mul_le_mul_right d h1
        have : (j + t₂ * d) - (j + t₁ * d) = (t₂ - t₁) * d := by
          rw [Nat.sub_mul]; omega
        omega
      · have hbd : j + t₁ * d < (expand d poles).length := by
          have h1 : (t₁ + 1) * d ≤ s.length * d := Nat.mul_le_mul_right d ht₁
          rw [Nat.add_mul, Nat.one_mul] at h1
          rw [Nat.mul_comm] at hlen
          omega
        have hdiff := hgrp (j + t₂ * d) (j + t₁ * d) (by
          have : t₂ * d < t₁ * d := Nat.mul_lt_mul_of_pos_right hgt (by omega)
          omega) hbd heq.symm
        have : d ≤ (t₁ - t₂) * d := by
          have h1 : 1 ≤ t₁ - t₂ := by omega
          simpa [Nat.one_mul] using Nat.mul_le_mul_right d h1
        have : (j + t₁ * d) - (j + t₂ * d) = (t₁ - t₂) * d := by
          rw [Nat.sub_mul]; omega
        omega
    exact List.pairwise_map.mpr hpw
  · simp [stride]
  · intro x hx hmem
    simp only [stride, List.mem_map, List.mem_range] at hmem
    obtain ⟨t, ht, rfl⟩ := hmem
    have hbd : j + t * d < (expand d poles).length := by
      have h1 : (t + 1) * d ≤ s.length * d := Nat.mul_le_mul_right d ht
      rw [Nat.add_mul, Nat.one_mul] at h1
      rw [Nat.mul_comm] at hlen
      omega
    exact hdisj _ hx (expand_mem d poles _ (getD_mem _ _ hbd))

private theorem count_map_range (n : Nat) (f : Nat → Q) (t : Q) :
    ((List.range n).map f).count t =
      ((List.range n).map (fun i => if f i == t then 1 else 0)).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil,
      List.count_append, List.count_cons, List.count_nil, List.sum_append,
      List.sum_cons, List.sum_nil, ih]
    split <;> omega

private theorem sum_map_range_swap (d q : Nat) (g : Nat → Nat → Nat) :
    ((List.range d).map (fun j => ((List.range q).map (fun r => g j r)).sum)).sum =
      ((List.range q).map (fun r => ((List.range d).map (fun j => g j r)).sum)).sum := by
  induction q with
  | zero =>
    have h0 : ∀ n, ((List.range n).map (fun _ => (0 : Nat))).sum = 0 := by
      intro n; induction n with
      | zero => rfl
      | succ n ih => simp [List.range_succ, ih]
    simp [h0]
  | succ q ih =>
    have hadd : ∀ n (a b : Nat → Nat),
        ((List.range n).map (fun j => a j + b j)).sum =
          ((List.range n).map a).sum + ((List.range n).map b).sum := by
      intro n a b
      induction n with
      | zero => simp
      | succ n ihn =>
        simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil,
          List.sum_append, List.sum_cons, List.sum_nil, ihn]
        omega
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil,
      List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [hadd, ih]

private theorem sum_blocks_eq_range (d q : Nat) (f : Nat → Nat) :
    ((List.range q).map (fun r => ((List.range d).map (fun j => f (j + r * d))).sum)).sum =
      ((List.range (q * d)).map f).sum := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hshift : ∀ n (a : Nat),
        ((List.range (a + n)).map f).sum =
          ((List.range a).map f).sum + ((List.range n).map (fun j => f (a + j))).sum := by
      intro n a
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [← Nat.add_assoc, List.range_succ, List.map_append, List.sum_append, ihn,
            List.range_succ, List.map_append, List.sum_append]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        omega
    rw [List.range_succ, List.map_append, List.sum_append, ih, Nat.succ_mul, hshift]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    congr 1
    apply congrArg List.sum
    apply List.map_congr_left
    intro j _
    rw [Nat.add_comm]

private theorem take_eq_map_range (h : R) (m : Nat) (hm : m ≤ h.length) :
    h.take m = (List.range m).map (fun i => h.getD i 0) := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left hm]
  · intro i hi₁ hi₂
    have hi : i < m := by simp at hi₂; exact hi₂
    simp only [List.getElem_take, List.getElem_map, List.getElem_range,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hi hm),
      Option.getD_some]

theorem bankList_count_le (d q : Nat) (poles : R) (hcap : d * q ≤ cap d poles) (t : Q) :
    ((bankList d q poles).map (fun p => p.count t)).sum ≤ poles.count t := by
  have hlen : q * d ≤ (expand d poles).length := by
    rw [expand_length, Nat.mul_comm]; exact hcap
  have h1 : ((bankList d q poles).map (fun p => p.count t)).sum =
      ((expand d poles).take (q * d)).count t := by
    unfold bankList stride
    rw [List.map_map]
    have hcongr : (List.range d).map ((fun p => p.count t) ∘ fun j =>
          (List.range q).map (fun r => (expand d poles).getD (j + r * d) 0)) =
        (List.range d).map (fun j =>
          ((List.range q).map (fun r => if (expand d poles).getD (j + r * d) 0 == t then 1 else 0)).sum) := by
      apply List.map_congr_left
      intro j _
      exact count_map_range q _ t
    rw [hcongr, sum_map_range_swap,
        sum_blocks_eq_range d q (fun i => if (expand d poles).getD i 0 == t then 1 else 0),
        take_eq_map_range _ _ hlen, count_map_range]
  rw [h1]
  have hsplit : (expand d poles).count t =
      ((expand d poles).take (q * d)).count t + ((expand d poles).drop (q * d)).count t := by
    conv => lhs; rw [← List.take_append_drop (q * d) (expand d poles)]
    rw [List.count_append]
  have hle := expand_count_le d poles t
  omega

theorem cap_sufficiency (d : Nat) (s poles : R) (hs : s.Nodup)
    (a b : Q) (ab : a ≠ b) (ha : a ∉ s) (hb : b ∉ s)
    (hdisj : ∀ x ∈ s, x ∉ poles) (hcap : d * s.length ≤ cap d poles) :
    ∃ ps : List R, ps.length = d ∧
      (∀ p ∈ ps, Grid s p) ∧
      (∀ t, (ps.map (fun p => p.count t)).sum ≤ poles.count t) ∧
      (∀ Y : Q → Mat (D ps.length), Sym Y →
        ∃ M, Fit s ps M ∧ ∀ x ∈ a :: b :: s, ∀ i j,
          Y x i j = chord Y a b x i j + (x - a) * (x - b) * M x i j) := by
  let ps := bankList d s.length poles
  have hgrid : ∀ p ∈ ps, Grid s p := by
    intro p hp
    simp only [ps, bankList, List.mem_map, List.mem_range] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    exact stride_grid d s poles hs hdisj hcap j hj
  exact ⟨ps, bankList_length d s.length poles, hgrid,
    bankList_count_le d s.length poles hcap,
    fun Y sy => upper s ps hgrid a b ab ha hb Y sy⟩

/-! ### Necessity of Prescribed Diagonal Pole Capacity -/

def sumRange : Nat → (Nat → Q) → Q
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

theorem sumRange_congr (n : Nat) (f g : Nat → Q) (h : ∀ i, i < n → f i = g i) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sumRange_add (n : Nat) (f g : Nat → Q) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => simp only [sumRange]; grind only
  | succ n ih =>
    simp only [sumRange, ih]
    grind only

theorem sumRange_mul (n : Nat) (c : Q) (f : Nat → Q) :
    sumRange n (fun i => c * f i) = c * sumRange n f := by
  induction n with
  | zero => simp only [sumRange]; grind only
  | succ n ih =>
    simp only [sumRange, ih]
    grind only

theorem sumRange_zero (n : Nat) : sumRange n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumRange, ih]; grind only

theorem sumRange_ite_eq (n j : Nat) (hj : j < n) (f : Nat → Q) :
    sumRange n (fun i => if i = j then f i else 0) = f j := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumRange]
    by_cases h : n = j
    · subst h
      have hz : sumRange n (fun i => if i = n then f i else 0) = 0 := by
        rw [sumRange_congr n _ (fun _ => 0) (fun i hi => by
          have : i ≠ n := by omega
          simp [this])]
        exact sumRange_zero n
      simp only [hz, ↓reduceIte]; grind only
    · have hj' : j < n := by omega
      simp only [h, ↓reduceIte, ih hj']; grind only

theorem rank_cap_factor (d c : Nat) (U' W' : Nat → Nat → Q) :
    ∃ U W : Nat → Nat → Q, ∀ i j, i < d → j < d →
      sumRange c (fun ℓ => U' ℓ i * W' ℓ j) =
        sumRange (min c d) (fun ℓ => U i ℓ * W ℓ j) := by
  by_cases h : c ≤ d
  · refine ⟨fun i ℓ => U' ℓ i, fun ℓ j => W' ℓ j, fun i j _ _ => ?_⟩
    rw [Nat.min_eq_left h]
  · refine ⟨fun i ℓ => if ℓ = i then 1 else 0,
            fun ℓ j => sumRange c (fun r => U' r ℓ * W' r j),
            fun i j hi _ => ?_⟩
    rw [Nat.min_eq_right (by omega)]
    have heq := sumRange_ite_eq d i hi (fun ℓ => sumRange c (fun r => U' r ℓ * W' r j))
    rw [← heq]
    apply sumRange_congr
    intro ℓ _
    split <;> grind only

def poleOff (d : Nat) (L : List (Q × Nat)) (k : Nat) : Nat :=
  d + ((L.take k).map Prod.snd).sum

def locate : Nat → List (Q × Nat) → Nat → Option (Nat × Nat)
  | _, [], _ => none
  | k, (_, m) :: rest, pos =>
    if pos < m then some (k, pos) else locate (k + 1) rest (pos - m)

private theorem locate_off (k0 : Nat) (L : List (Q × Nat)) (k ℓ : Nat)
    (hk : k < L.length) (hℓ : ℓ < (L[k]).2) :
    locate k0 L (((L.take k).map Prod.snd).sum + ℓ) = some (k0 + k, ℓ) := by
  induction L generalizing k0 k with
  | nil => simp at hk
  | cons hd tl ih =>
    cases k with
    | zero =>
      simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add, locate]
      simp only [List.getElem_cons_zero] at hℓ
      simp [hℓ]
    | succ k =>
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, locate]
      have hge : ¬ (hd.2 + ((tl.take k).map Prod.snd).sum + ℓ < hd.2) := by omega
      simp only [hge, ↓reduceIte]
      have hsub : hd.2 + ((tl.take k).map Prod.snd).sum + ℓ - hd.2 =
          ((tl.take k).map Prod.snd).sum + ℓ := by omega
      rw [hsub]
      simp only [List.length_cons] at hk
      simp only [List.getElem_cons_succ] at hℓ
      have hrec := ih (k0 + 1) k (by omega) hℓ
      rw [hrec]
      congr 1; congr 1; omega

private theorem locate_none (k0 : Nat) (L : List (Q × Nat)) (pos : Nat)
    (h : (L.map Prod.snd).sum ≤ pos) : locate k0 L pos = none := by
  induction L generalizing k0 pos with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons] at h
    simp only [locate]
    have hge : ¬ (pos < hd.2) := by omega
    simp only [hge, ↓reduceIte]
    exact ih (k0 + 1) (pos - hd.2) (by omega)

private theorem locate_some (k0 : Nat) (L : List (Q × Nat)) (pos k ℓ : Nat)
    (h : locate k0 L pos = some (k, ℓ)) :
    k0 ≤ k ∧ k - k0 < L.length ∧
      ∃ hk : k - k0 < L.length, ℓ < (L[k - k0]).2 ∧
        pos = ((L.take (k - k0)).map Prod.snd).sum + ℓ := by
  induction L generalizing k0 pos with
  | nil => simp [locate] at h
  | cons hd tl ih =>
    simp only [locate] at h
    split at h
    · cases h
      refine ⟨Nat.le_refl _, by simp, by simp, ?_, by simp⟩
      simpa using ‹ℓ < hd.2›
    · obtain ⟨hge, hlt, _, hℓ, hpos⟩ := ih (k0 + 1) (pos - hd.2) h
      have hsub : k - k0 = (k - (k0 + 1)) + 1 := by omega
      refine ⟨by omega, by simp; omega, by simp; omega, ?_, ?_⟩
      · simpa [hsub] using hℓ
      · rw [hsub, List.take_succ_cons, List.map_cons, List.sum_cons]
        omega

def sumPoles (d : Nat) (L : List (Q × Nat)) (f : Nat → Q → Nat → Nat → Q) : Q :=
  sumRange L.length (fun k =>
    let e := L.getD k (0, 0)
    f k e.1 e.2 (poleOff d L k))

theorem sumPoles_add (d : Nat) (L : List (Q × Nat)) (f g : Nat → Q → Nat → Nat → Q) :
    sumPoles d L (fun k p mp o => f k p mp o + g k p mp o) =
      sumPoles d L f + sumPoles d L g :=
  sumRange_add L.length _ _

theorem sumPoles_mul (d : Nat) (L : List (Q × Nat)) (c : Q) (f : Nat → Q → Nat → Nat → Q) :
    sumPoles d L (fun k p mp o => c * f k p mp o) = c * sumPoles d L f :=
  sumRange_mul L.length c _

/-- Any rational response function `A₀ + x B₀ + ∑_{k} R_k / (x - p_k)` with residue
    matrices factored through `m_k` channels (`R_k i j = ∑_{ℓ < m_k} U k i ℓ * W k ℓ j`)
    that vanishes at every `t ∈ s` and equals `I_d` at `b ∉ s` obeys
    `s.length * d ≤ d + ∑_k m_k`. In particular, for `m_k = min(c(p_k), d)` and
    `s.length = q + 1`, this yields `d * q ≤ ∑_p min(c(p), d)`. -/
theorem cap_necessity (d : Nat) (s : R) (nd : s.Nodup) (b : Q) (hb : b ∉ s)
    (L : List (Q × Nat))
    (hpB : ∀ k, (hk : k < L.length) → (L[k]).1 ≠ b)
    (hpS : ∀ k, (hk : k < L.length) → (L[k]).1 ∉ s)
    (A₀ B₀ : Nat → Nat → Q)
    (U W : Nat → Nat → Nat → Q)
    (hZero : ∀ t ∈ s, ∀ i j, i < d → j < d →
      A₀ i j + t * B₀ i j +
        sumPoles d L (fun k p mp _ =>
          sumRange mp (fun ℓ => U k i ℓ * W k ℓ j) / (t - p)) = 0)
    (hId : ∀ i j, i < d → j < d →
      A₀ i j + b * B₀ i j +
        sumPoles d L (fun k p mp _ =>
          sumRange mp (fun ℓ => U k i ℓ * W k ℓ j) / (b - p)) =
      if i = j then 1 else 0) :
    s.length * d ≤ d + (L.map Prod.snd).sum := by
  let r := (L.map Prod.snd).sum
  let Aop : V → V := fun u idx =>
    if idx < d then
      sumRange d (fun j => (A₀ idx j + b * B₀ idx j) * u j) +
        sumPoles d L (fun k _ mp o => sumRange mp (fun ℓ => U k idx ℓ * u (o + ℓ)))
    else
      match locate 0 L (idx - d) with
      | none => 0
      | some (k, ℓ) =>
        (b - (L.getD k (0, 0)).1) * u idx - sumRange d (fun j => W k ℓ j * u j)
  let Bop : V → V := fun u idx =>
    if idx < d then sumRange d (fun j => B₀ idx j * u j) else u idx
  let tVal : V → Nat → Q := fun y i =>
    y i - sumPoles d L (fun k p mp o =>
      sumRange mp (fun ℓ => (U k i ℓ / (b - p)) * y (o + ℓ)))
  let Inv : V → V := fun y idx =>
    if idx < d then tVal y idx
    else
      match locate 0 L (idx - d) with
      | none => 0
      | some (k, ℓ) =>
        (y idx + sumRange d (fun j => W k ℓ j * tVal y j)) / (b - (L.getD k (0, 0)).1)
  have hBop_axpy (t : Q) (u w : V) : Bop (axpy t u w) = axpy t (Bop u) (Bop w) := by
    funext idx
    simp only [Bop, axpy]
    split
    · have h1 : sumRange d (fun j => B₀ idx j * (t * u j + w j)) =
          sumRange d (fun j => t * (B₀ idx j * u j) + B₀ idx j * w j) :=
        sumRange_congr d _ _ (fun j _ => by grind only)
      rw [h1, sumRange_add, sumRange_mul]
    · rfl
  have htVal_axpy (t : Q) (u w : V) (i : Nat) :
      tVal (axpy t u w) i = t * tVal u i + tVal w i := by
    simp only [tVal, axpy]
    have h1 : sumPoles d L (fun k p mp o =>
          sumRange mp (fun ℓ => (U k i ℓ / (b - p)) * (t * u (o + ℓ) + w (o + ℓ)))) =
        t * sumPoles d L (fun k p mp o => sumRange mp (fun ℓ => (U k i ℓ / (b - p)) * u (o + ℓ))) +
          sumPoles d L (fun k p mp o => sumRange mp (fun ℓ => (U k i ℓ / (b - p)) * w (o + ℓ))) := by
      rw [← sumPoles_mul, ← sumPoles_add]
      apply sumRange_congr
      intro k _
      dsimp only
      rw [← sumRange_mul, ← sumRange_add]
      apply sumRange_congr
      intro ℓ _
      grind only
    rw [h1]
    grind only
  have hInv_axpy (t : Q) (u w : V) : Inv (axpy t u w) = axpy t (Inv u) (Inv w) := by
    funext idx
    simp only [Inv, axpy]
    split
    · exact htVal_axpy t u w idx
    · cases locate 0 L (idx - d) with
      | none => dsimp only; grind only
      | some p =>
        rcases p with ⟨k, ℓ⟩
        dsimp only
        have h1 : sumRange d (fun j => W k ℓ j * tVal (axpy t u w) j) =
            t * sumRange d (fun j => W k ℓ j * tVal u j) +
              sumRange d (fun j => W k ℓ j * tVal w j) := by
          rw [← sumRange_mul, ← sumRange_add]
          apply sumRange_congr
          intro j _
          rw [htVal_axpy]
          grind only
        rw [h1]
        grind only
  have hInv_Aop (u : V) (hsupp : ∀ j, d + r ≤ j → u j = 0) : Inv (Aop u) = u := by
    have htA (i : Nat) (hi : i < d) : tVal (Aop u) i = u i := by
      simp only [tVal, Aop, hi, ↓reduceIte]
      have hpole : sumPoles d L (fun k p mp o =>
            sumRange mp (fun ℓ => (U k i ℓ / (b - p)) * Aop u (o + ℓ))) =
          sumPoles d L (fun k _ mp o => sumRange mp (fun ℓ => U k i ℓ * u (o + ℓ))) -
            sumRange d (fun j =>
              sumPoles d L (fun k p mp _ =>
                sumRange mp (fun ℓ => U k i ℓ * W k ℓ j) / (b - p)) * u j) := by
        have hterm (k : Nat) (hk : k < L.length) :
            let e := L.getD k (0, 0)
            sumRange e.2 (fun ℓ => (U k i ℓ / (b - e.1)) * Aop u (poleOff d L k + ℓ)) =
              sumRange e.2 (fun ℓ => U k i ℓ * u (poleOff d L k + ℓ)) -
                sumRange d (fun j => (sumRange e.2 (fun ℓ => U k i ℓ * W k ℓ j) / (b - e.1)) * u j) := by
          intro e
          have he : e = L[k] := by
            simp only [e, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
          have hbp : b - e.1 ≠ 0 := by
            have := hpB k hk
            rw [← he] at this
            grind only
          have hinner : sumRange e.2 (fun ℓ => (U k i ℓ / (b - e.1)) * Aop u (poleOff d L k + ℓ)) =
              sumRange e.2 (fun ℓ => U k i ℓ * u (poleOff d L k + ℓ) +
                (- (U k i ℓ / (b - e.1)) * sumRange d (fun j => W k ℓ j * u j))) := by
            apply sumRange_congr
            intro ℓ hℓ
            have hge : ¬ (poleOff d L k + ℓ < d) := by unfold poleOff; omega
            have hsub : poleOff d L k + ℓ - d = ((L.take k).map Prod.snd).sum + ℓ := by
              unfold poleOff; omega
            have hloc : locate 0 L (poleOff d L k + ℓ - d) = some (k, ℓ) := by
              rw [hsub]
              simpa [Nat.zero_add] using locate_off 0 L k ℓ hk (by rw [← he]; exact hℓ)
            simp only [Aop, hge, ↓reduceIte, hloc]
            change (U k i ℓ / (b - e.1)) * ((b - e.1) * u (poleOff d L k + ℓ) -
              sumRange d (fun j => W k ℓ j * u j)) = _
            grind
          rw [hinner, sumRange_add]
          have hswap : ∀ m n (g : Nat → Nat → Q),
              sumRange m (fun ℓ => sumRange n (fun j => g ℓ j)) =
                sumRange n (fun j => sumRange m (fun ℓ => g ℓ j)) := by
            intro m n g
            induction m with
            | zero => simp [sumRange, sumRange_zero]
            | succ m ihm =>
              simp only [sumRange, ihm]
              rw [← sumRange_add]
          have hneg : sumRange e.2 (fun ℓ => -(U k i ℓ / (b - e.1)) * sumRange d (fun j => W k ℓ j * u j)) =
              - sumRange d (fun j => (sumRange e.2 (fun ℓ => U k i ℓ * W k ℓ j) / (b - e.1)) * u j) := by
            have ha : sumRange e.2 (fun ℓ => -(U k i ℓ / (b - e.1)) * sumRange d (fun j => W k ℓ j * u j)) =
                sumRange e.2 (fun ℓ => sumRange d (fun j => -(U k i ℓ * W k ℓ j / (b - e.1) * u j))) := by
              apply sumRange_congr
              intro ℓ _
              rw [← sumRange_mul]
              apply sumRange_congr
              intro j _
              grind only
            rw [ha, hswap]
            have hb' : sumRange d (fun j => sumRange e.2 (fun ℓ => -(U k i ℓ * W k ℓ j / (b - e.1) * u j))) =
                sumRange d (fun j => (-1) * ((sumRange e.2 (fun ℓ => U k i ℓ * W k ℓ j) / (b - e.1)) * u j)) := by
              apply sumRange_congr
              intro j _
              have hc : sumRange e.2 (fun ℓ => -(U k i ℓ * W k ℓ j / (b - e.1) * u j)) =
                  sumRange e.2 (fun ℓ => (-(u j / (b - e.1))) * (U k i ℓ * W k ℓ j)) := by
                apply sumRange_congr
                intro ℓ _
                grind only
              rw [hc, sumRange_mul]
              grind only
            rw [hb', sumRange_mul]
            grind only
          rw [hneg]
          grind only
        unfold sumPoles
        have hstep : sumRange L.length (fun k =>
              let e := L.getD k (0, 0)
              sumRange e.2 (fun ℓ => (U k i ℓ / (b - e.1)) * Aop u (poleOff d L k + ℓ))) =
            sumRange L.length (fun k =>
              let e := L.getD k (0, 0)
              sumRange e.2 (fun ℓ => U k i ℓ * u (poleOff d L k + ℓ)) +
                (- sumRange d (fun j => (sumRange e.2 (fun ℓ => U k i ℓ * W k ℓ j) / (b - e.1)) * u j))) := by
          apply sumRange_congr
          intro k hk
          have := hterm k hk
          grind only
        rw [hstep, sumRange_add]
        have hswap2 : ∀ m n (g : Nat → Nat → Q),
            sumRange m (fun k => sumRange n (fun j => g k j)) =
              sumRange n (fun j => sumRange m (fun k => g k j)) := by
          intro m n g
          induction m with
          | zero => simp [sumRange, sumRange_zero]
          | succ m ihm =>
            simp only [sumRange, ihm]
            rw [← sumRange_add]
        have hneg2 : sumRange L.length (fun k =>
              - sumRange d (fun j => (sumRange (L.getD k (0, 0)).2 (fun ℓ => U k i ℓ * W k ℓ j) /
                (b - (L.getD k (0, 0)).1)) * u j)) =
            - sumRange d (fun j =>
                sumRange L.length (fun k =>
                  sumRange (L.getD k (0, 0)).2 (fun ℓ => U k i ℓ * W k ℓ j) /
                    (b - (L.getD k (0, 0)).1)) * u j) := by
          have ha : sumRange L.length (fun k =>
                - sumRange d (fun j => (sumRange (L.getD k (0, 0)).2 (fun ℓ => U k i ℓ * W k ℓ j) /
                  (b - (L.getD k (0, 0)).1)) * u j)) =
              sumRange L.length (fun k =>
                sumRange d (fun j => -(sumRange (L.getD k (0, 0)).2 (fun ℓ => U k i ℓ * W k ℓ j) /
                  (b - (L.getD k (0, 0)).1) * u j))) := by
            apply sumRange_congr
            intro k _
            have : sumRange d (fun j => -(sumRange (L.getD k (0, 0)).2 (fun ℓ => U k i ℓ * W k ℓ j) /
                (b - (L.getD k (0, 0)).1) * u j)) =
              sumRange d (fun j => (-1) * ((sumRange (L.getD k (0, 0)).2 (fun ℓ => U k i ℓ * W k ℓ j) /
                (b - (L.getD k (0, 0)).1)) * u j)) :=
              sumRange_congr d _ _ (fun j _ => by grind only)
            rw [this, sumRange_mul]
            grind only
          rw [ha, hswap2]
          have hb' : sumRange d (fun j =>
                sumRange L.length (fun k => -(sumRange (L.getD k (0, 0)).2 (fun ℓ => U k i ℓ * W k ℓ j) /
                  (b - (L.getD k (0, 0)).1) * u j))) =
              sumRange d (fun j => (-1) * (sumRange L.length (fun k =>
                sumRange (L.getD k (0, 0)).2 (fun ℓ => U k i ℓ * W k ℓ j) /
                  (b - (L.getD k (0, 0)).1)) * u j)) := by
            apply sumRange_congr
            intro j _
            have hc : sumRange L.length (fun k => -(sumRange (L.getD k (0, 0)).2 (fun ℓ => U k i ℓ * W k ℓ j) /
                  (b - (L.getD k (0, 0)).1) * u j)) =
                sumRange L.length (fun k => (-u j) * (sumRange (L.getD k (0, 0)).2 (fun ℓ => U k i ℓ * W k ℓ j) /
                  (b - (L.getD k (0, 0)).1))) :=
              sumRange_congr L.length _ _ (fun k _ => by grind only)
            rw [hc, sumRange_mul]
            grind only
          rw [hb', sumRange_mul]
          grind only
        rw [hneg2]
        grind only
      rw [hpole]
      have hcomb : sumRange d (fun j => (A₀ i j + b * B₀ i j) * u j) +
          sumRange d (fun j =>
            sumPoles d L (fun k p mp _ =>
              sumRange mp (fun ℓ => U k i ℓ * W k ℓ j) / (b - p)) * u j) =
          sumRange d (fun j => if j = i then u j else 0) := by
        rw [← sumRange_add]
        apply sumRange_congr
        intro j hj
        have hY := hId i j hi hj
        have hdist : (A₀ i j + b * B₀ i j) * u j +
            sumPoles d L (fun k p mp _ =>
              sumRange mp (fun ℓ => U k i ℓ * W k ℓ j) / (b - p)) * u j =
            (A₀ i j + b * B₀ i j +
              sumPoles d L (fun k p mp _ =>
                sumRange mp (fun ℓ => U k i ℓ * W k ℓ j) / (b - p))) * u j := by grind only
        rw [hdist, hY]
        by_cases hji : j = i
        · subst hji; simp
        · have hij : i ≠ j := Ne.symm hji
          simp [hij, hji]
      have hid := sumRange_ite_eq d i hi u
      grind only
    funext idx
    simp only [Inv]
    by_cases hlt : idx < d
    · simp only [hlt, ↓reduceIte]
      exact htA idx hlt
    · simp only [hlt, ↓reduceIte]
      cases hloc : locate 0 L (idx - d) with
      | none =>
        dsimp only
        have hge : d + r ≤ idx := Decidable.byContradiction fun hlt2 => by
          have hpos : idx - d < r := by omega
          have hne : locate 0 L (idx - d) ≠ none := by
            have aux : ∀ k0 (M : List (Q × Nat)) (pos : Nat),
                pos < (M.map Prod.snd).sum → locate k0 M pos ≠ none := by
              intro k0 M
              induction M generalizing k0 with
              | nil => intro pos hp; simp at hp
              | cons hd tl ihm =>
                intro pos hp
                simp only [locate]
                split
                · simp
                · simp only [List.map_cons, List.sum_cons] at hp
                  exact ihm (k0 + 1) (pos - hd.2) (by omega)
            exact aux 0 L (idx - d) hpos
          exact hne hloc
        exact (hsupp idx hge).symm
      | some p =>
        rcases p with ⟨k, ℓ⟩
        dsimp only
        obtain ⟨_, hk, _, _, _⟩ := locate_some 0 L (idx - d) k ℓ hloc
        simp only [Nat.sub_zero] at hk
        have he : L.getD k (0, 0) = L[k] := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
        have hbp : b - (L.getD k (0, 0)).1 ≠ 0 := by
          rw [he]
          have := hpB k hk
          grind only
        have hsumW : sumRange d (fun j => W k ℓ j * tVal (Aop u) j) =
            sumRange d (fun j => W k ℓ j * u j) :=
          sumRange_congr d _ _ (fun j hj => by rw [htA j hj])
        simp only [Aop, hlt, ↓reduceIte, hloc, hsumW]
        grind
  let v : Idx → V := fun ij idx =>
    if idx < d then if idx = ij.2 then 1 else 0
    else
      match locate 0 L (idx - d) with
      | none => 0
      | some (k, ℓ) => W k ℓ ij.2 / (ij.1 - (L.getD k (0, 0)).1)
  exact lower d r s nd b hb v Aop Bop
    (fun f hf => ⟨fun y => f (Inv y),
      fun t u w => by dsimp only; rw [hInv_axpy, hf],
      fun t u w => by dsimp only; rw [hBop_axpy, hInv_axpy, hf],
      fun u hsupp => by dsimp only; rw [hInv_Aop u hsupp]⟩)
    (fun ij _ idx hidx => by
      have hge : ¬ (idx < d) := by omega
      have hloc : locate 0 L (idx - d) = none := locate_none 0 L (idx - d) (by omega)
      simp [v, hge, hloc])
    (fun ij _ idx hidx => by simp [v, hidx])
    (fun ij hij => by
      have hmem : ij.1 ∈ s ∧ ij.2 < d := by
        simp only [gridRows, List.mem_flatMap, List.mem_map, List.mem_range] at hij
        grind
      funext idx
      by_cases hlt : idx < d
      · simp only [Aop, Bop, axpy, hlt, ↓reduceIte, Rat.add_zero]
        have h1 : sumRange d (fun j => (A₀ idx j + b * B₀ idx j) * v ij j) =
            A₀ idx ij.2 + b * B₀ idx ij.2 := by
          have := sumRange_ite_eq d ij.2 hmem.2 (fun j => A₀ idx j + b * B₀ idx j)
          rw [← this]
          apply sumRange_congr
          intro j hj
          simp only [v, hj, ↓reduceIte]
          split <;> simp
        have h2 : sumRange d (fun j => B₀ idx j * v ij j) = B₀ idx ij.2 := by
          have := sumRange_ite_eq d ij.2 hmem.2 (fun j => B₀ idx j)
          rw [← this]
          apply sumRange_congr
          intro j hj
          simp only [v, hj, ↓reduceIte]
          split <;> simp
        have h3 : sumPoles d L (fun k _ mp o => sumRange mp (fun ℓ => U k idx ℓ * v ij (o + ℓ))) =
            sumPoles d L (fun k p mp _ => sumRange mp (fun ℓ => U k idx ℓ * W k ℓ ij.2) / (ij.1 - p)) := by
          unfold sumPoles
          apply sumRange_congr
          intro k hk
          have he : L.getD k (0, 0) = L[k] := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
          have hdiv : sumRange (L.getD k (0, 0)).2 (fun ℓ => U k idx ℓ * v ij (poleOff d L k + ℓ)) =
              sumRange (L.getD k (0, 0)).2 (fun ℓ => (ij.1 - (L.getD k (0, 0)).1)⁻¹ * (U k idx ℓ * W k ℓ ij.2)) := by
            apply sumRange_congr
            intro ℓ hℓ
            have hge : ¬ (poleOff d L k + ℓ < d) := by unfold poleOff; omega
            have hsub : poleOff d L k + ℓ - d = ((L.take k).map Prod.snd).sum + ℓ := by
              unfold poleOff; omega
            have hloc : locate 0 L (poleOff d L k + ℓ - d) = some (k, ℓ) := by
              rw [hsub]
              simpa [Nat.zero_add] using locate_off 0 L k ℓ hk (by rw [← he]; exact hℓ)
            simp only [v, hge, ↓reduceIte, hloc]
            grind only
          dsimp only
          rw [hdiv, sumRange_mul]
          grind only
        rw [h1, h2, h3]
        have hz := hZero ij.1 hmem.1 idx ij.2 hlt hmem.2
        grind only
      · simp only [Aop, Bop, axpy, hlt, ↓reduceIte, Rat.add_zero]
        cases hloc : locate 0 L (idx - d) with
        | none =>
          simp only [v, hlt, ↓reduceIte, hloc]
          grind only
        | some p =>
          rcases p with ⟨k, ℓ⟩
          obtain ⟨_, hk, _, _, _⟩ := locate_some 0 L (idx - d) k ℓ hloc
          simp only [Nat.sub_zero] at hk
          have he : L.getD k (0, 0) = L[k] := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
          have htp : ij.1 - (L.getD k (0, 0)).1 ≠ 0 := by
            rw [he]
            have hnot := hpS k hk
            intro heq
            have : (L[k]).1 = ij.1 := by grind only
            exact hnot (this ▸ hmem.1)
          have hW : sumRange d (fun j => W k ℓ j * v ij j) = W k ℓ ij.2 := by
            have := sumRange_ite_eq d ij.2 hmem.2 (fun j => W k ℓ j)
            rw [← this]
            apply sumRange_congr
            intro j hj
            simp only [v, hj, ↓reduceIte]
            split <;> simp
          simp only [v, hlt, ↓reduceIte, hloc, hW]
          grind)

/-- Diagonal-pole capacity obstruction: if `poles` has multiplicities `c(p) = poles.count p`
    and a rational response with `c(p)` rank-1 terms per distinct pole vanishes on `s`
    (`s.length = q + 1`) and equals `I_d` at `b ∉ s`, then `d * q ≤ cap d poles`. -/
theorem prescribed_pole_necessity (d : Nat) (s poles : R) (nd : s.Nodup) (b : Q) (hb : b ∉ s)
    (hpB : ∀ p ∈ poles, p ≠ b) (hpS : ∀ p ∈ poles, p ∉ s)
    (A₀ B₀ : Nat → Nat → Q)
    (U' W' : Q → Nat → Nat → Q)
    (hZero : ∀ t ∈ s, ∀ i j, i < d → j < d →
      A₀ i j + t * B₀ i j +
        sumRange (distinct poles).length (fun k =>
          let p := (distinct poles).getD k 0
          sumRange (poles.count p) (fun ℓ => U' p ℓ i * W' p ℓ j) / (t - p)) = 0)
    (hId : ∀ i j, i < d → j < d →
      A₀ i j + b * B₀ i j +
        sumRange (distinct poles).length (fun k =>
          let p := (distinct poles).getD k 0
          sumRange (poles.count p) (fun ℓ => U' p ℓ i * W' p ℓ j) / (b - p)) =
      if i = j then 1 else 0) :
    s.length * d ≤ d + cap d poles := by
  let L := (distinct poles).map (fun p => (p, min (poles.count p) d))
  have hLlen : L.length = (distinct poles).length := by simp [L]
  have hcap : (L.map Prod.snd).sum = cap d poles := by
    simp only [L, cap, List.map_map]; rfl
  have hfac : ∀ k : Nat, ∃ U W : Nat → Nat → Q, ∀ i j, i < d → j < d →
      sumRange (poles.count ((distinct poles).getD k 0))
        (fun ℓ => U' ((distinct poles).getD k 0) ℓ i * W' ((distinct poles).getD k 0) ℓ j) =
      sumRange (min (poles.count ((distinct poles).getD k 0)) d)
        (fun ℓ => U i ℓ * W ℓ j) :=
    fun k => rank_cap_factor d _ _ _
  let U : Nat → Nat → Nat → Q := fun k => Classical.choose (hfac k)
  let W : Nat → Nat → Nat → Q := fun k => Classical.choose (Classical.choose_spec (hfac k))
  have hUW (k i j : Nat) (hi : i < d) (hj : j < d) :
      sumRange (poles.count ((distinct poles).getD k 0))
        (fun ℓ => U' ((distinct poles).getD k 0) ℓ i * W' ((distinct poles).getD k 0) ℓ j) =
      sumRange (min (poles.count ((distinct poles).getD k 0)) d)
        (fun ℓ => U k i ℓ * W k ℓ j) :=
    Classical.choose_spec (Classical.choose_spec (hfac k)) i j hi hj
  have hsumEq (x : Q) (i j : Nat) (hi : i < d) (hj : j < d) :
      sumPoles d L (fun k p mp _ => sumRange mp (fun ℓ => U k i ℓ * W k ℓ j) / (x - p)) =
        sumRange (distinct poles).length (fun k =>
          let p := (distinct poles).getD k 0
          sumRange (poles.count p) (fun ℓ => U' p ℓ i * W' p ℓ j) / (x - p)) := by
    unfold sumPoles
    rw [hLlen]
    apply sumRange_congr
    intro k hk
    have hget : L.getD k (0, 0) = ((distinct poles).getD k 0, min (poles.count ((distinct poles).getD k 0)) d) := by
      simp only [L, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hk, Option.map_some, Option.getD_some]
    rw [hget]
    dsimp only
    rw [← hUW k i j hi hj]
  rw [← hcap]
  exact cap_necessity d s nd b hb L
    (fun k hk => by
      have hk' : k < (distinct poles).length := by simpa [L] using hk
      have hmem : (distinct poles)[k] ∈ poles := (mem_distinct poles _).mp (List.getElem_mem hk')
      simpa [L] using hpB _ hmem)
    (fun k hk => by
      have hk' : k < (distinct poles).length := by simpa [L] using hk
      have hmem : (distinct poles)[k] ∈ poles := (mem_distinct poles _).mp (List.getElem_mem hk')
      simpa [L] using hpS _ hmem)
    A₀ B₀ U W
    (fun t ht i j hi hj => by rw [hsumEq t i j hi hj]; exact hZero t ht i j hi hj)
    (fun i j hi hj => by rw [hsumEq b i j hi hj]; exact hId i j hi hj)

/-- Arithmetic only: `d * q ≤ cap d poles ↔ (q + 1) * d ≤ d + cap d poles`. This reformulates the
threshold between the sufficiency theorem `cap_sufficiency` and the necessity theorem
`prescribed_pole_necessity`; it is not itself a universality statement about networks. -/
theorem prescribed_pole_threshold_arith_iff (d q : Nat) (poles : R) :
    d * q ≤ cap d poles ↔ (q + 1) * d ≤ d + cap d poles := by
  have : (q + 1) * d = d + d * q := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm, Nat.add_comm]
  omega

end Ports
