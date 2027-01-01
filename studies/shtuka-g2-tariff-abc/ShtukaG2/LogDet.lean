import Init

/-! All scalars are rational. A determinant constraint fixes the radial ambiguity.
    The exterior product below is the unnormalised alternation with the block
    factorials divided out in the definition of B. -/
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option maxRecDepth 4096
namespace ShtukaG2.LogDet

variable {α β : Type}

def total (l : List α) (f : α → Rat) : Rat :=
  match l with
  | [] => 0
  | x :: xs => f x + total xs f

theorem tcongr {l : List α} {f g : α → Rat} (h : ∀ i, f i = g i) :
    total l f = total l g := congrArg (total l) (funext h)

theorem tzero (l : List α) : total l (fun _ => 0) = 0 := by
  induction l <;> simp_all [total, Rat.zero_add]

theorem tadd (l : List α) (f g : α → Rat) :
    total l (fun i => f i + g i) = total l f + total l g := by
  induction l <;> simp_all [total] <;> grind

theorem tsub (l : List α) (f g : α → Rat) :
    total l (fun i => f i - g i) = total l f - total l g := by
  induction l <;> simp_all [total] <;> grind

theorem tmul (l : List α) (c : Rat) (f : α → Rat) :
    total l (fun i => c * f i) = c * total l f := by
  induction l <;> simp_all [total, Rat.mul_add]

theorem tmulR (l : List α) (f : α → Rat) (c : Rat) :
    total l (fun i => f i * c) = total l f * c := by
  induction l <;> simp_all [total, Rat.add_mul]

theorem tcomm (l : List α) (m : List β) (f : α → β → Rat) :
    total l (fun i => total m (f i)) = total m (fun j => total l (fun i => f i j)) := by
  induction l <;> simp_all [total, tzero, tadd]

abbrev I := Fin 7
abbrev V := I → Rat
abbrev M := I → V
def ix : List I := [0,1,2,3,4,5,6]
def e (i : I) : V := fun j => if i = j then 1 else 0
def E := ix.map e
def dot (x y : V) := total ix (fun i => x i * y i)
def mv (P : M) (x : V) : V := fun i => dot (P i) x
def trp (P : M) : M := fun i j => P j i
def mm (P Q : M) : M := fun i j => dot (P i) (trp Q j)
def diag (d : V) : M := fun i j => d i * e i j

theorem cases7 (p : I → Prop) (a : p 0) (b : p 1) (c : p 2) (d : p 3)
    (f : p 4) (g : p 5) (h : p 6) : ∀ i, p i := by
  intro i
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by revert i; decide
  grind

theorem dot_e (i : I) (x : V) : dot (e i) x = x i := by
  revert i
  apply cases7 <;> simp [dot, ix, e, total, Rat.add_zero, Rat.zero_add]

theorem dot_comm (x y : V) : dot x y = dot y x :=
  tcongr (fun _ => Rat.mul_comm ..)

theorem dot_re (x : V) (i : I) : dot x (e i) = x i := by rw [dot_comm, dot_e]

theorem mv_e (P : M) (i : I) : mv P (e i) = trp P i := by
  funext j
  exact dot_re _ _

theorem mv_id (x : V) : mv e x = x := funext (fun i => dot_e i x)

theorem dot_move (P : M) (x y : V) : dot (mv P x) y = dot x (mv (trp P) y) := by
  simp only [mv, dot, trp, ← tmulR, ← tmul]
  rw [tcomm]
  apply tcongr
  intro
  apply tcongr
  intro
  grind

theorem mv_mm (P Q : M) (x : V) : mv (mm P Q) x = mv P (mv Q x) := by
  funext i
  change dot (fun j => dot (P i) (trp Q j)) x = dot (P i) (mv Q x)
  rw [← show mv (trp Q) (P i) = (fun j => dot (P i) (trp Q j)) from
    funext (fun j => dot_comm _ _), dot_move]
  rfl

/-- Alternating deletion, including the sign of the chosen slot. -/
def pick {R : Type} [Zero R] [Sub R] (l : List α) (f : α → List α → R) : R :=
  match l with
  | [] => 0
  | x::xs => f x xs - pick xs (fun a t => f a (x::t))

theorem pick_map (l : List α) (p : α → β) (f : β → List β → Rat) :
    pick (l.map p) f = pick l (fun a t => f (p a) (t.map p)) := by
  induction l generalizing f <;> simp_all [pick]

theorem pick_mul (l : List α) (c : Rat) (f : α → List α → Rat) :
    pick l (fun a t => c * f a t) = c * pick l f := by
  induction l generalizing f with
  | nil => simp [pick]
  | cons a l ih =>
    simp only [pick]
    rw [ih _]
    grind

theorem pick_total (l : List α) (s : List β) (f : β → α → List α → Rat) :
    pick l (fun a t => total s (fun i => f i a t)) = total s (fun i => pick l (f i)) := by
  induction l generalizing f with
  | nil => simp [pick, tzero]
  | cons a l ih =>
    simp only [pick]
    rw [ih (fun i b t => f i b (a::t)), tsub]

theorem pick_comm (l : List α) (m : List β)
    (f : α → List α → β → List β → Rat) :
    pick l (fun a t => pick m (f a t)) =
    pick m (fun b u => pick l (fun a t => f a t b u)) := by
  have sub (g h : β → List β → Rat) :
      pick m (fun b u => g b u - h b u) = pick m g - pick m h := by
    induction m generalizing g h with
    | nil => simp [pick] <;> grind
    | cons a l ih =>
      simp only [pick]
      rw [ih (fun b u => g b (a::u)) (fun b u => h b (a::u))]
      grind
  induction l generalizing f with
  | nil =>
    simp only [pick]
    clear sub
    induction m with
    | nil => rfl
    | cons b m ih => simp only [pick]; rw [← ih]; grind
  | cons a l ih =>
    simp only [pick]
    exact (congrArg (pick m (f a l) - ·) (ih (fun b u => f b (a::u)))).trans (sub (f a l) (fun b u => pick l (fun c v => f c (a::v) b u))).symm

def Alt (F : List V → Rat) : Prop :=
  ∀ (s : List V) (x y : V) (t : List V),
    F (s ++ x::y::t) = -F (s ++ y::x::t)

def Lin (F : V → Rat) : Prop :=
  ∀ x, F x = total ix (fun i => F (e i) * x i)

def Head (F : List V → Rat) : Prop :=
  ∀ t, Lin (fun x => F (x::t))

theorem pick_alt (f : V → List V → Rat) (h : ∀ a, Alt (f a)) :
    Alt (fun l => pick l f) := by
  intro s x y t
  induction s generalizing f with
  | nil =>
    simp only [List.nil_append, pick]
    have h' : pick t (fun a u => f a (x::y::u)) = -pick t (fun a u => f a (y::x::u)) := by
      have hh : (fun a u => f a (x::y::u)) = (fun a u => (-1) * f a (y::x::u)) := by
        funext a u
        have := h a [] x y u
        simp only [List.nil_append] at this
        grind
      rw [hh, pick_mul]
      grind
    grind
  | cons a s ih =>
    simp only [List.cons_append, pick]
    have hx := ih (fun b u => f b (a::u)) (fun b p => h b (a::p))
    have := h a s x y t
    grind

theorem pick_head (f : V → List V → Rat)
    (ha : ∀ t, Lin (fun x => f x t)) (hb : ∀ a, Head (f a)) :
    Head (fun l => pick l f) := by
  intro t x
  have dist (a b c : Rat) : (a-b)*c = a*c-b*c := by grind
  simp only [pick, dist, tsub]
  have H := ha t x
  dsimp only at H
  rw [H]
  congr 1
  have hh : (fun a u => f a (x::u)) =
      (fun a u => total ix (fun i => f a (e i::u) * x i)) :=
    funext (fun a => funext (fun u => hb a u x))
  rw [hh, pick_total t ix (fun i a u => f a (e i::u) * x i)]
  apply tcongr
  intro i
  simp only [Rat.mul_comm _ (x i), pick_mul]

theorem lin_mul (c : Rat) {F : V → Rat} (h : Lin F) :
    Lin (fun x => c * F x) := by
  intro x
  simp only [Rat.mul_assoc, tmul]
  exact congrArg (c * ·) (h x)

theorem lin_dot (v : V) : Lin (dot v) := by
  intro x
  simp only [dot_re]
  rfl

variable {F G : List V → Rat}

theorem alt_eq_perm (a : Alt F) (b : Alt G) {l m : List V} (p : l.Perm m) :
    ∀ s, F (s ++ l) = G (s ++ l) → F (s ++ m) = G (s ++ m) := by
  induction p with
  | nil => exact fun _ h => h
  | @cons x l m _ ih =>
    intro s
    simpa only [List.append_assoc, List.singleton_append] using ih (s ++ [x])
  | swap x y l =>
    intro s h
    rw [a s, b s, h]
  | trans _ _ ih jh => exact fun s h => jh s (ih s h)

theorem alt_dup (a : Alt F) (x : V) (t : List V) (h : x ∈ t) :
    ∀ s, F (s ++ x::t) = 0 := by
  induction t with
  | nil => simp at h
  | cons y t ih =>
    intro s
    rcases List.mem_cons.mp h with rfl | hm
    · have := a s x x t
      grind
    · rw [a s]
      have hw := ih hm (s ++ [y])
      simp only [List.append_assoc, List.singleton_append] at hw
      rw [hw, Rat.neg_zero]

theorem alt_span (a : Alt F) (b : Alt G) (l m : List V)
    (hs : l ⊆ m) (hl : l.length = m.length) :
    ∀ s, F (s ++ m) = G (s ++ m) → F (s ++ l) = G (s ++ l) := by
  induction l generalizing m with
  | nil =>
    have : m = [] := by simpa using hl.symm
    subst m
    exact fun _ h => h
  | cons x t ih =>
    intro s hh
    by_cases hx : x ∈ t
    · rw [alt_dup a x t hx, alt_dup b x t hx]
    obtain ⟨u,v,rfl⟩ := List.append_of_mem (hs (List.mem_cons_self ..))
    have p : (u ++ x::v).Perm (x::(u++v)) := List.perm_middle
    have ht : t ⊆ u ++ v := by
      intro y hy
      rcases List.mem_cons.mp (p.subset (hs (List.mem_cons_of_mem x hy))) with h | h
      · exact False.elim (hx (h ▸ hy))
      · exact h
    have w := ih (u ++ v) ht (Nat.succ.inj (hl.trans p.length_eq)) (s ++ [x])
    simp only [List.append_assoc, List.singleton_append] at w
    exact w (alt_eq_perm a b p s hh)

theorem top_unique (a : Alt F) (b : Alt G) (f : Head F) (g : Head G)
    (h : F E = G E) (l : List V) (hl : l.length = 7) : F l = G l := by
  have main (t s : List V) (hs : s ⊆ E) (ht : t.length + s.length = 7) :
      F (t ++ s) = G (t ++ s) := by
    induction t generalizing s with
    | nil =>
      simp only [List.nil_append]
      exact alt_span a b s E hs (by simp at ht; exact ht) [] h
    | cons x t ih =>
      simp only [List.cons_append]
      exact (f (t++s) x).trans ((tcongr (fun i => by
        have w := ih (e i::s) (by
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hm
          · exact List.mem_map.mpr ⟨i, (by decide : ∀ k, k ∈ ix) i, rfl⟩
          · exact hs hm) (by simp at ht ⊢; omega)
        have z : F (e i::(t++s)) = G (e i::(t++s)) :=
          alt_eq_perm a b List.perm_middle [] w
        exact congrArg (· * x i) z)).trans (g (t++s) x).symm)
  simpa using main l [] (by simp) (by simp [hl])

def D : List V → List V → Rat
  | [], ys => if ys.isEmpty then 1 else 0
  | x::xs, ys => pick ys (fun y t => dot x y * D xs t)

theorem D_alt (xs : List V) : Alt (D xs) := by
  induction xs with
  | nil => intro s x y t; cases s <;> simp [D, Rat.neg_zero]
  | cons x xs ih =>
    apply pick_alt (fun y t => dot x y * D xs t)
    intro y s u v t
    dsimp only
    rw [ih s, Rat.mul_neg]

theorem D_head (xs : List V) : Head (D xs) := by
  induction xs with
  | nil =>
    intro s x
    simp [D, tzero]
  | cons x xs ih =>
    apply pick_head (fun y t => dot x y * D xs t)
    · intro t
      simp only [Rat.mul_comm _ (D xs t)]
      exact lin_mul _ (lin_dot x)
    · intro y t
      exact lin_mul _ (ih t)

theorem D_col (xs : List V) (y : V) (ys : List V) :
    D xs (y::ys) = pick xs (fun x t => dot y x * D t ys) := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    simp only [D, pick, dot_comm x y]
    congr 1
    have hh : (fun a t => dot x a * D xs (y::t)) =
        (fun a t => pick xs (fun b u => dot y b * (dot x a * D u t))) := by
      funext a t
      rw [ih, ← pick_mul]
      apply congrArg (pick xs)
      funext b u
      grind
    rw [hh, pick_comm]
    simp only [pick_mul]

theorem D_sym (xs ys : List V) : D xs ys = D ys xs := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    rw [D_col ys, D]
    simp only [ih]

theorem D_map (P : M) (xs ys : List V) :
    D (xs.map (mv P)) ys = D xs (ys.map (mv (trp P))) := by
  induction xs generalizing ys with
  | nil => simp [D]
  | cons x xs ih => simp only [List.map_cons, D, pick_map, dot_move, ih]

def det (P : M) := D E (E.map (mv P))

theorem D_E : D E E = 1 := by
  have unit (i : I) (t : List I) (h : i ∉ t) (xs : List V) :
      D (e i::xs) (e i::t.map e) = D xs (t.map e) := by
    rw [D, pick, dot_e]
    have hg (s : List V) : pick (t.map e) (fun a u => dot (e i) a * D xs (s++u)) = 0 := by
      induction t generalizing s with
      | nil => rfl
      | cons j t ih =>
        have ne : i ≠ j := fun he => h (List.mem_cons.mpr (.inl he))
        simp only [List.map_cons, pick, dot_e]
        have w := ih (fun ht => h (List.mem_cons_of_mem _ ht)) (s ++ [e j])
        simp only [List.append_assoc, List.singleton_append, dot_e] at w
        rw [w, show e j i = 0 from by simp [e, Ne.symm ne], Rat.zero_mul,
          Rat.sub_self]
    have hz := hg [e i]
    simp only [List.singleton_append] at hz
    rw [hz, show e i i = 1 from by simp [e]]
    grind
  have go (l : List I) (h : l.Nodup) : D (l.map e) (l.map e) = 1 := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.map_cons, unit a l (List.nodup_cons.mp h).1, ih (List.nodup_cons.mp h).2]
  exact go ix (by decide)

theorem det_trp (P : M) : det (trp P) = det P := by
  unfold det
  rw [← D_map, D_sym]

theorem top_pull (a : Alt F) (h : Head F) (P : M) :
    F (E.map (mv P)) = det P * F E := by
  have w : F (E.map (mv P)) = F E * D E (E.map (mv P)) := by
    apply top_unique a (G := fun l => F E * D E l)
    · intro s x y t
      dsimp only
      rw [D_alt E s x y t, Rat.mul_neg]
    · exact h
    · exact fun t => lin_mul _ (D_head E t)
    · rw [D_E, Rat.mul_one]
    · rfl
  exact w.trans (Rat.mul_comm ..)


abbrev Form := V → V → V → Rat
def blade (i j k : I) (x y z : V) : Rat :=
  x i * (y j * z k - y k * z j) + x j * (y k * z i - y i * z k) +
  x k * (y i * z j - y j * z i)

def phi (x y z : V) : Rat :=
  blade 0 1 2 x y z + blade 0 3 4 x y z + blade 0 5 6 x y z +
  blade 1 3 5 x y z - blade 1 4 6 x y z - blade 2 3 6 x y z - blade 2 4 5 x y z

theorem phi12 (x y z : V) : phi x y z = -phi y x z := by
  unfold phi blade
  grind

theorem phi23 (x y z : V) : phi x y z = -phi x z y := by
  unfold phi blade
  grind

theorem phi1 (y z : V) : Lin (fun x => phi x y z) := by
  intro x
  simp [phi, blade, total, ix, e]
  grind

theorem lin_neg {f g : V → Rat} (h : Lin f) (w : ∀ x, g x = -f x) : Lin g := by
  have he : g = fun x => -1 * f x := by funext x; rw [w]; grind
  rw [he]
  exact lin_mul _ h

theorem phi2 (x z : V) : Lin (fun y => phi x y z) :=
  lin_neg (phi1 x z) (fun y => phi12 x y z)

theorem phi3 (x y : V) : Lin (fun z => phi x y z) :=
  lin_neg (phi2 x y) (fun z => phi23 x y z)

def tail3 {A R : Type} [Zero R] (f : A → A → A → R) : List A → R
  | [x,y,z] => f x y z
  | _ => 0

theorem tail_alt : Alt (tail3 phi) := by
  intro s x y t
  match s, t with
  | [], [] => exact Rat.neg_zero.symm
  | [], [a] => exact phi12 x y a
  | [], _::_::_ => exact Rat.neg_zero.symm
  | [a], [] => exact phi23 a x y
  | [_], _::_ => exact Rat.neg_zero.symm
  | _::_::[], _ | _::_::_::[], _ | _::_::_::_::_, _ => exact Rat.neg_zero.symm

theorem tail_head : Head (tail3 phi) := by
  intro t
  match t with
  | [y,z] => exact phi1 y z
  | [] | [_] | _::_::_::_ => intro x; simp [tail3, tzero]

def wedge2 {A R : Type} [Zero R] [Sub R] [Mul R]
    (f : A → A → R) (g : List A → R) (l : List A) :=
  pick l (fun a u => pick u (fun b v => f a b * g v))

theorem wedge_alt (f : V → V → Rat) (a : Alt F) : Alt (wedge2 f F) := by
  apply pick_alt
  intro x
  apply pick_alt
  intro y s u v t
  dsimp only
  rw [a s, Rat.mul_neg]

theorem wedge_head (f : V → V → Rat) (a : ∀ x, Lin (f x))
    (b : ∀ y, Lin (fun x => f x y)) (h : Head F) : Head (wedge2 f F) := by
  apply pick_head
  · intro t x
    dsimp only
    have w (y : V) (u : List V) :
        f x y * F u = total ix (fun i => f (e i) y * F u * x i) := by
      have z := b y x
      dsimp only at z
      rw [z, ← tmulR]
      exact tcongr (fun i => by grind)
    simp only [w, pick_total]
    apply tcongr
    intro i
    simp only [Rat.mul_comm _ (x i), pick_mul]
  · intro x
    apply pick_head
    · intro u
      simp only [Rat.mul_comm _ (F u)]
      exact lin_mul _ (a x)
    · intro y t
      exact lin_mul _ (h t)

def W (f : Form) (u v : V) := wedge2 (f u) (wedge2 (f v) (tail3 f))
def B (f : Form) (u v : V) := W f u v E / 24

theorem W_top (u v : V) : Alt (W phi u v) ∧ Head (W phi u v) :=
  ⟨wedge_alt _ (wedge_alt _ tail_alt),
   wedge_head _ (phi3 u) (phi2 u) (wedge_head _ (phi3 v) (phi2 v) tail_head)⟩

def pull (P : M) (f : Form) : Form :=
  fun x y z => f (mv P x) (mv P y) (mv P z)

theorem W_pull (P : M) (f : Form) (u v : V) (l : List V) :
    W (pull P f) u v l = W f (mv P u) (mv P v) (l.map (mv P)) := by
  have tail (t : List V) : tail3 (pull P f) t = tail3 f (t.map (mv P)) := by
    match t with
    | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_ => rfl
  simp only [W, wedge2, pick_map, tail, pull]

theorem Hitchin_naturality (P : M) (u v : V) :
    B (pull P phi) u v = det P * B phi (mv P u) (mv P v) := by
  unfold B
  rw [W_pull, top_pull (W_top ..).1 (W_top ..).2]
  simp only [Rat.div_def, Rat.mul_assoc]

theorem W_lin1 (v : V) : Lin (fun u => W phi u v E) := by
  intro x
  have hh (a b : V) (r : Rat) : phi x a b * r =
      total ix (fun i => x i * (phi (e i) a b * r)) := by
    have z := phi1 a b x
    dsimp only at z
    rw [z, ← tmulR]
    exact tcongr (fun i => by grind)
  simp only [W, wedge2, hh, pick_total, Rat.mul_comm _ (x _), pick_mul]

theorem W_lin2 (u : V) : Lin (W phi u · E) := by
  intro x
  have hh (a b : V) (r : Rat) : phi x a b * r =
      total ix (fun i => x i * (phi (e i) a b * r)) := by
    have z := phi1 a b x
    dsimp only at z
    rw [z, ← tmulR]
    exact tcongr (fun i => by grind)
  simp only [W, wedge2, hh, pick_total, Rat.mul_comm _ (x _), pick_mul, ← tmul]
  apply tcongr
  intro i
  rw [← pick_mul]
  apply congrArg (pick E)
  funext a t
  rw [← pick_mul]
  apply congrArg (pick t)
  funext b s
  grind


/-- Integer coefficients in the ordered coframe. -/
def coeff (i j k : I) : Int :=
  match i.val, j.val with
  | 0, 1 => if k = 2 then 1 else 0
  | 0, 2 => if k = 1 then -1 else 0
  | 1, 0 => if k = 2 then -1 else 0
  | 1, 2 => if k = 0 then 1 else 0
  | 2, 0 => if k = 1 then 1 else 0
  | 2, 1 => if k = 0 then -1 else 0
  | 0, 3 => if k = 4 then 1 else 0
  | 0, 4 => if k = 3 then -1 else 0
  | 3, 0 => if k = 4 then -1 else 0
  | 3, 4 => if k = 0 then 1 else 0
  | 4, 0 => if k = 3 then 1 else 0
  | 4, 3 => if k = 0 then -1 else 0
  | 0, 5 => if k = 6 then 1 else 0
  | 0, 6 => if k = 5 then -1 else 0
  | 5, 0 => if k = 6 then -1 else 0
  | 5, 6 => if k = 0 then 1 else 0
  | 6, 0 => if k = 5 then 1 else 0
  | 6, 5 => if k = 0 then -1 else 0
  | 1, 3 => if k = 5 then 1 else 0
  | 1, 5 => if k = 3 then -1 else 0
  | 3, 1 => if k = 5 then -1 else 0
  | 3, 5 => if k = 1 then 1 else 0
  | 5, 1 => if k = 3 then 1 else 0
  | 5, 3 => if k = 1 then -1 else 0
  | 1, 4 => if k = 6 then -1 else 0
  | 1, 6 => if k = 4 then 1 else 0
  | 4, 1 => if k = 6 then 1 else 0
  | 4, 6 => if k = 1 then -1 else 0
  | 6, 1 => if k = 4 then -1 else 0
  | 6, 4 => if k = 1 then 1 else 0
  | 2, 3 => if k = 6 then -1 else 0
  | 2, 6 => if k = 3 then 1 else 0
  | 3, 2 => if k = 6 then 1 else 0
  | 3, 6 => if k = 2 then -1 else 0
  | 6, 2 => if k = 3 then -1 else 0
  | 6, 3 => if k = 2 then 1 else 0
  | 2, 4 => if k = 5 then -1 else 0
  | 2, 5 => if k = 4 then 1 else 0
  | 4, 2 => if k = 5 then 1 else 0
  | 4, 5 => if k = 2 then -1 else 0
  | 5, 2 => if k = 4 then -1 else 0
  | 5, 4 => if k = 2 then 1 else 0
  | _, _ => 0

set_option maxHeartbeats 6000000 in
theorem phi_coeff : ∀ i j k, phi (e i) (e j) (e k) = (coeff i j k : Rat) := by
  decide +kernel

theorem pick_cast (l : List I) (f : I → List I → Int) :
    ((pick l f : Int) : Rat) = pick l (fun a t => (f a t : Rat)) := by
  induction l generalizing f <;> simp_all [pick, Rat.intCast_sub]

def iw (i j : I) : Int :=
  pick ix (fun a t => pick t (fun b s =>
    if coeff i a b = 0 then 0 else coeff i a b *
    pick s (fun c r => pick r (fun d u =>
      if coeff j c d = 0 then 0 else coeff j c d * tail3 coeff u))))

theorem W_coeff (i j : I) : W phi (e i) (e j) E = (iw i j : Rat) := by
  have hh (a b c : I) (x : Int) :
      (if coeff a b c = 0 then 0 else coeff a b c * x) = coeff a b c * x := by
    split <;> simp_all
  have ht (t : List I) : tail3 phi (t.map e) = ((tail3 coeff t : Int) : Rat) := by
    match t with
    | [] | [_] | [_,_] | _::_::_::_::_ => rfl
    | [x,y,z] => exact phi_coeff x y z
  simp only [W, wedge2, E, pick_map, iw, hh, pick_cast, Rat.intCast_mul, phi_coeff, ht]

set_option maxHeartbeats 8000000 in
theorem iw_table : ∀ i j, iw i j = if i = j then 24 else 0 := by
  decide +kernel

theorem W_basis (i j : I) : W phi (e i) (e j) E = 24 * e i j := by
  rw [W_coeff, iw_table, e]
  split <;> decide +kernel

theorem Hitchin_Fano (u v : V) : B phi u v = dot u v := by
  have b (i : I) : W phi (e i) v E = 24 * v i := by
    have h := W_lin2 (e i) v
    simp only [W_basis, Rat.mul_assoc, tmul] at h
    exact h.trans (congrArg (24 * ·) (dot_e i v))
  have z := W_lin1 v u
  simp only [b, Rat.mul_assoc, tmul] at z
  change W phi u v E = 24 * dot v u at z
  unfold B
  rw [z, dot_comm]
  grind

set_option maxHeartbeats 800000

theorem sq (x : Rat) : 0 ≤ x*x := by
  rcases Rat.nonneg_total x with h | h
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg h h
    grind

theorem cube_one {x : Rat} (h : x^3 = 1) : x = 1 := by
  have w := sq (2*x+1)
  have hpos : 0 < x*x+x+1 := by grind
  have hh : (x-1)*(x*x+x+1) = 0 := by grind
  have := (Rat.mul_eq_zero.mp hh).resolve_right (Rat.ne_of_gt hpos)
  grind

theorem D_conformal (P : M) (c : Rat) (h : ∀ x y, dot x y = c * dot (mv P x) (mv P y))
    (xs ys : List V) :
    D xs ys = c ^ xs.length * D (xs.map (mv P)) (ys.map (mv P)) := by
  induction xs generalizing ys with
  | nil => simp [D]
  | cons x xs ih =>
    simp only [List.map_cons, D, pick_map, List.length_cons, Rat.pow_succ]
    rw [← pick_mul]
    apply congrArg (pick ys)
    funext a t
    rw [h x a, ih t]
    grind

theorem det_ninth (P : M) (h : pull P phi = phi) : det P ^ 9 = 1 := by
  have w (x y : V) : dot x y = det P * dot (mv P x) (mv P y) := by
    simpa only [h, Hitchin_Fano] using Hitchin_naturality P x y
  have hh := D_conformal P (det P) w E E
  rw [D_E, top_pull (D_alt _) (D_head _), D_map] at hh
  change 1 = det P ^ 7 * (det P * det (trp P)) at hh
  rw [det_trp] at hh
  grind

theorem G2_subset_SO (P : M) (h : pull P phi = phi) :
    det P = 1 ∧ (∀ u v, dot (mv P u) (mv P v) = dot u v) ∧ mm (trp P) P = e := by
  have hh := det_ninth P h
  have d : det P = 1 := cube_one (cube_one (by grind))
  have w (x y : V) : dot (mv P x) (mv P y) = dot x y := by
    simpa only [h, d, Hitchin_Fano, Rat.one_mul] using (Hitchin_naturality P x y).symm
  refine ⟨d, w, ?_⟩
  funext i j
  change dot (trp P i) (trp P j) = e i j
  simpa only [mv_e, dot_e, show e j i = e i j from by simp [e, eq_comm]] using w (e i) (e j)

def times (c : Rat) (f : Form) : Form := fun x y z => c * f x y z

theorem B_times (c : Rat) (f : Form) (u v : V) :
    B (times c f) u v = c^3 * B f u v := by
  have ht (t : List V) : tail3 (times c f) t = c * tail3 f t := by
    match t with
    | [_,_,_] => rfl
    | [] | [_] | [_,_] | _::_::_::_::_ => simp [tail3]
  have w (a b : Rat) : c*a*(c*b) = c^2 * (a*b) := by grind
  have z (a b : Rat) : c*a*(c^2*b) = c^3 * (a*b) := by grind
  simp only [B, W, wedge2, ht, times, w, z, pick_mul, Rat.div_def, Rat.mul_assoc]

theorem diag_mv (d x : V) (i : I) : mv (diag d) x i = d i * x i := by
  change total ix (fun j => d i * e i j * x j) = _
  simp only [Rat.mul_assoc, tmul]
  exact congrArg (d i * ·) (dot_e i x)

theorem scalar_law (r : Rat) :
    pull (diag (fun _ => r)) phi = times (r^3) phi ∧
    ∀ u v, B (pull (diag (fun _ => r)) phi) u v = r^9 * B phi u v := by
  have h : pull (diag (fun _ => r)) phi = times (r^3) phi := by
    funext x y z
    simp only [pull, times, phi, blade, diag_mv]
    grind
  refine ⟨h, fun u v => ?_⟩
  rw [h, B_times]
  grind


def Lines (d : V) (c : Rat) : Prop :=
  d 0*d 1*d 2 = c ∧ d 0*d 3*d 4 = c ∧ d 0*d 5*d 6 = c ∧ d 1*d 3*d 5 = c ∧
  d 1*d 4*d 6 = c ∧ d 2*d 3*d 6 = c ∧ d 2*d 4*d 5 = c

theorem blade_diag (d : V) (i j k : I) (x y z : V) :
    blade i j k (mv (diag d) x) (mv (diag d) y) (mv (diag d) z) =
    d i * d j * d k * blade i j k x y z := by
  simp only [blade, diag_mv]
  grind

theorem diag_iff (d : V) (c : Rat) : pull (diag d) phi = times c phi ↔ Lines d c := by
  constructor
  · intro h
    have w (i j k : I) := congrFun (congrFun (congrFun h (e i)) (e j)) (e k)
    unfold Lines
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := w 0 1 2; simp [pull, times, phi, blade, e, diag_mv] at this; grind
    · have := w 0 3 4; simp [pull, times, phi, blade, e, diag_mv] at this; grind
    · have := w 0 5 6; simp [pull, times, phi, blade, e, diag_mv] at this; grind
    · have := w 1 3 5; simp [pull, times, phi, blade, e, diag_mv] at this; grind
    · have := w 1 4 6; simp [pull, times, phi, blade, e, diag_mv] at this; grind
    · have := w 2 3 6; simp [pull, times, phi, blade, e, diag_mv] at this; grind
    · have := w 2 4 5; simp [pull, times, phi, blade, e, diag_mv] at this; grind
  · rintro ⟨a,b,w,r,s,t,u⟩
    funext x y z
    simp only [pull, times, phi, blade_diag, a,b,w,r,s,t,u]
    grind

theorem nzmul {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) : a*b ≠ 0 :=
  fun h => (Rat.mul_eq_zero.mp h).elim ha hb

theorem cancelQ {a b c : Rat} (h : a ≠ 0) (e' : a*b = a*c) : b = c := by
  have hh : a*(b-c) = 0 := by grind
  have := (Rat.mul_eq_zero.mp hh).resolve_left h
  grind

theorem diag_square (d : V) (c : Rat) (h : pull (diag d) phi = times c phi) (i : I) :
    det (diag d) * (d i*d i) = c^3 := by
  have w := Hitchin_naturality (diag d) (e i) (e i)
  have v : mv (diag d) (e i) = fun j => d i * e i j := by
    funext j
    rw [diag_mv]
    unfold e
    split <;> grind
  rw [h, B_times, Hitchin_Fano, Hitchin_Fano, v, dot_e] at w
  have z : dot (fun j => d i * e i j) (fun j => d i * e i j) = d i*d i := by
    have hh := dot_e i (fun j => d i * e i j)
    change total ix (fun j => d i * e i j * (d i * e i j)) = _
    simp only [Rat.mul_assoc, tmul]
    unfold dot at hh
    rw [hh]
    simp [e]
  rw [z, show e i i = 1 from by simp [e], Rat.mul_one] at w
  exact w.symm

def Signs (d : V) (r a b t : Rat) : Prop :=
  a*a = 1 ∧ b*b = 1 ∧ t*t = 1 ∧
  d 0 = r*a ∧ d 1 = r*b ∧ d 2 = r*(a*b) ∧ d 3 = r*t ∧
  d 4 = r*(a*t) ∧ d 5 = r*(b*t) ∧ d 6 = r*(a*b*t)


theorem sign_iff (a : Rat) : a*a = 1 ↔ a = 1 ∨ a = -1 := by
  have w := Rat.mul_eq_zero (a := a-1) (b := a+1)
  grind

theorem normalize_three (r x y z : Rat) (hr : r ≠ 0) (hw : x*y*z = r^3)
    (hx : x*x = r*r) (hy : y*y = r*r) :
    z = r * ((x/r)*(y/r)) := by
  have h0 := Rat.div_mul_cancel (a := x) hr
  have h1 := Rat.div_mul_cancel (a := y) hr
  have h2 := nzmul (nzmul hr hr) hr
  apply cancelQ h2
  calc
    _ = x*y*z*z := by grind
    _ = _ := by grind

theorem diagonal_classification (d : V) (hd : ∀ i, d i ≠ 0) (c : Rat) :
    pull (diag d) phi = times c phi ↔
    ∃ r a b t, r ≠ 0 ∧ c = r^3 ∧ Signs d r a b t := by
  constructor
  · intro h
    obtain ⟨h0,h1,_,h3,_,h5,_⟩ := (diag_iff d c).mp h
    have hc : c ≠ 0 := h0 ▸ nzmul (nzmul (hd 0) (hd 1)) (hd 2)
    have hn : det (diag d) ≠ 0 := by
      intro hz
      have w := diag_square d c h 0
      have := nzmul (nzmul hc hc) hc
      grind
    have he (i : I) : d i*d i = d 0*d 0 :=
      cancelQ hn ((diag_square d c h i).trans (diag_square d c h 0).symm)
    let r := c / (d 0 * d 0)
    have hr : r * (d 0 * d 0) = c := Rat.div_mul_cancel (nzmul (hd 0) (hd 0))
    have hr0 : r ≠ 0 := by intro z; rw [z, Rat.zero_mul] at hr; exact hc hr.symm
    have rr : r*r = d 0*d 0 := by
      have hn0 := nzmul (hd 0) (hd 0)
      apply cancelQ (nzmul hn0 hn0)
      calc
        _ = (r*(d 0*d 0))*(r*(d 0*d 0)) := by grind
        _ = (d 0*d 0)*(d 1*d 1)*(d 2*d 2) := by rw [hr, ← h0]; grind
        _ = _ := by rw [he 1, he 2]
    have hr3 : c = r^3 := by rw [← hr, ← rr]; grind
    have hh (i : I) : d i*d i = r*r := (he i).trans rr.symm
    have m (i : I) : d i = r*(d i/r) :=
      (Rat.mul_comm .. |>.trans (Rat.div_mul_cancel hr0)).symm
    have s (i : I) : d i/r*(d i/r) = 1 := by
      apply cancelQ (nzmul hr0 hr0)
      have := m i
      calc
        _ = (r*(d i/r))*(r*(d i/r)) := by grind
        _ = _ := by rw [← this, hh, Rat.mul_one]
    refine ⟨r,d 0/r,d 1/r,d 3/r,hr0,hr3,s 0,s 1,s 3,m 0,m 1,
      normalize_three _ _ _ _ hr0 (h0.trans hr3) (hh 0) (hh 1),m 3,
      normalize_three _ _ _ _ hr0 (h1.trans hr3) (hh 0) (hh 3),
      normalize_three _ _ _ _ hr0 (h3.trans hr3) (hh 1) (hh 3), ?_⟩
    have ht := normalize_three _ _ _ _ hr0 (h0.trans hr3) (hh 0) (hh 1)
    rw [normalize_three _ _ _ _ hr0 (h5.trans hr3) (hh 2) (hh 3)]
    rw [cancelQ hr0 ((m 2).symm.trans ht)]
  · rintro ⟨r,a,b,t,_,rfl,ha,hb,ht,h0,h1,h2,h3,h4,h5,h6⟩
    apply (diag_iff d _).mpr
    simp only [Lines, h0,h1,h2,h3,h4,h5,h6]
    grind

theorem leg_lattice (k : I → Int) (c : Int)
    (h : k 0+k 1+k 2 = c ∧ k 0+k 3+k 4 = c ∧ k 0+k 5+k 6 = c ∧
      k 1+k 3+k 5 = c ∧ k 1+k 4+k 6 = c ∧ k 2+k 3+k 6 = c ∧ k 2+k 4+k 5 = c) :
    ∀ i, 3*k i = c := by
  apply cases7 <;> omega

theorem broken_leg :
    ¬ ∃ c, pull (diag (fun i => if i = 0 then 2 else 1)) phi = times c phi := by
  rintro ⟨c,h⟩
  have w := (diag_iff _ _).mp h
  simp [Lines] at w
  grind


namespace Cone

abbrev Vec (n : Nat) := Fin n → Rat
abbrev Mat (n : Nat) := Fin n → Vec n
variable {n : Nat}
def sum : {n : Nat} → Vec n → Rat
  | 0, _ => 0
  | _+1, f => f 0 + sum (fun i => f i.succ)
def Id (n : Nat) : Mat n := fun i j => if i = j then 1 else 0
def T (A : Mat n) : Mat n := fun i j => A j i
def mul (A B : Mat n) : Mat n := fun i j => sum (fun k => A i k * B k j)
infixl:72 " ⬝ " => mul
def diagonal (a : Vec n) : Mat n := fun i j => if i = j then a i else 0
def trace (A : Mat n) := sum (fun i => A i i)
def wtr (a : Vec n) (H : Mat n) := sum (fun i => a i * H i i)
def Positive (a : Vec n) := ∀ i, 0 < a i
def off (A : Mat (n+1)) : Vec n := fun i => A 0 i.succ
def rest (a : Vec (n+1)) : Vec n := fun i => a i.succ
def schur (A : Mat (n+1)) : Mat n :=
  fun i j => A i.succ j.succ - (off A i * off A j) * (A 0 0)⁻¹

/-- The positive-pivot test, over rationals, in fixed elimination order. -/
def SPD : {n : Nat} → Mat n → Prop
  | 0, _ => True
  | _+1, X => T X = X ∧ 0 < X 0 0 ∧ SPD (schur X)

def pivDet : {n : Nat} → Mat n → Rat
  | 0, _ => 1
  | _+1, X => X 0 0 * pivDet (schur X)

def volume : {n : Nat} → Vec n → Rat
  | 0, _ => 1
  | _+1, a => a 0 * volume (rest a)

def mass (a : Vec n) (X : Mat n) := volume a * pivDet X
def opt (a : Vec n) (r : Rat) : Mat n := diagonal (fun i => r / a i)

theorem scg {f g : Vec n} (h : ∀ i, f i = g i) : sum f = sum g := congrArg sum (funext h)
theorem sz (n : Nat) : sum (fun _ : Fin n => 0) = 0 := by
  induction n <;> simp [sum, *, Rat.zero_add]
theorem sadd (f g : Vec n) : sum (fun i => f i + g i) = sum f + sum g := by
  induction n with
  | zero => simp [sum, Rat.zero_add]
  | succ n ih => simp only [sum, ih]; grind
theorem smul (a : Rat) (f : Vec n) : sum (fun i => a * f i) = a * sum f := by
  induction n with
  | zero => simp [sum]
  | succ n ih => simp only [sum, ih, Rat.mul_add]
theorem smulR (a : Rat) (f : Vec n) : sum (fun i => f i * a) = sum f * a := by
  induction n with
  | zero => simp [sum]
  | succ n ih => simp only [sum, ih, Rat.add_mul]
theorem scomm {m : Nat} (f : Fin m → Vec n) :
    sum (fun i => sum (f i)) = sum (fun j => sum (fun i => f i j)) := by
  induction m with
  | zero => simp [sum, sz]
  | succ m ih => simp only [sum, sadd, ih (fun i => f i.succ)]

theorem select (f : Vec n) (i : Fin n) :
    sum (fun j => if i = j then f j else 0) = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      simp [sum, Ne.symm (Fin.succ_ne_zero _), sz, Rat.add_zero]
    | succ i => simp [sum, Fin.succ_ne_zero, ih (fun j => f j.succ), Rat.zero_add]

theorem assoc (A B C : Mat n) : A ⬝ B ⬝ C = A ⬝ (B ⬝ C) := by
  funext i j
  simp only [mul, ← smulR, ← smul, Rat.mul_assoc]
  rw [scomm]

theorem flip (A B : Mat n) : T (A ⬝ B) = T B ⬝ T A := by
  funext i j
  exact scg (fun _ => Rat.mul_comm ..)
theorem tt (A : Mat n) : T (T A) = A := rfl
theorem tid (n : Nat) : T (Id n) = Id n := by
  funext i j; simp [T, Id, eq_comm]
theorem left (A : Mat n) : Id n ⬝ A = A := by
  funext i j
  apply Eq.trans _ (select (fun k => A k j) i)
  apply scg
  intro k
  unfold Id
  split <;> simp
theorem right (A : Mat n) : A ⬝ Id n = A := by
  rw [← tt (A ⬝ Id n), flip, tid, left, tt]

theorem diag_left (a : Vec n) (B : Mat n) (i j : Fin n) :
    (diagonal a ⬝ B) i j = a i * B i j := by
  unfold mul diagonal
  apply Eq.trans _ (select (fun k => a i * B k j) i)
  apply scg
  intro k
  split <;> simp
theorem cycle (A B : Mat n) : trace (A ⬝ B) = trace (B ⬝ A) := by
  unfold trace mul
  rw [scomm]
  exact scg (fun _ => scg (fun _ => Rat.mul_comm ..))

theorem diag_T (a : Vec n) : T (diagonal a) = diagonal a := by
  funext i j
  unfold T diagonal
  split <;> grind

theorem diag_schur (a : Vec (n+1)) :
    schur (diagonal a) = diagonal (rest a) := by
  funext i j
  simp [schur, off, diagonal, rest, Ne.symm (Fin.succ_ne_zero _), Rat.sub_eq_add_neg,
    Rat.neg_zero, Rat.add_zero]

theorem diag_SPD (a : Vec n) (h : Positive a) : SPD (diagonal a) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [SPD, diag_T, diag_schur]
    exact ⟨rfl, by simpa [diagonal] using h 0, ih _ (fun i => h i.succ)⟩

theorem bern (n : Nat) (r s : Rat) (hr : 0 < r) (hs : 0 < s) :
    0 ≤ r^(n+1) + n*s^(n+1) - (n+1:Rat)*r*s^n ∧
    (0 < n → r^(n+1) + n*s^(n+1) - (n+1:Rat)*r*s^n = 0 → r = s) := by
  induction n with
  | zero => simp [Rat.pow_succ] <;> grind
  | succ n ih =>
    have h := Rat.mul_nonneg (Rat.le_of_lt hr) ih.1
    have hp := Rat.mul_pos (Rat.natCast_pos.mpr (Nat.succ_pos n)) (Rat.pow_pos (n := n) hs)
    have hq := Rat.mul_nonneg (Rat.le_of_lt hp) (sq (r-s))
    have w :
        r^(n+1+1) + ((n+1:Nat):Rat)*s^(n+1+1) - (((n+1:Nat):Rat)+1)*r*s^(n+1) =
        r*(r^(n+1) + n*s^(n+1) - (n+1:Rat)*r*s^n) +
        (((n+1:Nat):Rat)*s^n)*((r-s)*(r-s)) := by
      simp only [Rat.pow_succ, Rat.natCast_add, show ((1:Nat):Rat) = 1 from rfl]
      grind
    rw [w]
    refine ⟨Rat.add_nonneg h hq, ?_⟩
    intro _ hz
    have hw : (((n+1:Nat):Rat)*s^n)*((r-s)*(r-s)) = 0 := by grind
    have := Rat.mul_eq_zero.mp ((Rat.mul_eq_zero.mp hw).resolve_left (Rat.ne_of_gt hp))
    grind


theorem sum_nn (f : Vec n) (h : ∀ i, 0 ≤ f i) :
    0 ≤ sum f ∧ (sum f = 0 → ∀ i, f i = 0) := by
  induction n with
  | zero => exact ⟨Rat.le_refl, fun _ i => Fin.elim0 i⟩
  | succ n ih =>
    have w := ih (fun i => f i.succ) (fun i => h i.succ)
    have hz := h 0
    rw [sum]
    refine ⟨Rat.add_nonneg hz w.1, fun he i => ?_⟩
    cases i using Fin.cases with
    | zero => grind
    | succ i => exact w.2 (by grind) i

theorem cost_split (a : Vec (n+1)) (X : Mat (n+1)) (ha : Positive a) (hx : SPD X) :
    a 0*X 0 0 + wtr (rest a) (schur X) ≤ wtr a X ∧
    (a 0*X 0 0 + wtr (rest a) (schur X) = wtr a X → ∀ i, off X i = 0) := by
  rw [SPD] at hx
  let f : Vec n := fun i => (a i.succ * (X 0 0)⁻¹) * (off X i * off X i)
  have hp (i : Fin n) := Rat.mul_pos (ha i.succ) (Rat.inv_pos.mpr hx.2.1)
  have hn := sum_nn f (fun i => Rat.mul_nonneg (Rat.le_of_lt (hp i)) (sq _))
  have w : wtr a X = a 0*X 0 0 + (wtr (rest a) (schur X) + sum f) := by
    unfold wtr
    rw [sum, ← sadd]
    apply congrArg (a 0 * X 0 0 + ·)
    apply scg
    intro i
    unfold f rest schur
    grind
  rw [w]
  refine ⟨by grind, fun hw i => ?_⟩
  have he := hn.2 (by grind) i
  have := Rat.mul_eq_zero.mp ((Rat.mul_eq_zero.mp he).resolve_left (Rat.ne_of_gt (hp i)))
  grind

theorem trace_nn (a : Vec n) (X : Mat n) (ha : Positive a) (hx : SPD X) :
    0 ≤ wtr a X ∧ (0 < n → 0 < wtr a X) := by
  induction n with
  | zero => exact ⟨Rat.le_refl, by omega⟩
  | succ n ih =>
    have hw := (cost_split a X ha hx).1
    rw [SPD] at hx
    have h0 := Rat.mul_pos (ha 0) hx.2.1
    have := (ih (rest a) (schur X) (fun i => ha i.succ) hx.2.2).1
    grind

theorem mass_succ (a : Vec (n+1)) (X : Mat (n+1)) :
    mass a X = a 0*X 0 0 * mass (rest a) (schur X) := by
  simp only [mass, pivDet, volume]
  grind

theorem reconstruct (a : Vec (n+1)) (X : Mat (n+1)) (r : Rat) (ha : Positive a)
    (hx : T X = X) (hd : a 0 * X 0 0 = r) (hz : ∀ i, off X i = 0)
    (ht : schur X = opt (rest a) r) : X = opt a r := by
  funext i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · simp [opt, diagonal]
    exact (cancelQ (Rat.ne_of_gt (ha 0)) (hd.trans
      ((Rat.mul_comm ..).trans (Rat.div_mul_cancel (Rat.ne_of_gt (ha 0)))).symm))
  · rename_i j
    simpa [off, opt, diagonal, Ne.symm (Fin.succ_ne_zero j)] using hz j
  · rename_i i
    have hh : X i.succ 0 = X 0 i.succ := congrFun (congrFun hx 0) i.succ
    simpa [opt, diagonal, Fin.succ_ne_zero i] using hh.trans (hz i)
  · rename_i i j
    have hh := congrFun (congrFun ht i) j
    simpa [schur, hz, opt, diagonal, rest, Rat.sub_eq_add_neg, Rat.neg_zero,
      Rat.add_zero] using hh

theorem tr_opt (b : Vec n) (s : Rat) (hb : Positive b) : wtr b (opt b s) = n*s := by
  induction n with
  | zero => simp [wtr, sum]
  | succ m jm =>
    have w : wtr b (opt b s) = b 0 * (s / b 0) + wtr (rest b) (opt (rest b) s) := by
      simp [wtr, sum, opt, diagonal, rest]
    rw [w, jm (rest b) (fun i => hb i.succ), Rat.mul_comm, Rat.div_mul_cancel (Rat.ne_of_gt (hb 0)),
      Rat.natCast_add, show ((1:Nat):Rat) = 1 from rfl]
    grind

/-- Weighted AM-GM, in sublevel form. The equality conclusion includes
    all off-diagonal entries, by the Schur complement loss. -/
theorem determinant_trace (a : Vec n) (X : Mat n) (r : Rat) (ha : Positive a)
    (hx : SPD X) (hr : 0 < r) (ht : wtr a X ≤ n*r) :
    mass a X ≤ r^n ∧ (mass a X = r^n → X = opt a r) := by
  induction n generalizing r with
  | zero =>
    refine ⟨by simp [mass, volume, pivDet], fun _ => ?_⟩
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    have hw := cost_split a X ha hx
    rw [SPD] at hx
    rw [mass_succ]
    have ha' : Positive (rest a) := fun i => ha i.succ
    have hp := Rat.mul_pos (ha 0) hx.2.1
    by_cases hn : n = 0
    · subst n
      have ht0 : wtr (rest a) (schur X) = 0 := rfl
      have hm : mass (rest a) (schur X) = 1 := Rat.one_mul _
      rw [hm, Rat.mul_one, Rat.pow_succ, Rat.pow_zero, Rat.one_mul]
      have hl : ((0+1 : Nat):Rat) = 1 := rfl
      rw [hl, Rat.one_mul] at ht
      refine ⟨by grind, fun he => reconstruct a X r ha hx.1 he (fun i => Fin.elim0 i) ?_⟩
      funext i
      exact Fin.elim0 i
    have hn' : 0 < n := Nat.pos_of_ne_zero hn
    have hnr := Rat.natCast_pos.mpr hn'
    have hp' := (trace_nn _ _ ha' hx.2.2).2 hn'
    let x := a 0 * X 0 0
    let s := (((n+1:Nat):Rat)*r - x) / (n:Rat)
    have hs : s * (n:Rat) = ((n+1:Nat):Rat)*r - x := Rat.div_mul_cancel (Rat.ne_of_gt hnr)
    have hs0 : 0 < s := (Rat.mul_pos_iff_of_pos_right hnr).mp (by rw [hs]; unfold x; grind)
    have ht' : wtr (rest a) (schur X) ≤ n*s := by
      rw [Rat.mul_comm, hs]; unfold x; grind
    obtain ⟨h1,h2⟩ := ih (rest a) (schur X) s ha' hx.2.2 hs0 ht'
    have h3 := Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt hp)
    have h4 := bern n r s hr hs0
    have w : r^(n+1) - x*s^n =
        r^(n+1) + n*s^(n+1) - (n+1:Rat)*r*s^n := by
      rw [Rat.natCast_add, show ((1:Nat):Rat) = 1 from rfl] at hs
      rw [Rat.pow_succ s]
      have he : x = (n+1:Rat)*r - s*n := by grind
      rw [he]
      grind
    change x * _ ≤ _ ∧ (x * _ = _ → _)
    change x * _ ≤ x * _ at h3
    have hb : x*s^n ≤ r^(n+1) := (Rat.le_iff_sub_nonneg _ _).mpr (by rw [w]; exact h4.1)
    refine ⟨Rat.le_trans h3 hb, fun he => ?_⟩
    have heq : x*s^n = r^(n+1) := Rat.le_antisymm hb (he ▸ h3)
    have hrs := h4.2 hn' (by rw [← w, heq, Rat.sub_self])
    have hu := h2 (cancelQ (Rat.ne_of_gt hp) (he.trans heq.symm))
    rw [hrs] at ht ⊢
    rw [hrs, Rat.natCast_add, show ((1:Nat):Rat) = 1 from rfl] at hs
    have hx0 : x = s := by grind
    have hopt : wtr (rest a) (schur X) = n*s := by
      rw [hu]
      exact tr_opt _ s ha'
    exact reconstruct a X s ha hx.1 hx0 (hw.2 (by unfold x at hs; grind)) hu


theorem mass_opt (a : Vec n) (ha : Positive a) : mass a (opt a 1) = 1 := by
  induction n with
  | zero => exact Rat.one_mul _
  | succ n ih =>
    rw [mass_succ]
    unfold opt
    rw [diag_schur]
    change a 0 * (1 / a 0) * mass (rest a) (opt (rest a) 1) = 1
    rw [ih (rest a) (fun i => ha i.succ), Rat.mul_one, Rat.mul_comm,
      Rat.div_mul_cancel (Rat.ne_of_gt (ha 0))]

theorem opt_SPD (a : Vec n) (ha : Positive a) : SPD (opt a 1) := by
  apply diag_SPD
  intro i
  dsimp only
  rw [Rat.div_def, Rat.one_mul]
  exact Rat.inv_pos.mpr (ha i)

theorem opt_inv (a : Vec n) (ha : Positive a) : diagonal a ⬝ opt a 1 = Id n := by
  funext i j
  rw [diag_left]
  unfold opt diagonal Id
  split
  · exact (Rat.mul_comm ..).trans (Rat.div_mul_cancel (Rat.ne_of_gt (ha i)))
  · exact Rat.mul_zero _

theorem one_pow (n : Nat) : (1:Rat)^n = 1 := by
  induction n <;> simp [Rat.pow_succ, *]

structure Frame (n : Nat) where
  a : Vec n
  U : Mat n
  V' : Mat n
  pos : Positive a
  uv : U ⬝ V' = Id n
  vu : V' ⬝ U = Id n

def push (P H : Mat n) := P ⬝ H ⬝ T P
def prior (q : Frame n) := T q.U ⬝ (diagonal q.a ⬝ q.U)
def star (q : Frame n) := push q.V' (opt q.a 1)
def coord (q : Frame n) (H : Mat n) := push q.U H
def detAH (q : Frame n) (H : Mat n) := mass q.a (coord q H)
def cost (q : Frame n) (H : Mat n) := trace (prior q ⬝ H)

theorem undo (P Q H : Mat n) (h : P ⬝ Q = Id n) : push P (push Q H) = H := by
  unfold push
  rw [← assoc, ← assoc, h, left, assoc, ← flip, h, tid, right]

theorem star_right (q : Frame n) : prior q ⬝ star q = Id n := by
  unfold prior star push
  rw [assoc, assoc, ← assoc q.U, ← assoc q.U, q.uv, left, ← assoc (diagonal q.a),
    opt_inv _ q.pos, left, ← flip, q.vu, tid]

theorem star_left (q : Frame n) : star q ⬝ prior q = Id n := by
  have h := congrArg T (star_right q)
  unfold prior star push opt at *
  simpa only [flip, tt, diag_T, tid, assoc] using h

theorem cost_eq (q : Frame n) (H : Mat n) :
    cost q H = wtr q.a (coord q H) := by
  unfold cost prior
  rw [assoc, cycle, assoc, assoc, ← assoc q.U]
  exact scg (fun i => diag_left q.a (coord q H) i i)

def Feasible (q : Frame n) (H : Mat n) : Prop :=
  SPD (coord q H) ∧ 1 ≤ detAH q H ∧ cost q H ≤ n

theorem opt_feasible (q : Frame n) : Feasible q (star q) := by
  unfold Feasible detAH
  rw [cost_eq]
  unfold coord star
  rw [undo _ _ _ q.uv, mass_opt _ q.pos, tr_opt _ _ q.pos, Rat.mul_one]
  exact ⟨opt_SPD _ q.pos, Rat.le_refl, Rat.le_refl⟩

theorem unique (q : Frame n) (H : Mat n) (hh : Feasible q H) : star q = H := by
  obtain ⟨hx,hd,ht⟩ := hh
  rw [cost_eq] at ht
  have w := determinant_trace _ _ 1 q.pos hx (by decide +kernel) (by rw [Rat.mul_one]; exact ht)
  rw [one_pow] at w
  have h := w.2 (Rat.le_antisymm w.1 hd)
  unfold star
  rw [← h]
  exact undo _ _ H q.vu

theorem strict_LogDet (q : Frame n) (H : Mat n)
    (hs : SPD (coord q H)) (hd : 1 ≤ detAH q H) (hne : H ≠ star q) :
    cost q (star q) < cost q H := by
  have ht := (opt_feasible q).2.2
  have hu : ¬ cost q H ≤ n := fun hw => hne (unique q H ⟨hs,hd,hw⟩).symm
  grind

theorem fixed_iff_feasible {C : Type} {p : C → Prop} {R : C → C → Prop}
    {z : C} (hz : p z) (un : ∀ y, p y → R z y)
    (sat : ∀ x y, R x y → p x → p y) (f : C → C) : R z (f z) ↔ p (f z) :=
  ⟨fun h => sat _ _ h hz, un _⟩

theorem metric_fixed_iff (q : Frame n) (P : Mat n) :
    star q = push P (star q) ↔ Feasible q (push P (star q)) :=
  fixed_iff_feasible (R := Eq) (opt_feasible q) (unique q)
    (fun _ _ h hw => h ▸ hw) (push P)

theorem inverse_unique (q : Frame n) (H : Mat n) (h : prior q ⬝ H = Id n) :
    star q = H := by
  rw [← right (star q), ← h, ← assoc, star_left, left]

theorem equivariance (q : Frame n) (P Q : Mat n) (hp : P ⬝ Q = Id n)
    (h : T P ⬝ prior q ⬝ P = prior q) :
    star q = push P (star q) ∧ Feasible q (push P (star q)) := by
  have hw : prior q ⬝ P = T Q ⬝ prior q := by
    have := congrArg (T Q ⬝ ·) h
    simpa only [← assoc, ← flip, hp, tid, left] using this
  have he : star q = push P (star q) := by
    apply inverse_unique
    unfold push
    rw [← assoc, ← assoc, hw, assoc (T Q), star_right, right, ← flip, hp, tid]
  exact ⟨he, (metric_fixed_iff _ _).mp he⟩


/- Construct a rational LDLᵀ frame by recursion on positive pivots. -/
def row (x : Vec n) (U : Mat n) : Vec n := fun i => sum (fun k => x k * U k i)
def upper (x : Vec n) (U : Mat n) : Mat (n+1) :=
  Fin.cases (Fin.cases 1 x) (fun i => Fin.cases 0 (U i))

theorem up_inv (x y : Vec n) (U W : Mat n) (hu : U ⬝ W = Id n)
    (h : ∀ j, y j + row x W j = 0) :
    upper x U ⬝ upper y W = Id (n+1) := by
  funext i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · simp [mul, upper, sum, sz, Id, Rat.add_zero]
  · rename_i j
    simpa [mul, upper, sum, Id, row, Ne.symm (Fin.succ_ne_zero j)] using h j
  · rename_i i
    simp [mul, upper, sum, Id, sz, Fin.succ_ne_zero i, Rat.zero_add]
  · rename_i i j
    simpa [mul, upper, sum, Id, Rat.zero_add] using congrFun (congrFun hu i) j

theorem row_assoc (x : Vec n) (U W : Mat n) :
    row (row x U) W = row x (U ⬝ W) := by
  funext i
  simp only [row, mul, ← smulR, ← smul, Rat.mul_assoc]
  rw [scomm]

theorem row_id (x : Vec n) : row x (Id n) = x := by
  funext i
  apply Eq.trans _ (select x i)
  apply scg
  intro j
  simp [Id, eq_comm]; split <;> simp

def extend (q : Frame n) (p : Rat) (hp : 0 < p) (x : Vec n) : Frame (n+1) where
  a := Fin.cases p q.a
  U := upper x q.U
  V' := upper (fun i => -row x q.V' i) q.V'
  pos := by
    intro i; cases i using Fin.cases
    · exact hp
    · exact q.pos _
  uv := up_inv _ _ _ _ q.uv (by intro j; grind)
  vu := up_inv _ _ _ _ q.vu (by
    intro j
    have h : row (fun i => -row x q.V' i) q.U j = -1 * row (row x q.V') q.U j := by
      unfold row
      rw [← smul]
      exact scg (fun _ => by grind)
    rw [h, row_assoc, q.vu, row_id]
    grind)

theorem prior_entry (q : Frame n) (i j : Fin n) :
    prior q i j = sum (fun k => q.U k i * (q.a k * q.U k j)) := by
  unfold prior
  change sum (fun k => q.U k i * ((diagonal q.a ⬝ q.U) k j)) = _
  simp only [diag_left]

theorem factor (A : Mat n) (ha : SPD A) : ∃ q : Frame n, prior q = A := by
  induction n with
  | zero =>
    have he : Id 0 ⬝ Id 0 = Id 0 := left _
    refine ⟨⟨fun _ => 1, Id 0, Id 0, fun i => Fin.elim0 i, he, he⟩, ?_⟩
    funext i; exact Fin.elim0 i
  | succ n ih =>
    rw [SPD] at ha
    obtain ⟨q,hq⟩ := ih _ ha.2.2
    let x := fun i => off A i * (A 0 0)⁻¹
    have hx (i : Fin n) : A 0 0 * x i = off A i := by
      unfold x
      rw [Rat.mul_comm, ← Rat.div_def, Rat.div_mul_cancel (Rat.ne_of_gt ha.2.1)]
    refine ⟨extend q _ ha.2.1 x, ?_⟩
    funext i j
    rw [prior_entry]
    cases i using Fin.cases <;> cases j using Fin.cases
    · simp [extend, sum, upper, sz, Rat.add_zero]
    · rename_i j
      simpa [extend, sum, upper, sz, Rat.add_zero, off] using hx j
    · rename_i i
      have hh : A i.succ 0 = off A i := (congrFun (congrFun ha.1 i.succ) 0).symm
      simp [extend, sum, upper, sz, Rat.add_zero]
      rw [Rat.mul_comm, hx, hh]
    · rename_i i j
      simp only [sum, extend, upper, Fin.cases_zero, Fin.cases_succ]
      rw [← prior_entry, hq, hx]
      unfold schur x
      grind


def quad (H : Mat n) (x : Vec n) := sum (fun i => row x H i * x i)
def PD (H : Mat n) := ∀ x : Vec n, (∃ i, x i ≠ 0) → 0 < quad H x

theorem quad_push (P H : Mat n) (x : Vec n) :
    quad (push P H) x = quad H (row x P) := by
  unfold quad push
  simp only [← row_assoc]
  unfold row T
  simp only [← smulR, ← smul]
  rw [scomm]
  apply scg; intro i
  apply scg; intro j
  grind

theorem pd_push (P Q H : Mat n) (h : P ⬝ Q = Id n) (hp : PD H) : PD (push P H) := by
  intro x hx
  rw [quad_push]
  apply hp
  apply Classical.byContradiction
  intro he
  have hz (i : Fin n) : row x P i = 0 := by
    by_cases hh : row x P i = 0
    · exact hh
    · exact False.elim (he ⟨i,hh⟩)
  obtain ⟨j,hj⟩ := hx
  apply hj
  have hw : row (row x P) Q j = 0 := by
    change sum (fun i => row x P i * Q i j) = 0
    simp [hz, sz]
  rwa [row_assoc, h, row_id] at hw

theorem spd_pd (H : Mat n) (hh : SPD H) : PD H := by
  obtain ⟨q,rfl⟩ := factor H hh
  rw [show prior q = push (T q.U) (diagonal q.a) from (assoc ..).symm]
  apply pd_push _ (T q.V') _ (by rw [← flip, q.vu, tid])
  intro x hx
  have w (i : Fin n) : row x (diagonal q.a) i * x i = q.a i * (x i*x i) := by
    have h : row x (diagonal q.a) i = x i * q.a i := by
      apply Eq.trans _ (select (fun k => x k * q.a k) i)
      apply scg; intro j
      simp [diagonal, eq_comm]
      split <;> simp
    rw [h]
    grind
  have z := sum_nn (fun i => row x (diagonal q.a) i * x i) (by
    intro i; rw [w]; exact Rat.mul_nonneg (Rat.le_of_lt (q.pos i)) (sq _))
  apply Rat.lt_of_le_of_ne z.1
  intro he
  obtain ⟨i,hi⟩ := hx
  have hh := z.2 he.symm i
  rw [w] at hh
  exact nzmul (Rat.ne_of_gt (q.pos i)) (nzmul hi hi) hh

theorem pd_spd (A : Mat n) (ha : T A = A) (hp : PD A) : SPD A := by
  induction n with
  | zero => trivial
  | succ n ih =>
    have h0 : 0 < A 0 0 := by
      have w := hp (Fin.cases 1 (fun _ => 0)) ⟨0, by simp⟩
      simpa [quad, row, sum, sz, Rat.add_zero] using w
    rw [SPD]
    refine ⟨ha,h0,ih _ ?_ ?_⟩
    · funext i j
      have h : A j.succ i.succ = A i.succ j.succ := congrFun (congrFun ha i.succ) j.succ
      simp only [T, schur, h, Rat.mul_comm (off A j) (off A i)]
    intro x hx
    let b := sum (fun i => x i * off A i)
    let y : Vec (n+1) := Fin.cases (-(b / A 0 0)) x
    have h : 0 < quad A y := hp y (by
      obtain ⟨i,hi⟩ := hx
      exact ⟨i.succ,hi⟩)
    have he : row y A 0 = 0 := by
      have hh (i : Fin n) : A i.succ 0 = off A i := (congrFun (congrFun ha i.succ) 0).symm
      simp only [row, sum, y, Fin.cases_zero, Fin.cases_succ, hh, Rat.neg_mul,
        Rat.div_mul_cancel (Rat.ne_of_gt h0)]
      change -b + b = 0
      grind
    have hw (i : Fin n) : row y A i.succ = row x (schur A) i := by
      change -(b / A 0 0) * off A i + sum (fun j => x j * A j.succ i.succ) = _
      simp only [Rat.div_def, Rat.neg_mul, b, ← smulR]
      have neg (f : Vec n) : -sum f = sum (fun j => -f j) := by
        have hw := smul (-1) f
        have t (z : Rat) : -1*z = -z := by grind
        simp only [t] at hw
        exact hw.symm
      rw [neg, ← sadd]
      apply scg; intro j
      unfold schur; grind
    unfold quad at h
    rw [sum, he, Rat.zero_mul, Rat.zero_add] at h
    simp only [hw] at h
    exact h

theorem symm (A : Mat n) (ha : SPD A) : T A = A := by
  cases n with
  | zero => funext i; exact Fin.elim0 i
  | succ n => rw [SPD] at ha; exact ha.1

theorem spd_push (P Q H : Mat n) (h : P ⬝ Q = Id n) (hp : SPD H) : SPD (push P H) := by
  apply pd_spd _ _ (pd_push _ _ _ h (spd_pd _ hp))
  simp only [push, flip, tt, symm _ hp, assoc]

theorem chart_SPD (q : Frame n) (H : Mat n) : SPD (coord q H) ↔ SPD H := by
  constructor
  · intro h
    have := spd_push _ _ _ q.vu h
    rwa [coord, undo _ _ _ q.vu] at this
  · exact spd_push _ _ _ q.uv


/-- All dimensions, with the actual SPD domain. The comparison threshold
    det(AH) ≥ 1 fixes the scale. -/
def Solved (A : Mat n) : Prop := ∃ q : Frame n,
  prior q = A ∧ SPD (star q) ∧ A ⬝ star q = Id n ∧ star q ⬝ A = Id n ∧
  detAH q (star q) = 1 ∧ trace (A ⬝ star q) = n ∧
  ∀ H, SPD H → 1 ≤ detAH q H → H ≠ star q → trace (A ⬝ star q) < trace (A ⬝ H)

theorem LogDet_rigidity (A : Mat n) (h : SPD A) : Solved A := by
  obtain ⟨q,rfl⟩ := factor A h
  refine ⟨q,rfl,(chart_SPD q _).mp (opt_feasible q).1,star_right q,star_left q,?_,?_,
    fun H hs => strict_LogDet q H ((chart_SPD q _).mpr hs)⟩
  · unfold detAH coord star
    rw [undo _ _ _ q.uv, mass_opt _ q.pos]
  · change cost q (star q) = _
    rw [cost_eq]
    unfold coord star
    rw [undo _ _ _ q.uv, tr_opt _ _ q.pos, Rat.mul_one]

theorem LogDet2 (A : Mat 2) (h : SPD A) : Solved A := LogDet_rigidity A h
theorem LogDet3 (A : Mat 3) (h : SPD A) : Solved A := LogDet_rigidity A h

def plusI (X : Mat n) : Mat n := fun i j => Id n i j + X i j
def minusI (A : Mat n) : Mat n := fun i j => A i j - Id n i j

theorem X_bijection (A : Mat n) : plusI (minusI A) = A ∧ minusI (plusI A) = A := by
  constructor <;> funext i j <;> simp only [minusI, plusI] <;> grind

def barrier (A H : Mat n) (ell : Rat) := trace (A ⬝ H) - ell
def Laux (X H : Mat n) (ell : Rat) := ell - trace H + n - trace (H ⬝ X)

theorem Laux_identity (X H : Mat n) (ell : Rat) :
    Laux X H ell = n - barrier (plusI X) H ell := by
  have w : trace (plusI X ⬝ H) = trace H + trace (X ⬝ H) := by
    have he (i : Fin n) : (plusI X ⬝ H) i i = H i i + (X ⬝ H) i i := by
      have e' := congrFun (congrFun (left H) i) i
      simp only [mul, plusI, Rat.add_mul, sadd] at e' ⊢
      rw [e']
    simp only [trace, he, sadd]
  unfold Laux barrier
  rw [w, cycle H X]
  grind

theorem Laux_iff_min (X : Mat n) (dom : Mat n → Prop) (ell : Mat n → Rat) (K : Mat n) :
    (dom K ∧ ∀ H, dom H → barrier (plusI X) K (ell K) ≤ barrier (plusI X) H (ell H)) ↔
    (dom K ∧ ∀ H, dom H → Laux X H (ell H) ≤ Laux X K (ell K)) := by
  simp only [Laux_identity]
  have w (a b : Rat) : (n:Rat) - b ≤ n - a ↔ a ≤ b := by grind
  simp only [w]

theorem Laux_fixed (q : Frame n) (P : Mat n) (ell : Rat) :
    let K := push P (star q)
    star q = K ↔ SPD K ∧ 1 ≤ detAH q K ∧ ell ≤ Laux (minusI (prior q)) K ell := by
  dsimp only
  rw [metric_fixed_iff, Feasible, chart_SPD, Laux_identity, (X_bijection _).1]
  unfold cost barrier
  grind

def pair (a b : Rat) : Vec 2 := Fin.cases a (fun _ => b)
def det2 (A : Mat 2) := A 0 0 * A 1 1 - A 0 1 * A 1 0
def bad (a : Rat) := diagonal (pair a (-1))
def path (t : Rat) := diagonal (pair t⁻¹ t)

theorem bad_dets : det2 (bad (-1)) = 1 ∧ det2 (bad 1) = -1 := by decide +kernel

theorem path_witness (t : Rat) (ht : 0 < t) :
    SPD (path t) ∧ det2 (path t) = 1 ∧
    ∀ a, trace (bad a ⬝ path t) = a*t⁻¹ - t := by
  refine ⟨diag_SPD _ ?_, ?_, ?_⟩
  · intro i
    cases i using Fin.cases
    · exact Rat.inv_pos.mpr ht
    · exact ht
  · change t⁻¹*t - 0*0 = (1:Rat)
    rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt ht)]
    grind
  · intro a
    simp only [trace, sum, bad, diag_left]
    change a*t⁻¹ + (-1*t+0) = _
    grind

theorem Lorentzian_obstruction (a : Rat) (ha : a = -1 ∨ a = 1) (R : Rat) :
    ∃ T₀ : Rat, 0 < T₀ ∧ ∀ t, T₀ ≤ t →
      SPD (path t) ∧ det2 (path t) = 1 ∧ trace (bad a ⬝ path t) < R := by
  have hu := sq R
  have hv := sq (2*R+1)
  refine ⟨R*R+2, by grind, fun t ht => ?_⟩
  have hp : 0 < t := by grind
  obtain ⟨hs,hd,hw⟩ := path_witness t hp
  have hl : t⁻¹ ≤ 1 := by
    apply Rat.le_of_mul_le_mul_right _ hp
    rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt hp), Rat.one_mul]
    grind
  have := Rat.inv_pos.mpr hp
  refine ⟨hs,hd,?_⟩
  rw [hw]
  rcases ha with rfl | rfl <;> grind

theorem no_min (a : Rat) (ha : a = -1 ∨ a = 1) (ell : Mat 2 → Rat)
    (he : ∀ H, det2 H = 1 → ell H = 0) :
    ¬ ∃ K, SPD K ∧ ∀ H, SPD H → barrier (bad a) K (ell K) ≤ barrier (bad a) H (ell H) := by
  rintro ⟨K,_,hk⟩
  obtain ⟨t,_,h⟩ := Lorentzian_obstruction a ha (barrier (bad a) K (ell K))
  obtain ⟨hs, hd, hw⟩ := h t Rat.le_refl
  have := hk _ hs
  rw [he _ hd] at this
  unfold barrier at *
  grind


theorem orthogonal_reverse (P : Mat n) (hp : T P ⬝ P = Id n) : P ⬝ T P = Id n := by
  let K := P ⬝ T P
  have sym : T K = K := by unfold K; rw [flip, tt]
  have idem : K ⬝ K = K := by
    unfold K
    rw [assoc, ← assoc (T P), hp, left]
  have tr : trace K = trace (Id n) := (cycle ..).trans (congrArg trace hp)
  let Y := minusI K
  have yy (i : Fin n) : sum (fun j => Y i j * Y i j) = Id n i i - K i i := by
    have h : (K ⬝ K) i i = K i i := congrFun (congrFun idem i) i
    have u : (K ⬝ Id n) i i = K i i := congrFun (congrFun (right _) i) i
    have v : (Id n ⬝ K) i i = K i i := congrFun (congrFun (left _) i) i
    have w : (Id n ⬝ Id n) i i = Id n i i := congrFun (congrFun (left _) i) i
    have z : sum (fun j => Y i j * Y i j) + ((K ⬝ Id n) i i + (Id n ⬝ K) i i) =
        (K ⬝ K) i i + (Id n ⬝ Id n) i i := by
      simp only [mul, ← sadd]
      apply scg; intro j
      have hs : K j i = K i j := congrFun (congrFun sym i) j
      have ht : Id n j i = Id n i j := congrFun (congrFun (tid n) i) j
      unfold Y minusI
      grind
    grind
  have hn (i : Fin n) := sum_nn (fun j => Y i j * Y i j) (fun j => sq _)
  have zz : sum (fun i => sum (fun j => Y i j * Y i j)) + trace K = trace (Id n) := by
    unfold trace
    rw [← sadd]
    apply scg; intro i
    rw [yy, Rat.sub_add_cancel]
  have hw := (sum_nn _ (fun i => (hn i).1)).2 (by grind)
  funext i j
  have h := Rat.mul_eq_zero.mp ((hn i).2 (hw i) j)
  change K i j = _
  unfold Y minusI at h
  grind

def gram (f : Form) : Mat 7 := fun i j => B f (e i) (e j)
theorem gram_phi : gram phi = Id 7 := by
  funext i j
  rw [gram, Hitchin_Fano, dot_e]
  simp [e, Id, eq_comm]

theorem sum7 (v : V) : sum v = total ix v := rfl

theorem Hitchin_positive (x : V) (h : ∃ i, x i ≠ 0) : 0 < B phi x x := by
  rw [Hitchin_Fano, dot, ← sum7]
  have hh := sum_nn (fun i => x i * x i) (fun _ => sq _)
  apply Rat.lt_of_le_of_ne hh.1
  intro hz
  obtain ⟨i,hi⟩ := h
  exact nzmul hi hi (hh.2 hz.symm i)

def standard : Frame 7 :=
  ⟨fun _ => 1, Id 7, Id 7, fun _ => by dsimp only; decide +kernel, left _, left _⟩
theorem standard_prior : prior standard = gram phi := by
  rw [gram_phi]
  change T (Id 7) ⬝ (Id 7 ⬝ Id 7) = _
  rw [tid, left, left]
theorem standard_star : star standard = gram phi := by
  apply inverse_unique
  rw [standard_prior, gram_phi, left]

theorem G2_LogDet_Rigidity :
    prior standard = gram phi ∧ star standard = gram phi ∧
    Feasible standard (gram phi) ∧
    (∀ H, SPD H → 1 ≤ detAH standard H → H ≠ gram phi →
      trace (gram phi ⬝ gram phi) < trace (gram phi ⬝ H)) ∧
    (∀ P, pull P phi = phi → det P = 1 ∧ T P ⬝ gram phi ⬝ P = gram phi ∧
      gram phi = push P (gram phi) ∧ Feasible standard (push P (gram phi))) := by
  refine ⟨standard_prior, standard_star, standard_star ▸ opt_feasible standard, ?_, ?_⟩
  · intro H hs hd hn
    have hw := strict_LogDet standard H ((chart_SPD _ _).mpr hs) hd (by rwa [standard_star])
    simpa only [cost, standard_star, standard_prior] using hw
  intro P h
  obtain ⟨hd,_,ho⟩ := G2_subset_SO P h
  have hp : T P ⬝ P = Id 7 := ho
  have hs : T P ⬝ gram phi ⬝ P = gram phi := by rw [gram_phi, right, hp]
  have hw := equivariance standard P (T P) (orthogonal_reverse P hp)
    (by rw [standard_prior]; exact hs)
  rw [standard_star] at hw
  exact ⟨hd,hs,hw⟩

end Cone

theorem D_scale (r : Rat) (l m : List V) :
    D l (m.map (mv (diag (fun _ => r)))) = r ^ l.length * D l m := by
  induction l generalizing m with
  | nil => simp [D]
  | cons a l ih =>
    have h (x : V) : dot a (mv (diag (fun _ => r)) x) = r * dot a x := by
      unfold dot
      rw [← tmul]
      apply tcongr; intro i
      rw [diag_mv]; grind
    simp only [D, pick_map, h, ih, List.length_cons, Rat.pow_succ]
    rw [← pick_mul]
    apply congrArg (pick m); funext b t
    grind

theorem scalar_det (r : Rat) : det (diag (fun _ => r)) = r^7 := by
  rw [det, D_scale, D_E, Rat.mul_one]
  rfl

/-- s is the signed ninth root. The normalized covariant metric gains r². -/
theorem scalar_normalization (r : Rat) (hr : r ≠ 0) :
    let f := pull (diag (fun _ => r)) phi
    (r^7)^9 = det (Cone.gram f) ∧ r^7 ≠ 0 ∧
    ∀ u v, B f u v / r^7 = r^2 * B phi u v := by
  have h : Cone.gram (pull (diag (fun _ => r)) phi) = diag (fun _ => r^9) := by
    funext i j
    rw [Cone.gram, (scalar_law r).2, Hitchin_Fano, dot_e]
    simp [e, diag, eq_comm]
  have hn (k : Nat) : r^k ≠ 0 := by
    induction k with
    | zero => rw [Rat.pow_zero]; decide +kernel
    | succ k ih => rw [Rat.pow_succ]; exact nzmul ih hr
  dsimp only
  refine ⟨?_, hn 7, fun u v => ?_⟩
  · rw [h, scalar_det]
    grind
  · rw [(scalar_law r).2]
    apply cancelQ (hn 7)
    rw [Rat.mul_comm, Rat.div_mul_cancel (hn 7)]
    grind


theorem strict_scalar (r : Rat) : pull (diag (fun _ => r)) phi = phi ↔ r = 1 := by
  constructor
  · intro h
    have w : Lines (fun _ => r) 1 := (diag_iff _ _).mp (by
      rw [h]
      funext x y z
      simp [times])
    have ww : r*r*r = 1 := w.1
    exact cube_one (by grind)
  · intro h
    rw [h, (scalar_law 1).1, Cone.one_pow]
    funext x y z
    simp [times]

def dprod (d : V) : List I → Rat
  | [] => 1
  | i::l => d i * dprod d l

theorem det_diag (d : V) : det (diag d) = dprod d ix := by
  have step (l : List I) (m : List V) :
      D ((l.map e).map (mv (diag d))) m = dprod d l * D (l.map e) m := by
    induction l generalizing m with
    | nil => simp [dprod]
    | cons i l ih =>
      have w (x : V) : dot (mv (diag d) (e i)) x = d i * dot (e i) x := by
        have h : mv (diag d) (e i) = diag d i := by
          funext j
          rw [diag_mv, diag]
          unfold e
          split <;> grind
        rw [h]
        unfold dot diag
        simp only [Rat.mul_assoc, tmul]
      simp only [List.map_cons, dprod, D, w, ih]
      rw [← pick_mul]
      apply congrArg (pick m); funext a t; grind
  unfold det
  rw [D_sym]
  exact (step ix E).trans (by change dprod d ix * D E E = _; rw [D_E, Rat.mul_one])

def outside : V := fun i => if i = 0 ∨ i = 1 then -1 else 1

theorem orthogonal_outside :
    let P := diag outside
    det P = 1 ∧ pull P phi ≠ phi ∧ Cone.gram (pull P phi) = Cone.gram phi := by
  have hd : det (diag outside) = 1 := by rw [det_diag]; decide +kernel
  dsimp only
  refine ⟨hd, ?_, ?_⟩
  · intro h
    have hh : Lines outside 1 := (diag_iff _ _).mp (by
      rw [h]
      funext x y z
      simp [times])
    exact (by unfold Lines; decide +kernel : ¬ Lines outside 1) hh
  · funext i j
    rw [Cone.gram, Cone.gram, Hitchin_naturality, hd, Rat.one_mul, Hitchin_Fano, Hitchin_Fano]
    apply tcongr; intro k
    rw [diag_mv, diag_mv]
    have hw : outside k * outside k = 1 := by unfold outside; split <;> decide +kernel
    grind

namespace Cone
variable {n : Nat}

theorem pow_mul (a b : Rat) (m : Nat) : (a*b)^m = a^m*b^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [Rat.pow_succ, ih]
    grind

theorem trace_power (q : Frame n) (H : Mat n) (hs : SPD H) (hn : 0 < n) :
    (n:Rat)^n * detAH q H ≤ cost q H ^ n ∧
    ((n:Rat)^n * detAH q H = cost q H ^ n →
      coord q H = opt q.a (cost q H / n)) := by
  rw [cost_eq]
  have hx := (chart_SPD q H).mpr hs
  have hp := (trace_nn _ _ q.pos hx).2 hn
  have hn' := Rat.natCast_pos.mpr hn
  let r := wtr q.a (coord q H) / n
  have hw : n*r = wtr q.a (coord q H) :=
    (Rat.mul_comm ..).trans (Rat.div_mul_cancel (Rat.ne_of_gt hn'))
  have hr := (Rat.mul_pos_iff_of_pos_left hn').mp (hw.symm ▸ hp : 0 < (n:Rat)*r)
  have h := determinant_trace _ _ r q.pos hx hr (by rw [hw]; exact Rat.le_refl)
  have he : wtr q.a (coord q H)^n = (n:Rat)^n * r^n := by
    exact (congrArg (· ^ n) hw.symm).trans (pow_mul ..)
  rw [he]
  exact ⟨Rat.mul_le_mul_of_nonneg_left h.1 (Rat.le_of_lt (Rat.pow_pos hn')),
    fun heq => h.2 (cancelQ (Rat.ne_of_gt (Rat.pow_pos hn')) heq)⟩

theorem Laux_on_shell (q : Frame n) (ell : Rat) :
    Laux (minusI (prior q)) (star q) ell = ell := by
  rw [Laux_identity, (X_bijection _).1]
  have h : cost q (star q) = n := by
    rw [cost_eq]
    unfold coord star
    rw [undo _ _ _ q.uv, tr_opt _ _ q.pos, Rat.mul_one]
  unfold barrier
  unfold cost at h
  rw [h]
  grind

end Cone


end ShtukaG2.LogDet

