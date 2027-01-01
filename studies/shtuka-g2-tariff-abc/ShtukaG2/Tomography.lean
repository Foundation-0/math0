import Init

/-! The finite alternating algebra and compact form in the first section
are adapted from the companion LogDet module.
Coordinates are numbered 0 through 6. -/
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option maxRecDepth 4096
namespace ShtukaG2.Tomography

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

theorem diag_mv (d x : V) (i : I) : mv (diag d) x i = d i * x i := by
  change total ix (fun j => d i * e i j * x j) = _
  simp only [Rat.mul_assoc, tmul]
  exact congrArg (d i * ·) (dot_e i x)

theorem blade_diag (d : V) (i j k : I) (x y z : V) :
    blade i j k (mv (diag d) x) (mv (diag d) y) (mv (diag d) z) =
    d i * d j * d k * blade i j k x y z := by
  simp only [blade, diag_mv]
  grind

theorem nzmul {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) : a*b ≠ 0 :=
  fun h => (Rat.mul_eq_zero.mp h).elim ha hb

theorem cancelQ {a b c : Rat} (h : a ≠ 0) (e' : a*b = a*c) : b = c := by
  have hh : a*(b-c) = 0 := by grind
  have := (Rat.mul_eq_zero.mp hh).resolve_left h
  grind

/-! Witt coordinates and the determinant weight of the split form -/

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
namespace Split
def phi (x y z : V) : Rat :=
  blade 0 1 2 x y z + 2 * blade 4 5 6 x y z + blade 0 3 4 x y z +
  blade 1 3 5 x y z + blade 2 3 6 x y z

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

theorem phi2 (x z : V) : Lin (fun y => phi x y z) :=
  lin_neg (phi1 x z) (fun y => phi12 x y z)

theorem phi3 (x y : V) : Lin (fun z => phi x y z) :=
  lin_neg (phi2 x y) (fun z => phi23 x y z)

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

theorem W_top (u v : V) : Alt (W phi u v) ∧ Head (W phi u v) :=
  ⟨wedge_alt _ (wedge_alt _ tail_alt),
   wedge_head _ (phi3 u) (phi2 u) (wedge_head _ (phi3 v) (phi2 v) tail_head)⟩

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
  match i.val, j.val, k.val with
  | 0, 1, 2 => 1
  | 0, 2, 1 => -1
  | 1, 0, 2 => -1
  | 1, 2, 0 => 1
  | 2, 0, 1 => 1
  | 2, 1, 0 => -1
  | 4, 5, 6 => 2
  | 4, 6, 5 => -2
  | 5, 4, 6 => -2
  | 5, 6, 4 => 2
  | 6, 4, 5 => 2
  | 6, 5, 4 => -2
  | 0, 3, 4 => 1
  | 0, 4, 3 => -1
  | 3, 0, 4 => -1
  | 3, 4, 0 => 1
  | 4, 0, 3 => 1
  | 4, 3, 0 => -1
  | 1, 3, 5 => 1
  | 1, 5, 3 => -1
  | 3, 1, 5 => -1
  | 3, 5, 1 => 1
  | 5, 1, 3 => 1
  | 5, 3, 1 => -1
  | 2, 3, 6 => 1
  | 2, 6, 3 => -1
  | 3, 2, 6 => -1
  | 3, 6, 2 => 1
  | 6, 2, 3 => 1
  | 6, 3, 2 => -1
  | _, _, _ => 0
set_option maxHeartbeats 6000000 in
theorem phi_coeff : ∀ i j k, phi (e i) (e j) (e k) = (coeff i j k : Rat) := by
  decide +kernel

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


end Split
def seven {A : Type} (a b c d f g h : A) (i : I) : A :=
  if i = 0 then a else if i = 1 then b else if i = 2 then c else
  if i = 3 then d else if i = 4 then f else if i = 5 then g else h

namespace Split
def J : M := seven (e 4) (e 5) (e 6) (fun j => -e 3 j) (e 0) (e 1) (e 2)
def g (x y : V) := dot x (mv J y)

set_option maxHeartbeats 8000000 in
theorem iw_table : ∀ i j, (iw i j : Rat) = 24 * J i j := by decide +kernel

theorem Hitchin_split (u v : V) : B phi u v = g u v := by
  have b (i : I) : W phi (e i) v E = 24 * mv J v i := by
    have h := W_lin2 (e i) v
    simp only [W_coeff, iw_table, Rat.mul_assoc, tmul] at h
    exact h
  have z := W_lin1 v u
  simp only [b, Rat.mul_assoc, tmul] at z
  change W phi u v E = 24 * dot (mv J v) u at z
  unfold B g
  rw [z, dot_comm]
  grind

theorem entries (i j : I) : g (e i) (e j) = J i j := by
  rw [g, mv_e, dot_e]; rfl

theorem symm (x y : V) : g x y = g y x := by
  have h : trp J = J := funext fun i => funext fun j =>
    (by decide +kernel : ∀ a b, trp J a b = J a b) i j
  rw [g, g, dot_comm, dot_move, h]

theorem involution (v : V) : mv J (mv J v) = v := by
  funext i
  revert i
  apply cases7 <;> simp [mv, dot, ix, total, J, seven, e, Rat.zero_add, Rat.add_zero] <;> grind

theorem nondegenerate (v : V) (h : ∀ u, g u v = 0) : ∀ i, v i = 0 := by
  have he : mv J v = fun _ => 0 := funext fun i => (dot_e i _).symm.trans (h (e i))
  intro i
  rw [← involution v, he]
  simp [mv, dot, tzero]

def basisChange (v : V) : V :=
  seven (v 0+v 4) (v 1+v 5) (v 2+v 6) (v 3) (v 0-v 4) (v 1-v 5) (v 2-v 6)

theorem signature :
    (∀ y, ∃ x, basisChange x = y) ∧
    (∀ x y, basisChange x = basisChange y → x = y) ∧
    ∀ x y, g (basisChange x) (basisChange y) =
      2*(x 0*y 0+x 1*y 1+x 2*y 2) - x 3*y 3 - 2*(x 4*y 4+x 5*y 5+x 6*y 6) := by
  refine ⟨fun y => ⟨seven ((y 0+y 4)/2) ((y 1+y 5)/2) ((y 2+y 6)/2) (y 3)
    ((y 0-y 4)/2) ((y 1-y 5)/2) ((y 2-y 6)/2), ?_⟩, ?_, ?_⟩
  · funext i; revert i; apply cases7 <;> simp [basisChange, seven] <;> grind
  · intro x y h
    have a := congrFun h 0; have b := congrFun h 1; have c := congrFun h 2
    have d := congrFun h 3; have u := congrFun h 4; have v := congrFun h 5
    have w := congrFun h 6
    simp [basisChange, seven] at a b c d u v w
    funext i; revert i; apply cases7 <;> grind
  · intro x y
    simp [g, mv, dot, ix, total, J, e, basisChange, seven]
    grind

def sparseD : List V → List V → Rat
  | [], ys => if ys.isEmpty then 1 else 0
  | x::xs, ys => pick ys (fun y t => if dot x y = 0 then 0 else dot x y * sparseD xs t)

theorem sparseD_eq (xs ys : List V) : sparseD xs ys = D xs ys := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    rw [sparseD, D]
    apply congrArg (pick ys)
    funext y t; rw [ih]; split <;> simp_all

theorem det_J : det J = 1 := by
  rw [det, ← sparseD_eq]
  decide +kernel

theorem conformal (P : M) (c : Rat) (h : ∀ x y, g x y = c * g (mv P x) (mv P y))
    (xs ys : List V) :
    D xs (ys.map (mv J)) =
      c ^ xs.length * D (xs.map (mv P)) ((ys.map (mv P)).map (mv J)) := by
  induction xs generalizing ys with
  | nil => simp [D]
  | cons x xs ih =>
    simp only [List.map_cons, D, pick_map, List.length_cons, Rat.pow_succ]
    rw [← pick_mul]
    apply congrArg (pick ys)
    funext a t
    unfold g at h
    rw [h x a, ih t]
    grind

theorem det_ninth (P : M) (h : pull P phi = phi) : det P ^ 9 = 1 := by
  have w (x y : V) : g x y = det P * g (mv P x) (mv P y) := by
    simpa only [h, Hitchin_split] using Hitchin_naturality P x y
  have hh := conformal P (det P) w E E
  have d (l : List V) : D (E.map (mv P)) l = det P * D E l := by
    rw [D_sym, top_pull (D_alt _) (D_head _), D_sym]
  have dj (l : List V) : D E (l.map (mv J)) = D (E.map (mv (trp J))) l := by
    rw [D_map]; rfl
  rw [d, dj (E.map (mv P)), top_pull (D_alt _) (D_head _) P, ← dj] at hh
  change det J = det P ^ 7 * (det P * (det P * det J)) at hh
  rw [det_J] at hh
  grind

theorem ninth_one {r : Rat} (h : r^9 = 1) : r = 1 :=
  cube_one (cube_one (by grind))

theorem G2_subset_SO (P : M) (h : pull P phi = phi) :
    det P = 1 ∧ (∀ x y, g (mv P x) (mv P y) = g x y) ∧ mm (trp P) (mm J P) = J := by
  have d := ninth_one (det_ninth P h)
  have w (x y : V) : g (mv P x) (mv P y) = g x y := by
    simpa only [h, d, Hitchin_split, Rat.one_mul] using (Hitchin_naturality P x y).symm
  refine ⟨d, w, ?_⟩
  funext i j
  change dot (trp P i) (trp (mm J P) j) = J i j
  rw [← mv_e, ← mv_e, mv_mm, ← entries]; exact w _ _
end Split

/-! Split composition algebra and scalar-fixing automorphisms -/
namespace Split
theorem witt (x y : V) :
    g x y = x 0*y 4 + x 1*y 5 + x 2*y 6 - x 3*y 3 + x 4*y 0 + x 5*y 1 + x 6*y 2 := by
  simp [g,mv,dot,total,ix,J,e,seven]; grind

/-- The imaginary cross product. The scalar part of the product of imaginary vectors is -g. -/
def cross (x y : V) : V :=
  let m := fun i j => x i*y j - x j*y i
  seven (m 0 3 + 2*m 5 6) (m 1 3 + 2*m 6 4) (m 2 3 + 2*m 4 5)
    (m 0 4 + m 1 5 + m 2 6)
    (m 1 2 + m 3 4) (m 2 0 + m 3 5) (m 0 1 + m 3 6)

theorem cross_form (x y z : V) : g (cross x y) z = phi x y z := by
  rw [witt]; simp [cross,seven,phi,blade]; grind

theorem cross_norm (x y : V) :
    g (cross x y) (cross x y) = g x x * g y y - g x y * g x y := by
  simp only [witt]; simp [cross,seven]; grind

def vecSum (a : Rat) (x : V) (b : Rat) (y : V) (z : V) : V :=
  fun i => a*x i+b*y i+z i
abbrev Oct := Rat × V
def norm (x : Oct) := x.1*x.1 + g x.2 x.2
def mul (x y : Oct) : Oct :=
  (x.1*y.1-g x.2 y.2,vecSum x.1 y.2 y.1 x.2 (cross x.2 y.2))
theorem expand (a b : Rat) (x y z : V) :
    g (vecSum a x b y z) (vecSum a x b y z) =
    a*a*g x x + b*b*g y y + g z z + 2*a*b*g x y + 2*a*g z x + 2*b*g z y := by
  simp only [witt,vecSum]; grind

theorem composition (x y : Oct) : norm (mul x y) = norm x * norm y := by
  have h := phi12 x.2 x.2 y.2
  have k := phi23 x.2 y.2 x.2
  have v := phi23 x.2 y.2 y.2
  simp only [norm,mul,expand,cross_norm]
  simp only [cross_form]
  rw [symm y.2 x.2]; grind

theorem isotropic : norm (0,e 0) = 0 ∧ (e 0) 0 ≠ 0 := by
  simp only [norm,entries]
  decide +kernel

theorem unit_laws (x : Oct) :
    mul (1,fun _ => 0) x = x ∧ mul x (1,fun _ => 0) = x := by
  have l : cross (fun _ => 0) x.2 = fun _ => 0 := by
    funext i; revert i; apply cases7 <;> simp [cross,seven] <;> decide +kernel
  have r : cross x.2 (fun _ => 0) = fun _ => 0 := by
    funext i; revert i; apply cases7 <;> simp [cross,seven] <;> decide +kernel
  simp only [mul,l,r]
  constructor <;> apply Prod.ext
  · simp [witt]; grind
  · funext i; simp [vecSum,Rat.add_zero]
  · simp [witt]; grind
  · funext i; simp [vecSum,Rat.add_zero,Rat.zero_add]

def G2 (P : M) :=
  (∀ x y, g (mv P x) (mv P y) = g x y) ∧
  (∀ x y, cross (mv P x) (mv P y) = mv P (cross x y))

theorem stabilizer_iff (P : M) (surj : ∀ z, ∃ w, mv P w = z) :
    pull P phi = phi ↔ G2 P := by
  constructor
  · intro h
    have s := (G2_subset_SO P h).2.1
    refine ⟨s,fun x y => ?_⟩
    have w (z : V) : g (cross (mv P x) (mv P y)) z = g (mv P (cross x y)) z := by
      obtain ⟨u,rfl⟩ := surj z
      rw [s,cross_form,cross_form]
      exact congrFun (congrFun (congrFun h x) y) u
    have separated (a b : V) (k : ∀ z, g a z = g b z) : a = b := by
      have eq (i : I) : mv J a i = mv J b i := by
        have u := k (e i)
        rw [symm a, symm b, g, g, dot_e, dot_e] at u
        exact u
      rw [← involution a,funext eq,involution]
    exact separated _ _ w
  · rintro ⟨s,t⟩
    funext x y z
    rw [pull,← cross_form,t,s,cross_form]

def extend (P : M) (x : Oct) : Oct := (x.1,mv P x.2)

theorem extends_iff (P : M) : G2 P ↔
    ∀ x y, mul (extend P x) (extend P y) = extend P (mul x y) := by
  have lin (a b : Rat) (x y z : V) :
      mv P (vecSum a x b y z) = vecSum a (mv P x) b (mv P y) (mv P z) := by
    funext i
    simp only [mv,dot,vecSum,Rat.mul_add,tadd]
    have w (c : Rat) (v : V) : total ix (fun j => P i j * (c*v j)) =
        c * total ix (fun j => P i j * v j) := by
      rw [← tmul]; exact tcongr fun j => by grind
    rw [w,w]
  constructor
  · rintro ⟨s,t⟩ x y
    simp only [extend,mul,s,t,lin]
  · intro h
    have u (x y : V) := h (0,x) (0,y)
    simp only [mul,extend,lin,Prod.mk.injEq] at u
    constructor
    · intro x y; have := (u x y).1; grind
    · intro x y
      funext i; simpa [vecSum,Rat.zero_add] using congrFun (u x y).2 i
end Split

/-! The strict diagonal torus, its exponent lattice and Weyl action -/
namespace Split
def Lines (d : V) := d 0*d 1*d 2 = 1 ∧ d 4*d 5*d 6 = 1 ∧
  d 0*d 3*d 4 = 1 ∧ d 1*d 3*d 5 = 1 ∧ d 2*d 3*d 6 = 1

theorem diagonal (d : V) : pull (diag d) phi = phi ↔ Lines d := by
  constructor
  · intro h
    have w (i j k : I) := congrFun (congrFun (congrFun h (e i)) (e j)) (e k)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have := w 0 1 2; simp [pull, phi, blade, e, diag_mv] at this; grind
    · have := w 4 5 6; simp [pull, phi, blade, e, diag_mv] at this; grind
    · have := w 0 3 4; simp [pull, phi, blade, e, diag_mv] at this; grind
    · have := w 1 3 5; simp [pull, phi, blade, e, diag_mv] at this; grind
    · have := w 2 3 6; simp [pull, phi, blade, e, diag_mv] at this; grind
  · rintro ⟨a,b,c,f,g⟩
    funext x y z
    simp only [pull, phi, blade_diag, a,b,c,f,g, Rat.one_mul]

def T (a b : Rat) : V := seven a b (a*b)⁻¹ 1 a⁻¹ b⁻¹ (a*b)

theorem prodNZ {a b : Rat} (h : a*b = 1) : a ≠ 0 ∧ b ≠ 0 := by
  constructor <;> intro z <;> rw [z] at h <;> simp at h

theorem torus_iff (d : V) :
    pull (diag d) phi = phi ↔ ∃ a b, a ≠ 0 ∧ b ≠ 0 ∧ d = T a b := by
  rw [diagonal]
  constructor
  · rintro ⟨p,q,r,s,t⟩
    have z : d 3 ^ 3 = 1 := by
      calc
        _ = d 0*d 1*d 2 * (d 4*d 5*d 6) * d 3 ^ 3 := by rw [p,q]; grind
        _ = d 0*d 3*d 4 * (d 1*d 3*d 5) * (d 2*d 3*d 6) := by grind
        _ = 1 := by rw [r,s,t]; grind
    have m := cube_one z
    simp only [m, Rat.mul_one] at r s t
    have ha := (prodNZ r).1
    have hb := (prodNZ s).1
    refine ⟨d 0,d 1,ha,hb,?_⟩
    funext i; revert i; apply cases7
    · rfl
    · rfl
    · exact cancelQ (nzmul ha hb) (p.trans (Rat.mul_inv_cancel _ (nzmul ha hb)).symm)
    · exact m
    · exact cancelQ ha (r.trans (Rat.mul_inv_cancel _ ha).symm)
    · exact cancelQ hb (s.trans (Rat.mul_inv_cancel _ hb).symm)
    · exact cancelQ (prodNZ p).2 (t.trans ((Rat.mul_comm ..).trans p).symm)
  · rintro ⟨a,b,ha,hb,rfl⟩
    have u := Rat.mul_inv_cancel _ ha
    have v := Rat.mul_inv_cancel _ hb
    have w := Rat.mul_inv_cancel _ (nzmul ha hb)
    simp [Lines, T, seven]
    grind

abbrev L := Int × Int
abbrev Degrees := I → Int
def wt : I → L := seven (1,0) (0,1) (-1,-1) (0,0) (-1,0) (0,-1) (1,1)
def pair (u x : L) := u.1*x.1 + u.2*x.2
def lift (x : L) : Degrees := fun i => pair (wt i) x
def Strict (u : Degrees) := u 0+u 1+u 2 = 0 ∧ u 4+u 5+u 6 = 0 ∧
  u 0+u 3+u 4 = 0 ∧ u 1+u 3+u 5 = 0 ∧ u 2+u 3+u 6 = 0
def sl (u : Degrees) := u 0+u 1+u 2+u 3+u 4+u 5+u 6 = 0

theorem degrees (x : L) : lift x =
    seven x.1 x.2 (-x.1-x.2) 0 (-x.1) (-x.2) (x.1+x.2) := by
  funext i; revert i; apply cases7 <;> simp [lift, wt, pair, seven] <;> omega

theorem rank_two (u : Degrees) : Strict u ↔ u = lift (u 0,u 1) := by
  constructor
  · intro h; unfold Strict at h
    rw [degrees]; funext i; revert i; apply cases7 <;> simp [seven] <;> omega
  · intro h; rw [h, degrees]; simp [Strict, seven]; omega

theorem strict_lift (x : L) : Strict (lift x) := by
  rw [rank_two, degrees]; simp [seven, degrees]

theorem coordinates (x : L) : (lift x 0,lift x 1) = x := by simp [degrees, seven]

def plus (x y : L) : L := (x.1+y.1,x.2+y.2)
theorem lift_plus (x y : L) (i : I) : lift (plus x y) i = lift x i + lift y i := by
  simp only [lift, plus, pair]; grind

theorem trace_and_four (u : Degrees) : Strict u ↔ sl u ∧
    u 3 = 0 ∧ u 0+u 1+u 2 = 0 ∧ u 0+u 4 = 0 ∧ u 1+u 5 = 0 := by
  unfold sl Strict; omega

/-- The trace together with these four further equations is primitive and independent. -/
theorem onto_constraints (s a b c d : Int) : ∃ u : Degrees,
    u 0+u 1+u 2+u 3+u 4+u 5+u 6 = s ∧
    u 3 = a ∧ u 0+u 1+u 2 = b ∧ u 0+u 4 = c ∧ u 1+u 5 = d := by
  refine ⟨seven 0 0 b a c d (s-b-a-c-d), ?_⟩; simp [seven]; omega

theorem separation :
    let u : Degrees := seven 1 (-1) 0 0 0 0 0
    sl u ∧ ¬Strict u ∧ pull (diag (seven 2 (1/2) 1 1 1 1 1)) phi ≠ phi := by
  dsimp only
  rw [Ne, diagonal]; unfold sl Strict Lines; decide +kernel

def short : List L := [(1,0),(0,1),(-1,-1),(-1,0),(0,-1),(1,1)]
def long : List L := [(1,-1),(-1,1),(2,1),(-2,-1),(1,2),(-1,-2)]
theorem standard_weights : ix.map wt =
    short.take 3 ++ [(0,0)] ++ short.drop 3 := by decide +kernel

-- The invariant inner product has Gram matrix [[2,-1],[-1,2]].
def inner (u v : L) : Int := u.1*(2*v.1-v.2)+u.2*(2*v.2-v.1)
def a : L := (1,0)
def b : L := (-1,1)
def cartan (u v : L) := 2 * inner u v / inner v v
def reflect (v u : L) : L :=
  (u.1-cartan u v*v.1, u.2-cartan u v*v.2)
def S (x : L) : L := (x.2-x.1,x.2)
def H (x : L) : L := (x.2,x.1)
def R (x : L) := S (H x)
theorem simple (x : L) : reflect a x = S x ∧ reflect b x = H x := by
  simp [reflect,cartan,inner,a,b,S,H,Prod.mk.injEq]; omega

set_option synthInstance.maxSize 2048 in
theorem cartan_matrix :
    (cartan a a,cartan a b,cartan b a,cartan b b) = (2,-1,-3,2) ∧
    (short ++ long).Nodup ∧
    (∀ x ∈ short, inner x x = 2 ∧ S x ∈ short ∧ H x ∈ short) ∧
    (∀ x ∈ long, inner x x = 6 ∧ S x ∈ long ∧ H x ∈ long) := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

def rot : Nat → L → L
  | 0, x => x
  | n+1, x => R (rot n x)
def word : List Bool → L → L
  | [], x => x
  | h::t, x => (if h then S else H) (word t x)
def normal (i : Fin 6) (f : Bool) (x : L) := rot i.val (if f then S x else x)
theorem dihedral (x : L) : rot 6 x = x ∧ S (R (S x)) = rot 5 x ∧
    S (S x) = x ∧ H (H x) = x := by
  cases x; simp [rot,R,H,S] <;> omega

theorem left_step (i : Fin 6) (f t : Bool) :
    (fun x => (if t then S else H) (normal i f x)) =
    normal ⟨(if t then 6-i.val else 11-i.val)%6, by omega⟩ (!f) := by
  funext x; cases x
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by revert i; decide
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> cases t <;> cases f <;>
    simp [normal,rot,S,R,H, show (3 : Fin 6).val = 3 from rfl, show (4 : Fin 6).val = 4 from rfl, show (5 : Fin 6).val = 5 from rfl] <;> omega

theorem weyl_normal (l : List Bool) : ∃ i f, word l = normal i f := by
  induction l with
  | nil => exact ⟨0,false,rfl⟩
  | cons t l ih =>
    obtain ⟨i,f,h⟩ := ih
    exact ⟨_,_,(show word (t::l) = (fun x => (if t then S else H) (normal i f x)) by
      funext x; rw [word,h]).trans (left_step i f t)⟩

theorem generated (i : Fin 6) (f : Bool) : ∃ l, word l = normal i f := by
  suffices ∀ n : Nat, ∃ l, word l = fun x => rot n (if f then S x else x) from this i.val
  intro n; induction n with
  | zero => cases f
            · exact ⟨[], rfl⟩
            · exact ⟨[true], rfl⟩
  | succ n ih =>
    obtain ⟨l,h⟩ := ih
    exact ⟨true::false::l,by funext x; simp only [word,h]; rfl⟩

theorem weyl_twelve (i j : Fin 6) (f g : Bool) (h : normal i f = normal j g) :
    i = j ∧ f = g := by
  have u : ∀ i j : Fin 6, ∀ f g : Bool,
      normal i f a = normal j g a → normal i f b = normal j g b → i = j ∧ f = g := by
    decide +kernel
  exact u i j f g (congrFun h a) (congrFun h b)
end Split

/-! First variation on the 35 increasing coordinate triples -/
namespace Split
abbrev Param := Fin 14 → Rat
def tangent (X : M) (i j k : I) : Rat :=
  phi (trp X i) (e j) (e k) + phi (e i) (trp X j) (e k) + phi (e i) (e j) (trp X k)
def Lie (X : M) := ∀ i j k : I, i < j → j < k → tangent X i j k = 0

def build (p : Param) : M := seven
  (seven (p 0) (p 8) (p 10) (p 2) (0) (p 7) (p 6))
  (seven (p 9) (p 1) (p 12) (p 3) (-p 7) (0) (p 5))
  (seven (p 11) (p 13) (-p 0 -p 1) (p 4) (-p 6) (-p 5) (0))
  (seven (-p 5) (p 6) (-p 7) (0) (p 2) (p 3) (p 4))
  (seven (0) (1/2 * p 4) (- 1/2 * p 3) (-p 5) (-p 0) (-p 9) (-p 11))
  (seven (- 1/2 * p 4) (0) (1/2 * p 2) (p 6) (-p 8) (-p 1) (-p 13))
  (seven (1/2 * p 3) (- 1/2 * p 2) (0) (-p 7) (-p 10) (-p 12) (p 0 + p 1))
def read (X : M) (n : Fin 14) : Rat :=
  match n.val with
  | 0 => X 0 0
  | 1 => X 1 1
  | 2 => X 0 3
  | 3 => X 1 3
  | 4 => X 2 3
  | 5 => X 1 6
  | 6 => X 0 6
  | 7 => X 0 5
  | 8 => X 0 1
  | 9 => X 1 0
  | 10 => X 0 2
  | 11 => X 2 0
  | 12 => X 1 2
  | _ => X 2 1

theorem read_build (p : Param) : read (build p) = p := by
  funext n
  have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 := by revert n; decide
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem increasing (F : I → I → I → Prop)
    (h012 : F 0 1 2)
    (h013 : F 0 1 3)
    (h014 : F 0 1 4)
    (h015 : F 0 1 5)
    (h016 : F 0 1 6)
    (h023 : F 0 2 3)
    (h024 : F 0 2 4)
    (h025 : F 0 2 5)
    (h026 : F 0 2 6)
    (h034 : F 0 3 4)
    (h035 : F 0 3 5)
    (h036 : F 0 3 6)
    (h045 : F 0 4 5)
    (h046 : F 0 4 6)
    (h056 : F 0 5 6)
    (h123 : F 1 2 3)
    (h124 : F 1 2 4)
    (h125 : F 1 2 5)
    (h126 : F 1 2 6)
    (h134 : F 1 3 4)
    (h135 : F 1 3 5)
    (h136 : F 1 3 6)
    (h145 : F 1 4 5)
    (h146 : F 1 4 6)
    (h156 : F 1 5 6)
    (h234 : F 2 3 4)
    (h235 : F 2 3 5)
    (h236 : F 2 3 6)
    (h245 : F 2 4 5)
    (h246 : F 2 4 6)
    (h256 : F 2 5 6)
    (h345 : F 3 4 5)
    (h346 : F 3 4 6)
    (h356 : F 3 5 6)
    (h456 : F 4 5 6)
    : ∀ i j k : I, i < j → j < k → F i j k := by
  intro i j k h t
  have v : (i = 0 ∧ j = 1 ∧ k = 2) ∨
      (i = 0 ∧ j = 1 ∧ k = 3) ∨
      (i = 0 ∧ j = 1 ∧ k = 4) ∨
      (i = 0 ∧ j = 1 ∧ k = 5) ∨
      (i = 0 ∧ j = 1 ∧ k = 6) ∨
      (i = 0 ∧ j = 2 ∧ k = 3) ∨
      (i = 0 ∧ j = 2 ∧ k = 4) ∨
      (i = 0 ∧ j = 2 ∧ k = 5) ∨
      (i = 0 ∧ j = 2 ∧ k = 6) ∨
      (i = 0 ∧ j = 3 ∧ k = 4) ∨
      (i = 0 ∧ j = 3 ∧ k = 5) ∨
      (i = 0 ∧ j = 3 ∧ k = 6) ∨
      (i = 0 ∧ j = 4 ∧ k = 5) ∨
      (i = 0 ∧ j = 4 ∧ k = 6) ∨
      (i = 0 ∧ j = 5 ∧ k = 6) ∨
      (i = 1 ∧ j = 2 ∧ k = 3) ∨
      (i = 1 ∧ j = 2 ∧ k = 4) ∨
      (i = 1 ∧ j = 2 ∧ k = 5) ∨
      (i = 1 ∧ j = 2 ∧ k = 6) ∨
      (i = 1 ∧ j = 3 ∧ k = 4) ∨
      (i = 1 ∧ j = 3 ∧ k = 5) ∨
      (i = 1 ∧ j = 3 ∧ k = 6) ∨
      (i = 1 ∧ j = 4 ∧ k = 5) ∨
      (i = 1 ∧ j = 4 ∧ k = 6) ∨
      (i = 1 ∧ j = 5 ∧ k = 6) ∨
      (i = 2 ∧ j = 3 ∧ k = 4) ∨
      (i = 2 ∧ j = 3 ∧ k = 5) ∨
      (i = 2 ∧ j = 3 ∧ k = 6) ∨
      (i = 2 ∧ j = 4 ∧ k = 5) ∨
      (i = 2 ∧ j = 4 ∧ k = 6) ∨
      (i = 2 ∧ j = 5 ∧ k = 6) ∨
      (i = 3 ∧ j = 4 ∧ k = 5) ∨
      (i = 3 ∧ j = 4 ∧ k = 6) ∨
      (i = 3 ∧ j = 5 ∧ k = 6) ∨
      (i = 4 ∧ j = 5 ∧ k = 6) := by
    revert i j k; set_option synthInstance.maxSize 8192 in decide +kernel
  rcases v with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> assumption

set_option maxHeartbeats 16000000 in
theorem build_lie (p : Param) : Lie (build p) := by
  apply increasing (fun i j k => tangent (build p) i j k = 0) <;>
    simp [tangent, phi, blade, trp, e, build, seven] <;> grind

set_option maxHeartbeats 16000000 in
theorem lie_build (X : M) (h : Lie X) : build (read X) = X := by
  have h012 := h 0 1 2 (by decide) (by decide)
  have h013 := h 0 1 3 (by decide) (by decide)
  have h014 := h 0 1 4 (by decide) (by decide)
  have h015 := h 0 1 5 (by decide) (by decide)
  have h016 := h 0 1 6 (by decide) (by decide)
  have h023 := h 0 2 3 (by decide) (by decide)
  have h024 := h 0 2 4 (by decide) (by decide)
  have h025 := h 0 2 5 (by decide) (by decide)
  have h026 := h 0 2 6 (by decide) (by decide)
  have h034 := h 0 3 4 (by decide) (by decide)
  have h035 := h 0 3 5 (by decide) (by decide)
  have h036 := h 0 3 6 (by decide) (by decide)
  have h045 := h 0 4 5 (by decide) (by decide)
  have h046 := h 0 4 6 (by decide) (by decide)
  have h056 := h 0 5 6 (by decide) (by decide)
  have h123 := h 1 2 3 (by decide) (by decide)
  have h124 := h 1 2 4 (by decide) (by decide)
  have h125 := h 1 2 5 (by decide) (by decide)
  have h126 := h 1 2 6 (by decide) (by decide)
  have h134 := h 1 3 4 (by decide) (by decide)
  have h135 := h 1 3 5 (by decide) (by decide)
  have h136 := h 1 3 6 (by decide) (by decide)
  have h145 := h 1 4 5 (by decide) (by decide)
  have h146 := h 1 4 6 (by decide) (by decide)
  have h156 := h 1 5 6 (by decide) (by decide)
  have h234 := h 2 3 4 (by decide) (by decide)
  have h235 := h 2 3 5 (by decide) (by decide)
  have h236 := h 2 3 6 (by decide) (by decide)
  have h245 := h 2 4 5 (by decide) (by decide)
  have h246 := h 2 4 6 (by decide) (by decide)
  have h256 := h 2 5 6 (by decide) (by decide)
  have h345 := h 3 4 5 (by decide) (by decide)
  have h346 := h 3 4 6 (by decide) (by decide)
  have h356 := h 3 5 6 (by decide) (by decide)
  have h456 := h 4 5 6 (by decide) (by decide)
  clear h
  simp [tangent, phi, blade, trp, e] at *
  funext i j; revert i j
  apply cases7 <;> apply cases7 <;> simp [build, seven, read] <;> grind

def unit (n : Fin 14) : Param := fun k => if n = k then 1 else 0
def degree (i j : I) : L := ((wt i).1-(wt j).1,(wt i).2-(wt j).2)
def root (n : Fin 14) : L :=
  match n.val with
  | 0 => (0, 0)
  | 1 => (0, 0)
  | 2 => (1, 0)
  | 3 => (0, 1)
  | 4 => (-1, -1)
  | 5 => (-1, 0)
  | 6 => (0, -1)
  | 7 => (1, 1)
  | 8 => (1, -1)
  | 9 => (-1, 1)
  | 10 => (2, 1)
  | 11 => (-2, -1)
  | 12 => (1, 2)
  | _ => (-1, -2)

theorem root_spaces :
    (List.finRange 14).map root = [(0,0),(0,0)] ++ short ++ long ∧
    ∀ n i j, build (unit n) i j ≠ 0 → degree i j = root n := by decide +kernel

theorem eigen (x : L) (n : Fin 14) (i j : I) :
    (lift x i - lift x j : Int) * (build (unit n) i j : Rat) =
    (pair (root n) x : Rat) * build (unit n) i j := by
  by_cases z : build (unit n) i j = 0
  · simp [z]
  · rw [← root_spaces.2 n i j z]
    have u : lift x i - lift x j = pair (degree i j) x := by
      simp only [lift,degree,pair]; grind
    rw [u]
end Split

/-! Ordered legs in the fixed split apartment -/
namespace Legs
open Split
theorem chosen {P : Prop} [Decidable P] {x y : L} (h : P) : (if P then x else y) = x := by
  simp [h]
theorem skipped {P : Prop} [Decidable P] {x y : L} (h : ¬P) : (if P then x else y) = y := by
  simp [h]

def zero : L := (0,0)
def sub (p q : L) : L := (p.1-q.1,p.2-q.2)

/-- Decreasing filtration of the Laurent jet space, with coordinatewise valuation bounds. -/
def jet (p : L) (n : Int) (v : Int → V) : Prop :=
  ∀ k i, k < n + lift p i → v k i = 0

theorem decreasing (p : L) (n m : Int) (h : n ≤ m) (v : Int → V) (hv : jet p m v) :
    jet p n v := fun k i w => hv k i (by omega)

def monomial (i : I) (k : Int) (j : Int) : V := if j = k then e i else fun _ => 0

theorem threshold (p : L) (i : I) (k : Int) :
    jet p 0 (monomial i k) ↔ lift p i ≤ k := by
  constructor
  · intro h
    by_cases t : k < lift p i
    · have u := h k i (by omega)
      simp [monomial,e] at u
    · omega
  · intro h j l hj
    by_cases t : j = k
    · have ne : i ≠ l := by intro he; subst l; omega
      simp [monomial,t,e,ne]
    · simp [monomial,t]

theorem faithful (p q : L) (h : jet p = jet q) : p = q := by
  have he : lift p = lift q := by
    funext i
    have u (k : Int) : lift p i ≤ k ↔ lift q i ≤ k := by rw [← threshold, ← threshold, h]
    have := (u (lift p i)).mp (Int.le_refl _)
    have := (u (lift q i)).mpr (Int.le_refl _)
    omega
  rw [← coordinates p, ← coordinates q, he]

theorem compatible (p q : L) :
    Strict (lift p) ∧ Strict (lift (sub q p)) ∧
    ∀ i, lift (sub q p) i = lift q i - lift p i := by
  refine ⟨strict_lift _, strict_lift _, fun i => ?_⟩
  simp only [lift,pair,sub]; grind

variable {X : Type} [LE X] [LT X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X]
  [DecidableLT X]

/-- In positive coordinates a stride acts by multiplication. In log coordinates by addition. -/
def iterate (f : X → X) (x : X) : Nat → X
  | 0 => x
  | n+1 => f (iterate f x n)

structure Scale (X : Type) [LT X] [LE X] where
  o : X
  step : X → X → X
  down : ∀ a : X, ∃ x, x < a
  up : ∀ a : X, ∃ x, a < x
  inc : ∀ t x, o < t → x < step t x
  mono : ∀ t x y, x ≤ y → step t x ≤ step t y
  near : ∀ x y, x < y → ∃ e, o < e ∧ ∀ t, o < t → t < e → step t x < y
  arch : ∀ t x y, o < t → ∃ n, y < iterate (step t) x n

def Dense (_s : Scale X) (D : X → Prop) :=
  ∀ u v, u < v → ∃ t, D t ∧ u < t ∧ t < v
abbrev Leg (X : Type) := X × L
def Good (l : List (Leg X)) :=
  l.Pairwise (fun a b => a.1 < b.1) ∧ ∀ a ∈ l, a.2 ≠ zero
def sum : List L → L
  | [] => zero
  | a::l => plus a (sum l)
def net (l : List (Leg X)) := sum (l.map Prod.snd)
def band (l : List (Leg X)) (x : X) := net (l.filter (fun a => decide (a.1 < x)))
def hits (l : List (Leg X)) (x y : X) :=
  l.filter (fun a => !decide (a.1 < x) && decide (a.1 < y))

omit [LE X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X] in
theorem band_cons (a : Leg X) (l : List (Leg X)) (x : X) :
    band (a::l) x = if a.1 < x then plus a.2 (band l x) else band l x := by
  by_cases h : a.1 < x <;> simp [band,net,h,sum]

theorem jump (l : List (Leg X)) (x y : X) (h : x < y) :
    sub (band l y) (band l x) = net (hits l x y) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    unfold hits at *
    rw [band_cons,band_cons,List.filter_cons]
    by_cases hx : a.1 < x
    · have hy : a.1 < y := by grind
      simp [hx,hy,← ih,sub,plus]; omega
    · by_cases hy : a.1 < y
      · simp [hx,hy,net,sum] at *
        rw [← ih]; simp [sub,plus]; omega
      · simpa [hx,hy] using ih

theorem bounds (l : List (Leg X)) (s : Scale X) :
    ∃ lo hi, (∀ x, x ≤ lo → band l x = zero) ∧ (∀ x, hi < x → band l x = net l) := by
  induction l with
  | nil => exact ⟨s.o,s.o,fun _ _ => rfl,fun _ _ => rfl⟩
  | cons a l ih =>
    obtain ⟨u,v,hu,hv⟩ := ih
    refine ⟨if a.1 < u then a.1 else u, if a.1 < v then v else a.1, ?_, ?_⟩
    · intro x hx; rw [band_cons,skipped (by grind)]; apply hu; grind
    · intro x hx; rw [band_cons,chosen (by grind),hv x (by grind)]; rfl

def Left (T : X → L) := ∀ x, ∃ u, u < x ∧ ∀ y, u < y → y ≤ x → T y = T x
theorem left_band (s : Scale X) (l : List (Leg X)) : Left (band l) := by
  intro x; induction l with
  | nil =>
    obtain ⟨u,h⟩ := s.down x
    exact ⟨u,h,fun _ _ _ => rfl⟩
  | cons a l ih =>
    obtain ⟨u,h,ih⟩ := ih
    refine ⟨if a.1 < x ∧ u < a.1 then a.1 else u, by grind, ?_⟩
    intro y hy hxy
    rw [band_cons,band_cons,ih y (by grind) hxy]
    split <;> split <;> grind

def Small (s : Scale X) (P : X → Prop) :=
  ∃ e, s.o < e ∧ ∀ t, s.o < t → t < e → P t

theorem common (s : Scale X) {P Q : X → Prop} (p : Small s P) (q : Small s Q) :
    Small s (fun t => P t ∧ Q t) := by
  obtain ⟨u,hu,p⟩ := p; obtain ⟨v,hv,q⟩ := q
  refine ⟨if u < v then u else v, by grind, fun t h k => ⟨p t h ?_,q t h ?_⟩⟩ <;> grind

theorem gap (s : Scale X) (x : X) (l : List (Leg X))
    (h : ∀ b ∈ l, x < b.1) :
    Small s (fun t => ∀ b ∈ l, s.step t x < b.1) := by
  induction l with
  | nil =>
    obtain ⟨u,k⟩ := s.up s.o
    exact ⟨u,k,by simp⟩
  | cons a l ih =>
    simp only [List.forall_mem_cons] at *
    exact common s (s.near x a.1 h.1) (ih h.2)

theorem separate (s : Scale X) (l : List (Leg X)) (h : Good l) :
    Small s (fun t => ∀ x, (hits l x (s.step t x)).length ≤ 1) := by
  induction l with
  | nil =>
    obtain ⟨u,k⟩ := s.up s.o
    exact ⟨u,k,by simp [hits]⟩
  | cons a l ih =>
    obtain ⟨w,v⟩ := h
    obtain ⟨wa,wl⟩ := List.pairwise_cons.mp w
    obtain ⟨u,k,hh⟩ := common s (gap s a.1 l wa)
      (ih ⟨wl, fun b hb => v b (List.mem_cons_of_mem _ hb)⟩)
    refine ⟨u,k,fun t ht htu x => ?_⟩
    obtain ⟨hw,hs⟩ := hh t ht htu
    unfold hits at *
    rw [List.filter_cons]
    split
    · rename_i hz
      simp at hz
      have hm := s.mono t x a.1 (by grind)
      have he : l.filter (fun b => !decide (b.1 < x) && decide (b.1 < s.step t x)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro b hb; have := hw b hb
        simp; grind
      rw [he]; exact Nat.le_refl _
    · exact hs x

def Supported (T : X → L) := ∃ lo hi, ∀ x, x < lo ∨ hi < x → T x = zero
def ShtukaCondition (s : Scale X) (D : X → Prop) (l : List (Leg X)) (T : X → L) :=
  Good l ∧ Left T ∧ Supported T ∧
  Small s (fun t => D t → ∀ x, (hits l x (s.step t x)).length ≤ 1 ∧
    sub (T (s.step t x)) (T x) = net (hits l x (s.step t x)))

theorem classification (s : Scale X) (D : X → Prop) (hd : Dense s D)
    (l : List (Leg X)) (T : X → L) :
    ShtukaCondition s D l T ↔ Good l ∧ net l = zero ∧ T = band l := by
  obtain ⟨a,b,ha,hb⟩ := bounds l s
  constructor
  · rintro ⟨h,_,⟨c,d,supp⟩,u,hu,j⟩
    obtain ⟨t,ht,ht0,htu⟩ := hd s.o u hu
    have drift (x : X) : sub (band l x) (T x) = net l := by
      obtain ⟨n,hn⟩ := s.arch t x (if b < d then d else b) ht0
      have w (m : Nat) :
          sub (band l x) (T x) =
          sub (band l (iterate (s.step t) x m)) (T (iterate (s.step t) x m)) := by
        induction m with
        | zero => rfl
        | succ m ih =>
          rw [ih,iterate]
          let y := iterate (s.step t) x m
          have k := (jump l y _ (s.inc t y ht0)).trans (j t ht0 htu ht y).2.symm
          change sub (band l y) (T y) = sub (band l (s.step t y)) (T (s.step t y))
          unfold sub at *
          simp only [Prod.mk.injEq] at *
          omega
      rw [w n,hb _ (by grind),supp _ (.inr (by grind))]
      simp [sub,zero]
    obtain ⟨z,hz⟩ := s.down (if a < c then a else c)
    have r := drift z
    rw [ha _ (by grind),supp _ (.inl (by grind))] at r
    have hn : net l = zero := r.symm
    refine ⟨h,hn,?_⟩
    funext x
    have h0 := (drift x).trans hn
    simp [sub,zero] at h0
    exact Prod.ext (by omega) (by omega)
  · rintro ⟨h,hn,rfl⟩
    obtain ⟨u,hu,hh⟩ := separate s l h
    refine ⟨h,left_band s l,⟨a,b,?_⟩,u,hu,fun t ht k _ x =>
      ⟨hh t ht k x, jump l x _ (s.inc t x ht)⟩⟩
    intro x hx; rcases hx with h | h
    · apply ha; grind
    · exact (hb x h).trans hn

theorem balance (s : Scale X) (D : X → Prop) (hd : Dense s D)
    (l : List (Leg X)) (T : X → L) (h : ShtukaCondition s D l T) :
    net l = zero ∧ ∀ i, (l.map (fun a => lift a.2 i)).sum = 0 := by
  have z := ((classification s D hd l T).mp h).2.1
  refine ⟨z,fun i => ?_⟩
  have v (k : List (Leg X)) : (k.map (fun a => lift a.2 i)).sum = lift (net k) i := by
    induction k with
    | nil => simp [net,sum,zero,lift,pair]
    | cons a l ih => rw [List.map_cons,List.sum_cons,ih]; exact (lift_plus a.2 (net l) i).symm
  rw [v,z]; simp [zero,lift,pair]

theorem independent (s : Scale X) (D E : X → Prop) (hd : Dense s D) (he : Dense s E)
    (l : List (Leg X)) (T : X → L) :
    ShtukaCondition s D l T ↔ ShtukaCondition s E l T := by
  rw [classification s D hd,classification s E he]

theorem order_only (s : Scale X) (D : X → Prop) (hd : Dense s D)
    (l k : List (Leg X)) (hk : Good k) (w : l.map Prod.snd = k.map Prod.snd)
    (T : X → L) (h : ShtukaCondition s D l T) :
    ShtukaCondition s D k (band k) ∧ band l = T := by
  obtain ⟨_,u,v⟩ := (classification s D hd l T).mp h
  exact ⟨(classification s D hd k _).mpr ⟨hk,by unfold net at *; rw [← w]; exact u,rfl⟩,v.symm⟩

def triangle (a b c : X) : List (Leg X) := [(a,(1,0)),(b,(0,1)),(c,(-1,-1))]
theorem triangle_shtuka (s : Scale X) (D : X → Prop) (hd : Dense s D)
    (a b c : X) (hab : a < b) (hbc : b < c) :
    ShtukaCondition s D (triangle a b c) (band (triangle a b c)) ∧
    band (triangle a b c) b = (1,0) ∧ band (triangle a b c) c = (1,1) := by
  rw [classification s D hd]
  have hac : a < c := by grind
  refine ⟨⟨?_,rfl,rfl⟩,?_,?_⟩
  · simp [Good,triangle,hab,hbc,hac,zero]
  · unfold triangle; rw [band_cons,chosen hab,band_cons,skipped (by grind),band_cons,skipped (by grind)]; rfl
  · unfold triangle; rw [band_cons,chosen hac,band_cons,chosen hbc,band_cons,skipped (by grind)]; rfl
end Legs

/-! Rational log coordinates and the effect of changing one Weyl representative -/
namespace Legs
open Split

theorem unbounded (x : Rat) : ∃ n : Nat, x < (n : Rat) := by
  refine ⟨x.num.natAbs+1,?_⟩
  rw [Rat.lt_iff, Rat.num_natCast, Rat.den_natCast]
  have h := x.den_pos
  have w : (1 : Int) ≤ x.den := by omega
  have u := Int.mul_le_mul_of_nonneg_left w (show (0 : Int) ≤ ↑(x.num.natAbs+1 : Nat) by omega)
  omega

def logQ : Scale Rat where
  o := 0
  step t x := x+t
  down x := ⟨x-1, by grind⟩
  up x := ⟨x+1,by grind⟩
  inc := by intros; grind
  mono := by intros; grind
  near := by intro x y h; exact ⟨y-x,by grind,by intros; grind⟩
  arch := by
    intro t x y ht
    obtain ⟨n,h⟩ := unbounded ((y-x)/t)
    have u (m : Nat) : iterate (fun z => z+t) x m = x+(m : Rat)*t := by
      induction m with
      | zero => simp [iterate,Rat.add_zero]
      | succ m ih => rw [iterate,ih,Rat.natCast_add]; grind
    rw [Rat.div_lt_iff ht] at h
    exact ⟨n, by rw [u]; grind⟩

theorem example_three :
    ShtukaCondition logQ (fun _ => True) (triangle 0 1 2) (band (triangle 0 1 2)) ∧
    ∀ a ∈ triangle (0 : Rat) 1 2, Strict (lift a.2) := by
  have h : Dense logQ (fun _ => True) :=
    fun u v huv => ⟨(u+v)/2, trivial,by grind,by grind⟩
  exact ⟨(triangle_shtuka logQ _ h 0 1 2 (by decide +kernel) (by decide +kernel)).1,
    fun _ _ => strict_lift _⟩

/-- Dual action of the short reflection. Independent changes of representative can destroy closure. -/
def dualS (p : L) : L := (-p.1,p.1+p.2)
theorem dual (x p : L) : pair (S x) (dualS p) = pair x p := by
  simp only [pair,S,dualS]; grind

theorem local_representatives :
    sum [(1,0),(-1,0)] = zero ∧ sum [dualS (1,0),(-1,0)] ≠ zero := by decide +kernel
end Legs

/-! Rational one-parameter subgroups, adjoint scaling and a coroot triangle -/
namespace Split
def cochar (u : Degrees) (t : Rat) : M := diag (fun i => t ^ u i)

theorem pow_detect (k : Int) (h : (2 : Rat)^k = 1) : k = 0 := by
  have step (n : Nat) : 1 < (2 : Rat)^(n+1) := by
    induction n with
    | zero => decide +kernel
    | succ n ih => rw [Rat.pow_succ]; grind
  have pos (m : Int) (hm : 0 < m) : (2 : Rat)^m ≠ 1 := by
    have e : m = ((m.toNat-1+1 : Nat) : Int) := by omega
    rw [e,Rat.zpow_natCast]
    exact Rat.ne_of_gt (step _)
  by_cases w : k < 0
  · exact False.elim (pos (-k) (by omega) (by rw [Rat.zpow_neg,h]; decide +kernel))
  by_cases z : k = 0
  · exact z
  · exact False.elim (pos k (by omega) h)

theorem cocharacter_iff (u : Degrees) :
    (∀ t : Rat, t ≠ 0 → pull (cochar u t) phi = phi) ↔ Strict u := by
  constructor
  · intro h
    have z : (2 : Rat) ≠ 0 := by decide +kernel
    have w := (diagonal _).mp (h 2 z)
    simp only [Lines,← Rat.zpow_add z] at w
    obtain ⟨a,b,c,d,f⟩ := w
    exact ⟨pow_detect _ a,pow_detect _ b,pow_detect _ c,pow_detect _ d,pow_detect _ f⟩
  · rintro ⟨a,b,c,d,f⟩ t ht
    apply (diagonal _).mpr
    simp only [Lines,← Rat.zpow_add ht,a,b,c,d,f,Rat.zpow_zero,and_self]

theorem cocharacter_group (u : Degrees) (s t : Rat) :
    cochar u (s*t) = mm (cochar u s) (cochar u t) := by
  have mul (m : Int) : (s*t)^m = s^m*t^m := by
    have pos (n : Nat) : (s*t)^n = s^n*t^n := by
      induction n with
      | zero => simp
      | succ n ih => rw [Rat.pow_succ,ih,Rat.pow_succ s,Rat.pow_succ t]; grind
    cases m with
    | ofNat n => exact pos n
    | negSucc n =>
      rw [Int.negSucc_eq,Rat.zpow_neg,Rat.zpow_neg,Rat.zpow_neg, ← Int.natCast_add_one, Rat.zpow_natCast,
        Rat.zpow_natCast,Rat.zpow_natCast,pos,Rat.inv_mul_rev,Rat.mul_comm]
  funext i j
  change (s*t)^u i * e i j = mv (cochar u s) (trp (cochar u t) j) i
  rw [cochar,diag_mv,mul]; exact Rat.mul_assoc _ _ _

theorem lie_linear (c : Rat) (p q : Param) (i j : I) :
    build (fun n => c*p n + q n) i j = c * build p i j + build q i j := by
  revert i j; apply cases7 <;> apply cases7 <;> simp [build,seven] <;> grind

theorem adjoint (n : Fin 14) (x : L) (t : Rat) (h : t ≠ 0) (i j : I) :
    t ^ lift x i * build (unit n) i j * (t ^ lift x j)⁻¹ =
      t ^ pair (root n) x * build (unit n) i j := by
  by_cases z : build (unit n) i j = 0
  · simp [z]
  · have v : pair (root n) x = lift x i + -lift x j := by
      rw [← root_spaces.2 n i j z]
      simp only [lift,pair,degree]; grind
    rw [v,Rat.zpow_add h,Rat.zpow_neg]; grind

def positiveRoots : List L := [a,b,plus a b,plus a (plus a b),
    plus a (plus a (plus a b)),plus b (plus a (plus a (plus a b)))]
theorem root_system :
    (∀ x ∈ short ++ long, x ∈ positiveRoots ∨ (-x.1,-x.2) ∈ positiveRoots) ∧
    (∀ x ∈ short, ∃ i : Fin 6, rot i.val a = x) ∧
    (∀ x ∈ long, ∃ i : Fin 6, rot i.val b = x) := by decide +kernel

end Split

namespace Legs
open Split
def coroot (u : L) : L := (2*u.1-u.2,2*u.2-u.1)
def shortTriangle (x y z : Rat) : List (Leg Rat) :=
  [(x,coroot (1,0)),(y,coroot (0,1)),(z,coroot (-1,-1))]
theorem short_triangle :
    ShtukaCondition logQ (fun _ => True) (shortTriangle 0 1 2) (band (shortTriangle 0 1 2)) ∧
    ∀ t : Rat, t ≠ 0 → ∀ a ∈ shortTriangle 0 1 2,
      pull (cochar (lift a.2) t) Split.phi = Split.phi := by
  have h : Dense logQ (fun _ => True) :=
    fun u v huv => ⟨(u+v)/2,trivial,by grind,by grind⟩
  refine ⟨(classification logQ _ h _ _).mpr ⟨?_,rfl,rfl⟩,
    fun t ht a _ => (cocharacter_iff _).mpr (strict_lift a.2) t ht⟩
  unfold Good shortTriangle
  decide +kernel

theorem simultaneous (x y : L) :
    dualS (plus x y) = plus (dualS x) (dualS y) ∧ dualS zero = zero := by
  simp [dualS,plus,zero]; omega

end Legs

/-! Cardinality bounds for signed frames, by choosing columns without replacement -/
namespace Orbit
variable {A B C : Type}
def injOn (f : A → B) (l : List A) :=
  ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y

theorem distinct_map {l : List A} {f : A → B} (nd : l.Nodup) (inj : injOn f l) :
    (l.map f).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  exact List.Pairwise.imp_of_mem (fun ha hb h he => h (inj _ ha _ hb he)) nd

theorem of_distinct {l : List A} {f : A → B} (h : (l.map f).Nodup) :
    l.Nodup ∧ injOn f l := by
  induction l with
  | nil => simp [injOn]
  | cons a l ih =>
    rw [List.map_cons, List.nodup_cons] at h
    obtain ⟨d,k⟩ := ih h.2
    refine ⟨List.nodup_cons.mpr ⟨fun m => h.1 (List.mem_map.mpr ⟨a,m,rfl⟩),d⟩,?_⟩
    intro x hx y hy he
    rcases List.mem_cons.mp hx with rfl|mx <;> rcases List.mem_cons.mp hy with rfl|my
    · rfl
    · exact False.elim (h.1 (List.mem_map.mpr ⟨_,my,he.symm⟩))
    · exact False.elim (h.1 (List.mem_map.mpr ⟨_,mx,he⟩))
    · exact k _ mx _ my he

theorem fill {l m : List A} (nd : l.Nodup) (sub : l ⊆ m)
    (size : m.length ≤ l.length) : m ⊆ l := by
  intro x hx
  by_cases h : x ∈ l
  · exact h
  have k := List.nodup_cons.mpr ⟨h,nd⟩
  have v := k.length_le_of_subset (show x::l ⊆ m by
    intro y hy; rcases List.mem_cons.mp hy with rfl|w
    · exact hx
    · exact sub w)
  simp at v; omega

def grid (l : List A) (m : List B) (f : A → B → C) :=
  l.flatMap fun a => m.map (f a)

theorem in_grid {l : List A} {m : List B} {f : A → B → C} {x : C} :
    x ∈ grid l m f ↔ ∃ a ∈ l, ∃ b ∈ m, f a b = x := by simp [grid]

theorem grid_length (l : List A) (m : List B) (f : A → B → C) :
    (grid l m f).length = l.length*m.length := by
  induction l with
  | nil => simp [grid]
  | cons a l ih => simp [grid,Nat.add_mul] at *; omega

theorem grid_distinct {l : List A} {m : List B} {f : A → B → C}
    (d : l.Nodup) (e : m.Nodup)
    (h : ∀ a ∈ l, ∀ b ∈ m, ∀ c ∈ l, ∀ u ∈ m, f a b = f c u → a = c ∧ b = u) :
    (grid l m f).Nodup := by
  induction l with
  | nil => simp [grid]
  | cons a l ih =>
    rw [List.nodup_cons] at d
    simp only [List.forall_mem_cons] at h
    change (m.map (f a) ++ grid l m f).Nodup
    refine List.nodup_append.mpr ⟨distinct_map e (fun x hx y hy w => ((h.1 x hx).1 y hy w).2),
      ih d.2 (fun x hx y hy => (h.2 x hx y hy).2),?_⟩
    intro x hx y hy w
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
    obtain ⟨c,hc,u,hu,rfl⟩ := in_grid.mp hy
    exact d.1 ((h.1 b hb).2 c hc u hu w |>.1 ▸ hc : a ∈ l)

abbrev Col := I × Bool
abbrev Frame := I → Col
def base (p : Frame) (i : I) := (p i).1
def Valid (p : Frame) := ∀ i j, base p i = base p j → i = j
theorem all_ix (i : I) : i ∈ ix := (by decide : ∀ j, j ∈ ix) i
theorem onto {p : Frame} (h : Valid p) (j : I) : ∃ i, base p i = j := by
  have d := distinct_map (l := ix) (f := base p) (by decide) (fun _ _ _ _ => h _ _)
  have z := fill (m := ix) d (fun {_} _ => all_ix _) (by simp) (all_ix j)
  obtain ⟨i,_,hi⟩ := List.mem_map.mp z
  exact ⟨i,hi⟩

/-- Upper enumeration with one unused coordinate removed per column. -/
def pool : Nat → List I → List (List Col)
  | 0,_ => [[]]
  | n+1,l => l.flatMap fun i =>
     grid [false,true] (pool n (l.erase i)) (fun b u => (i,b)::u)

def cap : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*(2*cap n)

theorem flat_length (l : List A) (f : A → List B) (n : Nat)
    (h : ∀ a ∈ l, (f a).length = n) : (l.flatMap f).length = l.length*n := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.forall_mem_cons] at h
    rw [List.flatMap_cons, List.length_append, h.1, ih h.2, List.length_cons,Nat.add_mul]
    omega

theorem pool_length (n : Nat) (l : List I) (h : l.length = n) : (pool n l).length = cap n := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    rw [pool, cap, ← h]
    apply flat_length
    intro i hi
    rw [grid_length, ih _ (by rw [List.length_erase_of_mem hi,h]; omega)]
    rfl

theorem pool_covers (u : List Col) (l : List I) (h : (u.map Prod.fst).Nodup)
    (w : u.map Prod.fst ⊆ l) : u ∈ pool u.length l := by
  induction u generalizing l with
  | nil => simp [pool]
  | cons a u ih =>
    rw [List.map_cons,List.nodup_cons] at h
    rw [List.length_cons,pool]
    refine List.mem_flatMap.mpr ⟨a.1,w (by simp),in_grid.mpr
      ⟨a.2,by cases a.2 <;> simp,u,ih _ h.2 ?_,rfl⟩⟩
    intro i hi
    rw [List.mem_erase_of_ne (show i ≠ a.1 by intro z; exact h.1 (z ▸ hi))]
    exact w (by simp only [List.map_cons]; exact List.mem_cons_of_mem _ hi)

def code (p : Frame) := ix.map p
theorem code_inj (p q : Frame) (h : code p = code q) : p = q := by
  simp [code,ix] at h
  funext i; revert i; apply cases7 <;> grind

theorem saturation (l : List Frame) (nd : l.Nodup) (ok : ∀ p ∈ l, Valid p)
    (size : l.length = 645120) (p : Frame) (hp : Valid p) : p ∈ l := by
  have z (q : Frame) (h : Valid q) : code q ∈ pool 7 ix := by
    have w : (code q).length = 7 := by simp [code,ix]
    rw [← w]; apply pool_covers
    · simp only [code,List.map_map]
      exact distinct_map (by decide) (fun _ _ _ _ => h _ _)
    · exact fun {_} _ => all_ix _
  have d := distinct_map (f := code) nd (fun _ _ _ _ => code_inj _ _)
  have t : l.map code ⊆ pool 7 ix := by
    intro x hx; obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx; exact z _ (ok q hq)
  have v := fill d t (by rw [pool_length 7 ix rfl, List.length_map, size]; decide) (z p hp)
  obtain ⟨q,hq,eq⟩ := List.mem_map.mp v
  exact code_inj q p eq ▸ hq
end Orbit

/-! Signed frames act on rational forms by pullback -/
namespace Orbit
def sg (b : Bool) : Int := if b then -1 else 1
def sign (p : Frame) (i : I) : Rat := sg (p i).2
def mat (p : Frame) : M := fun i j => sign p j * e (base p j) i
def act (p : Frame) := pull (mat p) phi
def comp (p q : Frame) : Frame :=
  fun i => (base p (base q i), (p (base q i)).2 ^^ (q i).2)

theorem valid_comp {p q : Frame} (hp : Valid p) (hq : Valid q) : Valid (comp p q) :=
  fun _ _ w => hq _ _ (hp _ _ w)

theorem right_cancel {p r q : Frame} (hq : Valid q) (h : comp p q = comp r q) : p = r := by
  funext i
  obtain ⟨j,rfl⟩ := onto hq i
  have z := congrFun h j
  apply Prod.ext
  · have hh := congrArg Prod.fst z; exact hh
  · have u := congrArg Prod.snd z
    simp only [comp] at u
    cases (q j).2 <;> simp_all

theorem column (p : Frame) (i : I) :
    mv (mat p) (e i) = fun j => sign p i * e (base p i) j := mv_e _ _

theorem product (p q : Frame) : mat (comp p q) = mm (mat p) (mat q) := by
  funext i j
  have u : sign (comp p q) j = sign p (base q j) * sign q j := by
    change (sg ((p (base q j)).2 ^^ (q j).2) : Rat) = _ * _
    unfold sign; cases (p (base q j)).2 <;> cases (q j).2 <;> decide +kernel
  change sign (comp p q) j * e (base p (base q j)) i =
    total ix (fun k => mat p i k * (sign q j * e (base q j) k))
  rw [u]
  have h (x : V) (c : Rat) (b : I) :
      total ix (fun k => x k * (c * e b k)) = c * x b := by
    have z (r s : Rat) : r * (c * s) = c * (r * s) := by grind
    simp only [z,tmul]
    exact congrArg (c * ·) (dot_re _ _)
  rw [h]; unfold mat; grind

theorem action (p q : Frame) : act (comp p q) = pull (mat q) (act p) := by
  funext x y z; simp only [act,pull,product,mv_mm]

theorem det_product (p q : Frame) : det (mat (comp p q)) = det (mat q) * det (mat p) := by
  rw [product,det]
  have h : E.map (mv (mm (mat p) (mat q))) = (E.map (mv (mat q))).map (mv (mat p)) := by
    rw [List.map_map]; exact List.map_congr_left (fun x _ => mv_mm _ _ x)
  have z (l : List V) : D E (l.map (mv (mat p))) = D (E.map (mv (trp (mat p)))) l := by rw [D_map]; rfl
  rw [h, z, top_pull (D_alt _) (D_head _) (mat q), D_map]
  rfl

theorem orthogonal {p : Frame} (h : Valid p) (x y : V) :
    dot (mv (mat p) x) (mv (mat p) y) = dot x y := by
  have hh : mm (trp (mat p)) (mat p) = e := by
    funext i j
    change total ix (fun k => sign p i * e (base p i) k * (sign p j * e (base p j) k)) = _
    have u (a b c d : Rat) : a*b*(c*d) = a*c*(b*d) := by grind
    simp only [u (sign p i) _ (sign p j),tmul]
    change sign p i * sign p j * dot (e _) (e _) = _
    rw [dot_e]
    by_cases w : i = j
    · subst j
      have v : sign p i * sign p i = 1 := by
        unfold sign; cases (p i).2 <;> decide +kernel
      simp [v,e]
    · simp [e,w, show base p j ≠ base p i from fun z => w (h _ _ z.symm)]
  rw [dot_move, ← mv_mm,hh,mv_id]

theorem metric {p : Frame} (h : Valid p) (x y : V) :
    B (act p) x y = det (mat p) * dot x y := by
  rw [act,Hitchin_naturality,Hitchin_Fano,orthogonal h]

abbrev Query := I × I × I
def ask (p : Frame) (t : Query) : Int :=
  let i := t.1
  let j := t.2.1
  let k := t.2.2
  sg (p i).2 * sg (p j).2 * sg (p k).2 * coeff (base p i) (base p j) (base p k)

theorem ask_eq (p : Frame) (t : Query) :
    act p (e t.1) (e t.2.1) (e t.2.2) = (ask p t : Rat) := by
  simp only [act,pull,column,ask, Rat.intCast_mul,← phi_coeff,sign,phi,blade]
  grind


theorem lin_pre {f : V → Rat} (lin : Lin f) (P : M) : Lin (fun x => f (mv P x)) := by
  let v := fun i => f (e i)
  have w : (fun x => f (mv P x)) = dot (mv (trp P) v) := by
    funext x
    rw [dot_move]
    exact lin _
  rw [w]; exact lin_dot _

theorem lin_ext {f g : V → Rat} (a : Lin f) (b : Lin g)
    (w : ∀ i, f (e i) = g (e i)) (x : V) : f x = g x := by
  rw [a x,b x]; simp only [w]

theorem stabilize {p : Frame}
    (hc : ∀ i j k : I, i < j → j < k → ask p (i,j,k) = coeff i j k) : act p = phi := by
  have h (i j k : I) (a : i < j) (b : j < k) :
      act p (e i) (e j) (e k) = phi (e i) (e j) (e k) :=
    (ask_eq p (i,j,k)).trans (by rw [hc i j k a b,phi_coeff])
  have u (f : Form) (a : ∀ x y z, f x y z = -f y x z)
      (b : ∀ x y z, f x y z = -f x z y) (x y : V) :
      f x x y = 0 ∧ f x y y = 0 ∧ f x y x = 0 := by
    have := a x x y; have := b x y y; have := b x y x; grind
  have a (x y z : V) : act p x y z = -act p y x z := phi12 _ _ _
  have b (x y z : V) : act p x y z = -act p x z y := phi23 _ _ _
  have ordered (i j k : I) (w : i < j) :
      act p (e i) (e j) (e k) = phi (e i) (e j) (e k) := by
    by_cases q : j < k
    · exact h _ _ _ w q
    by_cases r : i < k
    · by_cases s : k = j
      · subst k; exact (u _ a b _ _).2.1.trans (u _ phi12 phi23 _ _).2.1.symm
      rw [b, phi23 (e i), h i k j r (by grind)]
    by_cases t : i = k
    · subst k; exact (u _ a b _ _).2.2.trans (u _ phi12 phi23 _ _).2.2.symm
    rw [b,phi23 (e i),a,phi12 (e i),h k i j (by grind) w]
  funext x y z
  apply lin_ext (lin_pre (phi1 _ _) (mat p)) (phi1 y z) _ x
  intro i
  apply lin_ext (lin_pre (phi2 _ _) (mat p)) (phi2 (e i) z) _ y
  intro j
  apply lin_ext (lin_pre (phi3 _ _) (mat p)) (phi3 (e i) (e j)) _ z
  intro k
  change act p (e i) (e j) (e k) = _
  by_cases w : i < j
  · exact ordered _ _ _ w
  by_cases t : i = j
  · subst j; exact (u _ a b _ _).1.trans (u _ phi12 phi23 _ _).1.symm
  rw [a,phi12 (e i),ordered j i k (by grind)]

end Orbit

/-! Exact signed Laplace expansion and finite certificate predicates -/
namespace Orbit

def lap : List Col → List I → Int
  | [], ys => if ys.isEmpty then 1 else 0
  | a::l, ys => pick ys fun j t => if a.1 = j then sg a.2 * lap l t else 0

def vec (a : Col) : V := fun j => (sg a.2 : Rat) * e a.1 j
theorem lap_eq (l : List Col) (ys : List I) :
    D (l.map vec) (ys.map e) = (lap l ys : Rat) := by
  induction l generalizing ys with
  | nil =>
    simp [lap, D]; split <;> simp
  | cons a l ih =>
    rw [List.map_cons,D,pick_map,lap,pick_cast]
    apply congrArg (pick ys)
    funext j t
    rw [dot_re,ih]
    by_cases h : a.1 = j <;> simp [vec,e,h,Rat.intCast_mul]

theorem orientation (p : Frame) : det (mat p) = (lap (code p) ix : Rat) := by
  rw [det,D_sym]
  have h : E.map (mv (mat p)) = (code p).map vec := by
    simp only [E,code,List.map_map]
    exact List.map_congr_left (fun i _ => column p i)
  rw [h]; exact lap_eq _ _

abbrev Perm7 := I → I
abbrev Signs := I → Bool
abbrev Block := Perm7 × List Signs
def frame (u : Perm7) (s : Signs) : Frame := fun i => (u i,s i)
def rows (b : Block) := b.2.map (frame b.1)
def okPerm (u : Perm7) := decide (∀ i j, u i = u j → i = j)
def ok (p : Frame) := okPerm (base p)
def special (p : Frame) := ok p && (lap (code p) ix == 1)

def tests : List Query :=
  [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
def good (p : Frame) := ok p && tests.all fun t =>
  ask p t == coeff t.1 t.2.1 t.2.2

theorem good_sound {p : Frame} (h : good p = true) : Valid p ∧ act p = phi := by
  simp only [good,ok,okPerm,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] at h
  have z : ∀ i j k : I, i < j → j < k → (i,j,k) ∈ tests := by decide +kernel
  exact ⟨h.1, stabilize fun i j k u v => h.2 _ (z i j k u v)⟩

theorem special_sound {p : Frame} (h : special p = true) : Valid p ∧ det (mat p) = 1 := by
  simp only [special,ok,okPerm,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  exact ⟨h.1, by rw [orientation,h.2]; rfl⟩

def sig (qs : List Query) (p : Frame) := qs.map (ask p)

theorem observes {p q : Frame} (h : act p = act q) (qs : List Query) :
    sig qs p = sig qs q := by
  apply List.map_congr_left
  intro t _
  apply Rat.intCast_inj.mp
  rw [← ask_eq,← ask_eq,h]

def digits : List Int → Nat
  | [] => 0
  | a::l => (a+1).toNat + 3*digits l

def unique : List Nat → Bool
  | [] => true
  | a::l => !l.contains a && unique l

theorem unique_sound {l : List Nat} (h : unique l = true) : l.Nodup := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    simp [unique] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩

def indexKey (p : Frame) := ix.foldl (fun n i => n*7+(base p i).val) 0
def signKey (p : Frame) := ix.foldl (fun n i => n*2+(p i).2.toNat) 0

def cost (t : Query) (u : Perm7) : Nat :=
  if coeff (u t.1) (u t.2.1) (u t.2.2) = 0 then 0 else 1

def incidence (bs : List Block) (t : Query) := (bs.map fun b => cost t b.1).sum
end Orbit

/-! Finite witnesses. A block gives a permutation and eight orientation-compatible sign choices. -/
namespace Orbit
def queries : List Query := [(0,1,2),(0,1,3),(0,1,4),(0,1,6),(0,2,3),(0,2,4),(0,2,6),(0,3,4),(0,3,6),(1,2,6),(1,3,6),(1,5,6),(2,3,6),(2,5,6),(3,5,6)]
def lifts : List Frame := [
    frame (seven 0 1 2 3 4 5 6) (seven false false false false false false false),
    frame (seven 0 1 2 4 3 6 5) (seven false false false false true true false),
    frame (seven 0 1 2 5 6 3 4) (seven false false false false false true true),
    frame (seven 0 1 2 6 5 4 3) (seven false false false false true false true),
    frame (seven 0 2 1 3 4 6 5) (seven false false true false false true false),
    frame (seven 0 2 1 4 3 5 6) (seven false false true false true true true),
    frame (seven 0 2 1 5 6 4 3) (seven false false true false false false true),
    frame (seven 0 2 1 6 5 3 4) (seven false false true false true false false),
    frame (seven 0 3 4 1 2 5 6) (seven false false false false false true true),
    frame (seven 0 3 4 2 1 6 5) (seven false false false false true false true),
    frame (seven 0 3 4 5 6 1 2) (seven false false false false false false false),
    frame (seven 0 3 4 6 5 2 1) (seven false false false false true true false),
    frame (seven 0 4 3 1 2 6 5) (seven false false true false false false true),
    frame (seven 0 4 3 2 1 5 6) (seven false false true false true false false),
    frame (seven 0 4 3 5 6 2 1) (seven false false true false false true false),
    frame (seven 0 4 3 6 5 1 2) (seven false false true false true true true),
    frame (seven 0 5 6 1 2 3 4) (seven false false false false false false false),
    frame (seven 0 5 6 2 1 4 3) (seven false false false false true true false),
    frame (seven 0 5 6 3 4 1 2) (seven false false false false false true true),
    frame (seven 0 5 6 4 3 2 1) (seven false false false false true false true),
    frame (seven 0 6 5 1 2 4 3) (seven false false true false false true false),
    frame (seven 0 6 5 2 1 3 4) (seven false false true false true true true),
    frame (seven 0 6 5 3 4 2 1) (seven false false true false false false true),
    frame (seven 0 6 5 4 3 1 2) (seven false false true false true false false),
    frame (seven 1 0 2 3 5 4 6) (seven false false true false false false true),
    frame (seven 1 0 2 4 6 3 5) (seven false false true false true true true),
    frame (seven 1 0 2 5 3 6 4) (seven false false true false true false false),
    frame (seven 1 0 2 6 4 5 3) (seven false false true false false true false),
    frame (seven 1 2 0 3 5 6 4) (seven false false false false false true true),
    frame (seven 1 2 0 4 6 5 3) (seven false false false false true true false),
    frame (seven 1 2 0 5 3 4 6) (seven false false false false true false true),
    frame (seven 1 2 0 6 4 3 5) (seven false false false false false false false),
    frame (seven 1 3 5 0 2 4 6) (seven false false false false true true false),
    frame (seven 1 3 5 2 0 6 4) (seven false false false false false false false),
    frame (seven 1 3 5 4 6 0 2) (seven false false false false true false true),
    frame (seven 1 3 5 6 4 2 0) (seven false false false false false true true),
    frame (seven 1 4 6 0 2 3 5) (seven false false true false true false false),
    frame (seven 1 4 6 2 0 5 3) (seven false false true false false false true),
    frame (seven 1 4 6 3 5 0 2) (seven false false true false false true false),
    frame (seven 1 4 6 5 3 2 0) (seven false false true false true true true),
    frame (seven 1 5 3 0 2 6 4) (seven false false true false true true true),
    frame (seven 1 5 3 2 0 4 6) (seven false false true false false true false),
    frame (seven 1 5 3 4 6 2 0) (seven false false true false true false false),
    frame (seven 1 5 3 6 4 0 2) (seven false false true false false false true),
    frame (seven 1 6 4 0 2 5 3) (seven false false false false true false true),
    frame (seven 1 6 4 2 0 3 5) (seven false false false false false true true),
    frame (seven 1 6 4 3 5 2 0) (seven false false false false false false false),
    frame (seven 1 6 4 5 3 0 2) (seven false false false false true true false),
    frame (seven 2 0 1 3 6 4 5) (seven false false false false true false true),
    frame (seven 2 0 1 4 5 3 6) (seven false false false false true true false),
    frame (seven 2 0 1 5 4 6 3) (seven false false false false false false false),
    frame (seven 2 0 1 6 3 5 4) (seven false false false false false true true),
    frame (seven 2 1 0 3 6 5 4) (seven false false true false true false false),
    frame (seven 2 1 0 4 5 6 3) (seven false false true false true true true),
    frame (seven 2 1 0 5 4 3 6) (seven false false true false false true false),
    frame (seven 2 1 0 6 3 4 5) (seven false false true false false false true),
    frame (seven 2 3 6 0 1 4 5) (seven false false true false false true false),
    frame (seven 2 3 6 1 0 5 4) (seven false false true false true true true),
    frame (seven 2 3 6 4 5 0 1) (seven false false true false true false false),
    frame (seven 2 3 6 5 4 1 0) (seven false false true false false false true),
    frame (seven 2 4 5 0 1 3 6) (seven false false true false false false true),
    frame (seven 2 4 5 1 0 6 3) (seven false false true false true false false),
    frame (seven 2 4 5 3 6 0 1) (seven false false true false true true true),
    frame (seven 2 4 5 6 3 1 0) (seven false false true false false true false),
    frame (seven 2 5 4 0 1 6 3) (seven false false false false false true true),
    frame (seven 2 5 4 1 0 3 6) (seven false false false false true false true),
    frame (seven 2 5 4 3 6 1 0) (seven false false false false true true false),
    frame (seven 2 5 4 6 3 0 1) (seven false false false false false false false),
    frame (seven 2 6 3 0 1 5 4) (seven false false false false false false false),
    frame (seven 2 6 3 1 0 4 5) (seven false false false false true true false),
    frame (seven 2 6 3 4 5 1 0) (seven false false false false true false true),
    frame (seven 2 6 3 5 4 0 1) (seven false false false false false true true),
    frame (seven 3 0 4 1 5 2 6) (seven false false true false true false false),
    frame (seven 3 0 4 2 6 1 5) (seven false false true false false true false),
    frame (seven 3 0 4 5 1 6 2) (seven false false true false false false true),
    frame (seven 3 0 4 6 2 5 1) (seven false false true false true true true),
    frame (seven 3 1 5 0 4 2 6) (seven false false true false true true true),
    frame (seven 3 1 5 2 6 0 4) (seven false false true false false false true),
    frame (seven 3 1 5 4 0 6 2) (seven false false true false false true false),
    frame (seven 3 1 5 6 2 4 0) (seven false false true false true false false),
    frame (seven 3 2 6 0 4 1 5) (seven false false false false true false true),
    frame (seven 3 2 6 1 5 0 4) (seven false false false false true true false),
    frame (seven 3 2 6 4 0 5 1) (seven false false false false false true true),
    frame (seven 3 2 6 5 1 4 0) (seven false false false false false false false),
    frame (seven 3 4 0 1 5 6 2) (seven false false false false true false true),
    frame (seven 3 4 0 2 6 5 1) (seven false false false false false false false),
    frame (seven 3 4 0 5 1 2 6) (seven false false false false false true true),
    frame (seven 3 4 0 6 2 1 5) (seven false false false false true true false),
    frame (seven 3 5 1 0 4 6 2) (seven false false false false true true false),
    frame (seven 3 5 1 2 6 4 0) (seven false false false false false true true),
    frame (seven 3 5 1 4 0 2 6) (seven false false false false false false false),
    frame (seven 3 5 1 6 2 0 4) (seven false false false false true false true),
    frame (seven 3 6 2 0 4 5 1) (seven false false true false true false false),
    frame (seven 3 6 2 1 5 4 0) (seven false false true false true true true),
    frame (seven 3 6 2 4 0 1 5) (seven false false true false false false true),
    frame (seven 3 6 2 5 1 0 4) (seven false false true false false true false),
    frame (seven 4 0 3 1 6 2 5) (seven false false false false false false false),
    frame (seven 4 0 3 2 5 1 6) (seven false false false false false true true),
    frame (seven 4 0 3 5 2 6 1) (seven false false false false true false true),
    frame (seven 4 0 3 6 1 5 2) (seven false false false false true true false),
    frame (seven 4 1 6 0 3 2 5) (seven false false false false false true true),
    frame (seven 4 1 6 2 5 0 3) (seven false false false false false false false),
    frame (seven 4 1 6 3 0 5 2) (seven false false false false true false true),
    frame (seven 4 1 6 5 2 3 0) (seven false false false false true true false),
    frame (seven 4 2 5 0 3 1 6) (seven false false false false false false false),
    frame (seven 4 2 5 1 6 0 3) (seven false false false false false true true),
    frame (seven 4 2 5 3 0 6 1) (seven false false false false true true false),
    frame (seven 4 2 5 6 1 3 0) (seven false false false false true false true),
    frame (seven 4 3 0 1 6 5 2) (seven false false true false false true false),
    frame (seven 4 3 0 2 5 6 1) (seven false false true false false false true),
    frame (seven 4 3 0 5 2 1 6) (seven false false true false true false false),
    frame (seven 4 3 0 6 1 2 5) (seven false false true false true true true),
    frame (seven 4 5 2 0 3 6 1) (seven false false true false false true false),
    frame (seven 4 5 2 1 6 3 0) (seven false false true false false false true),
    frame (seven 4 5 2 3 0 1 6) (seven false false true false true true true),
    frame (seven 4 5 2 6 1 0 3) (seven false false true false true false false),
    frame (seven 4 6 1 0 3 5 2) (seven false false true false false false true),
    frame (seven 4 6 1 2 5 3 0) (seven false false true false false true false),
    frame (seven 4 6 1 3 0 2 5) (seven false false true false true false false),
    frame (seven 4 6 1 5 2 0 3) (seven false false true false true true true),
    frame (seven 5 0 6 1 3 2 4) (seven false false true false false false true),
    frame (seven 5 0 6 2 4 1 3) (seven false false true false true true true),
    frame (seven 5 0 6 3 1 4 2) (seven false false true false true false false),
    frame (seven 5 0 6 4 2 3 1) (seven false false true false false true false),
    frame (seven 5 1 3 0 6 2 4) (seven false false false false true true false),
    frame (seven 5 1 3 2 4 0 6) (seven false false false false true false true),
    frame (seven 5 1 3 4 2 6 0) (seven false false false false false true true),
    frame (seven 5 1 3 6 0 4 2) (seven false false false false false false false),
    frame (seven 5 2 4 0 6 1 3) (seven false false true false true false false),
    frame (seven 5 2 4 1 3 0 6) (seven false false true false false true false),
    frame (seven 5 2 4 3 1 6 0) (seven false false true false true true true),
    frame (seven 5 2 4 6 0 3 1) (seven false false true false false false true),
    frame (seven 5 3 1 0 6 4 2) (seven false false true false true true true),
    frame (seven 5 3 1 2 4 6 0) (seven false false true false true false false),
    frame (seven 5 3 1 4 2 0 6) (seven false false true false false false true),
    frame (seven 5 3 1 6 0 2 4) (seven false false true false false true false),
    frame (seven 5 4 2 0 6 3 1) (seven false false false false true false true),
    frame (seven 5 4 2 1 3 6 0) (seven false false false false false false false),
    frame (seven 5 4 2 3 1 0 6) (seven false false false false true true false),
    frame (seven 5 4 2 6 0 1 3) (seven false false false false false true true),
    frame (seven 5 6 0 1 3 4 2) (seven false false false false false true true),
    frame (seven 5 6 0 2 4 3 1) (seven false false false false true true false),
    frame (seven 5 6 0 3 1 2 4) (seven false false false false true false true),
    frame (seven 5 6 0 4 2 1 3) (seven false false false false false false false),
    frame (seven 6 0 5 1 4 2 3) (seven false false false false true false true),
    frame (seven 6 0 5 2 3 1 4) (seven false false false false true true false),
    frame (seven 6 0 5 3 2 4 1) (seven false false false false false false false),
    frame (seven 6 0 5 4 1 3 2) (seven false false false false false true true),
    frame (seven 6 1 4 0 5 2 3) (seven false false true false false true false),
    frame (seven 6 1 4 2 3 0 5) (seven false false true false true false false),
    frame (seven 6 1 4 3 2 5 0) (seven false false true false false false true),
    frame (seven 6 1 4 5 0 3 2) (seven false false true false true true true),
    frame (seven 6 2 3 0 5 1 4) (seven false false true false false false true),
    frame (seven 6 2 3 1 4 0 5) (seven false false true false true true true),
    frame (seven 6 2 3 4 1 5 0) (seven false false true false false true false),
    frame (seven 6 2 3 5 0 4 1) (seven false false true false true false false),
    frame (seven 6 3 2 0 5 4 1) (seven false false false false false true true),
    frame (seven 6 3 2 1 4 5 0) (seven false false false false true true false),
    frame (seven 6 3 2 4 1 0 5) (seven false false false false false false false),
    frame (seven 6 3 2 5 0 1 4) (seven false false false false true false true),
    frame (seven 6 4 1 0 5 3 2) (seven false false false false false false false),
    frame (seven 6 4 1 2 3 5 0) (seven false false false false true false true),
    frame (seven 6 4 1 3 2 0 5) (seven false false false false false true true),
    frame (seven 6 4 1 5 0 2 3) (seven false false false false true true false),
    frame (seven 6 5 0 1 4 3 2) (seven false false true false true false false),
    frame (seven 6 5 0 2 3 4 1) (seven false false true false true true true),
    frame (seven 6 5 0 3 2 1 4) (seven false false true false false true false),
    frame (seven 6 5 0 4 1 2 3) (seven false false true false false false true)]
def flips : List Frame := [
    frame id (seven false false false false false false false),
    frame id (seven false false false true true true true),
    frame id (seven false true true false false true true),
    frame id (seven false true true true true false false),
    frame id (seven true false true false true false true),
    frame id (seven true false true true false true false),
    frame id (seven true true false false true true false),
    frame id (seven true true false true false false true)]
def blocks : List Block := [
    ((seven 0 1 2 3 4 5 6),
      [(seven false false false false false false false),
       (seven false false false false false true true),
       (seven false false false false true false true),
       (seven false false false false true true false),
       (seven false false true false false false true),
       (seven false false true false false true false),
       (seven false false true false true false false),
       (seven false false true false true true true)]),
    ((seven 0 1 2 3 4 6 5),
      [(seven false false false false false false true),
       (seven false false false false false true false),
       (seven false false false false true false false),
       (seven false false false false true true true),
       (seven false false true false false false false),
       (seven false false true false false true true),
       (seven false false true false true false true),
       (seven false false true false true true false)]),
    ((seven 0 1 2 3 5 4 6),
      [(seven false false false false false false true),
       (seven false false false false false true false),
       (seven false false false false true false false),
       (seven false false false false true true true),
       (seven false false true false false false false),
       (seven false false true false false true true),
       (seven false false true false true false true),
       (seven false false true false true true false)]),
    ((seven 0 1 2 3 5 6 4),
      [(seven false false false false false false false),
       (seven false false false false false true true),
       (seven false false false false true false true),
       (seven false false false false true true false),
       (seven false false true false false false true),
       (seven false false true false false true false),
       (seven false false true false true false false),
       (seven false false true false true true true)]),
    ((seven 0 1 2 3 6 4 5),
      [(seven false false false false false false false),
       (seven false false false false false true true),
       (seven false false false false true false true),
       (seven false false false false true true false),
       (seven false false true false false false true),
       (seven false false true false false true false),
       (seven false false true false true false false),
       (seven false false true false true true true)]),
    ((seven 0 1 2 3 6 5 4),
      [(seven false false false false false false true),
       (seven false false false false false true false),
       (seven false false false false true false false),
       (seven false false false false true true true),
       (seven false false true false false false false),
       (seven false false true false false true true),
       (seven false false true false true false true),
       (seven false false true false true true false)]),
    ((seven 0 1 3 2 4 5 6),
      [(seven false false false false false false true),
       (seven false false false false false true false),
       (seven false false false false true false false),
       (seven false false false false true true true),
       (seven false false false true false false false),
       (seven false false false true false true true),
       (seven false false false true true false true),
       (seven false false false true true true false)]),
    ((seven 0 1 3 2 4 6 5),
      [(seven false false false false false false false),
       (seven false false false false false true true),
       (seven false false false false true false true),
       (seven false false false false true true false),
       (seven false false false true false false true),
       (seven false false false true false true false),
       (seven false false false true true false false),
       (seven false false false true true true true)]),
    ((seven 0 1 3 2 5 4 6),
      [(seven false false false false false false false),
       (seven false false false false false true true),
       (seven false false false false true false true),
       (seven false false false false true true false),
       (seven false false false true false false true),
       (seven false false false true false true false),
       (seven false false false true true false false),
       (seven false false false true true true true)]),
    ((seven 0 1 3 2 5 6 4),
      [(seven false false false false false false true),
       (seven false false false false false true false),
       (seven false false false false true false false),
       (seven false false false false true true true),
       (seven false false false true false false false),
       (seven false false false true false true true),
       (seven false false false true true false true),
       (seven false false false true true true false)]),
    ((seven 0 1 3 2 6 4 5),
      [(seven false false false false false false true),
       (seven false false false false false true false),
       (seven false false false false true false false),
       (seven false false false false true true true),
       (seven false false false true false false false),
       (seven false false false true false true true),
       (seven false false false true true false true),
       (seven false false false true true true false)]),
    ((seven 0 1 3 2 6 5 4),
      [(seven false false false false false false false),
       (seven false false false false false true true),
       (seven false false false false true false true),
       (seven false false false false true true false),
       (seven false false false true false false true),
       (seven false false false true false true false),
       (seven false false false true true false false),
       (seven false false false true true true true)]),
    ((seven 0 1 3 4 2 5 6),
      [(seven false false false false false false false),
       (seven false false false false false true true),
       (seven false false false false true false true),
       (seven false false false false true true false),
       (seven false false false true false false true),
       (seven false false false true false true false),
       (seven false false false true true false false),
       (seven false false false true true true true)]),
    ((seven 0 1 3 4 2 6 5),
      [(seven false false false false false false true),
       (seven false false false false false true false),
       (seven false false false false true false false),
       (seven false false false false true true true),
       (seven false false false true false false false),
       (seven false false false true false true true),
       (seven false false false true true false true),
       (seven false false false true true true false)]),
    ((seven 0 1 3 4 5 2 6),
      [(seven false false false false false false true),
       (seven false false false false false true false),
       (seven false false false false true false false),
       (seven false false false false true true true),
       (seven false false false true false false false),
       (seven false false false true false true true),
       (seven false false false true true false true),
       (seven false false false true true true false)]),
    ((seven 0 1 3 4 5 6 2),
      [(seven false false false false false false false),
       (seven false false false false false true true),
       (seven false false false false true false true),
       (seven false false false false true true false),
       (seven false false false true false false true),
       (seven false false false true false true false),
       (seven false false false true true false false),
       (seven false false false true true true true)]),
    ((seven 0 1 3 4 6 2 5),
      [(seven false false false false false false false),
       (seven false false false false false true true),
       (seven false false false false true false true),
       (seven false false false false true true false),
       (seven false false false true false false true),
       (seven false false false true false true false),
       (seven false false false true true false false),
       (seven false false false true true true true)]),
    ((seven 0 1 3 4 6 5 2),
      [(seven false false false false false false true),
       (seven false false false false false true false),
       (seven false false false false true false false),
       (seven false false false false true true true),
       (seven false false false true false false false),
       (seven false false false true false true true),
       (seven false false false true true false true),
       (seven false false false true true true false)]),
    ((seven 0 1 3 5 2 4 6),
      [(seven false false false false false false true),
       (seven false false false false false true false),
       (seven false false false false true false false),
       (seven false false false false true true true),
       (seven false false false true false false false),
       (seven false false false true false true true),
       (seven false false false true true false true),
       (seven false false false true true true false)]),
    ((seven 0 1 3 5 2 6 4),
      [(seven false false false false false false false),
       (seven false false false false false true true),
       (seven false false false false true false true),
       (seven false false false false true true false),
       (seven false false false true false false true),
       (seven false false false true false true false),
       (seven false false false true true false false),
       (seven false false false true true true true)]),
    ((seven 0 1 3 5 4 2 6),
      [(seven false false false false false false false),
       (seven false false false false false true true),
       (seven false false false false true false true),
       (seven false false false false true true false),
       (seven false false false true false false true),
       (seven false false false true false true false),
       (seven false false false true true false false),
       (seven false false false true true true true)]),
    ((seven 0 1 3 5 4 6 2),
      [(seven false false false false false false true),
       (seven false false false false false true false),
       (seven false false false false true false false),
       (seven false false false false true true true),
       (seven false false false true false false false),
       (seven false false false true false true true),
       (seven false false false true true false true),
       (seven false false false true true true false)]),
    ((seven 0 1 3 5 6 2 4),
      [(seven false false false false false false true),
       (seven false false false false false true false),
       (seven false false false false true false false),
       (seven false false false false true true true),
       (seven false false false true false false false),
       (seven false false false true false true true),
       (seven false false false true true false true),
       (seven false false false true true true false)]),
    ((seven 0 1 3 5 6 4 2),
      [(seven false false false false false false false),
       (seven false false false false false true true),
       (seven false false false false true false true),
       (seven false false false false true true false),
       (seven false false false true false false true),
       (seven false false false true false true false),
       (seven false false false true true false false),
       (seven false false false true true true true)]),
    ((seven 0 1 3 6 2 4 5),
      [(seven false false false false false false false),
       (seven false false false false false true true),
       (seven false false false false true false true),
       (seven false false false false true true false),
       (seven false false false true false false true),
       (seven false false false true false true false),
       (seven false false false true true false false),
       (seven false false false true true true true)]),
    ((seven 0 1 3 6 2 5 4),
      [(seven false false false false false false true),
       (seven false false false false false true false),
       (seven false false false false true false false),
       (seven false false false false true true true),
       (seven false false false true false false false),
       (seven false false false true false true true),
       (seven false false false true true false true),
       (seven false false false true true true false)]),
    ((seven 0 1 3 6 4 2 5),
      [(seven false false false false false false true),
       (seven false false false false false true false),
       (seven false false false false true false false),
       (seven false false false false true true true),
       (seven false false false true false false false),
       (seven false false false true false true true),
       (seven false false false true true false true),
       (seven false false false true true true false)]),
    ((seven 0 1 3 6 4 5 2),
      [(seven false false false false false false false),
       (seven false false false false false true true),
       (seven false false false false true false true),
       (seven false false false false true true false),
       (seven false false false true false false true),
       (seven false false false true false true false),
       (seven false false false true true false false),
       (seven false false false true true true true)]),
    ((seven 0 1 3 6 5 2 4),
      [(seven false false false false false false false),
       (seven false false false false false true true),
       (seven false false false false true false true),
       (seven false false false false true true false),
       (seven false false false true false false true),
       (seven false false false true false true false),
       (seven false false false true true false false),
       (seven false false false true true true true)]),
    ((seven 0 1 3 6 5 4 2),
      [(seven false false false false false false true),
       (seven false false false false false true false),
       (seven false false false false true false false),
       (seven false false false false true true true),
       (seven false false false true false false false),
       (seven false false false true false true true),
       (seven false false false true true false true),
       (seven false false false true true true false)])]
def reps := blocks.flatMap rows
end Orbit

/-! Reduction of the finite witness checks in the kernel -/
namespace Orbit
set_option maxHeartbeats 50000000
theorem lifts_check : lifts.length = 168 ∧ unique (lifts.map indexKey) = true ∧
    lifts.all good = true := by decide +kernel
theorem flips_check : flips.length = 8 ∧ unique (flips.map signKey) = true ∧
    flips.all good = true ∧ ∀ p ∈ flips, ∀ i, base p i = i := by decide +kernel
theorem reps_check : reps.length = 240 ∧ reps.all special = true := by decide +kernel
theorem distinguish_check :
    queries.length = 15 ∧ unique ((reps.map (sig queries)).map digits) = true := by
  decide +kernel
theorem blocks_check : blocks.length = 30 ∧ (∀ b ∈ blocks, (rows b).length = 8) := by
  decide +kernel
theorem incidence_check : ∀ i j k : I, incidence blocks (i,j,k) ≤ 6 := by decide +kernel
end Orbit

/-! Saturation, orbit counts and metric blindness -/
namespace Orbit

def stab := grid lifts flips comp

theorem lifted (p : Frame) (h : p ∈ lifts) : Valid p ∧ act p = phi :=
  good_sound (List.all_eq_true.mp lifts_check.2.2 p h)
theorem flipped (p : Frame) (h : p ∈ flips) : Valid p ∧ act p = phi :=
  good_sound (List.all_eq_true.mp flips_check.2.2.1 p h)
theorem represented (p : Frame) (h : p ∈ reps) : Valid p ∧ det (mat p) = 1 :=
  special_sound (List.all_eq_true.mp reps_check.2 p h)

theorem stabilizers (p : Frame) (h : p ∈ stab) :
    Valid p ∧ act p = phi ∧ det (mat p) = 1 := by
  obtain ⟨a,ha,b,hb,rfl⟩ := in_grid.mp h
  have w : act (comp a b) = phi := by
    rw [action,(lifted a ha).2]; exact (flipped b hb).2
  exact ⟨valid_comp (lifted _ ha).1 (flipped _ hb).1,w,(G2_subset_SO _ w).1⟩

theorem stab_count : stab.Nodup ∧ stab.length = 1344 := by
  obtain ⟨dl,kl⟩ := of_distinct (unique_sound lifts_check.2.1)
  obtain ⟨df,_⟩ := of_distinct (unique_sound flips_check.2.1)
  refine ⟨grid_distinct dl df ?_,by rw [stab,grid_length,lifts_check.1,flips_check.1]⟩
  intro a ha b hb c hc d hd w
  have he : base a = base c := by
    funext i
    have z : base a (base b i) = base c (base d i) := by have k := congrArg Prod.fst (congrFun w i); exact k
    rw [flips_check.2.2.2 b hb, flips_check.2.2.2 d hd] at z
    exact z
  have hac := kl _ ha _ hc (by unfold indexKey; rw [he])
  subst c
  refine ⟨rfl,?_⟩
  funext i
  have u := congrArg Prod.snd (congrFun w i)
  simp only [comp,flips_check.2.2.2 b hb,flips_check.2.2.2 d hd] at u
  apply Prod.ext
  · exact (flips_check.2.2.2 b hb i).trans (flips_check.2.2.2 d hd i).symm
  · cases h : (a i).2 <;> simp [h] at u <;> exact u

theorem sharp_codes : (reps.map (sig queries)).Nodup :=
  (of_distinct (unique_sound distinguish_check.2)).1

theorem rep_inj : injOn act reps :=
  fun _ hp _ hq w => (of_distinct sharp_codes).2 _ hp _ hq (observes w _)

def positive := grid stab reps comp
theorem pos_facts (p : Frame) (h : p ∈ positive) :
    Valid p ∧ det (mat p) = 1 ∧ act p ∈ reps.map act := by
  obtain ⟨a,ha,b,hb,rfl⟩ := in_grid.mp h
  obtain ⟨u,v,t⟩ := stabilizers a ha
  obtain ⟨w,s⟩ := represented b hb
  exact ⟨valid_comp u w,by rw [det_product,t,s,Rat.one_mul],
    List.mem_map.mpr ⟨b,hb,by rw [action,v]; rfl⟩⟩

theorem positive_count : positive.Nodup ∧ positive.length = 322560 := by
  refine ⟨grid_distinct stab_count.1 (of_distinct sharp_codes).1 ?_,
    by rw [positive,grid_length,stab_count.2,reps_check.1]⟩
  intro a ha b hb c hc d hd w
  have e := congrArg act w
  rw [action,action,(stabilizers _ ha).2.1,(stabilizers _ hc).2.1] at e
  have t := rep_inj b hb d hd e
  subst d
  exact ⟨right_cancel (represented _ hb).1 w,rfl⟩

def reflection : Frame := fun i => (i,decide (i = 0))
def rev (p : Frame) := comp p reflection
theorem reflect_valid : Valid reflection := fun _ _ h => h
theorem reflect_det (p : Frame) : det (mat (rev p)) = -det (mat p) := by
  have z : det (mat reflection) = -1 := by rw [orientation]; decide +kernel
  rw [rev,det_product,z]; grind

theorem twice (p : Frame) : rev (rev p) = p := by
  funext i
  change ((p i).1, ((p i).2 ^^ decide (i = 0)) ^^ decide (i = 0)) = p i
  cases p i with
  | mk a b => cases b <;> cases decide (i = 0) <;> rfl

def full := positive ++ positive.map rev

theorem full_count : full.Nodup ∧ full.length = 645120 := by
  have n := positive_count.1
  refine ⟨List.nodup_append.mpr ⟨n,distinct_map n (fun a _ b _ h => by
    simpa only [twice] using congrArg rev h),?_⟩,
    by rw [full,List.length_append,List.length_map,positive_count.2]⟩
  intro x hx y hy e
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
  have w := (pos_facts x hx).2.1
  rw [e,reflect_det,(pos_facts _ hz).2.1] at w
  exact (by decide +kernel : (-1:Rat) ≠ 1) w

theorem exhaustive (p : Frame) : Valid p ↔ p ∈ full := by
  have h (q : Frame) (m : q ∈ full) : Valid q := by
    rcases List.mem_append.mp m with u | u
    · exact (pos_facts _ u).1
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp u
    exact valid_comp (pos_facts _ hz).1 reflect_valid
  exact ⟨saturation full full_count.1 h full_count.2 p,h p⟩

theorem proper (p : Frame) : Valid p ∧ det (mat p) = 1 ↔ p ∈ positive := by
  constructor
  · rintro ⟨h,w⟩
    rcases List.mem_append.mp ((exhaustive p).mp h) with z|z
    · exact z
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp z
    rw [reflect_det,(pos_facts q hq).2.1] at w
    exact False.elim ((by decide +kernel : (-1:Rat) ≠ 1) w)
  · intro h; exact ⟨(pos_facts _ h).1,(pos_facts _ h).2.1⟩

def identity := frame (seven 0 1 2 3 4 5 6) (seven false false false false false false false)
theorem identity_in : identity ∈ reps := List.Mem.head _
theorem identity_right (p : Frame) : comp p identity = p := by
  have h : identity = (fun i => (i,false)) := by
    funext i; revert i; apply cases7 <;> rfl
  rw [h]; funext i
  change ((p i).1, (p i).2 ^^ false) = p i
  simp
theorem identity_act : act identity = phi := by
  have h : good identity = true := by decide +kernel
  exact (good_sound h).2

theorem stab_exact (p : Frame) : Valid p ∧ act p = phi ↔ p ∈ stab := by
  constructor
  · rintro ⟨h,w⟩
    obtain ⟨a,ha,b,hb,rfl⟩ := in_grid.mp ((proper p).mp ⟨h,(G2_subset_SO _ w).1⟩)
    rw [action,(stabilizers _ ha).2.1] at w
    have z := rep_inj _ hb _ identity_in (w.trans identity_act.symm)
    rw [z,identity_right]; exact ha
  · intro h; exact ⟨(stabilizers _ h).1,(stabilizers _ h).2.1⟩

def soForms := reps.map act
def oForms := soForms ++ (reps.map rev).map act
def observed (f : Form) := fun x y => B f x y

theorem so_orbit (f : Form) :
    f ∈ soForms ↔ ∃ p, Valid p ∧ det (mat p) = 1 ∧ act p = f := by
  constructor
  · intro h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    exact ⟨p,(represented _ hp).1,(represented _ hp).2,rfl⟩
  · rintro ⟨p,h,w,rfl⟩; exact (pos_facts _ ((proper _).mp ⟨h,w⟩)).2.2

theorem blind (f : Form) (h : f ∈ soForms) : observed f = dot := by
  obtain ⟨p,hp,d,rfl⟩ := (so_orbit f).mp h
  funext x y; rw [observed,metric hp,d,Rat.one_mul]

theorem so_count : soForms.Nodup ∧ soForms.length = 240 :=
  ⟨distinct_map (of_distinct sharp_codes).1 rep_inj, by rw [soForms,List.length_map,reps_check.1]⟩

theorem o_orbit (f : Form) : f ∈ oForms ↔ ∃ p, Valid p ∧ act p = f := by
  rw [oForms,List.mem_append,so_orbit]
  constructor
  · rintro (⟨p,h,_,rfl⟩|h)
    · exact ⟨p,h,rfl⟩
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    exact ⟨_,valid_comp (represented _ hp).1 reflect_valid,rfl⟩
  · rintro ⟨p,h,rfl⟩
    rcases List.mem_append.mp ((exhaustive p).mp h) with w|w
    · exact .inl ⟨p,h,(pos_facts _ w).2.1,rfl⟩
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp w
    obtain ⟨z,hz,e⟩ := List.mem_map.mp (pos_facts _ hq).2.2
    right
    exact List.mem_map.mpr ⟨rev z,List.mem_map.mpr ⟨z,hz,rfl⟩,by rw [rev,rev,action,action,e]⟩

theorem o_count : oForms.Nodup ∧ oForms.length = 480 := by
  have d : (reps.map rev).Nodup := distinct_map (of_distinct sharp_codes).1
    (fun _ _ _ _ e => by simpa only [twice] using congrArg rev e)
  refine ⟨List.nodup_append.mpr ⟨so_count.1,distinct_map d ?_,?_⟩,
    by rw [oForms,List.length_append,so_count.2,List.length_map,List.length_map,reps_check.1]⟩
  · intro x hx y hy w
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hy
    have u : act p = act q := by
      rw [← twice p, ← twice q]
      change act (comp (rev p) reflection) = act (comp (rev q) reflection)
      rw [action,action,w]
    rw [rep_inj p hp q hq u]
  · intro x hx y hy w
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hy
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    have u := blind _ hx
    rw [w] at u
    have v : B (act (rev q)) (e 0) (e 0) = dot (e 0) (e 0) :=
      congrFun (congrFun u _) _
    rw [metric (p := rev q) (valid_comp (represented _ hq).1 reflect_valid), reflect_det,
      (represented _ hq).2,dot_e] at v
    exact (by decide +kernel : (-1 : Rat) * e 0 0 ≠ e 0 0) v
end Orbit
namespace Orbit
theorem faithful (p q : Frame) (h : mat p = mat q) : p = q := by
  funext i
  have v : sign p i = sign q i * e (base q i) (base p i) := by
    have u := congrFun (congrFun h (base p i)) i
    simpa only [mat,show e (base p i) (base p i) = 1 by simp [e],Rat.mul_one] using u
  have he : base q i = base p i := by
    by_cases z : base q i = base p i
    · exact z
    · simp [e,z,sign,sg] at v
      split at v <;> contradiction
  apply Prod.ext
  · exact he.symm
  · rw [he] at v
    simp [e,sign] at v
    have s : ∀ x y : Bool, sg x = sg y → x = y := by decide
    exact s _ _ v

theorem signed_matrices :
    (full.map mat).Nodup ∧ (full.map mat).length = 645120 ∧
    (positive.map mat).Nodup ∧ (positive.map mat).length = 322560 ∧
    (stab.map mat).Nodup ∧ (stab.map mat).length = 1344 := by
  have d (l : List Frame) (h : l.Nodup) : (l.map mat).Nodup :=
    distinct_map h (fun _ _ _ _ => faithful _ _)
  simp only [List.length_map, full_count.2,positive_count.2,stab_count.2]
  exact ⟨d _ full_count.1,trivial,d _ positive_count.1,trivial,d _ stab_count.1,trivial⟩

theorem diagonal_eight (p : Frame) : (Valid p ∧ act p = phi ∧ ∀ i, base p i = i) ↔ p ∈ flips := by
  have u : identity ∈ lifts := List.Mem.head _
  have ui : ∀ i, base identity i = i := by decide +kernel
  constructor
  · rintro ⟨h,w,z⟩
    obtain ⟨a,ha,b,hb,rfl⟩ := in_grid.mp ((stab_exact p).mp ⟨h,w⟩)
    have k := (of_distinct (unique_sound lifts_check.2.1)).2
    have v : base a = base identity := by
      funext i
      have hh : base a (base b i) = i := z i
      rw [flips_check.2.2.2 b hb] at hh
      exact hh.trans (ui i).symm
    have ea := k _ ha _ u (by unfold indexKey; rw [v])
    have r : comp identity b = b := by
      have e : identity = (fun i => (i,false)) := by
        funext i; revert i; apply cases7 <;> rfl
      rw [e]
      funext i; change ((b i).1, false ^^ (b i).2) = b i; simp
    rw [ea,r]; exact hb
  · intro h; exact ⟨(flipped _ h).1,(flipped _ h).2,flips_check.2.2.2 p h⟩
end Orbit

/-! Minimum number of fixed queries, with repeated or unordered triples allowed -/
namespace Orbit

def measure (qs : List Query) (f : Form) :=
  qs.map fun t => f (e t.1) (e t.2.1) (e t.2.2)
def Separates (qs : List Query) := injOn (measure qs) soForms

theorem measure_iff (qs : List Query) (p q : Frame) :
    measure qs (act p) = measure qs (act q) ↔ sig qs p = sig qs q := by
  simp only [measure,sig,List.map_inj_left,ask_eq,Rat.intCast_inj]

theorem tomography (qs : List Query) :
    Separates qs ↔ (reps.map (sig qs)).Nodup := by
  constructor
  · intro h
    apply distinct_map (of_distinct sharp_codes).1
    intro x hx y hy w
    exact rep_inj _ hx _ hy (h _ (List.mem_map.mpr ⟨x,hx,rfl⟩) _
      (List.mem_map.mpr ⟨y,hy,rfl⟩) ((measure_iff qs _ _).mpr w))
  · intro h x hx y hy w
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hy
    exact congrArg act ((of_distinct h).2 _ hp _ hq ((measure_iff qs p q).mp w))

def options (t : Query) (u : Perm7) :=
  let c := coeff (u t.1) (u t.2.1) (u t.2.2)
  if c = 0 then [0] else [c,-c]

theorem options_sound (t : Query) (u : Perm7) (s : Signs) :
    ask (frame u s) t ∈ options t u := by
  have z (a b d : Bool) (c : Int) :
      sg a * sg b * sg d * c ∈ (if c = 0 then [0] else [c,-c]) := by
    cases a <;> cases b <;> cases d <;> split <;> simp_all [sg]
  exact z _ _ _ _

def price (qs : List Query) (u : Perm7) := (qs.map (fun t => cost t u)).sum
def words (u : Perm7) : List Query → List (List Int)
  | [] => [[]]
  | t::l => grid (options t u) (words u l) List.cons

theorem words_length (u : Perm7) (qs : List Query) :
    (words u qs).length = 2 ^ price qs u := by
  induction qs with
  | nil => rfl
  | cons t l ih =>
    have k : (options t u).length = 2 ^ cost t u := by
      unfold options cost; dsimp only; split <;> rfl
    rw [words,grid_length,k,ih,← Nat.pow_add]
    simp only [price,List.map_cons,List.sum_cons]

theorem words_cover (u : Perm7) (s : Signs) (qs : List Query) :
    sig qs (frame u s) ∈ words u qs := by
  induction qs with
  | nil => simp [words,sig]
  | cons t l ih =>
    exact in_grid.mpr ⟨_,options_sound t u s,_,ih,rfl⟩

theorem lower_per_block (qs : List Query) (b : Block) (h : (rows b).length = 8)
    (nd : ((rows b).map (sig qs)).Nodup) : 3 ≤ price qs b.1 := by
  have s : (rows b).map (sig qs) ⊆ words b.1 qs := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hp
    exact words_cover _ _ _
  have w := nd.length_le_of_subset s
  rw [List.length_map,h,words_length] at w
  by_cases k : price qs b.1 ≤ 2
  · have z := Nat.pow_le_pow_right (n := 2) (by decide) k; omega
  · omega

def totalCost (bs : List Block) (qs : List Query) :=
  (bs.map (fun b => price qs b.1)).sum

theorem charge (bs : List Block) (qs : List Query) (t : Query) :
    totalCost bs (t::qs) = incidence bs t + totalCost bs qs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [totalCost,price,incidence,List.map_cons,List.sum_cons] at *
    omega

theorem upper_cost (qs : List Query) : totalCost blocks qs ≤ 6 * qs.length := by
  induction qs with
  | nil => exact Nat.le_refl 0
  | cons t qs ih =>
    have u := incidence_check t.1 t.2.1 t.2.2
    change incidence blocks t ≤ 6 at u
    rw [charge,List.length_cons]; omega

theorem lower_cost (bs : List Block) (qs : List Query) (h : ∀ b ∈ bs, (rows b).length = 8)
    (nd : ((bs.flatMap rows).map (sig qs)).Nodup) :
    bs.length * 3 ≤ totalCost bs qs := by
  induction bs with
  | nil => exact Nat.le_refl 0
  | cons b bs ih =>
    rw [List.flatMap_cons,List.map_append,List.nodup_append] at nd
    simp only [List.forall_mem_cons] at h
    have i := ih h.2 nd.2.1
    have u := lower_per_block _ _ h.1 nd.1
    simp only [totalCost,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

theorem minimal :
    queries.length = 15 ∧ Separates queries ∧ ∀ qs, Separates qs → 15 ≤ qs.length := by
  refine ⟨distinguish_check.1,(tomography queries).mpr sharp_codes,?_⟩
  intro qs h
  have v := lower_cost blocks qs blocks_check.2 ((tomography qs).mp h)
  have z := upper_cost qs
  rw [blocks_check.1] at v
  omega
end Orbit
/-! Full observation diagram for the mod-five kernel count. -/
namespace Bridge
open Orbit
abbrev Mat := Int × Int × Int × Int
def obs : Mat → Mat
  | (a,b,c,d) => (a*a+c*c,a*b+c*d,b*b+d*d,a*d-b*c)
def count (a b c d : Nat) :=
  let pts := [0,1,2,3,4].flatMap fun x => [0,1,2,3,4].map fun y => (x,y)
  (pts.filter fun (x,y) =>
    (a*x+b*y)%5 == 0 && (c*x+d*y)%5 == 0).length
def kernel : Mat → Nat
  | (a,b,c,d) => count (a%5).toNat (b%5).toNat (c%5).toNat (d%5).toNat

def m25 : Mat := (5,0,0,5)
def m5 : Mat := (3,-4,4,3)
theorem gram_witness :
    obs m25 = obs m5 ∧ kernel m25 = 25 ∧ kernel m5 = 5 := by decide +kernel

set_option maxHeartbeats 12000000 in
theorem ranks (m : Mat) : kernel m = 1 ∨ kernel m = 5 ∨ kernel m = 25 := by
  have z : ∀ a b c d : Fin 5,
      count a b c d = 1 ∨ count a b c d = 5 ∨ count a b c d = 25 := by decide +kernel
  let r (a : Int) : Fin 5 := ⟨(a%5).toNat,by omega⟩
  obtain ⟨a,b,c,d⟩ := m
  exact z (r a) (r b) (r c) (r d)

def minus : Frame := frame id (fun i => decide (i = 0 ∨ i = 1))
def off : Frame := frame (seven 0 3 2 1 4 5 6) (fun i => decide (i = 0))
def embed (m : Mat) := if kernel m = 25 then identity else if kernel m = 5 then minus else off
def lift (m : Mat) := act (embed m)
def forget (_ : Mat) := dot
def read (f : Form) : Nat :=
  if f (e 0) (e 3) (e 4) = 1 then 25 else if f (e 0) (e 3) (e 4) = -1 then 5 else 1

theorem lands (m : Mat) : lift m ∈ soForms := by
  have h : special (embed m) = true := by unfold embed; split <;> first | decide +kernel | split <;> decide +kernel
  exact (so_orbit _).mpr ⟨_,(special_sound h).1,(special_sound h).2,rfl⟩

theorem diagram (m : Mat) : observed (lift m) = forget (obs m) ∧ read (lift m) = kernel m := by
  refine ⟨blind _ (lands m),?_⟩
  unfold lift embed
  rcases ranks m with h|h|h <;> rw [h] <;> decide +kernel

theorem no_factor :
    ¬∃ f : (V → V → Rat) → Nat, ∀ t ∈ soForms, f (observed t) = read t := by
  rintro ⟨f,h⟩
  have a := (h _ (lands m25)).trans (diagram m25).2
  have b := (h _ (lands m5)).trans (diagram m5).2
  rw [(diagram _).1,gram_witness.1,gram_witness.2.1] at a
  rw [(diagram _).1,gram_witness.2.2,a] at b
  contradiction

theorem no_reconstruction :
    ¬∃ f : (V → V → Rat) → Form, ∀ t ∈ soForms, f (observed t) = t := by
  rintro ⟨f,h⟩
  exact no_factor ⟨fun g => read (f g),fun t ht => congrArg read (h t ht)⟩
end Bridge

end ShtukaG2.Tomography

