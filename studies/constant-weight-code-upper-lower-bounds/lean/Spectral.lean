import Init

namespace Spectral

set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

variable {α β γ : Type}

def S (xs : List α) (f : α → Int) : Int := (xs.map f).sum

@[simp] theorem snil (f : α → Int) : S [] f = 0 := rfl
@[simp] theorem scons (x : α) (xs : List α) (f : α → Int) :
    S (x :: xs) f = f x + S xs f := rfl

theorem congS {xs : List α} {f g : α → Int} (h : ∀ x ∈ xs, f x = g x) :
    S xs f = S xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [scons, scons, h x (.head _), ih fun y hy => h y (.tail _ hy)]

theorem monoS {xs : List α} {f g : α → Int} (h : ∀ x ∈ xs, f x ≤ g x) :
    S xs f ≤ S xs g := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons x xs ih =>
    exact Int.add_le_add (h x (.head _)) (ih fun y hy => h y (.tail _ hy))

theorem addS (xs : List α) (f g : α → Int) :
    S xs (fun x => f x + g x) = S xs f + S xs g := by
  induction xs <;> simp [*] <;> omega

theorem subS (xs : List α) (f g : α → Int) :
    S xs (fun x => f x - g x) = S xs f - S xs g := by
  induction xs <;> simp [*] <;> omega

theorem mulS (xs : List α) (b : Int) (f : α → Int) :
    S xs (fun x => b * f x) = b * S xs f := by
  induction xs <;> simp [*, Int.mul_add]

theorem rightS (xs : List α) (b : Int) (f : α → Int) :
    S xs (fun x => f x * b) = S xs f * b := by
  induction xs <;> simp [*, Int.add_mul]

theorem constS (xs : List α) (b : Int) : S xs (fun _ => b) = xs.length * b := by
  induction xs <;> simp [*, Int.add_mul, Int.add_comm]

theorem posS {xs : List α} {f : α → Int} (h : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ S xs f := by
  have e := monoS (g := f) (f := fun _ => 0) h
  simpa [constS] using e

theorem flipS (xs : List α) (ys : List β) (f : α → β → Int) :
    S xs (fun x => S ys (f x)) = S ys (fun y => S xs (fun x => f x y)) := by
  induction xs <;> simp [*, constS, addS]

theorem permS {ps qs : List α} (h : ps.Perm qs) (f : α → Int) : S ps f = S qs f := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [scons, scons, ih]
  | swap => simp only [scons]; omega
  | trans _ _ i j => exact i.trans j

theorem square (a : Int) : 0 ≤ a*a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  have m : 0 ≤ -a := by omega
  have F : -a * -a = a*a := by grind
  exact F ▸ Int.mul_nonneg m m

def bit (b : Bool) : Int := if b then 1 else 0
abbrev W (α : Type) := α → Bool
def cell (x y : W α) (i j : Bool) (p : α) := bit ((x p == i) && (y p == j))

/-- Each step removes one pair of coordinates on which both words change bit. -/
def K : Nat → Int → Int → Int → Int → Int
  | 0, _, _, _, _ => 1
  | j+1, a,b,c,d => a*d*K j (a-1) b c (d-1) - b*c*K j a (b-1) (c-1) d

def gram (j : Nat) (ps : List α) (x y : W α) :=
  K j (S ps (cell x y true true)) (S ps (cell x y true false))
    (S ps (cell x y false true)) (S ps (cell x y false false))

def diff (p q : α) (x : W α) : Int := bit (x p) - bit (x q)

variable [DecidableEq α]

theorem peel (ps : List α) (x y : W α) (j : Nat) {p q : α} (hp : p ∈ ps) (hq : q ∈ ps) :
    diff p q x * diff p q y * gram j ((ps.erase p).erase q) x y =
    let A := cell x y true true
    let B := cell x y true false
    let C := cell x y false true
    let D := cell x y false false
    (A p*D q + D p*A q) * K j (S ps A-1) (S ps B) (S ps C) (S ps D-1) -
    (B p*C q + C p*B q) * K j (S ps A) (S ps B-1) (S ps C-1) (S ps D) := by
  by_cases h : q = p
  · subst q
    cases ex : x p <;> cases ey : y p <;> simp [diff,cell,bit,ex,ey]
  have r := (List.perm_cons_erase hp).trans
    ((List.perm_cons_erase ((List.mem_erase_of_ne h).mpr hq)).cons p)
  dsimp only
  rw [permS r, permS r (cell x y true false), permS r (cell x y false true),
    permS r (cell x y false false)]
  cases a : x p <;> cases b : y p <;> cases c : x q <;> cases d : y q <;>
    simp [diff,gram,cell,bit,a,b,c,d,Int.add_comm] <;> grind

theorem step (ps : List α) (x y : W α) (j : Nat) :
    S ps (fun p => S ps (fun q =>
      diff p q x * diff p q y * gram j ((ps.erase p).erase q) x y)) =
      2 * gram (j+1) ps x y := by
  refine Eq.trans (congS fun p hp => congS fun q hq => peel ps x y j hp hq) ?_
  dsimp only
  simp only [subS, rightS, addS, mulS]
  unfold gram
  rw [K]
  grind

def quad (xs : List β) (v : β → Int) (G : β → β → Int) :=
  S xs fun x => S xs fun y => v x * v y * G x y

omit [DecidableEq α] in
theorem commute4 (xs : List β) (ps : List α) (f : β → β → α → α → Int) :
    (S xs fun x => S xs fun y => S ps fun p => S ps fun q => f x y p q) =
      (S ps fun p => S ps fun q => S xs fun x => S xs fun y => f x y p q) := by
  have e (x : β) : (S xs fun y => S ps fun p => S ps fun q => f x y p q) =
      (S ps fun p => S ps fun q => S xs fun y => f x y p q) := by
    rw [flipS xs ps]
    exact congS fun p _ => flipS xs ps (fun y q => f x y p q)
  rw [congS (fun x (_ : x ∈ xs) => e x), flipS xs ps]
  exact congS fun p _ => flipS xs ps (fun x q => S xs fun y => f x y p q)

theorem psd (j : Nat) (ps : List α) (xs : List β) (word : β → W α) (v : β → Int) :
    0 ≤ quad xs v (fun x y => gram j ps (word x) (word y)) := by
  induction j generalizing ps v with
  | zero =>
    simp only [quad, gram, K, Int.mul_one, mulS, rightS]
    exact square _
  | succ j ih =>
    have h : 0 ≤ S ps fun p => S ps fun q => quad xs (fun x => v x * diff p q (word x))
        (fun x y => gram j ((ps.erase p).erase q) (word x) (word y)) :=
      posS fun _ _ => posS fun _ _ => ih _ _
    unfold quad at *
    rw [← commute4 xs ps (fun x y p q => v x * diff p q (word x) *
        (v y * diff p q (word y)) * gram j ((ps.erase p).erase q) (word x) (word y))] at h
    have fac' (a b c d e : Int) : a*b*(c*d)*e = a*c*(b*d*e) := by grind
    have lift (x y : β) :
        (S ps fun p => S ps fun q => v x * diff p q (word x) *
          (v y * diff p q (word y)) * gram j ((ps.erase p).erase q) (word x) (word y)) =
          2 * (v x * v y * gram (j+1) ps (word x) (word y)) := by
      have red (p q : α) := fac' (v x) (diff p q (word x)) (v y) (diff p q (word y))
        (gram j ((ps.erase p).erase q) (word x) (word y))
      simp only [red, mulS, step]
      grind
    simp only [lift, mulS] at h
    exact (show ∀ z : Int, 0 ≤ 2*z → 0 ≤ z by omega) _ h
#print axioms psd

end Spectral

namespace Spectral
variable {α β : Type}

def wt (ps : List α) (x : W α) := S ps (fun p => bit (x p))
def dist (ps : List α) (x y : W α) := wt ps (fun p => Bool.xor (x p) (y p))

theorem indicator (ps : List α) (f : α → Bool) :
    S ps (fun p => bit (f p)) = ((ps.filter f).length : Int) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [scons, ih, List.filter_cons]
    cases f p <;> simp [bit, Int.add_comm]

theorem self (ps : List α) (x : W α) : dist ps x x = 0 := by
  simp [dist, wt, bit, constS]

theorem oneIndex [DecidableEq β] {xs : List β} (nd : xs.Nodup) {x : β} (hx : x ∈ xs)
    (f : β → Int) (b : Int) (h : ∀ y ∈ xs, x ≠ y → f y ≤ b) :
    S xs f ≤ f x + (xs.length - (1:Int))*b := by
  have r := List.perm_cons_erase hx
  have e := List.nodup_cons.mp (r.nodup_iff.mp nd)
  have u : S (xs.erase x) f ≤ S (xs.erase x) (fun _ => b) := by
    apply monoS
    intro y hy
    exact h y (r.mem_iff.mpr (.tail _ hy)) (fun a => e.1 (a.symm ▸ hy))
  rw [permS r, scons, r.length_eq, List.length_cons]
  rw [constS] at u
  simp
  exact u

/-- Two groups of coordinates with separately fixed weights and total distance ten. -/
def Good (ps qs : List α) (C : List (W α)) (u z : Int) : Prop :=
  C.Nodup ∧ (∀ x ∈ C, wt ps x = u) ∧ (∀ x ∈ C, wt qs x = z) ∧
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 10 ≤ dist ps x y + dist qs x y

def T (n u v z m : Int) : Prop :=
  ∀ {β : Type} [DecidableEq β] (ps qs : List β) (C : List (W β)),
    (ps.length : Int) = n → (qs.length : Int) = v → Good ps qs C u z → (C.length : Int) ≤ m

variable {ps qs : List α} {C : List (W α)} {n u v z m b : Int}

theorem reverse (t : T n u v z m) : T v z n u m := by
  intro β _ ps qs C lp lq h
  exact t qs ps C lq lp ⟨h.1,h.2.2.1,h.2.1,fun x hx y hy ne => by
    have e := h.2.2.2 x hx y hy ne
    omega⟩

theorem enough (u v n z : Int) (h : u+z<5) : T n u v z 1 := by
  have tri {γ : Type} (ps : List γ) (x y : W γ) : dist ps x y ≤ wt ps x + wt ps y := by
    unfold dist wt
    rw [← addS]
    apply monoS
    intro p _
    dsimp only
    cases x p <;> cases y p <;> decide
  intro β _ ps qs C _ _ good
  match C with
  | [] | [_] => simp
  | x :: y :: ys =>
    have neq : x ≠ y := by
      intro e
      exact (List.nodup_cons.mp good.1).1 (by rw [e]; exact .head _)
    have sep := good.2.2.2 x (.head _) y (.tail _ (.head _)) neq
    have a := tri ps x y
    have c := tri qs x y
    rw [good.2.1 x (.head _),good.2.1 y (.tail _ (.head _))] at a
    rw [good.2.2.1 x (.head _),good.2.2.1 y (.tail _ (.head _))] at c
    omega

def column (p : α) (t : Bool) (x : W α) : Bool := x p == t

theorem sliceT (t : Bool) (child : T (n-1) (u-bit t) v z b)
    (ok : ∀ M : Int, M * (if t then u else n-u) ≤ n*b → M ≤ m) : T n u v z m := by
  intro β _ ps qs C lp lq h
  have hv (p : β) (hp : p ∈ ps) : S C (fun x => bit (column p t x)) ≤ b := by
    rw [indicator]
    have r := List.perm_cons_erase hp
    have ht {x : W β} (hx : x ∈ C.filter (column p t)) : x ∈ C ∧ x p = t := by
      simpa [column] using List.mem_filter.mp hx
    apply child (ps.erase p) qs _ _ lq
    · refine ⟨List.Pairwise.sublist List.filter_sublist h.1, ?_, ?_, ?_⟩
      · intro x hx
        have e := h.2.1 x (ht hx).1
        unfold wt at *
        rw [permS r, scons, (ht hx).2] at e
        omega
      · exact fun x hx => h.2.2.1 x (ht hx).1
      · intro x hx y hy ne
        have e := h.2.2.2 x (ht hx).1 y (ht hy).1 ne
        unfold dist wt at *
        rw [permS r, scons] at e
        dsimp only at e
        rw [(ht hx).2, (ht hy).2] at e
        simpa [bit] using e
    · have L := r.length_eq
      simp at L
      omega
  have a := monoS (g := fun _ => b) hv
  rw [flipS ps C, constS, lp] at a
  have e (x : W β) (hx : x ∈ C) :
      S ps (fun p => bit (column p t x)) = if t then u else n-u := by
    cases t
    · have f (p : β) : bit (column p false x) = 1 - bit (x p) := by
        unfold column
        cases x p <;> decide
      simp only [f, subS, constS, lp, Int.mul_one, Bool.false_eq_true, ↓reduceIte]
      rw [← wt, h.2.1 x hx]
    · simpa [column,wt] using h.2.1 x hx
  rw [congS e, constS] at a
  exact ok _ a

theorem tangent (t k : Int) : 0 ≤ (t-k)*(t-k-1) := by
  by_cases h : t > k
  · exact Int.mul_nonneg (by omega) (by omega)
  have g := Int.mul_nonneg (show 0 ≤ k-t by omega) (show 0 ≤ k+1-t by omega)
  have e : (t-k)*(t-k-1) = (k-t)*(k+1-t) := by grind
  exact e.symm ▸ g

theorem distanceSum (x : α → Bool) (xs : List α) :
    S xs (fun i => S xs (fun j => bit (Bool.xor (x i) (x j)))) =
    2 * S xs (fun i => bit (x i)) * (xs.length - S xs (fun i => bit (x i))) := by
  have f (i j : α) : bit (Bool.xor (x i) (x j)) =
      bit (x i) + bit (x j) - 2*bit (x i)*bit (x j) := by
    cases x i <;> cases x j <;> decide
  simp only [f, subS, addS, constS, mulS, rightS]
  grind

theorem moment (C : List (W α)) (ps : List α) (k : Int) (h : ∀ x ∈ C, wt ps x = u) :
    S C (fun x => S C (fun y => dist ps x y)) ≤
    2*((C.length - 2*k-1)*(C.length*u)+ps.length*(k*(k+1))) := by
  have e (p : α) : (S C fun x => S C fun y => bit (Bool.xor (x p) (y p))) ≤
      2*((C.length - 2*k-1)*S C (fun x => bit (x p)) + k*(k+1)) := by
    rw [distanceSum (fun x : W α => x p) C]
    have a := tangent (S C (fun x => bit (x p))) k
    grind
  have s := monoS (fun p (_ : p ∈ ps) => e p)
  have z : S ps (fun p => S C (fun x => bit (x p))) = C.length*u := by
    rw [flipS ps C, ← constS C u]
    exact congS h
  rw [mulS, addS, mulS, z, constS] at s
  unfold dist wt
  have flip (x : W α) := flipS C ps (fun y p => bit (Bool.xor (x p) (y p)))
  simp only [flip]
  rw [flipS C ps]
  exact s

theorem doubleCount (k l : Int) (pos : 0 ≤ m)
    (bad : let r := m+1
           2*((r-2*k-1)*(r*u)+n*(k*(k+1))) +
           2*((r-2*l-1)*(r*z)+v*(l*(l+1))) < r*((r-1)*10)) :
    T n u v z m := by
  intro β _ ps qs C lp lq h
  classical
  by_cases lt : (C.length : Int) ≤ m
  · exact lt
  let X := C.take (m+1).toNat
  have L : (X.length : Int) = m+1 := by
    dsimp [X]
    rw [List.length_take]
    omega
  have sub : X.Sublist C := List.take_sublist _ _
  have f := moment X ps k (u := u) fun x hx => h.2.1 x (sub.subset hx)
  have g := moment X qs l (u := z) fun x hx => h.2.2.1 x (sub.subset hx)
  have j (x : W β) (hx : x ∈ X) :
      (X.length - (1:Int)) * 10 ≤ S X (fun y => dist ps x y + dist qs x y) := by
    have a := oneIndex (h.1.sublist sub) hx (fun y => 0 - (dist ps x y + dist qs x y)) (-10)
      (fun y hy ne => by
        have s := h.2.2.2 x (sub.subset hx) y (sub.subset hy) ne
        omega)
    rw [subS, constS, self, self] at a
    omega
  have u' := monoS (xs := X) (f := fun _ => (X.length - (1:Int))*10) j
  simp only [addS, constS] at u'
  rw [lp, L] at f
  rw [lq, L] at g
  rw [L] at u'
  exact False.elim (Int.not_le.mpr bad (Int.le_trans u' (Int.add_le_add f g)))

def Valid (ps : List α) (C : List (W α)) (w : Int) : Prop :=
  C.Nodup ∧ (∀ x ∈ C, wt ps x = w) ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 10 ≤ dist ps x y

def Bound (n w m : Int) : Prop :=
  ∀ {β : Type} [DecidableEq β] (ps : List β) (C : List (W β)),
    (ps.length : Int) = n → Valid ps C w → (C.length : Int) ≤ m

theorem split (ps : List α) (x : W α) :
    (ps.filter x ++ ps.filter (fun p => !(x p))).Perm ps := by
  induction ps with
  | nil => exact .nil
  | cons p ps ih =>
    rw [List.filter_cons, List.filter_cons]
    cases x p
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact (List.perm_middle).trans (ih.cons _)
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.cons_append]
      exact ih.cons _

theorem splitWeight (ps : List α) (x y : W α) :
    wt ps y = wt (ps.filter x) y + wt (ps.filter fun p => !(x p)) y := by
  unfold wt
  rw [← permS (split ps x)]
  simp [S]

theorem parts (ps : List α) (x y : W α) :
    S ps (cell x y true true) = wt (ps.filter x) y ∧
    S ps (cell x y false true) = wt (ps.filter fun p => !(x p)) y ∧
    wt ps x = S ps (cell x y true true) + S ps (cell x y true false) ∧
    wt ps y = S ps (cell x y true true) + S ps (cell x y false true) ∧
    dist ps x y = S ps (cell x y true false) + S ps (cell x y false true) ∧
    (ps.length : Int) = S ps (cell x y true true) + S ps (cell x y true false)
      + S ps (cell x y false true) + S ps (cell x y false false) := by
  induction ps with
  | nil => simp [wt,dist]
  | cons p ps ih =>
    unfold dist wt at *
    simp only [scons,List.filter_cons,List.length_cons] at *
    cases a : x p <;> cases d : y p <;>
      simp [cell, bit, a, d] at * <;> omega

def near (ps : List α) (x y : W α) := dist ps x y == 10

theorem neighbours {w : Int} (lp : (ps.length : Int) = n) (h : Valid ps C w)
    (t : T w (w-5) (n-w) 5 b) (x : W α) (hx : x ∈ C) [DecidableEq α] :
    S C (fun y => bit (near ps x y)) ≤ b := by
  rw [indicator]
  have a : ((ps.filter x).length : Int) = w := (indicator ps x).symm.trans (h.2.1 x hx)
  have l := (split ps x).length_eq
  rw [List.length_append] at l
  have count {y : W α} (hy : y ∈ C.filter (near ps x)) :
      wt (ps.filter x) y = w-5 ∧ wt (ps.filter (fun p => !(x p))) y = 5 := by
    have r := List.mem_filter.mp hy
    have d : dist ps x y = 10 := by simpa [near] using r.2
    have j := parts ps x y
    have f := h.2.1 x hx
    have g := h.2.1 y r.1
    omega
  apply t (ps.filter x) (ps.filter (fun p => !(x p))) _ a (by omega)
  refine ⟨h.1.sublist List.filter_sublist, fun _ hy => (count hy).1, fun _ hy => (count hy).2, ?_⟩
  intro y hy z hz ne
  have e := h.2.2 y (List.mem_filter.mp hy).1 z (List.mem_filter.mp hz).1 ne
  unfold dist at *
  rw [← splitWeight ps x]
  exact e

abbrev Coeff := List (Nat × Nat)

def value (cs : Coeff) (a b c d : Int) : Int :=
  S cs (fun t => (t.2 : Int) * K t.1 a b c d)

def poly (cs : Coeff) (n w i : Int) := value cs (w-i) i i (n-w-i)

def score (cs : Coeff) (ps : List α) (x y : W α) :=
  S cs (fun t => (t.2 : Int) * gram t.1 ps x y)

theorem positive [DecidableEq α] (cs : Coeff) (ps : List α) (C : List (W α)) :
    0 ≤ S C (fun x => S C (fun y => score cs ps x y)) := by
  have e (x : W α) := flipS C cs (fun y t => (t.2 : Int) * gram t.1 ps x y)
  unfold score
  simp only [e]
  rw [flipS C cs]
  apply posS
  intro t _
  simp only [mulS]
  have h := psd t.1 ps C (fun x => x) (fun _ => 1)
  simp only [quad,Int.one_mul] at h
  exact Int.mul_nonneg (by omega) h

theorem valueAt {x y : W α} {w i : Int} (cs : Coeff)
    (lp : (ps.length : Int) = n) (hx : wt ps x = w) (hy : wt ps y = w)
    (d : dist ps x y = 2*i) : score cs ps x y = poly cs n w i := by
  have h := parts ps x y
  unfold score poly value gram
  rw [show S ps (cell x y true true) = w-i by omega,
      show S ps (cell x y true false) = i by omega,
      show S ps (cell x y false true) = i by omega,
      show S ps (cell x y false false) = n-w-i by omega]

/-- The constant coefficient is r. A neighbour at distance ten can
contribute at most fee. Every more distant word contributes at most zero. -/
theorem dual {w r fee diag : Int} (cs : Coeff) (t : T w (w-5) (n-w) 5 b)
    (cost : 0 ≤ fee) (nonneg : 0 ≤ m)
    (diagonal : r + poly cs n w 0 = diag)
    (off : ∀ i : Int, 5 ≤ i → i ≤ w → r + poly cs n w i ≤ fee * bit (i == 5))
    (rounding : ∀ z : Int, z*r ≤ diag + fee*b → z ≤ m) : Bound n w m := by
  intro β _ ps C lp h
  classical
  have row (x : W β) (hx : x ∈ C) :
      S C (fun y => score cs ps x y) ≤ diag + fee*b - C.length*r := by
    let f := fun y => r + score cs ps x y - fee * bit (near ps x y)
    have pair (y : W β) (hy : y ∈ C) (ne : x ≠ y) : f y ≤ 0 := by
      have dx := h.2.1 x hx
      have dy := h.2.1 y hy
      have sep := h.2.2 x hx y hy ne
      have g := parts ps x y
      let i := S ps (cell x y true false)
      have d : dist ps x y = 2*i := by unfold i; omega
      have l : 0 ≤ S ps (cell x y true true) := by
        apply posS
        intro p _
        unfold cell bit
        split <;> decide
      have hi := off i (by omega) (by unfold i; omega)
      have e : near ps x y = (i == 5) := by
        unfold near
        by_cases eq : i = 5
        · rw [eq] at d; rw [d,eq]; decide
        · rw [beq_eq_false_iff_ne.mpr eq, beq_eq_false_iff_ne.mpr (show dist ps x y ≠ 10 by omega)]
      unfold f
      rw [e, valueAt cs lp dx dy d]
      omega
    have u' := oneIndex h.1 hx f 0 pair
    have fx : f x = diag := by
      unfold f
      have dx := h.2.1 x hx
      rw [valueAt cs lp dx dx (i := 0) (self ps x), ← diagonal]
      simp [near,self,bit]
    rw [fx] at u'
    unfold f at u'
    rw [subS, addS, constS, mulS] at u'
    have a := Int.mul_le_mul_of_nonneg_left (neighbours lp h t x hx) cost
    change S C (score cs ps x) ≤ diag + fee*b - C.length*r
    omega
  have all := monoS row
  rw [constS] at all
  have pos := Int.le_trans (positive cs ps C) all
  by_cases empty : (C.length : Int) = 0
  · omega
  apply rounding
  by_cases le : C.length*r ≤ diag + fee*b
  · exact le
  have bad := Int.mul_pos (show (0:Int) < C.length by omega)
    (show 0 < C.length*r - (diag + fee*b) by omega)
  have E : (C.length : Int)*(C.length*r - (diag+fee*b)) =
      -((C.length : Int)*(diag+fee*b-C.length*r)) := by grind
  omega

#print axioms dual

theorem asT {w : Int} (h : Bound n w m) : T n w 0 0 m := by
  intro β inst ps qs C l r g
  have eq : qs = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst qs
  apply h ps _ l
  refine ⟨g.1, g.2.1, fun x hx y hy ne => ?_⟩
  have e := g.2.2.2 x hx y hy ne
  simpa [dist,wt] using e

theorem fromT {w : Int} (h : T n w 0 0 m) : Bound n w m := by
  intro β inst ps C l g
  apply h ps [] _ l rfl
  refine ⟨g.1, g.2.1, (by intros; rfl), fun x hx y hy ne => ?_⟩
  simpa [dist,wt] using g.2.2 x hx y hy ne

def Result (n : Nat) (w m : Int) : Prop :=
  ∀ C : List (W (Fin n)), Valid (List.finRange n) C w → (C.length : Int) ≤ m
-- Numerical certificates

theorem group0 : T 5 2 23 4 8 := by
  intro β inst ps qs C
  exact doubleCount (n := 5) (u := 2) (v := 23) (z := 4) (m := 8) 3 1 (by decide) (by decide) ps qs C

theorem group1 : T 6 2 23 4 12 := by
  intro β inst ps qs C
  exact sliceT (n := 6) (u := 2) (v := 23) (z := 4) (b := 8) (m := 12) false
    group0 (by change ∀ a : Int, a*4 ≤ 48 → a ≤ 12; omega) ps qs C

theorem group2 : T 7 2 23 4 16 := by
  intro β inst ps qs C
  exact sliceT (n := 7) (u := 2) (v := 23) (z := 4) (b := 12) (m := 16) false
    group1 (by change ∀ a : Int, a*5 ≤ 84 → a ≤ 16; omega) ps qs C

theorem group3 : T 23 4 7 2 16 := by
  intro β inst ps qs C
  exact reverse group2 ps qs C

theorem group4 : T 24 5 7 2 76 := by
  intro β inst ps qs C
  exact sliceT (n := 24) (u := 5) (v := 7) (z := 2) (b := 16) (m := 76) true
    group3 (by change ∀ a : Int, a*5 ≤ 384 → a ≤ 76; omega) ps qs C

theorem group5 : T 7 2 24 5 76 := by
  intro β inst ps qs C
  exact reverse group4 ps qs C

theorem group6 : T 6 1 24 3 1 := by
  intro β inst ps qs C
  exact enough 1 24 6 3 (by decide) ps qs C

theorem group7 : T 7 2 24 3 3 := by
  intro β inst ps qs C
  exact sliceT (n := 7) (u := 2) (v := 24) (z := 3) (b := 1) (m := 3) true
    group6 (by change ∀ a : Int, a*2 ≤ 7 → a ≤ 3; omega) ps qs C

theorem group8 : T 24 3 7 2 3 := by
  intro β inst ps qs C
  exact reverse group7 ps qs C

theorem group9 : T 25 4 7 2 18 := by
  intro β inst ps qs C
  exact sliceT (n := 25) (u := 4) (v := 7) (z := 2) (b := 3) (m := 18) true
    group8 (by change ∀ a : Int, a*4 ≤ 75 → a ≤ 18; omega) ps qs C

theorem group10 : T 26 5 7 2 93 := by
  intro β inst ps qs C
  exact sliceT (n := 26) (u := 5) (v := 7) (z := 2) (b := 18) (m := 93) true
    group9 (by change ∀ a : Int, a*5 ≤ 468 → a ≤ 93; omega) ps qs C

theorem group11 : T 7 2 26 5 93 := by
  intro β inst ps qs C
  exact reverse group10 ps qs C

theorem group12 : T 7 6 18 5 8 := by
  intro β inst ps qs C
  exact doubleCount (n := 7) (u := 6) (v := 18) (z := 5) (m := 8) 7 2 (by decide) (by decide) ps qs C

theorem group13 : T 8 6 18 5 32 := by
  intro β inst ps qs C
  exact sliceT (n := 8) (u := 6) (v := 18) (z := 5) (b := 8) (m := 32) false
    group12 (by change ∀ a : Int, a*2 ≤ 64 → a ≤ 32; omega) ps qs C

theorem group14 : T 9 6 18 5 96 := by
  intro β inst ps qs C
  exact sliceT (n := 9) (u := 6) (v := 18) (z := 5) (b := 32) (m := 96) false
    group13 (by change ∀ a : Int, a*3 ≤ 288 → a ≤ 96; omega) ps qs C

theorem group15 : T 10 6 18 5 240 := by
  intro β inst ps qs C
  exact sliceT (n := 10) (u := 6) (v := 18) (z := 5) (b := 96) (m := 240) false
    group14 (by change ∀ a : Int, a*4 ≤ 960 → a ≤ 240; omega) ps qs C

theorem group16 : T 11 6 18 5 528 := by
  intro β inst ps qs C
  exact sliceT (n := 11) (u := 6) (v := 18) (z := 5) (b := 240) (m := 528) false
    group15 (by change ∀ a : Int, a*5 ≤ 2640 → a ≤ 528; omega) ps qs C

theorem group17 : T 7 6 19 5 9 := by
  intro β inst ps qs C
  exact doubleCount (n := 7) (u := 6) (v := 19) (z := 5) (m := 9) 8 2 (by decide) (by decide) ps qs C

theorem group18 : T 8 6 19 5 36 := by
  intro β inst ps qs C
  exact sliceT (n := 8) (u := 6) (v := 19) (z := 5) (b := 9) (m := 36) false
    group17 (by change ∀ a : Int, a*2 ≤ 72 → a ≤ 36; omega) ps qs C

theorem group19 : T 9 6 19 5 108 := by
  intro β inst ps qs C
  exact sliceT (n := 9) (u := 6) (v := 19) (z := 5) (b := 36) (m := 108) false
    group18 (by change ∀ a : Int, a*3 ≤ 324 → a ≤ 108; omega) ps qs C

theorem group20 : T 10 6 19 5 270 := by
  intro β inst ps qs C
  exact sliceT (n := 10) (u := 6) (v := 19) (z := 5) (b := 108) (m := 270) false
    group19 (by change ∀ a : Int, a*4 ≤ 1080 → a ≤ 270; omega) ps qs C

theorem group21 : T 11 6 19 5 594 := by
  intro β inst ps qs C
  exact sliceT (n := 11) (u := 6) (v := 19) (z := 5) (b := 270) (m := 594) false
    group20 (by change ∀ a : Int, a*5 ≤ 2970 → a ≤ 594; omega) ps qs C

theorem group22 : T 8 7 18 5 8 := by
  intro β inst ps qs C
  exact doubleCount (n := 8) (u := 7) (v := 18) (z := 5) (m := 8) 7 2 (by decide) (by decide) ps qs C

theorem group23 : T 9 7 18 5 36 := by
  intro β inst ps qs C
  exact sliceT (n := 9) (u := 7) (v := 18) (z := 5) (b := 8) (m := 36) false
    group22 (by change ∀ a : Int, a*2 ≤ 72 → a ≤ 36; omega) ps qs C

theorem group24 : T 10 7 18 5 120 := by
  intro β inst ps qs C
  exact sliceT (n := 10) (u := 7) (v := 18) (z := 5) (b := 36) (m := 120) false
    group23 (by change ∀ a : Int, a*3 ≤ 360 → a ≤ 120; omega) ps qs C

theorem group25 : T 11 7 18 5 330 := by
  intro β inst ps qs C
  exact sliceT (n := 11) (u := 7) (v := 18) (z := 5) (b := 120) (m := 330) false
    group24 (by change ∀ a : Int, a*4 ≤ 1320 → a ≤ 330; omega) ps qs C

theorem group26 : T 12 7 18 5 792 := by
  intro β inst ps qs C
  exact sliceT (n := 12) (u := 7) (v := 18) (z := 5) (b := 330) (m := 792) false
    group25 (by change ∀ a : Int, a*5 ≤ 3960 → a ≤ 792; omega) ps qs C

theorem group27 : T 8 7 19 5 10 := by
  intro β inst ps qs C
  exact doubleCount (n := 8) (u := 7) (v := 19) (z := 5) (m := 10) 9 2 (by decide) (by decide) ps qs C

theorem group28 : T 9 7 19 5 45 := by
  intro β inst ps qs C
  exact sliceT (n := 9) (u := 7) (v := 19) (z := 5) (b := 10) (m := 45) false
    group27 (by change ∀ a : Int, a*2 ≤ 90 → a ≤ 45; omega) ps qs C

theorem group29 : T 10 7 19 5 150 := by
  intro β inst ps qs C
  exact sliceT (n := 10) (u := 7) (v := 19) (z := 5) (b := 45) (m := 150) false
    group28 (by change ∀ a : Int, a*3 ≤ 450 → a ≤ 150; omega) ps qs C

theorem group30 : T 11 7 19 5 412 := by
  intro β inst ps qs C
  exact sliceT (n := 11) (u := 7) (v := 19) (z := 5) (b := 150) (m := 412) false
    group29 (by change ∀ a : Int, a*4 ≤ 1650 → a ≤ 412; omega) ps qs C

theorem group31 : T 12 7 19 5 988 := by
  intro β inst ps qs C
  exact sliceT (n := 12) (u := 7) (v := 19) (z := 5) (b := 412) (m := 988) false
    group30 (by change ∀ a : Int, a*5 ≤ 4944 → a ≤ 988; omega) ps qs C

theorem group32 : T 8 7 20 5 12 := by
  intro β inst ps qs C
  exact doubleCount (n := 8) (u := 7) (v := 20) (z := 5) (m := 12) 11 3 (by decide) (by decide) ps qs C

theorem group33 : T 9 7 20 5 54 := by
  intro β inst ps qs C
  exact sliceT (n := 9) (u := 7) (v := 20) (z := 5) (b := 12) (m := 54) false
    group32 (by change ∀ a : Int, a*2 ≤ 108 → a ≤ 54; omega) ps qs C

theorem group34 : T 10 7 20 5 180 := by
  intro β inst ps qs C
  exact sliceT (n := 10) (u := 7) (v := 20) (z := 5) (b := 54) (m := 180) false
    group33 (by change ∀ a : Int, a*3 ≤ 540 → a ≤ 180; omega) ps qs C

theorem group35 : T 11 7 20 5 495 := by
  intro β inst ps qs C
  exact sliceT (n := 11) (u := 7) (v := 20) (z := 5) (b := 180) (m := 495) false
    group34 (by change ∀ a : Int, a*4 ≤ 1980 → a ≤ 495; omega) ps qs C

theorem group36 : T 12 7 20 5 1188 := by
  intro β inst ps qs C
  exact sliceT (n := 12) (u := 7) (v := 20) (z := 5) (b := 495) (m := 1188) false
    group35 (by change ∀ a : Int, a*5 ≤ 5940 → a ≤ 1188; omega) ps qs C

theorem bound31_7 : Bound 31 7 102 := by
  intro β inst ps C
  apply dual (n := 31) (w := 7) (r := 51156) (fee := 53940)
    (diag := 1132740) (b := 76) (m := 102)
    [(1, 2160), (2, 31)]
    group5 (by decide) (by decide) (by decide +kernel) _ _ ps C
  · intro i lo hi
    have cases' : i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases cases' with rfl | rfl | rfl <;> decide +kernel
  · intro z; omega

theorem A31_10_7 : Result 31 7 102 :=
  fun C => bound31_7 (List.finRange 31) C rfl

#print axioms A31_10_7

theorem bound33_7 : Bound 33 7 136 := by
  intro β inst ps C
  apply dual (n := 33) (w := 7) (r := 18228) (fee := 21824)
    (diag := 458304) (b := 93) (m := 136)
    [(1, 768), (2, 11)]
    group11 (by decide) (by decide) (by decide +kernel) _ _ ps C
  · intro i lo hi
    have cases' : i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases cases' with rfl | rfl | rfl <;> decide +kernel
  · intro z; omega

theorem A33_10_7 : Result 33 7 136 :=
  fun C => bound33_7 (List.finRange 33) C rfl

#print axioms A33_10_7

theorem bound29_11 : Bound 29 11 2027 := by
  intro β inst ps C
  apply dual (n := 29) (w := 11) (r := 110957299200) (fee := 288432144000)
    (diag := 72684900288000) (b := 528) (m := 2027)
    [(1, 6517280000), (2, 188439680), (3, 3605280), (4, 44660), (5, 377)]
    group16 (by decide) (by decide) (by decide +kernel) _ _ ps C
  · intro i lo hi
    have cases' : i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
    rcases cases' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · intro z; omega

theorem A29_10_11 : Result 29 11 2027 :=
  fun C => bound29_11 (List.finRange 29) C rfl

#print axioms A29_10_11

theorem bound30_11 : Bound 30 11 2737 := by
  intro β inst ps C
  apply dual (n := 30) (w := 11) (r := 59424235200) (fee := 192288096000)
    (diag := 48456600192000) (b := 594) (m := 2737)
    [(1, 3486542400), (2, 99641520), (3, 1914000), (4, 23345), (5, 203)]
    group21 (by decide) (by decide) (by decide +kernel) _ _ ps C
  · intro i lo hi
    have cases' : i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
    rcases cases' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · intro z; omega

theorem A30_10_11 : Result 30 11 2737 :=
  fun C => bound30_11 (List.finRange 30) C rfl

#print axioms A30_10_11

theorem bound30_12 : Bound 30 12 4573 := by
  intro β inst ps C
  apply dual (n := 30) (w := 12) (r := 1185118387200) (fee := 5191778592000)
    (diag := 1308328205184000) (b := 792) (m := 4573)
    [(1, 72689126400), (2, 1967328000), (3, 41629500), (4, 466900), (5, 5481)]
    group26 (by decide) (by decide) (by decide +kernel) _ _ ps C
  · intro i lo hi
    have cases' : i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by omega
    rcases cases' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · intro z; omega

theorem A30_10_12 : Result 30 12 4573 :=
  fun C => bound30_12 (List.finRange 30) C rfl

#print axioms A30_10_12

theorem bound31_12 : Bound 31 12 6924 := by
  intro β inst ps C
  apply dual (n := 31) (w := 12) (r := 25671269606400) (fee := 125179550496000)
    (diag := 54077565814272000) (b := 988) (m := 6924)
    [(1, 1531171382400), (2, 45501948800), (3, 919936160), (4, 13161360), (5, 138446), (6, 899)]
    group31 (by decide) (by decide) (by decide +kernel) _ _ ps C
  · intro i lo hi
    have cases' : i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by omega
    rcases cases' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · intro z; omega

theorem A31_10_12 : Result 31 12 6924 :=
  fun C => bound31_12 (List.finRange 31) C rfl

#print axioms A31_10_12

theorem bound32_12 : Bound 32 12 10088 := by
  intro β inst ps C
  apply dual (n := 32) (w := 12) (r := 180919417536000) (fee := 1126615954464000)
    (diag := 486698092328448000) (b := 1188) (m := 10088)
    [(1, 10790154698400), (2, 316641441600), (3, 6393488112), (4, 90706000), (5, 951142), (6, 6293)]
    group36 (by decide) (by decide) (by decide +kernel) _ _ ps C
  · intro i lo hi
    have cases' : i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by omega
    rcases cases' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · intro z; omega

theorem A32_10_12 : Result 32 12 10088 :=
  fun C => bound32_12 (List.finRange 32) C rfl

#print axioms A32_10_12

theorem A34_10_8 : Result 34 8 578 := by
  intro C
  apply fromT (n := 34) (w := 8) (m := 578) _ (List.finRange 34) C rfl
  intro β inst ps qs X
  exact sliceT (n := 34) (u := 8) (v := 0) (z := 0) (b := 136) (m := 578) true
    (asT bound33_7) (by change ∀ a : Int, a*8 ≤ 4624 → a ≤ 578; omega) ps qs X

#print axioms A34_10_8
end Spectral
