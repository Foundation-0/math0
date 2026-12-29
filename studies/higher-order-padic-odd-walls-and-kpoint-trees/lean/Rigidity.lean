import Init

/-!
Arbitrary order divided differences of polynomial displacement trees.
The Horner operations and their elementary evaluation lemmas are adapted
from Mod2TreeClassificationAndStep2Law in Foundation-0/math0, #246.
-/

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
namespace Rigidity

abbrev Poly := List Int

def eval : Poly → Int → Int
  | [], _ => 0
  | a :: r, x => a + x * eval r x

def pAdd : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a :: r, b :: s => (a + b) :: pAdd r s

def pScale (c : Int) : Poly → Poly
  | [] => []
  | a :: r => (c * a) :: pScale c r

def pSub (p q : Poly) : Poly := pAdd p (pScale (-1) q)

def pMul : Poly → Poly → Poly
  | [], _ => []
  | a :: r, q => pAdd (pScale a q) (0 :: pMul r q)

def pComp : Poly → Poly → Poly
  | [], _ => []
  | a :: r, q => pAdd [a] (pMul q (pComp r q))

def pDeriv : Poly → Poly
  | [] => []
  | _ :: r => pAdd r (0 :: pDeriv r)

def pDiv1 (a : Int) : Poly → Poly
  | [] => []
  | _ :: r => pAdd r (pScale a (pDiv1 a r))

def pTaylor2 (d : Poly) : Poly → Poly
  | [] => []
  | _ :: r => pAdd (pDeriv r) (pMul (pAdd [0, 1] d) (pTaylor2 d r))

def dd2 (p : Poly) (a b c : Int) : Int :=
  eval (pDiv1 b (pDiv1 a p)) c

@[simp] theorem eval_nil (x : Int) : eval [] x = 0 := rfl
@[simp] theorem eval_cons (a : Int) (r : Poly) (x : Int) :
    eval (a :: r) x = a + x * eval r x := rfl

@[simp] theorem eval_pAdd (p q : Poly) (x : Int) :
    eval (pAdd p q) x = eval p x + eval q x := by
  induction p generalizing q with
  | nil => simp [pAdd]
  | cons a r ih =>
    cases q with
    | nil => simp [pAdd]
    | cons b s => simp only [pAdd, eval_cons, ih]; grind only

@[simp] theorem eval_pScale (c : Int) (p : Poly) (x : Int) :
    eval (pScale c p) x = c * eval p x := by
  induction p with
  | nil => simp [pScale]
  | cons a r ih => simp only [pScale, eval_cons, ih]; grind only

@[simp] theorem eval_pSub (p q : Poly) (x : Int) :
    eval (pSub p q) x = eval p x - eval q x := by
  simp only [pSub, eval_pAdd, eval_pScale]; grind only

@[simp] theorem eval_pMul (p q : Poly) (x : Int) :
    eval (pMul p q) x = eval p x * eval q x := by
  induction p with
  | nil => simp [pMul]
  | cons a r ih => simp only [pMul, eval_pAdd, eval_pScale, eval_cons, ih]; grind only

@[simp] theorem eval_pComp (p q : Poly) (x : Int) :
    eval (pComp p q) x = eval p (eval q x) := by
  induction p with
  | nil => simp [pComp]
  | cons a r ih => simp only [pComp, eval_pAdd, eval_pMul, eval_cons, eval_nil, ih]; grind only

theorem eval_pDiv1 (a : Int) (p : Poly) (x : Int) :
    eval p x - eval p a = (x - a) * eval (pDiv1 a p) x := by
  induction p with
  | nil => simp [pDiv1]
  | cons c r ih =>
    simp only [pDiv1, eval_cons, eval_pAdd, eval_pScale]
    grind only

theorem eval_pDiv1_self (a : Int) (p : Poly) :
    eval (pDiv1 a p) a = eval (pDeriv p) a := by
  induction p with
  | nil => simp [pDiv1, pDeriv]
  | cons c r ih =>
    simp only [pDiv1, pDeriv, eval_pAdd, eval_pScale, eval_cons, ih]
    grind only

theorem eval_pTaylor2 (d p : Poly) (x : Int) :
    eval p (x + eval d x) =
      eval p x + eval d x * eval (pDeriv p) x + (eval d x) ^ 2 * eval (pTaylor2 d p) x := by
  induction p with
  | nil => simp [pDeriv, pTaylor2]
  | cons c r ih =>
    simp only [pDeriv, pTaylor2, eval_cons, eval_pAdd, eval_pMul, eval_nil]
    rw [ih]
    grind only

def PolyEq (p q : Poly) : Prop := ∀ x : Int, eval p x = eval q x

theorem eval_zero_at_point (h : Poly) (a : Int) (hz : ∀ x : Int, x ≠ a → eval h x = 0) :
    eval h a = 0 := by
  let M : Int := ((eval h a).natAbs : Int) + 1
  have hne : a + M ≠ a := by omega
  have h0 : eval h (a + M) = 0 := hz (a + M) hne
  have hd := eval_pDiv1 a h (a + M)
  rw [h0] at hd
  have heq : eval h a = M * (-eval (pDiv1 a h) (a + M)) := by grind only
  have hnat : (eval h a).natAbs = M.natAbs * (-eval (pDiv1 a h) (a + M)).natAbs := by
    have := congrArg Int.natAbs heq
    simpa [Int.natAbs_mul] using this
  cases hk : (-eval (pDiv1 a h) (a + M)).natAbs with
  | zero =>
    rw [hk, Nat.mul_zero] at hnat
    omega
  | succ k =>
    have hle : M.natAbs ≤ M.natAbs * (k + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    rw [hk] at hnat
    have hMn : M.natAbs = (eval h a).natAbs + 1 := by omega
    omega

theorem polyEq_div1 {p q : Poly} (h : PolyEq p q) (a : Int) :
    PolyEq (pDiv1 a p) (pDiv1 a q) := by
  intro x
  by_cases hxa : x = a
  · subst hxa
    have hz : ∀ y : Int, y ≠ x → eval (pSub (pDiv1 x p) (pDiv1 x q)) y = 0 := by
      intro y hy
      rw [eval_pSub]
      have h1 := eval_pDiv1 x p y
      have h2 := eval_pDiv1 x q y
      have hp := h y
      have hpa := h x
      have hmul : (y - x) * (eval (pDiv1 x p) y - eval (pDiv1 x q) y) = 0 := by grind only
      exact (Int.mul_eq_zero.mp hmul).resolve_left (by omega)
    have h0 := eval_zero_at_point (pSub (pDiv1 x p) (pDiv1 x q)) x hz
    rw [eval_pSub] at h0
    omega
  · have h1 := eval_pDiv1 a p x
    have h2 := eval_pDiv1 a q x
    have hp := h x
    have hpa := h a
    have hmul : (x - a) * (eval (pDiv1 a p) x - eval (pDiv1 a q) x) = 0 := by grind only
    exact Int.eq_of_sub_eq_zero ((Int.mul_eq_zero.mp hmul).resolve_left (by omega))

theorem polyEq_deriv {p q : Poly} (h : PolyEq p q) :
    PolyEq (pDeriv p) (pDeriv q) := by
  intro a
  rw [← eval_pDiv1_self, ← eval_pDiv1_self]
  exact polyEq_div1 h a a

theorem eval_pDeriv_pAdd (p q : Poly) (x : Int) :
    eval (pDeriv (pAdd p q)) x = eval (pDeriv p) x + eval (pDeriv q) x := by
  induction p generalizing q with
  | nil => simp [pAdd, pDeriv]
  | cons a r ih =>
    cases q with
    | nil => simp [pAdd, pDeriv]
    | cons b s =>
      simp only [pAdd, pDeriv, eval_pAdd, eval_cons, ih]
      grind only

theorem eval_pDeriv_pScale (c : Int) (p : Poly) (x : Int) :
    eval (pDeriv (pScale c p)) x = c * eval (pDeriv p) x := by
  induction p with
  | nil => simp [pScale, pDeriv]
  | cons a r ih =>
    simp only [pScale, pDeriv, eval_pAdd, eval_pScale, eval_cons, ih]
    grind only

theorem eval_pDeriv_pMul (p q : Poly) (x : Int) :
    eval (pDeriv (pMul p q)) x =
      eval (pDeriv p) x * eval q x + eval p x * eval (pDeriv q) x := by
  induction p with
  | nil => simp [pMul, pDeriv]
  | cons a r ih =>
    have h0 : eval (pDeriv (0 :: pMul r q)) x =
        eval (pMul r q) x + x * eval (pDeriv (pMul r q)) x := by
      simp [pDeriv]
    rw [show pMul (a :: r) q = pAdd (pScale a q) (0 :: pMul r q) from rfl,
        eval_pDeriv_pAdd, eval_pDeriv_pScale, h0, ih]
    simp only [pDeriv, eval_pAdd, eval_pMul, eval_cons]
    grind only

theorem pDiv1_pAdd (a : Int) (p q : Poly) :
    PolyEq (pDiv1 a (pAdd p q)) (pAdd (pDiv1 a p) (pDiv1 a q)) := by
  intro x
  by_cases hxa : x = a
  · subst hxa
    rw [eval_pAdd, eval_pDiv1_self, eval_pDiv1_self, eval_pDiv1_self, eval_pDeriv_pAdd]
  · rw [eval_pAdd]
    have ha := eval_pDiv1 a (pAdd p q) x
    have hb := eval_pDiv1 a p x
    have hc := eval_pDiv1 a q x
    simp only [eval_pAdd] at ha
    have hm : (x - a) * (eval (pDiv1 a (pAdd p q)) x -
        (eval (pDiv1 a p) x + eval (pDiv1 a q) x)) = 0 := by grind only
    exact Int.eq_of_sub_eq_zero ((Int.mul_eq_zero.mp hm).resolve_left (by omega))

theorem pDiv1_pScale (a k : Int) (p : Poly) :
    PolyEq (pDiv1 a (pScale k p)) (pScale k (pDiv1 a p)) := by
  intro x
  by_cases hxa : x = a
  · subst hxa
    rw [eval_pScale, eval_pDiv1_self, eval_pDiv1_self, eval_pDeriv_pScale]
  · rw [eval_pScale]
    have ha := eval_pDiv1 a (pScale k p) x
    have hb := eval_pDiv1 a p x
    simp only [eval_pScale] at ha
    have hm : (x - a) * (eval (pDiv1 a (pScale k p)) x - k * eval (pDiv1 a p) x) = 0 := by
      grind only
    exact Int.eq_of_sub_eq_zero ((Int.mul_eq_zero.mp hm).resolve_left (by omega))

theorem eval_pDiv1_pMul (a : Int) (p q : Poly) (x : Int) :
    eval (pDiv1 a (pMul p q)) x =
      eval p a * eval (pDiv1 a q) x + eval (pDiv1 a p) x * eval q x := by
  by_cases hxa : x = a
  · subst hxa
    rw [eval_pDiv1_self, eval_pDiv1_self, eval_pDiv1_self, eval_pDeriv_pMul]
    grind only
  · have h1 := eval_pDiv1 a (pMul p q) x
    have h2 := eval_pDiv1 a p x
    have h3 := eval_pDiv1 a q x
    simp only [eval_pMul] at h1
    have hm : (x - a) * (eval (pDiv1 a (pMul p q)) x -
        (eval p a * eval (pDiv1 a q) x + eval (pDiv1 a p) x * eval q x)) = 0 := by grind only
    exact Int.eq_of_sub_eq_zero ((Int.mul_eq_zero.mp hm).resolve_left (by omega))

theorem eval_mod_eq (m : Int) (p : Poly) {x y : Int} (h : x % m = y % m) :
    eval p x % m = eval p y % m := by
  induction p with
  | nil => simp
  | cons a r ih =>
    simp only [eval_cons]
    rw [Int.add_emod, Int.add_emod a (y * _), Int.mul_emod, Int.mul_emod y, h, ih]

def iterPoly (f : Poly) : Nat → Poly
  | 0 => [0, 1]
  | n + 1 => pComp f (iterPoly f n)

theorem eval_iterPoly_add (f : Poly) (n m : Nat) (x : Int) :
    eval (iterPoly f (n + m)) x = eval (iterPoly f m) (eval (iterPoly f n) x) := by
  induction m with
  | zero => simp [iterPoly]
  | succ m ih =>
    rw [Nat.add_succ, iterPoly, iterPoly, eval_pComp, eval_pComp, ih]

def Fstep (s : Int) (p : Poly) : Poly := pAdd [0, 1] (pScale s p)

inductive Tree where
  | leaf (p : Poly) (k e : Nat)
  | fork (l r : Tree)

def leafLen (p : Int) (k e : Nat) : Nat := k * p.toNat ^ e

def Dstep (p s : Int) : Tree → Poly
  | .leaf f k e => pSub (iterPoly (Fstep s f) (leafLen p k e)) [0, 1]
  | .fork l r => pSub (pComp (Dstep p s l) (pAdd [0, 1] (Dstep p s r))) (Dstep p s l)

def LeavesIn (S : Poly → Prop) : Tree → Prop
  | .leaf p _ _ => S p
  | .fork l r => LeavesIn S l ∧ LeavesIn S r

def IsPrimeInt (p : Int) : Prop :=
  2 ≤ p ∧ ∀ x y : Int, p ∣ x * y → p ∣ x ∨ p ∣ y

/-- Any injective endomap of `Fin n` is surjective (Pure-`Init` pigeonhole via `List`). -/
theorem list_nodup_len_le {α : Type} [DecidableEq α] :
    ∀ (l m : List α), l.Nodup → (∀ x ∈ l, x ∈ m) → l.length ≤ m.length := by
  intro l
  induction l with
  | nil => intro _ _ _; simp
  | cons a r ih =>
    intro m hnd hsub
    have ha : a ∈ m := hsub a (by simp)
    have hnd_r : r.Nodup := (List.nodup_cons.mp hnd).2
    have hna : a ∉ r := (List.nodup_cons.mp hnd).1
    have hsub' : ∀ x ∈ r, x ∈ m.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hna (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (by simp [hx]))
    have hle := ih (m.erase a) hnd_r hsub'
    have hlen : (m.erase a).length + 1 = m.length := by
      have := List.length_erase_of_mem ha
      have hpos : 0 < m.length := List.length_pos_of_mem ha
      omega
    simp only [List.length_cons]
    omega

theorem nodup_map {α β : Type} (f : α → β) (hinj : ∀ a b, f a = f b → a = b) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: r, hnd => by
    obtain ⟨hna, hr⟩ := List.nodup_cons.mp hnd
    apply List.nodup_cons.mpr
    refine ⟨?_, nodup_map f hinj hr⟩
    intro hmem
    obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hmem
    exact hna (hinj b a hfb ▸ hb)

theorem fin_inj_surj {n : Nat} (f : Fin n → Fin n)
    (hinj : ∀ a b : Fin n, f a = f b → a = b) (y : Fin n) :
    ∃ x : Fin n, f x = y := by
  let L := (List.finRange n).map f
  have hnd : L.Nodup := nodup_map f hinj (List.nodup_finRange n)
  apply Classical.byContradiction
  intro hno
  have hnotmem : y ∉ L := by
    intro hmem
    obtain ⟨x, _, hx⟩ := List.mem_map.mp hmem
    exact hno ⟨x, hx⟩
  have hsub : ∀ z ∈ y :: L, z ∈ List.finRange n := by
    intro z _; exact List.mem_finRange z
  have hnd2 : (y :: L).Nodup := List.nodup_cons.mpr ⟨hnotmem, hnd⟩
  have hle := list_nodup_len_le (y :: L) (List.finRange n) hnd2 hsub
  simp [L] at hle
  omega

theorem not_dvd_fin_diff {p : Int} (hp : 2 ≤ p) {u v : Fin p.toNat} (huv : u ≠ v) :
    ¬ p ∣ ((u.val : Int) - (v.val : Int)) := by
  intro ⟨m, hm⟩
  have hu' : (u.val : Int) < p := by have := u.isLt; omega
  have hv' : (v.val : Int) < p := by have := v.isLt; omega
  have hm0 : m = 0 := by
    by_cases hmp : 0 < m
    · have hle : p * 1 ≤ p * m := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      have hle' : p ≤ (u.val : Int) - (v.val : Int) := by
        rw [hm]; rw [Int.mul_one] at hle; exact hle
      omega
    · by_cases hmn : m < 0
      · have hle : p * m ≤ p * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        have hle' : (u.val : Int) - (v.val : Int) ≤ -p := by
          rw [hm]; rw [Int.mul_neg_one] at hle; exact hle
        omega
      · omega
  rw [hm0, Int.mul_zero] at hm
  exact huv (Fin.ext (by omega))


variable {p a b c u v : Int} {f g : Poly} {d m n : Nat}

/- Congruence and repeated synthetic division. Good p d asks for a unit on every tuple, including repeated points. -/
def C (p x y : Int) := p ∣ x - y

theorem C.mod : C p a b ↔ a % p = b % p :=
  Int.dvd_iff_emod_eq_zero.trans Int.emod_eq_emod_iff_emod_sub_eq_zero.symm

@[refl] theorem C.rfl : C p a a := C.mod.mpr (Eq.refl _)

theorem C.symm (h : C p a b) : C p b a := C.mod.mpr (C.mod.mp h).symm
theorem C.trans (h : C p a b) (k : C p b c) : C p a c :=
  C.mod.mpr ((C.mod.mp h).trans (C.mod.mp k))
theorem C.eq (h : a = b) : C p a b := h ▸ C.rfl
theorem C.add (h : C p a b) (k : C p u v) : C p (a+u) (b+v) := by
  apply C.mod.mpr
  rw [Int.add_emod, C.mod.mp h, C.mod.mp k, ← Int.add_emod]
theorem C.sub (h : C p a b) (k : C p u v) : C p (a-u) (b-v) := by
  apply C.mod.mpr
  rw [Int.sub_emod, C.mod.mp h, C.mod.mp k, ← Int.sub_emod]
theorem C.mul (h : C p a b) (k : C p u v) : C p (a*u) (b*v) := by
  apply C.mod.mpr
  rw [Int.mul_emod, C.mod.mp h, C.mod.mp k, ← Int.mul_emod]
theorem C.zero : C p a 0 ↔ p ∣ a := by simp [C]
theorem C.nz (h : C p a b) (k : ¬ p ∣ b) : ¬ p ∣ a :=
  fun z => k (C.zero.mp (h.symm.trans (C.zero.mpr z)))
theorem C.cancel (hp : IsPrimeInt p) (ha : ¬p ∣ a) (h : C p (a*b) (a*c)) : C p b c := by
  unfold C at *
  rw [← Int.mul_sub] at h
  exact (hp.2 _ _ h).resolve_left ha

theorem unitMul (hp : IsPrimeInt p) (ha : ¬p ∣ a) (hb : ¬p ∣ b) : ¬p ∣ a*b :=
  fun h => hb ((hp.2 _ _ h).resolve_left ha)

theorem smallUnit (_hp : IsPrimeInt p) (h : 0 < a) (k : a < p) : ¬p ∣ a := by
  intro z
  have := Int.le_of_dvd h z
  omega

theorem oneUnit (hp : IsPrimeInt p) : ¬p ∣ 1 := smallUnit hp (by decide) hp.1

def Good (p : Int) : Nat → Poly → Prop
  | 0, f => ∀ a, ¬p ∣ eval f a
  | d+1, f => ∀ a, Good p d (pDiv1 a f)

theorem slope_sym (f : Poly) (a b : Int) : eval (pDiv1 a f) b = eval (pDiv1 b f) a := by
  by_cases h : a = b
  · rw [h]
  have H := eval_pDiv1 a f b
  have K := eval_pDiv1 b f a
  apply Int.eq_of_sub_eq_zero
  exact (Int.mul_eq_zero.mp (show (a-b)*(eval (pDiv1 a f) b - eval (pDiv1 b f) a) = 0 by
    grind only)).resolve_left (by omega)

theorem recDiv (h : ∀ x, eval f x = c + (x-a) * eval g x) :
    PolyEq (pDiv1 a f) g := by
  have hx : ∀ x, x ≠ a → eval (pSub (pDiv1 a f) g) x = 0 := by
    intro x hne
    rw [eval_pSub]
    have H := eval_pDiv1 a f x
    rw [h x, h a] at H
    exact (Int.mul_eq_zero.mp (show (x-a)*(eval (pDiv1 a f) x - eval g x) = 0 by
      grind only)).resolve_left (by omega)
  intro x
  have hz := if h' : x = a then h' ▸ eval_zero_at_point _ a hx else hx x h'
  rwa [eval_pSub, Int.sub_eq_zero] at hz

theorem commute (f : Poly) (a b : Int) :
    PolyEq (pDiv1 b (pDiv1 a f)) (pDiv1 a (pDiv1 b f)) := by
  have h : PolyEq (pDiv1 b f)
      (pAdd [eval (pDiv1 a f) b] (pMul [-a,1] (pDiv1 b (pDiv1 a f)))) := by
    apply recDiv (c := eval f b)
    intro x
    have := eval_pDiv1 a f x
    have := eval_pDiv1 a f b
    have := eval_pDiv1 b (pDiv1 a f) x
    simp only [eval_pAdd, eval_pMul, eval_cons, eval_nil]
    grind only
  have k : PolyEq (pDiv1 a (pDiv1 b f)) (pDiv1 b (pDiv1 a f)) := by
    apply recDiv (c := eval (pDiv1 a f) b)
    intro x
    rw [h x]
    simp only [eval_pAdd, eval_pMul, eval_cons, eval_nil]
    grind only
  exact fun x => (k x).symm

theorem productPerm {α : Type} (w : α → Int) {s t : List α} (h : s.Perm t) :
    (s.map w).prod = (t.map w).prod := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.map_cons, List.prod_cons]; grind only
  | trans _ _ h k => exact h.trans k

theorem productC {α : Type} (s : List α) (w z : α → Int)
    (h : ∀ i, C p (w i) (z i)) : C p (s.map w).prod (s.map z).prod := by
  induction s with
  | nil => exact C.rfl
  | cons a s ih => exact (h a).mul ih

theorem productMul {α : Type} (s : List α) (w z : α → Int) :
    (s.map (fun x => w x * z x)).prod = (s.map w).prod * (s.map z).prod := by
  induction s with
  | nil => simp
  | cons a s ih => simp only [List.map_cons, List.prod_cons, ih]; grind only

theorem unitProduct {α : Type} (hp : IsPrimeInt p) (s : List α) (w : α → Int)
    (h : ∀ i, ¬p ∣ w i) : ¬p ∣ (s.map w).prod := by
  induction s with
  | nil => exact oneUnit hp
  | cons a s ih => exact unitMul hp (h a) ih

def rep (hp : IsPrimeInt p) (x : Int) : Fin p.toNat :=
  ⟨(x % p).toNat, by
    have := hp.1
    have := Int.emod_lt_of_pos x (by omega : 0 < p)
    omega⟩

theorem repC (hp : IsPrimeInt p) (x : Int) : C p ((rep hp x).val : Int) x := by
  apply C.mod.mpr
  have := hp.1
  simp [rep, Int.toNat_of_nonneg (Int.emod_nonneg x (by omega : p ≠ 0))]

theorem bijProduct {n : Nat} (φ : Fin n → Fin n) (h : ∀ i j, φ i = φ j → i = j)
    (w : Fin n → Int) :
    ((List.finRange n).map (fun i => w (φ i))).prod = ((List.finRange n).map w).prod := by
  have k : ((List.finRange n).map φ).Perm (List.finRange n) := by
    apply (List.perm_ext_iff_of_nodup (nodup_map φ h (List.nodup_finRange n))
      (List.nodup_finRange n)).mpr
    intro i
    obtain ⟨j,hj⟩ := fin_inj_surj φ h i
    exact ⟨fun _ => List.mem_finRange _, fun _ => List.mem_map.mpr ⟨j,List.mem_finRange _,hj⟩⟩
  simpa [List.map_map, Function.comp_def] using productPerm w k

/-- The product of all secants of a residue permutation,
with the diagonal factor retained, equals its derivative there. -/
theorem productSlope (hp : IsPrimeInt p) (h : Good p 1 f) (a : Int) :
    C p ((List.finRange p.toNat).map
      (fun i => eval (pDiv1 a f) (i.val : Int))).prod (eval (pDiv1 a f) a) := by
  let φ (i : Fin p.toNat) := rep hp (eval f i.val - eval f a + a)
  have hc (i : Fin p.toNat) : C p ((φ i).val : Int) (eval f i.val - eval f a + a) :=
    repC hp _
  have hinj (i j) (e : φ i = φ j) : i = j := by
    have k := hc i
    rw [e] at k
    have l := k.symm.trans (hc j)
    unfold C at l
    rw [show eval f i.val - eval f a + a - (eval f j.val - eval f a + a) =
      eval f i.val - eval f j.val by grind only, eval_pDiv1] at l
    exact Classical.byContradiction fun ne => unitMul hp (not_dvd_fin_diff hp.1 ne)
      (h j.val i.val) l
  let s := List.finRange p.toNat
  let z := rep hp a
  let w (i : Fin p.toNat) : Int := if i = z then 1 else (i.val : Int) - a
  let q (i : Fin p.toNat) := eval (pDiv1 a f) i.val
  have hz : C p (z.val : Int) a := repC hp a
  have fix : φ z = z := by
    have k := hc z
    have r := C.mod.mpr (eval_mod_eq p f (C.mod.mp hz))
    have e := k.trans (((r.sub C.rfl).add C.rfl).trans
      (C.eq (show eval f a - eval f a + a = a by grind only)))
    exact Classical.byContradiction fun ne => not_dvd_fin_diff hp.1 ne (e.trans hz.symm)
  have hw (i) : ¬p ∣ w i := by
    unfold w
    split
    · exact oneUnit hp
    · rename_i ne
      exact fun v => not_dvd_fin_diff hp.1 ne (C.trans v hz.symm)
  let r (i : Fin p.toNat) := if i = z then q z else (1 : Int)
  have hr (t : List (Fin p.toNat)) (ht : t.Nodup) :
      (t.map r).prod = if z ∈ t then q z else 1 := by
    induction t with
    | nil => simp
    | cons i t ih =>
      obtain ⟨ni,nt⟩ := List.nodup_cons.mp ht
      rw [List.map_cons, List.prod_cons, ih nt]
      by_cases e : i = z
      · subst i; simp [r, ni]
      · simp [r,e,Ne.symm e]
  have hk (i) : C p (w i * q i) (w (φ i) * r i) := by
    by_cases e : i = z
    · subst i; rw [fix]; simp [r]; exact C.rfl
    have ne : φ i ≠ z := fun y => e (hinj _ _ (y.trans fix.symm))
    simp only [w, q, r, e, ne, ite_false, Int.mul_one, ← eval_pDiv1]
    exact (C.eq (show eval f i.val - eval f a = eval f i.val - eval f a + a - a by omega)).trans
      (((hc i).sub C.rfl).symm)
  have H := productC s (fun i => w i * q i) (fun i => w (φ i) * r i) hk
  rw [productMul, productMul s (fun i => w (φ i)), bijProduct φ hinj w,
      hr _ (List.nodup_finRange _), ite_eq_left (List.mem_finRange _)] at H
  exact (C.cancel hp (unitProduct hp s w hw) H).trans
    (C.mod.mpr (eval_mod_eq p _ (C.mod.mp hz)))

/- Taylor coefficients in the basis (X - a)^i. No factorials have to be inverted. -/
def peel (a : Int) : Nat → Poly → Poly
  | 0, f => f
  | n+1, f => peel a n (pDiv1 a f)

def J (a : Int) (n : Nat) (f : Poly) := eval (peel a n f) a

@[simp] theorem J0 : J a 0 f = eval f a := rfl
theorem JS : J a (n+1) f = J a n (pDiv1 a f) := rfl

theorem peelEq (h : PolyEq f g) (a : Int) (n : Nat) :
    PolyEq (peel a n f) (peel a n g) := by
  induction n generalizing f g with
  | zero => exact h
  | succ n ih => exact ih (polyEq_div1 h a)

theorem JEq (h : PolyEq f g) : J a n f = J a n g := peelEq h a n a

theorem Jadd : J a n (pAdd f g) = J a n f + J a n g := by
  induction n generalizing f g with
  | zero => exact eval_pAdd _ _ _
  | succ n ih => rw [JS, JEq (pDiv1_pAdd _ _ _), ih, JS, JS]

theorem Jscale : J a n (pScale c f) = c * J a n f := by
  induction n generalizing f with
  | zero => exact eval_pScale _ _ _
  | succ n ih => rw [JS, JEq (pDiv1_pScale _ _ _), ih, JS]

theorem Jsub : J a n (pSub f g) = J a n f - J a n g := by
  rw [pSub,Jadd,Jscale]; grind only

theorem mulDiv (a : Int) (f g : Poly) : PolyEq (pDiv1 a (pMul f g))
    (pAdd (pScale (eval f a) (pDiv1 a g)) (pMul (pDiv1 a f) g)) := by
  intro x; rw [eval_pDiv1_pMul,eval_pAdd,eval_pScale,eval_pMul]

theorem Jmul : J a (n+1) (pMul f g) =
    eval f a * J a (n+1) g + J a n (pMul (pDiv1 a f) g) := by
  rw [JS, JEq (mulDiv _ _ _), Jadd, Jscale, JS]

theorem Jlinear : J a (n+1) (c :: f) = J a n f + a * J a (n+1) f := by
  rw [JS,pDiv1,Jadd,Jscale,JS]

theorem Jnil : J a n [] = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem Jder : J a n (pDeriv f) = (↑n+1) * J a (n+1) f := by
  induction f generalizing n with
  | nil => simp [pDeriv,Jnil]
  | cons b f ih =>
    rw [pDeriv,Jadd,Jlinear]
    cases n with
    | zero =>
      rw [J0 (f := 0 :: _), eval_cons, ← J0, ih]
      simp [JS]
    | succ n =>
      rw [Jlinear, ih, ih, Int.natCast_succ]
      grind only

theorem peelSwap (a b : Int) (n : Nat) (f : Poly) :
    PolyEq (peel a n (pDiv1 b f)) (pDiv1 b (peel a n f)) := by
  induction n generalizing f with
  | zero => exact fun _ => rfl
  | succ n ih =>
    intro x
    exact (peelEq (commute f b a) a n x).trans (ih (pDiv1 a f) x)

theorem Jswap : J a n (pDiv1 b f) = eval (pDiv1 b (peel a n f)) a :=
  peelSwap a b n f a

theorem Jrec : J a (n+1) f =
    J a n (pDiv1 b f) + (a-b) * J a (n+1) (pDiv1 b f) := by
  have r : PolyEq f (pAdd [eval f b] (pMul [-b,1] (pDiv1 b f))) := by
    intro x
    have := eval_pDiv1 b f x
    simp only [eval_pAdd, eval_pMul, eval_cons, eval_nil]
    grind only
  rw [JEq r,Jadd,Jlinear,Jnil,Jnil,Jmul]
  rw [JEq (show PolyEq (pMul (pDiv1 a [-b,1]) (pDiv1 b f)) (pDiv1 b f) from
    fun x => by simp [pDiv1])]
  simp only [eval_cons,eval_nil]
  grind only

theorem goodPeel (h : Good p (n+d) f) (a : Int) : Good p d (peel a n f) := by
  induction n generalizing f with
  | zero => simpa [peel] using h
  | succ n ih =>
    rw [Nat.succ_add] at h
    exact ih (h a)

/- Apply the product identity with the two base points interchanged. The products agree term by term. -/
theorem tangent (hp : IsPrimeInt p) (h : Good p 2 f) (a b : Int) :
    C p (dd2 f a b b) (dd2 f a b a) := by
  have k := productSlope hp (h a) b
  have t := productSlope hp (h b) a
  have u : (fun i : Fin p.toNat => eval (pDiv1 a (pDiv1 b f)) i.val) =
      (fun i => eval (pDiv1 b (pDiv1 a f)) i.val) := funext fun i => commute f b a _
  rw [u, commute f b a] at t
  exact k.symm.trans t

theorem midpoint (hp : IsPrimeInt p) (h : Good p 2 f) (a b : Int) :
    C p (2 * eval (pDiv1 a f) b) (J a 1 f + J b 1 f) := by
  obtain ⟨m,hm⟩ := tangent hp h a b
  unfold dd2 at hm
  have s := eval_pDiv1 a (pDiv1 b f) b
  rw [commute f b a, slope_sym f b a] at s
  have t := eval_pDiv1 b (pDiv1 a f) a
  refine ⟨-(b-a)*m, ?_⟩
  change 2 * _ - (eval (pDiv1 a f) a + eval (pDiv1 b f) b) = _
  grind only

theorem mixedTwo (hp : IsPrimeInt p) (h : Good p 2 f) (ha : ¬p ∣ a) :
    C p (J a 1 (pDiv1 0 f)) (J 1 1 (pDiv1 0 f)) := by
  have t (b : Int) : C p (J b 1 (pDiv1 0 f)) (eval (pDiv1 0 (pDiv1 0 f)) b) := by
    change C p (dd2 f 0 b b) _
    exact (tangent hp h 0 b).trans (C.eq (slope_sym (pDiv1 0 f) b 0))
  apply (t a).trans
  refine C.trans ?_ (t 1).symm
  by_cases hp2 : p = 2
  · apply C.mod.mpr
    apply eval_mod_eq
    subst p; omega
  have hu := smallUnit hp (a := 2) (by decide) (by have := hp.1; omega)
  obtain ⟨m,hm⟩ := midpoint hp h a 1
  obtain ⟨n,hn⟩ := midpoint hp h 0 a
  obtain ⟨r,hr⟩ := midpoint hp h 0 1
  have s := eval_pDiv1 0 (pDiv1 0 f) a
  have t' := eval_pDiv1 0 (pDiv1 0 f) 1
  have k := eval_pDiv1 a f 1
  have l := eval_pDiv1 0 f a
  have j := eval_pDiv1 0 f 1
  change 2 * _ - (eval (pDiv1 0 f) 0 + _) = _ at hn hr
  apply C.cancel hp (unitMul hp hu ha)
  refine ⟨(a-1)*(m-n-r), ?_⟩
  grind only

/- Match compares the first n Taylor coefficients at one point. -/
def Match (p a n f g) := ∀ i : Nat, i < n → C p (J a i f) (J a i g)

theorem Match.refl : Match p a n f f := fun _ _ => C.rfl

theorem Match.trans {k : Poly} (h : Match p a n f g) (t : Match p a n g k) :
    Match p a n f k := fun i hi => (h i hi).trans (t i hi)

theorem Match.symm (h : Match p a n f g) : Match p a n g f :=
  fun i hi => (h i hi).symm

theorem Match.cut (h : Match p a n f g) (hm : m ≤ n) : Match p a m f g :=
  fun i hi => h i (by omega)

theorem Match.mul {s t : Poly} (h : Match p a n f g) (k : Match p a n s t) :
    Match p a n (pMul f s) (pMul g t) := by
  intro i hi
  replace h := h.cut (show i+1 ≤ n by omega)
  induction i generalizing f g with
  | zero =>
    rw [J0,J0,eval_pMul,eval_pMul]
    exact (h 0 (by decide)).mul (k 0 hi)
  | succ i ih =>
    rw [Jmul,Jmul]
    exact ((h 0 (by omega)).mul (k _ hi)).add
      (ih (f := pDiv1 a f) (g := pDiv1 a g) (by omega) (fun j hj => h (j+1) (by omega)))

theorem Match.der (h : Match p a (n+1) f g) : Match p a n (pDeriv f) (pDeriv g) := by
  intro i hi; rw [Jder,Jder]; exact C.rfl.mul (h _ (by omega))

theorem Match.quot (hp : IsPrimeInt p) (h : Match p a (n+1) f g)
    (k : C p (eval f b) (eval g b)) :
    Match p a n (pDiv1 b f) (pDiv1 b g) := by
  intro i hi
  by_cases e : C p a b
  · have l := h (i+1) (by omega)
    rw [Jrec (b := b),Jrec (f := g) (b := b)] at l
    have kill (u v : Int) : C p (u + (a-b)*v) u := by
      simpa using (C.rfl (p := p) (a := u)).add ((C.zero.mpr e).mul (C.rfl (a := v)))
    exact (kill _ _).symm.trans (l.trans (kill _ _))
  induction i with
  | zero =>
    apply C.cancel hp e
    rw [J0,J0,← eval_pDiv1,← eval_pDiv1]
    exact (h 0 (by omega)).sub k
  | succ i ih =>
    have l := h (i+1) (by omega)
    rw [Jrec (b := b),Jrec (f := g) (b := b)] at l
    apply C.cancel hp e
    simpa [show ∀ x y : Int, x+y-x=y from fun x y => by omega] using l.sub (ih (by omega))

theorem Match.scale (h : Match p a n f g) (c : Int) :
    Match p a n (pScale c f) (pScale c g) := by
  intro i hi; rw [Jscale,Jscale]; exact C.rfl.mul (h _ hi)

theorem goodMatch (hp : IsPrimeInt p) (h : ∀ a, Match p a (d+1) f g)
    (hg : Good p d g) : Good p d f := by
  induction d generalizing f g with
  | zero => exact fun a => (h a 0 (by decide)).nz (hg a)
  | succ d ih => exact fun b => ih (fun a =>
      (h a).quot hp (h b 0 (by omega))) (hg b)

theorem goodScale (hp : IsPrimeInt p) (hc : ¬p ∣ c) (h : Good p d f)
    (r : PolyEq g (pScale c f)) : Good p d g := by
  induction d generalizing f g with
  | zero =>
    intro a
    rw [r a, eval_pScale]
    exact unitMul hp hc (h a)
  | succ d ih =>
    exact fun a => ih (h a) (fun x =>
      (polyEq_div1 r a x).trans (pDiv1_pScale a c f x))

theorem diag (h : Good p d f) (a : Int) : ¬p ∣ J a d f :=
  goodPeel (d := 0) h a a

theorem finiteJ (f : Poly) (a : Int) (n : Nat) (h : f.length ≤ n) : J a n f = 0 := by
  induction f generalizing n with
  | nil => exact Jnil
  | cons b f ih =>
    simp only [List.length_cons] at h
    cases n with
    | zero => omega
    | succ n =>
      rw [Jlinear,ih n (by omega),ih (n+1) (by omega)]
      simp

/- Low p n means degree strictly below n after reduction. The zero polynomial satisfies Low p 0. -/
def Low (p : Int) (n : Nat) (f : Poly) := ∀ i, n ≤ i → p ∣ J 0 i f

theorem lower (h : Low p (n+1) f) (b : Int) : Low p n (pDiv1 b f) := by
  intro i hi
  suffices ∀ k j, (pDiv1 b f).length ≤ j+k → n ≤ j → p ∣ J 0 j (pDiv1 b f) from
    this (pDiv1 b f).length i (by omega) hi
  intro k
  induction k with
  | zero => intro j hj _; rw [finiteJ _ _ j hj]; exact Int.dvd_zero _
  | succ k ih =>
    intro j hj hn
    have t := h (j+1) (by omega)
    rw [Jrec (b := b)] at t
    have l : p ∣ (0-b)*J 0 (j+1) (pDiv1 b f) := Int.dvd_mul_of_dvd_right (ih (j+1) (by omega) (by omega))
    simpa using Int.dvd_sub t l

theorem lowAll (h : Low p 0 f) (a : Int) (i : Nat) : p ∣ J a i f := by
  induction f generalizing i with
  | nil => rw [Jnil]; exact Int.dvd_zero _
  | cons b f ih =>
    have k : Low p 0 f := by
      intro j _
      simpa [Jlinear] using h (j+1) (by omega)
    cases i with
    | zero =>
      have t : p ∣ b := by simpa using h 0 (by decide)
      rw [J0,eval_cons]
      exact Int.dvd_add t (Int.dvd_mul_of_dvd_right (ih k 0))
    | succ i =>
      rw [Jlinear]
      exact Int.dvd_add (ih k i) (Int.dvd_mul_of_dvd_right (ih k (i+1)))

theorem lowUp (k : Low p 0 (pDiv1 a f)) (z : p ∣ eval f a) : Low p 0 f := by
  intro i _
  cases i with
  | zero =>
    have t : p ∣ (0-a)*J 0 0 (pDiv1 a f) := Int.dvd_mul_of_dvd_right (k 0 (by decide))
    rw [J0, ← eval_pDiv1] at t
    simpa using Int.dvd_add t z
  | succ i =>
    rw [Jrec (b := a)]
    exact Int.dvd_add (k i (by omega)) (Int.dvd_mul_of_dvd_right (k (i+1) (by omega)))

def Van (p a n f) := ∀ i : Nat, i < n → p ∣ J a i f

theorem vanDiv (hp : IsPrimeInt p) (h : Van p a m f) (z : p ∣ eval f b)
    (e : ¬ C p a b) : Van p a m (pDiv1 b f) := by
  intro i hi
  induction i with
  | zero =>
    apply (hp.2 (a-b) _ _).resolve_left e
    rw [J0,← eval_pDiv1]
    exact Int.dvd_sub (h 0 hi) z
  | succ i ih =>
    have t := h (i+1) hi
    rw [Jrec (b := b)] at t
    apply (hp.2 (a-b) _ _).resolve_left e
    simpa [show ∀ x y : Int, x+y-x=y from fun x y => by omega] using Int.dvd_sub t (ih (by omega))

theorem roots (hp : IsPrimeInt p) {l : Nat} (h : Low p (n+m+l) f)
    (u : Van p 0 n f) (v : Van p 1 m f) (w : Van p 2 l f)
    (e : l = 0 ∨ 2 < p) : Low p 0 f := by
  have step {f : Poly} {a : Int} (t : Van p 2 l f) (ha : a = 0 ∨ a = 1) (z : p ∣ eval f a) :
      Van p 2 l (pDiv1 a f) := by
    rcases e with rfl|e
    · exact fun i hi => by omega
    · exact vanDiv hp t z (smallUnit hp (by omega) (by omega))
  induction n generalizing f with
  | succ n ih =>
    have z := u 0 (by omega)
    apply lowUp (a := 0) _ z
    rw [Nat.succ_add,Nat.succ_add] at h
    exact ih (lower h 0) (fun i hi => u (i+1) (by omega))
      (vanDiv hp v z (by unfold C; simpa using oneUnit hp)) (step w (.inl rfl) z)
  | zero =>
    rw [Nat.zero_add] at h
    clear u
    induction m generalizing f with
    | succ m ih =>
      have z := v 0 (by omega)
      rw [Nat.succ_add] at h
      exact lowUp (ih (lower h 1) (fun i hi => v (i+1) (by omega))
        (step w (.inr rfl) z)) z
    | zero =>
      rw [Nat.zero_add] at h
      clear v step e
      induction l generalizing f with
      | zero => exact h
      | succ l ih =>
        exact lowUp (ih (lower h 2) (fun i hi => w (i+1) (by omega))) (w 0 (by omega))

/- Use d copies of zero and one copy of one as Newton nodes. -/
def core : Nat → Poly → Poly
  | 0, f => [eval f 1]
  | n+1, f => eval f 0 :: core n (pDiv1 0 f)

theorem coreLength (n : Nat) (f : Poly) : (core n f).length = n+1 := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp [core,ih]

theorem coreTop (n : Nat) (a : Int) (f : Poly) :
    J a n (core n f) = eval (peel 0 n f) 1 := by
  induction n generalizing f with
  | zero => simp [core,peel]
  | succ n ih =>
    rw [core,Jlinear,finiteJ _ _ (n+1) (Nat.le_of_eq (coreLength n _)), ih, peel]
    simp

theorem headUnit (h : Good p d f) : ¬p ∣ eval (peel 0 d f) 1 :=
  goodPeel (d := 0) h 0 1

theorem mixedTop (hp : IsPrimeInt p) (h : Good p (d+2) f) (ha : ¬p ∣ a) :
    C p (J a (d+1) (pDiv1 0 f)) (eval (peel 0 (d+2) f) 1) := by
  induction d generalizing f with
  | zero =>
    have t := tangent hp h 0 1
    unfold dd2 at t
    rw [slope_sym (pDiv1 0 f) 1 0] at t
    exact (mixedTwo hp h ha).trans t
  | succ d ih =>
    have k : Good p 2 (peel a (d+1) f) := goodPeel h a
    have t := tangent hp k 0 a
    unfold dd2 at t
    rw [slope_sym (pDiv1 0 _) a 0] at t
    apply C.trans _ (ih (h 0))
    have u : PolyEq (peel a (d+1) (pDiv1 0 (pDiv1 0 f))) (pDiv1 0 (pDiv1 0 (peel a (d+1) f))) :=
      fun z => (peelSwap _ _ _ _ z).trans (polyEq_div1 (peelSwap _ _ _ _) _ z)
    rw [JS, Jswap, polyEq_div1 (peelSwap a 0 (d+1) f) a a,
        show J a (d+1) (pDiv1 0 (pDiv1 0 f)) = _ from u a]
    exact t

theorem extendCore (hp : IsPrimeInt p) (h : Good p (d+2) f)
    (prev : ∀ a, Match p a (d+1) (pDiv1 0 f) (core (d+1) (pDiv1 0 f))) (a : Int) :
    Match p a (d+2) f (core (d+2) f) := by
  have top : C p (a * J a (d+1) (pDiv1 0 f)) (a * J a (d+1) (core (d+1) (pDiv1 0 f))) := by
    by_cases ha : p ∣ a
    · exact Int.dvd_sub (Int.dvd_mul_of_dvd_left ha) (Int.dvd_mul_of_dvd_left ha)
    rw [coreTop]
    exact C.rfl.mul (mixedTop hp h ha)
  intro i hi
  rw [core]
  cases i with
  | zero =>
    rw [J0,J0,eval_cons]
    have t := eval_pDiv1 0 f a
    apply C.trans (C.eq (show eval f a = eval f 0 + a * eval (pDiv1 0 f) a by grind only))
    exact C.rfl.add (C.rfl.mul (prev a 0 (by omega)))
  | succ i =>
    rw [Jlinear,Jrec (b := 0),Int.sub_zero]
    apply (prev a i (by omega)).add
    by_cases e : i = d
    · subst i; exact top
    exact C.rfl.mul (prev a (i+1) (by omega))

theorem fit (hp : IsPrimeInt p) (h : Good p (d+2) f) (a : Int) :
    Match p a (d+2) f (core (d+2) f) := by
  induction d generalizing f a with
  | succ d ih => exact extendCore hp h (ih (h 0)) a
  | zero =>
    apply extendCore hp h _ a
    intro x i hi
    have : i = 0 := by omega
    subst i
    let g := pDiv1 0 f
    have t := eval_pDiv1 0 g x
    have u : C p (x * eval (pDiv1 0 g) x) (x * eval (pDiv1 0 g) 1) := by
      by_cases hx : p ∣ x
      · exact Int.dvd_sub (Int.dvd_mul_of_dvd_left hx) (Int.dvd_mul_of_dvd_left hx)
      have e := tangent hp h 0 x
      unfold dd2 at e
      rw [slope_sym (pDiv1 0 f) x 0] at e
      exact C.rfl.mul (e.symm.trans (mixedTop hp h hx))
    change C p (eval g x) (eval (core 1 g) x)
    rw [core,core]
    simp only [eval_cons,eval_nil,Int.mul_zero,Int.add_zero]
    exact (C.eq (show eval g x = eval g 0 + x * eval (pDiv1 0 g) x by grind only)).trans
      (C.rfl.add u)

theorem fitStrong (hp : IsPrimeInt p) (h : Good p (d+2) f) (a : Int) :
    Match p a (d+2 + (if p = 2 then 1 else 0)) f (core (d+2) f) := by
  intro i hi
  by_cases k : i < d+2
  · exact fit hp h a i k
  split at hi
  next he =>
    have : i = d+2 := by omega
    subst i; subst p
    rw [coreTop]
    apply C.mod.mpr
    have := diag h a
    have := headUnit h
    omega
  next => omega

theorem lowProduct (h : Low p (m+1) f) (k : Low p (n+1) g) :
    Low p (m+n+1) (pMul f g) ∧
    C p (J 0 (m+n) (pMul f g)) (J 0 m f * J 0 n g) := by
  induction m generalizing f with
  | zero =>
    rw [Nat.zero_add]
    have t (i : Nat) : C p (J 0 i (pMul f g)) (eval f 0 * J 0 i g) := by
      have hf : Match p 0 (i+1) f [eval f 0] := by
        intro j _
        cases j with
        | zero => simp; exact C.rfl
        | succ j =>
          rw [Jlinear,Jnil,Jnil]; simp only [Int.zero_mul,Int.add_zero]
          exact C.zero.mpr (h _ (by omega))
      have e : PolyEq (pMul [eval f 0] g) (pScale (eval f 0) g) := by intro x; simp
      have r := (hf.mul (Match.refl (f := g))) i (by omega)
      rwa [JEq e,Jscale] at r
    exact ⟨fun i hi => C.zero.mp ((t i).trans
      (C.zero.mpr (Int.dvd_mul_of_dvd_right (k _ hi)))),t n⟩
  | succ m ih =>
    rw [Nat.succ_add]
    obtain ⟨u,v⟩ := ih (lower h 0)
    constructor
    · intro i hi
      cases i with
      | zero => omega
      | succ i =>
        rw [Jmul]
        exact Int.dvd_add (Int.dvd_mul_of_dvd_right (k _ (by omega))) (u _ (by omega))
    · rw [Jmul, JS (f := f)]
      have e : C p (eval f 0 * J 0 (m+n+1) g) 0 :=
        C.zero.mpr (Int.dvd_mul_of_dvd_right (k _ (by omega)))
      simpa using e.add v

/- Leading polynomial at a fork. Three residues suffice for odd primes. At two we have one extra coefficient at both residues. -/
def star (f g : Poly) := pMul (pDeriv f) g

theorem collapse (hp : IsPrimeInt p) (hd : 3 ≤ d) (hf : Good p d f)
    (hg : Good p d g) (hk : Good p d (star f g)) :
    Low p 0 (pSub (star (core d f) (core d g)) (core d (star f g))) := by
  obtain ⟨r, rfl⟩ : ∃ r, d = r+2 := ⟨d-2,by omega⟩
  let d := r+2
  let q := pSub (star (core d f) (core d g)) (core d (star f g))
  have van (a) : Van p a (r+1 + (if p = 2 then 1 else 0)) q := by
    have H := fitStrong hp hf a
    have G := fitStrong hp hg a
    have K := fitStrong hp hk a
    generalize (if p = 2 then 1 else 0 : Nat) = l at *
    rw [show r+2+l = r+1+l+1 by omega] at H G K
    intro i hi
    dsimp only [q,star,d]
    rw [Jsub]
    exact ((H.der.mul (G.cut (by omega))) i hi).symm.trans (K i (by omega))
  have hF : Low p (r+1+1) (pDeriv (core d f)) := by
    intro i hi
    rw [Jder,finiteJ _ _ (i+1) (by rw [coreLength]; unfold d; omega)]
    simp
  have hG : Low p (d+1) (core d g) := by
    intro i hi
    rw [finiteJ _ _ i (by rw [coreLength]; omega)]; simp
  have low (k : Nat) (he : d+d ≤ k) : Low p k q := by
    intro i hi
    dsimp only [q,star]
    rw [Jsub,finiteJ (core d _) _ i (by rw [coreLength]; unfold d at *; omega)]
    rw [Int.sub_zero]
    exact (lowProduct hF hG).1 _ (by unfold d at *; omega)
  by_cases e : p = 2
  · simp only [e,ite_true] at van
    subst p
    exact roots hp (low (d+d+0) (by omega)) (van 0) (van 1) (fun _ h => by omega) (.inl rfl)
  · simp only [e,ite_false,Nat.add_zero] at van
    exact roots hp (low (r+1+(r+1)+(r+1)) (by unfold d; omega)) (van 0) (van 1)
      (van 2) (.inr (by have := hp.1; omega))

theorem lowCore (p : Int) (d : Nat) (f : Poly) : Low p (d+1) (core d f) := by
  intro i hi
  rw [finiteJ _ _ i (by rw [coreLength]; omega)]; simp

theorem linearDerivative (hp : IsPrimeInt p) (hd : 3 ≤ d) (hf : Good p d f)
    (hg : Good p d g) (hk : Good p d (star f g)) :
    Low p 1 (pDeriv (core d f)) ∧ ¬p ∣ J 0 0 (pDeriv (core d f)) := by
  have e := collapse hp hd hf hg hk
  let A := pDeriv (core d f)
  have reduce (m : Nat) (h : Low p (m+1) A) :
      C p (J 0 m A * J 0 d (core d g)) (J 0 (m+d) (core d (star f g))) := by
    have u := e (m+d) (by omega)
    rw [Jsub] at u
    exact (lowProduct h (lowCore p d g)).2.symm.trans u
  have t : ¬p ∣ J 0 d (core d g) := by rw [coreTop]; exact headUnit hg
  have z (n : Nat) (h : Low p (n+1) A) : Low p 1 A := by
    induction n with
    | zero => exact h
    | succ n ih =>
      apply ih
      intro i hi
      by_cases le : n+1+1 ≤ i
      · exact h i le
      have : i = n+1 := by omega
      subst i
      have u := (reduce (n+1) h).trans (C.zero.mpr (lowCore p d _ _ (by omega)))
      exact (hp.2 _ _ (C.zero.mp u)).resolve_right t
  have k := z A.length (fun i hi => by rw [finiteJ _ _ i (by omega)]; simp)
  refine ⟨k, ?_⟩
  have l := reduce 0 k
  rw [Nat.zero_add,coreTop,coreTop] at l
  exact fun v => l.nz (headUnit hk) (Int.dvd_mul_of_dvd_left v)

def Flat (p a n f c) := Match p a n (pDeriv f) [c]

theorem constantLow (h : Low p 1 f) (a : Int) (n : Nat) :
    Match p a n f [J 0 0 f] := by
  have l : Low p 0 (pSub f [J 0 0 f]) := by
    intro i _
    rw [Jsub]
    cases i with
    | zero => simp
    | succ i =>
      rw [Jlinear,Jnil,Jnil]; simpa using h (i+1) (by omega)
  intro i _
  have := lowAll l a i
  rwa [Jsub] at this

theorem flatBase (hp : IsPrimeInt p) (hd : 3 ≤ d) (hf : Good p d f)
    (hg : Good p d g) (hk : Good p d (star f g)) :
    p ∣ (d : Int) ∧ ∃ c, ¬p ∣ c ∧ ∀ a, Flat p a d f c := by
  obtain ⟨r,rfl⟩ : ∃ r, d = r+2 := ⟨d-2,by omega⟩
  obtain ⟨l,t⟩ := linearDerivative hp hd hf hg hk
  have u := l (r+1) (by omega)
  rw [Jder,coreTop, ← Int.natCast_succ] at u
  have pd := (hp.2 _ _ u).resolve_right (headUnit hf)
  refine ⟨pd,_,t,fun a => Match.trans ?_ (constantLow l a _)⟩
  intro i hi
  rw [Jder,Jder]
  by_cases k : i+1 < r+2
  · exact C.rfl.mul (fit hp hf a _ k)
  have z : i+1 = r+2 := by omega
  rw [show (i : Int)+1 = ((r+2 : Nat) : Int) by omega]
  exact Int.dvd_sub (Int.dvd_mul_of_dvd_left pd) (Int.dvd_mul_of_dvd_left pd)

theorem Jconst : J a (n+1) [c] = 0 := by rw [Jlinear,Jnil,Jnil]; simp

theorem mulEdge (h : Match p a n f [c]) (g : Poly) :
    C p (J a n (pMul f g))
      (c * J a n g + (J a n f - J a n [c]) * eval g a) := by
  suffices ∀ t, Match p a n f t →
      C p (J a n (pMul f g))
        (J a n (pMul t g) + (J a n f - J a n t) * eval g a) by
    have k := this [c] h
    have e : PolyEq (pMul [c] g) (pScale c g) := fun x => by simp
    rwa [JEq e, Jscale] at k
  intro t ht
  clear h
  induction n generalizing f t with
  | zero =>
    simp only [J0,eval_pMul]
    exact C.eq (by grind only)
  | succ n ih =>
    rw [Jmul,Jmul,JS (f := f), JS (f := t)]
    apply C.trans (((ht 0 (by omega)).mul C.rfl).add
      (ih (f := pDiv1 a f) (t := pDiv1 a t) (fun i hi => ht (i+1) (by omega))))
    exact C.eq (by rw [J0]; grind only)

theorem edge (h : Flat p a (n+1) f c) (g : Poly) :
    C p (J a (n+1) (star f g))
      (c * J a (n+1) g + J a (n+1) (pDeriv f) * eval g a) := by
  have t := mulEdge h g
  rwa [Jconst,Int.sub_zero] at t

theorem powersUnit (hp : IsPrimeInt p) (hc : ¬p ∣ c) (n : Nat) : ¬p ∣ c^n := by
  induction n with
  | zero => rw [Int.pow_zero]; exact oneUnit hp
  | succ n ih => rw [Int.pow_succ]; exact unitMul hp ih hc

/- The right comb repeats its first argument. The left chain repeatedly differentiates the accumulated expression. -/
def comb (f g : Poly) : Nat → Poly
  | 0 => g
  | n+1 => star f (comb f g n)

def chain (f g : Poly) : Nat → Poly
  | 0 => f
  | n+1 => star (chain f g n) g

theorem orbitValue (h : Flat p a (d+1) f c) (g : Poly) (n : Nat) :
    C p (eval (comb f g n) a) (c^n * eval g a) := by
  have k := h 0 (by omega)
  simp only [J0,eval_cons,eval_nil,Int.mul_zero,Int.add_zero] at k
  induction n with
  | zero => simp [comb]; exact C.rfl
  | succ n ih =>
    rw [comb,star,eval_pMul,Int.pow_succ]
    exact (k.mul ih).trans (C.eq (by grind only))

theorem orbitJet (h : Flat p a (d+1) f c) (g : Poly) (n : Nat) :
    C p (c * J a (d+1) (comb f g n))
      (c^n * (c * J a (d+1) g + (n : Int) * (J a (d+1) (pDeriv f) * eval g a))) := by
  induction n with
  | zero => simp [comb]; exact C.rfl
  | succ n ih =>
    rw [comb,Int.pow_succ,Int.natCast_succ]
    have e := (edge h (comb f g n)).trans (C.rfl.add (C.rfl.mul (orbitValue h g n)))
    apply C.trans ((C.rfl (a := c)).mul e)
    apply C.trans (C.rfl.mul (ih.add C.rfl))
    exact C.eq (by grind only)

theorem hitZero (hp : IsPrimeInt p) (u : Int) (hb : ¬p ∣ b) :
    ∃ n : Nat, n < p.toNat ∧ p ∣ u + (n : Int)*b := by
  let φ (i : Fin p.toNat) := rep hp (u + i.val*b)
  have k (i : Fin p.toNat) : C p ((φ i).val : Int) (u+i.val*b) := repC hp _
  have inj (i j) (e : φ i = φ j) : i = j := by
    have t := k i
    rw [e] at t
    have s := t.symm.trans (k j)
    unfold C at s
    rw [show u + (i.val : Int)*b - (u + (j.val : Int)*b) =
      ((i.val : Int)-j.val)*b by grind only] at s
    exact Classical.byContradiction fun ne => unitMul hp (not_dvd_fin_diff hp.1 ne) hb s
  obtain ⟨n,hn⟩ := fin_inj_surj φ inj (rep hp 0)
  have t := k n
  rw [hn] at t
  exact ⟨n.val,n.isLt,C.zero.mp (t.symm.trans (repC hp 0))⟩

theorem firstGap (hp : IsPrimeInt p) (pd : p ∣ ((d+1 : Nat) : Int))
    (h : Flat p a (d+1) f c) (hc : ¬p ∣ c) (ha : ¬p ∣ eval g a)
    (k : ∀ n, n < p.toNat → Good p (d+1) (comb f g n)) : p ∣ J a (d+2) f := by
  apply Classical.byContradiction
  intro t
  have b : ¬p ∣ J a (d+1) (pDeriv f) := by
    rw [Jder]
    exact unitMul hp (fun z => oneUnit hp (by simpa [show ∀ x : Int, x+1-x=1 from fun _ => by omega] using Int.dvd_sub z pd)) t
  obtain ⟨n,hn,zn⟩ := hitZero hp (c * J a (d+1) g) (unitMul hp b ha)
  have r := (orbitJet h g n).trans (C.zero.mpr (Int.dvd_mul_of_dvd_right zn))
  exact unitMul hp hc (diag (k n hn) a) (C.zero.mp r)

def Gap (p a : Int) (d j : Nat) (f : Poly) :=
  ∀ i : Nat, 0 < i → i ≤ j → p ∣ J a (d+i) f

theorem extendFlat (h : Flat p a d f c) (hd : 0 < d) (k : Gap p a d n f) :
    Flat p a (d+n) f c := by
  intro i hi
  by_cases l : i < d
  · exact h i l
  obtain ⟨j,rfl⟩ : ∃ j, i = j+1 := ⟨i-1,by omega⟩
  rw [Jconst,Jder]
  apply C.zero.mpr
  apply Int.dvd_mul_of_dvd_right
  have t := k (j+2-d) (by omega) (by omega)
  rwa [show d+(j+2-d) = j+1+1 by omega] at t

def Probes (p : Int) (d : Nat) (S : Poly → Prop) :=
  ∀ f g, S f → S g → ∀ i, i+2 ≤ p.toNat →
    ∀ n, n < p.toNat → Good p d (comb (chain f g i) g n)

def Active (p : Int) (S : Poly → Prop) (a : Int) := ∃ g, S g ∧ ¬p ∣ eval g a

def Profile (p : Int) (d : Nat) (S : Poly → Prop) (f : Poly) :=
  Good p d f ∧ (∃ c, ¬p ∣ c ∧ ∀ a, Flat p a d f c) ∧
    ∀ a, Active p S a → Gap p a d (p.toNat-1) f

def Criterion (p : Int) (d : Nat) (S : Poly → Prop) :=
  ∀ f, S f → p ∣ (d : Int) ∧ Profile p d S f

variable {S : Poly → Prop}

/- One more left fork brings the next Taylor coefficient into the range of the right comb. -/
theorem gaps (hp : IsPrimeInt p) (hd : 3 ≤ d) (k : Probes p d S)
    (hf : S f) (hg : S g) (ha : ¬p ∣ eval g a)
    (j i : Nat) (hi : i+j < p.toNat) : Gap p a d j (chain f g i) := by
  have hp' := hp.1
  have test (m : Nat) (hm : m+1 ≤ p.toNat) : Good p d (chain f g m) := by
    cases m with
    | zero => exact k f f hf hf 0 (by omega) 0 (by omega)
    | succ m => exact k f g hf hg m hm 1 (by omega)
  have base (m : Nat) (hm : m+2 ≤ p.toNat) :=
    flatBase hp hd (test m (by omega)) (k g g hg hg 0 (by omega) 0 (by omega))
      (test (m+1) hm)
  induction j generalizing f i with
  | zero => exact fun _ h l => by omega
  | succ j ih =>
    obtain ⟨pd,c,hc,h⟩ := base i (by omega)
    intro r hr hr'
    by_cases l : r ≤ j
    · exact ih hf i (by omega) test base _ hr l
    have : r = j+1 := by omega
    subst r
    cases j with
    | zero =>
      cases d with
      | zero => omega
      | succ d => exact firstGap hp pd (h a) hc ha (k f g hf hg i (by omega))
    | succ j =>
      have left := ih hf i (by omega) test base
      have right := ih hf (i+1) (by omega) test base
      have tt (m : Nat) (hm : m+1 ≤ p.toNat) : Good p d (chain g g m) := by
        cases m with
        | zero => exact k g g hg hg 0 (by omega) 0 (by omega)
        | succ m => exact k g g hg hg m hm 1 (by omega)
      have bot := ih hg 0 (by omega) tt (fun m hm =>
        flatBase hp hd (tt m (by omega)) (tt 0 (by omega)) (tt (m+1) hm))
      have e := edge (show Flat p a (d+j+1) (chain f g i) c from extendFlat (d := d) (n := j+1) (h a) (by omega) left) g
      have z := right (j+1) (by omega) (by omega)
      have y := bot (j+1) (by omega) (by omega)
      obtain ⟨w,hw⟩ := e
      have l : p ∣ J a (d+j+1) (pDeriv (chain f g i)) * eval g a := by
        have u : p ∣ J a (d+j+1) (star (chain f g i) g) - c * J a (d+j+1) g :=
          Int.dvd_sub z (Int.dvd_mul_of_dvd_right y)
        have v := Int.dvd_sub u (Int.dvd_mul_right p w)
        rwa [show J a (d+j+1) (star (chain f g i) g) - c * J a (d+j+1) g - p*w =
            J a (d+j+1) (pDeriv (chain f g i))*eval g a by grind only] at v
      have t := (hp.2 _ _ l).resolve_right ha
      rw [Jder] at t
      apply (hp.2 _ _ t).resolve_left
      intro e
      have b := Int.dvd_sub e pd
      exact smallUnit hp (by omega) (by omega) b

theorem probesForce (hp : IsPrimeInt p) (hd : 3 ≤ d) (k : Probes p d S) :
    Criterion p d S := by
  intro f hf
  have := hp.1
  have t : Good p d f := k f f hf hf 0 (by omega) 0 (by omega)
  obtain ⟨pd,c,hc,h⟩ := flatBase hp hd t t (k f f hf hf 0 (by omega) 1 (by omega))
  refine ⟨pd,t,⟨c,hc,h⟩,fun a ⟨g,hg,ha⟩ => ?_⟩
  exact gaps hp hd k hf hg ha _ 0 (by omega)

def Supported (p : Int) (S : Poly → Prop) (f : Poly) :=
  ∀ a, ¬p ∣ eval f a → Active p S a

/- At an active residue the last derivative coefficient vanishes because p divides d+p. At a common zero the right factor supplies the extra zero. -/
theorem transport (hp : IsPrimeInt p) (hd : 3 ≤ d) (pd : p ∣ (d : Int))
    (h : Profile p d S f) (s : Supported p S g) :
    ∃ c, ¬p ∣ c ∧ (∀ a, Match p a (d+1) (star f g) (pScale c g)) ∧
      ∀ a, Active p S a → Match p a (d+p.toNat) (star f g) (pScale c g) := by
  obtain ⟨c,hc,l⟩ := h.2.1
  have h2 := hp.1
  have act (a : Int) (ha : Active p S a) :
      Match p a (d+p.toNat) (star f g) (pScale c g) := by
    intro i hi
    have w := extendFlat (l a) (by omega) (h.2.2 a ha)
    rw [Jscale]
    cases i with
    | zero =>
      have b := w 0 (by omega)
      simp only [J0,eval_cons,eval_nil,Int.mul_zero,Int.add_zero] at b
      rw [star,J0,eval_pMul,J0]
      exact b.mul C.rfl
    | succ i =>
      apply C.trans (edge (Match.cut w (show i+1 ≤ d+(p.toNat-1) by omega)) g)
      have z : C p (J a (i+1) (pDeriv f)) 0 := by
        by_cases e : i+1 < d+(p.toNat-1)
        · have t := w (i+1) e
          rwa [Jconst] at t
        rw [Jder,show ((i+1 : Nat) : Int)+1 = (d : Int)+p by omega]
        exact C.zero.mpr (Int.dvd_mul_of_dvd_left (Int.dvd_add pd (Int.dvd_refl p)))
      simpa using (C.rfl (a := c * J a (i+1) g)).add (z.mul (C.rfl (a := eval g a)))
  refine ⟨c,hc,fun a => ?_,act⟩
  by_cases ha : Active p S a
  · exact (act a ha).cut (by omega)
  have z : p ∣ eval g a := Classical.byContradiction fun e => ha (s a e)
  intro i hi
  rw [Jscale]
  apply C.trans (mulEdge (Match.cut (l a) (show i ≤ d by omega)) g)
  unfold C
  rw [show ∀ x y : Int, x+y-x=y from fun _ _ => by omega]
  exact Int.dvd_mul_of_dvd_right z

theorem closed (hp : IsPrimeInt p) (hd : 3 ≤ d) (pd : p ∣ (d : Int))
    (h : Profile p d S f) (k : Profile p d S g) (s : Supported p S g) :
    Profile p d S (star f g) ∧ Supported p S (star f g) := by
  obtain ⟨c,hc,h1,h2⟩ := transport hp hd pd h s
  obtain ⟨b,hb,r⟩ := k.2.1
  have H := goodMatch hp h1 (goodScale hp hc k.1 (g := pScale c g) (fun _ => rfl))
  refine ⟨⟨H, ⟨c*b,unitMul hp hc hb,fun a => ?_⟩,fun a ha i hi il => ?_⟩,fun a e => ?_⟩
  · apply (h1 a).der.trans
    have k' : PolyEq (pDeriv (pScale c g)) (pScale c (pDeriv g)) := by
      intro x; rw [eval_pDeriv_pScale,eval_pScale]
    intro i hi
    rw [JEq k']
    exact ((r a).scale c) i hi
  · have u := h2 a ha (d+i) (by omega)
    rw [Jscale] at u
    exact C.zero.mp (u.trans (C.zero.mpr (Int.dvd_mul_of_dvd_right (k.2.2 a ha i hi il))))
  · apply s
    rw [star,eval_pMul] at e
    exact fun z => e (Int.dvd_mul_of_dvd_right z)

def symbol : Tree → Poly
  | .leaf f _ _ => f
  | .fork l r => star (symbol l) (symbol r)

def SymbolLaw (p : Int) (d : Nat) (S : Poly → Prop) :=
  ∀ T, LeavesIn S T → Good p d (symbol T)

theorem sufficient (hp : IsPrimeInt p) (hd : 3 ≤ d) (h : Criterion p d S) :
    SymbolLaw p d S := by
  intro T ht
  suffices p ∣ (d : Int) ∧ Profile p d S (symbol T) ∧ Supported p S (symbol T) from this.2.1.1
  induction T with
  | leaf f k e => exact ⟨(h f ht).1,(h f ht).2,fun a ha => ⟨f,ht,ha⟩⟩
  | fork l r il ir =>
    obtain ⟨pd,v,s⟩ := ir ht.2
    exact ⟨pd,closed hp hd pd (il ht.1).2.1 v s⟩

theorem necessary (h : SymbolLaw p d S) : Probes p d S := by
  intro f g hf hg i hi n hn
  clear hi hn
  have u : ∃ T, LeavesIn S T ∧ symbol T = chain f g i := by
    induction i with
    | zero => exact ⟨.leaf f 1 0,hf,rfl⟩
    | succ i ih =>
      obtain ⟨T,ht,t⟩ := ih
      exact ⟨.fork T (.leaf g 1 0),⟨ht,hg⟩,by rw [symbol,t]; rfl⟩
  obtain ⟨L,hl,l⟩ := u
  have v : ∃ T, LeavesIn S T ∧ symbol T = comb (chain f g i) g n := by
    induction n with
    | zero => exact ⟨.leaf g 1 0,hg,rfl⟩
    | succ n ih =>
      obtain ⟨T,ht,t⟩ := ih
      exact ⟨.fork L T,⟨hl,ht⟩,by rw [symbol,l,t]; rfl⟩
  obtain ⟨T,ht,t⟩ := v
  rw [← t]
  exact h T ht

theorem differential_iff (hp : IsPrimeInt p) (hd : 3 ≤ d) :
    SymbolLaw p d S ↔ Criterion p d S :=
  ⟨fun h => probesForce hp hd (necessary h), sufficient hp hd⟩

theorem finite_iff (hp : IsPrimeInt p) (hd : 3 ≤ d) :
    SymbolLaw p d S ↔ Probes p d S :=
  ⟨necessary,fun h => sufficient hp hd (probesForce hp hd h)⟩

theorem lowGood (h : Low p (d+1) f)
    (k : ¬p ∣ J 0 d f) : Good p d f := by
  induction d generalizing f with
  | zero =>
      intro a
      have t := constantLow h a 1 0 (by decide)
      simp only [J0,eval_cons,eval_nil,Int.mul_zero,Int.add_zero] at t
      exact t.nz k
  | succ d ih =>
    intro a
    have t := lower h a
    apply ih t
    intro z
    rw [Jrec (b := a)] at k
    exact k (Int.dvd_add z (Int.dvd_mul_of_dvd_right (t _ (by omega))))

theorem Jcong (k : C p a b) (f : Poly) (n : Nat) : C p (J a n f) (J b n f) := by
  induction f generalizing n with
  | nil => rw [Jnil,Jnil]
  | cons x f ih =>
    cases n with
    | zero => exact C.mod.mpr (eval_mod_eq _ _ (C.mod.mp k))
    | succ n => rw [Jlinear,Jlinear]; exact (ih n).add (k.mul (ih (n+1)))

theorem matchAway (hp : IsPrimeInt p) (h : Match p a (d+1) f g)
    (hb : C p (eval f b) (eval g b)) (e : ¬C p a b) :
    Match p a (d+1) (pDiv1 b f) (pDiv1 b g) := by
  intro i hi
  apply C.cancel hp e
  cases i with
  | zero =>
    rw [J0,J0,← eval_pDiv1,← eval_pDiv1]
    exact (h 0 (by omega)).sub hb
  | succ i =>
    have k := h (i+1) hi
    rw [Jrec (b := b),Jrec (b := b) (f := g)] at k
    simpa [show ∀ x y : Int, x+y-x=y from fun _ _ => by omega] using
      k.sub (h.quot hp hb i (by omega))

theorem leafSuffices (hp : IsPrimeInt p) (h : ∀ a, Match p a d f g)
    (u : ∀ a, ¬p ∣ J a d f) (k : Good p d g) : Good p d f := by
  induction d generalizing f g with
  | zero => exact u
  | succ d ih =>
    intro b
    apply ih (fun a => (h a).quot hp (h b 0 (by omega))) _ (k b)
    intro a
    by_cases e : C p a b
    · exact (Jcong e (pDiv1 b f) d).nz (u b)
    exact (matchAway hp (h a) (h b 0 (by omega)) e d (by omega)).nz (diag (k b) a)

def LeafJets (p : Int) (d : Nat) (f : Poly) :=
  (¬p ∣ J 0 d (core d f)) ∧ (∀ a, Match p a d f (core d f)) ∧
    ∀ a, ¬p ∣ J a d f

theorem leaf_iff (hp : IsPrimeInt p) (hd : 2 ≤ d) :
    Good p d f ↔ LeafJets p d f := by
  constructor
  · intro h
    refine ⟨by rw [coreTop]; exact headUnit h, ?_,diag h⟩
    obtain ⟨k,rfl⟩ : ∃ k, d = k+2 := ⟨d-2,by omega⟩
    exact fit hp h
  · rintro ⟨k,h,u⟩
    exact leafSuffices hp h u (lowGood (lowCore p d f) k)

def JetTest (p : Int) (d : Nat) (S : Poly → Prop) :=
  ∀ f, S f → p ∣ (d : Int) ∧ LeafJets p d f ∧
    (∃ c, ¬p ∣ c ∧ ∀ a, Flat p a d f c) ∧
    ∀ a, Active p S a → Gap p a d (p.toNat-1) f

theorem jets_iff (hp : IsPrimeInt p) (hd : 3 ≤ d) :
    SymbolLaw p d S ↔ JetTest p d S := by
  rw [differential_iff hp hd]
  simp only [Criterion,Profile,JetTest,leaf_iff hp (show 2 ≤ d by omega)]

/-! Iteration at a prime power step. -/

def pairs : Nat → Int
  | 0 => 0
  | n+1 => pairs n + (n : Int)

theorem twicePairs (n : Nat) : 2 * pairs n = (n : Int) * ((n : Int)-1) := by
  induction n with
  | zero => decide
  | succ n ih => rw [pairs,Int.natCast_succ]; grind only

theorem iteration (b : Int) (f : Poly) (n : Nat) :
    ∃ r : Poly, ∀ x, eval (iterPoly (Fstep b f) n) x =
      x + (n : Int)*b*eval f x + pairs n*b^2*eval (star f f) x + b^3*eval r x := by
  induction n with
  | zero => exact ⟨[],by simp [iterPoly,pairs]⟩
  | succ n ih =>
    obtain ⟨r,hr⟩ := ih
    let q := pAdd (pScale (pairs n) (star f f)) (pScale b r)
    let w := pAdd (pScale (n : Int) f) (pScale b q)
    refine ⟨pAdd r (pAdd (pMul q (pDeriv f)) (pMul (pMul w w) (pTaylor2 (pScale b w) f))),
      fun x => ?_⟩
    have t : eval (iterPoly (Fstep b f) n) x = x + eval (pScale b w) x := by
      rw [hr]
      simp only [w,q,eval_pAdd,eval_pScale]
      grind only
    rw [iterPoly,eval_pComp,Fstep,eval_pAdd,eval_pScale]
    change eval [0,1] (eval (iterPoly (Fstep b f) n) x) +
      b * eval f (eval (iterPoly (Fstep b f) n) x) = _
    rw [t,eval_pTaylor2 _ f]
    have k := (hr x).symm.trans t
    simp only [eval_pAdd,eval_pScale,eval_pMul,eval_cons,eval_nil,pairs,Int.natCast_succ]
    have e : eval w x = (n : Int) * eval f x + b * eval q x := by
      simp only [w,eval_pAdd,eval_pScale]
    rw [star,eval_pMul] at k ⊢
    rw [eval_pScale,e] at k
    rw [e]
    grind only

theorem iterReplace {u v : Poly} (h : PolyEq u v) (n : Nat) :
    PolyEq (iterPoly u n) (iterPoly v n) := by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    intro x; rw [iterPoly,iterPoly,eval_pComp,eval_pComp,ih x,h]

theorem eval_iterPoly_mul (f : Poly) (a b : Nat) (x : Int) :
    eval (iterPoly (iterPoly f a) b) x = eval (iterPoly f (a * b)) x := by
  induction b with
  | zero => simp [iterPoly]
  | succ b ih =>
    rw [iterPoly, eval_pComp, ih, Nat.mul_succ, eval_iterPoly_add]


def Tracks (p c : Int) (q f : Poly) :=
  ∀ a i, C p (J a i q) (c * J a i f)

theorem trackErr (p c : Int) (f r : Poly) :
    Tracks p c (pAdd (pScale c f) (pScale p r)) f := by
  intro a i; rw [Jadd,Jscale,Jscale]
  exact ⟨J a i r,by grind only⟩

theorem trackStar {q r : Poly} (h : Tracks p a q f) (k : Tracks p b r g) :
    Tracks p (a*b) (star q r) (star f g) := by
  intro x i
  have l : Match p x (i+2) q (pScale a f) := fun j _ => by rw [Jscale]; exact h x j
  have m : Match p x (i+1) r (pScale b g) := fun j _ => by rw [Jscale]; exact k x j
  have t := (l.der.mul m) i (by omega)
  have e : PolyEq (star (pScale a f) (pScale b g)) (pScale (a*b) (star f g)) := by
    intro y
    simp only [star,eval_pMul,eval_pDeriv_pScale,eval_pScale]; grind only
  exact t.trans (C.eq ((JEq e).trans Jscale))

theorem trackGood {q : Poly} (hp : IsPrimeInt p) (h : Tracks p a q f)
    (ha : ¬p ∣ a) : Good p d q ↔ Good p d f := by
  induction d generalizing q f with
  | zero =>
    constructor
    · intro k x z
      exact k x (C.zero.mp ((h x 0).trans (C.zero.mpr (Int.dvd_mul_of_dvd_right z))))
    · intro k x
      exact (h x 0).nz (unitMul hp ha (k x))
  | succ d ih =>
    simp only [Good]
    apply forall_congr'
    intro b
    apply ih
    intro x i
    have l : Match p x (i+2) q (pScale a f) := fun j _ => by rw [Jscale]; exact h x j
    have z : C p (eval q b) (eval (pScale a f) b) := by rw [eval_pScale]; exact h b 0
    have t := l.quot hp z i (by omega)
    rwa [JEq (pDiv1_pScale _ _ _),Jscale] at t

theorem unitIter (p : Int) (hs : 1 ≤ n) (f : Poly) (k : Nat) :
    ∃ q, Tracks p k q f ∧ ∀ x, eval (iterPoly (Fstep (p^n) f) k) x = x+p^n*eval q x := by
  obtain ⟨r,hr⟩ := iteration (p^n) f k
  obtain ⟨j,rfl⟩ : ∃ j, n = j+1 := ⟨n-1,by omega⟩
  let w := pAdd (pScale (p^j*pairs k) (star f f)) (pScale (p^j*p^(j+1)) r)
  refine ⟨_,trackErr p (k : Int) f w,fun x => ?_⟩
  rw [hr]
  simp only [w,eval_pAdd,eval_pScale,Int.pow_succ]
  grind only

theorem liftIter (hp : IsPrimeInt p) (hs : 1 ≤ n)
    (ok : 2 < p ∨ 2 ≤ n) (f : Poly) :
    ∃ q, Tracks p 1 q f ∧ ∀ x,
      eval (iterPoly (Fstep (p^n) f) p.toNat) x = x+p^(n+1)*eval q x := by
  have hp' := hp.1
  have cp : (p.toNat : Int) = p := by omega
  obtain ⟨r,hr⟩ := iteration (p^n) f p.toNat
  obtain ⟨j,rfl⟩ : ∃ j, n = j+1 := ⟨n-1,by omega⟩
  have e : p ∣ p^j*pairs p.toNat := by
    cases j with
    | zero =>
      rw [Int.pow_zero,Int.one_mul]
      have t := twicePairs p.toNat
      rw [cp] at t
      exact (hp.2 _ _ (show p ∣ 2*pairs p.toNat from ⟨_,t⟩)).resolve_left
        (smallUnit hp (by decide) (by omega))
    | succ j =>
      rw [Int.pow_succ]
      exact Int.dvd_mul_of_dvd_left (Int.dvd_mul_left _ _)
  obtain ⟨v,hv⟩ := e
  let w := pAdd (pScale v (star f f)) (pScale (p^j*p^j) r)
  refine ⟨_,trackErr p 1 f w,fun x => ?_⟩
  rw [hr,cp]
  simp only [w,eval_pAdd,eval_pScale,Int.pow_succ]
  grind only

/- The first doubling at step two changes the symbol. All subsequent prime lifts preserve it. -/
def initial (p : Int) (s e : Nat) (f : Poly) :=
  if p = 2 ∧ s = 1 ∧ e ≠ 0 then pAdd f (star f f) else f

def residue (p : Int) (s : Nat) : Tree → Poly
  | .leaf f _ e => initial p s e f
  | .fork l r => star (residue p s l) (residue p s r)

def weight (s : Nat) : Tree → Nat
  | .leaf _ _ e => s + e
  | .fork l r => weight s l + weight s r

def Valid (p : Int) : Tree → Prop
  | .leaf _ k _ => ¬p ∣ (k : Int)
  | .fork l r => Valid p l ∧ Valid p r

def Units : Tree → Prop
  | .leaf _ _ e => e = 0
  | .fork l r => Units l ∧ Units r

theorem powerIter (hp : IsPrimeInt p) (hs : 1 ≤ n) (f : Poly) (e : Nat) :
    ∃ q, Tracks p 1 q (initial p n e f) ∧
      PolyEq (iterPoly (Fstep (p^n) f) (p.toNat^e)) (Fstep (p^(n+e)) q) := by
  have hp' := hp.1
  induction e with
  | zero =>
    refine ⟨f,fun a i => by simp [initial]; exact C.rfl,fun x => ?_⟩
    simp [iterPoly]
  | succ e ih =>
    by_cases ok : 2 < p ∨ 2 ≤ n+e
    · obtain ⟨r,t,u⟩ := ih
      obtain ⟨q,hq,h⟩ := liftIter hp (show 1 ≤ n+e by omega) ok r
      refine ⟨q,fun a i => ?_,fun x => ?_⟩
      · have z : initial p n (e+1) f = initial p n e f := by
          unfold initial; split <;> split <;> first | rfl | omega
        rw [z]
        have k := hq a i
        rw [Int.one_mul] at k
        exact k.trans (t a i)
      · rw [Nat.pow_succ,← eval_iterPoly_mul,iterReplace u _ x,h]
        simp [Fstep,Nat.add_assoc]
    · have ep : p = 2 := by omega
      have en : n = 1 := by omega
      have ee : e = 0 := by omega
      subst p; subst n; subst e
      obtain ⟨r,hr⟩ := iteration 2 f 2
      let q := pAdd (pScale 1 (pAdd f (star f f))) (pScale 2 r)
      refine ⟨q,trackErr 2 1 _ r,fun x => ?_⟩
      change eval (iterPoly (Fstep (2^1) f) 2) x = eval (Fstep (2^(1+1)) q) x
      rw [Int.pow_one,hr]
      simp only [Fstep,q,eval_pAdd,eval_pScale,eval_cons,eval_nil,
        show pairs 2 = 1 by decide,show ((2 : Nat) : Int) = 2 by decide]
      grind only

theorem weightPos (hs : 1 ≤ n) (T : Tree) : 1 ≤ weight n T := by
  induction T with
  | leaf => simp only [weight]; omega
  | fork _ _ ih ik => rw [weight]; omega

theorem normal (hp : IsPrimeInt p) (hs : 1 ≤ n) (T : Tree) (ht : Valid p T) :
    ∃ c q, (¬p ∣ c) ∧ Tracks p c q (residue p n T) ∧
      PolyEq (Dstep p (p^n) T) (pScale (p^weight n T) q) := by
  induction T with
  | leaf f k e =>
    obtain ⟨r,t,u⟩ := powerIter hp hs f e
    obtain ⟨q,v,w⟩ := unitIter p (show 1 ≤ n+e by omega) r k
    refine ⟨k,q,ht,fun a i => ?_,fun x => ?_⟩
    · have z := t a i
      rw [Int.one_mul] at z
      exact (v a i).trans (C.rfl.mul z)
    · rw [Dstep,eval_pSub,leafLen,Nat.mul_comm,← eval_iterPoly_mul,
        iterReplace u _ x,w,weight,eval_pScale]
      simp; omega
  | fork l r il ir =>
    obtain ⟨a,f,hf,tf,uf⟩ := il ht.1
    obtain ⟨b,g,hg,tg,ug⟩ := ir ht.2
    let w := pScale (p^weight n r) g
    let z := pMul (pMul g g) (pTaylor2 w f)
    let q := pAdd (star f g) (pScale (p^weight n r) z)
    have dvd : p ∣ p^weight n r := by
      obtain ⟨i,hi⟩ : ∃ i, weight n r = i+1 :=
        ⟨weight n r - 1,by have := weightPos hs r; omega⟩
      rw [hi,Int.pow_succ]; exact Int.dvd_mul_left _ _
    refine ⟨a*b,q,unitMul hp hf hg,fun x i => ?_, fun x => ?_⟩
    · apply C.trans _ (trackStar tf tg x i)
      dsimp only [q]
      rw [Jadd,Jscale]
      exact C.trans (C.rfl.add (C.zero.mpr (Int.dvd_mul_of_dvd_left dvd))) (C.eq (Int.add_zero _))
    · rw [Dstep,eval_pSub,eval_pComp,eval_pAdd,ug x,uf,uf,
          eval_pScale,eval_pScale,weight,Int.pow_add,eval_pScale]
      rw [show eval [0,1] x = x by simp,← eval_pScale _ g,eval_pTaylor2 (pScale _ _) f]
      simp only [q,z,star,w,eval_pScale,eval_pMul,eval_pAdd]
      grind only

theorem regularResidue (T : Tree) (ok : 2 < p ∨ 2 ≤ n ∨ Units T) :
    residue p n T = symbol T := by
  induction T with
  | leaf f k e =>
    simp only [Units] at ok
    rw [residue,symbol,initial,ite_eq_right_iff]
    intro h; omega
  | fork l r il ir =>
    simp only [Units] at ok
    rw [residue,symbol,il (by exact ok.imp_right (Or.imp_right And.left)),
      ir (by exact ok.imp_right (Or.imp_right And.right))]

/-! Elimination in the last column of the Vandermonde matrix. -/

def pivots (x : Int) : List Int → Int
  | [] => 1
  | y :: ys => (y-x) * pivots x ys

def vand (x : Int) : List Int → Int
  | [] => 1
  | y :: ys => pivots x (y::ys) * vand y ys

def minor (x : Int) : List Int → (Int → Int) → Int
  | [], F => F x
  | y :: ys, F => pivots x (y::ys) * minor y ys (fun t => (F t - F x) / (t-x))

def diff (x : Int) : List Int → Poly → Int
  | [], f => eval f x
  | y :: ys, f => diff y ys (pDiv1 x f)

theorem pivotNonzero {xs : List Int} (h : a ∉ xs) : pivots a xs ≠ 0 := by
  induction xs with
  | nil => simp [pivots]
  | cons x xs ih =>
    simp only [List.mem_cons,not_or] at h
    rw [pivots]; exact Int.mul_ne_zero (by omega) (ih h.2)

theorem vandNonzero {xs : List Int} (h : (a::xs).Nodup) : vand a xs ≠ 0 := by
  induction xs generalizing a with
  | nil => simp [vand]
  | cons x xs ih =>
    obtain ⟨k,t⟩ := List.nodup_cons.mp h
    rw [vand]; exact Int.mul_ne_zero (pivotNonzero k) (ih t)

theorem factor {xs : List Int} {F : Int → Int} (h : (a::xs).Nodup)
    (e : ∀ x ∈ a::xs, F x = c * eval f x) :
    minor a xs F = vand a xs * (c * diff a xs f) := by
  induction xs generalizing a f F with
  | nil => simpa [minor,vand,diff] using e a (by simp)
  | cons x xs ih =>
    obtain ⟨k,t⟩ := List.nodup_cons.mp h
    rw [minor,vand,diff,Int.mul_assoc]
    apply congrArg (pivots a (x::xs) * ·)
    apply ih t
    intro y hy
    have ne : y-a ≠ 0 := by
      intro eq
      have eq' : y = a := by omega
      exact k (eq' ▸ hy)
    rw [e y (by simp [hy]),e a (by simp), ← Int.mul_sub,eval_pDiv1]
    exact Int.ediv_eq_of_eq_mul_left ne (by grind only)

theorem goodDiff (h : Good p d f) (a : Int) (xs : List Int) (l : xs.length = d) :
    ¬p ∣ diff a xs f := by
  subst d
  induction xs generalizing a f with
  | nil => exact h a
  | cons x xs ih => exact ih x (h a)

theorem fresh (hp : IsPrimeInt p) (a b : Int) : ∃ y, b < y ∧ C p a y := by
  let r : Int := (b-a).natAbs+1
  have h : 1*r ≤ p*r := Int.mul_le_mul_of_nonneg_right (by have := hp.1; omega) (by omega)
  exact ⟨a+p*r,by omega, -r, by grind only⟩

theorem goodOfDistinct (hp : IsPrimeInt p) (b : Int)
    (h : ∀ a xs, (xs : List Int).length = d → (a::xs).Nodup →
      (∀ x ∈ a::xs, b < x) → ¬p ∣ diff a xs f) : Good p d f := by
  induction d generalizing f b with
  | zero =>
    intro a
    obtain ⟨y,hy,k⟩ := fresh hp a b
    exact (C.mod.mpr (eval_mod_eq p f (C.mod.mp k))).nz
      (h y [] rfl (by simp) (by simpa))
  | succ d ih =>
    intro a
    obtain ⟨y,hy,k⟩ := fresh hp a b
    have l : Good p d (pDiv1 y f) := by
      apply ih y
      intro z xs hx hd hgt
      apply h y (z::xs) (by simp [hx])
      · exact List.nodup_cons.mpr ⟨fun e => Int.lt_irrefl _ (hgt _ e),hd⟩
      · intro x hx'
        rcases List.mem_cons.mp hx' with rfl|e
        · exact hy
        · exact Int.lt_trans hy (hgt _ e)
    apply goodMatch hp _ l
    intro x i _
    rw [Jswap,Jswap,slope_sym _ a x,slope_sym _ y x]
    exact C.mod.mpr (eval_mod_eq _ _ (C.mod.mp k))

def Exact (p : Int) (d n : Nat) (T : Tree) :=
  ∀ a xs, (xs : List Int).length = d → (a::xs).Nodup →
    ∃ z : Int, (¬p ∣ z) ∧ minor a xs (eval (Dstep p (p^n) T)) =
      vand a xs * (p^weight n T * z)

theorem exact_iff (hp : IsPrimeInt p) (hs : 1 ≤ n) (T : Tree) (ht : Valid p T) :
    Exact p d n T ↔ Good p d (residue p n T) := by
  obtain ⟨c,q,hc,t,u⟩ := normal hp hs T ht
  have e (a : Int) (xs : List Int) (h : (a::xs).Nodup) :=
    factor (c := p^weight n T) (f := q) (F := eval (Dstep p (p^n) T)) h
      (fun x _ => (u x).trans (eval_pScale _ _ _))
  rw [← trackGood hp t hc]
  constructor
  · intro k
    apply goodOfDistinct hp 0
    intro a xs l h _
    obtain ⟨z,hz,v⟩ := k a xs l h
    rw [e a xs h] at v
    have r := Int.eq_of_mul_eq_mul_left (vandNonzero h) v
    rw [Int.eq_of_mul_eq_mul_left
      (Int.pow_ne_zero (by have := hp.1; omega : p ≠ 0)) r]
    exact hz
  · intro k a xs l h
    exact ⟨_,goodDiff k a xs l,e _ _ h⟩

def TreeLaw (p : Int) (d n : Nat) (S : Poly → Prop) :=
  ∀ T, LeavesIn S T → Valid p T → Exact p d n T

theorem unitTest (hp : IsPrimeInt p) (hs : 1 ≤ n)
    (h : ∀ T, LeavesIn S T → Valid p T → Units T → Exact p d n T) : SymbolLaw p d S := by
  intro T ht
  suffices ∃ U, LeavesIn S U ∧ Valid p U ∧ Units U ∧ symbol U = symbol T by
    obtain ⟨U,hu,v,w,t⟩ := this
    rw [← t, ← regularResidue (p := p) (n := n) U (.inr (.inr w))]
    exact (exact_iff hp hs U v).mp (h U hu v w)
  induction T with
  | leaf f k e => exact ⟨.leaf f 1 0,ht,oneUnit hp,rfl,rfl⟩
  | fork l r il ir =>
    obtain ⟨U,hu,v,w,t⟩ := il ht.1
    obtain ⟨V,hv,y,z,s⟩ := ir ht.2
    exact ⟨.fork U V,⟨hu,hv⟩,⟨v,y⟩,⟨w,z⟩,by rw [symbol,symbol,t,s]⟩

theorem tree_symbol_iff (hp : IsPrimeInt p) (hs : 1 ≤ n) (ok : 2 < p ∨ 2 ≤ n) :
    TreeLaw p d n S ↔ SymbolLaw p d S := by
  refine ⟨fun h => unitTest hp hs (fun T t v _ => h T t v),fun h T t v => ?_⟩
  rw [exact_iff hp hs _ v,regularResidue T (ok.imp_right Or.inl)]
  exact h _ t

theorem tree_iff (hp : IsPrimeInt p) (hd : 3 ≤ d) (hs : 1 ≤ n) (ok : 2 < p ∨ 2 ≤ n) :
    TreeLaw p d n S ↔ JetTest p d S :=
  (tree_symbol_iff hp hs ok).trans (jets_iff hp hd)

theorem tree_probes_iff (hp : IsPrimeInt p) (hd : 3 ≤ d) (hs : 1 ≤ n) (ok : 2 < p ∨ 2 ≤ n) :
    TreeLaw p d n S ↔ Probes p d S :=
  (tree_symbol_iff hp hs ok).trans (finite_iff hp hd)

theorem primeTwo : IsPrimeInt 2 := by
  refine ⟨by decide,fun x y h => ?_⟩
  rw [Int.dvd_iff_emod_eq_zero,Int.mul_emod] at h
  by_cases u : 2 ∣ x
  · exact .inl u
  rw [show x%2 = 1 by omega,Int.one_mul,Int.emod_emod] at h
  exact .inr (Int.dvd_of_emod_eq_zero h)

/- The vanishing orders needed to propagate a failed doubling through either side of a fork. -/
def Silent (d : Nat) (S : Poly → Prop) (f : Poly) :=
  (∀ a, Match 2 a (d+1) f []) ∧ ∀ a, Active 2 S a → Match 2 a (d+2) f []

theorem silentSupported (h : Silent d S f) : Supported 2 S f := by
  intro a k
  exact False.elim (k (C.zero.mp (h.1 a 0 (by omega))))

theorem silentRight (h : Silent d S g) (f : Poly) : Silent d S (star f g) := by
  have t {a : Int} {n : Nat} (k : Match 2 a n g []) : Match 2 a n (star f g) [] := by
    intro i hi
    have v := (Match.refl (f := pDeriv f) |>.mul k) i hi
    have e : PolyEq (pMul (pDeriv f) []) [] := by intro x; simp
    exact v.trans (C.eq (JEq e))
  exact ⟨fun a => t (h.1 a),fun a ha => t (h.2 a ha)⟩

theorem silentLeft (pd : 2 ∣ (d : Int)) (h : Silent d S f)
    (k : Supported 2 S g) : Silent d S (star f g) := by
  have t (a : Int) (ha : Active 2 S a) : Match 2 a (d+2) (star f g) [] := by
    have v : Match 2 a (d+2) (pDeriv f) [] := by
      intro i hi
      by_cases l : i < d+1
      · exact (h.2 a ha).der i l
      rw [Jder,Jnil]
      apply C.zero.mpr
      exact Int.dvd_mul_of_dvd_left (by omega)
    exact v.mul (Match.refl (f := g))
  refine ⟨fun a => ?_, t⟩
  by_cases ha : Active 2 S a
  · exact (t a ha).cut (by omega)
  have z : 2 ∣ eval g a := Classical.byContradiction fun l => ha (k a l)
  intro i hi
  have v : Match 2 a i (pDeriv f) [0] := by
    intro j hj
    have u := (h.1 a).der j (by omega)
    have e : PolyEq (pDeriv []) [0] := by intro x; simp [pDeriv]
    exact u.trans (C.eq (JEq e))
  apply C.trans (mulEdge v g)
  rw [Jnil,Int.zero_mul,Int.zero_add]
  exact C.zero.mpr (Int.dvd_mul_of_dvd_right z)

theorem doubled (hd : 3 ≤ d) (h : Criterion 2 d S) (hf : S f) :
    Silent d S (pAdd f (star f f)) := by
  obtain ⟨pd,v⟩ := h f hf
  have k : Supported 2 S f := fun _ e => ⟨f,hf,e⟩
  obtain ⟨c,hc,l,r⟩ := transport primeTwo hd pd v k
  have t {a : Int} {n : Nat} (w : Match 2 a n (star f f) (pScale c f)) :
      Match 2 a n (pAdd f (star f f)) [] := by
    intro i hi
    rw [Jadd,Jnil]
    have u := w i hi
    rw [Jscale] at u
    apply C.trans (C.rfl.add u)
    rw [show ∀ x : Int, x+c*x = (1+c)*x from fun _ => by grind only]
    exact C.zero.mpr (Int.dvd_mul_of_dvd_left (by omega))
  exact ⟨fun a => t (l a),fun a ha => t (r a ha)⟩

theorem evenSilent (hd : 3 ≤ d) (h : Criterion 2 d S) (T : Tree) (ht : LeavesIn S T) :
    2 ∣ (d : Int) ∧ Supported 2 S (residue 2 1 T) ∧
      (¬Units T → Silent d S (residue 2 1 T)) := by
  induction T with
  | leaf f k e =>
    have pd := (h f ht).1
    by_cases z : e = 0
    · rw [residue,initial,ite_eq_right_of_eq_false _ _ (by simp [z])]
      exact ⟨pd,fun _ l => ⟨f,ht,l⟩,fun t => False.elim (t z)⟩
    · rw [residue,initial,ite_eq_left (show 2 = (2 : Int) ∧ (1 : Nat) = 1 ∧ e ≠ 0 from ⟨rfl,rfl,z⟩)]
      have u := doubled hd h (show S f from ht)
      exact ⟨pd,silentSupported u,fun _ => u⟩
  | fork l r il ir =>
    obtain ⟨pd,_,sl⟩ := il ht.1
    obtain ⟨_,k,sr⟩ := ir ht.2
    refine ⟨pd,fun a e => k a ?_,fun z => ?_⟩
    · rw [residue,star,eval_pMul] at e
      exact fun w => e (Int.dvd_mul_of_dvd_right w)
    by_cases u : Units r
    · exact silentLeft pd (sl (fun v => z ⟨v,u⟩)) k
    exact silentRight (sr u) _

theorem silentDiff (hp : IsPrimeInt p) (h : ∀ a, Match p a (d+1) f [])
    (a : Int) (xs : List Int) (l : xs.length = d) : p ∣ diff a xs f := by
  subst d
  induction xs generalizing f a with
  | nil => exact C.zero.mp (h a 0 (by simp))
  | cons x xs ih => exact ih x (fun y => (h y).quot hp (h a 0 (by omega)))

theorem dyadic_jump (hd : 3 ≤ d) (h : JetTest 2 d S) (T : Tree)
    (ht : LeavesIn S T) (v : Valid 2 T) (u : ¬Units T)
    (a : Int) (xs : List Int) (l : xs.length = d) (k : (a::xs).Nodup) :
    vand a xs * 2^(weight 1 T + 1) ∣ minor a xs (eval (Dstep 2 2 T)) := by
  have t := (differential_iff primeTwo hd).mp ((jets_iff primeTwo hd).mpr h)
  have z := ((evenSilent hd t T ht).2.2 u).1
  obtain ⟨c,q,_,r,w⟩ := normal primeTwo (n := 1) (by decide) T v
  have y (x : Int) : Match 2 x (d+1) q [] := by
    intro i hi
    have e := z x i hi
    rw [Jnil] at e ⊢
    exact (r x i).trans (C.zero.mpr (Int.dvd_mul_of_dvd_right (C.zero.mp e)))
  obtain ⟨b,hb⟩ := silentDiff primeTwo y a xs l
  rw [factor (c := 2^weight 1 T) (f := q) k (fun x _ =>
    by have e := w x; rw [Int.pow_one,eval_pScale] at e; exact e),hb,Int.pow_succ]
  exact ⟨b,by grind only⟩

theorem step_two_iff (hd : 3 ≤ d) (h : JetTest 2 d S) (T : Tree)
    (ht : LeavesIn S T) (v : Valid 2 T) : Exact 2 d 1 T ↔ Units T := by
  rw [exact_iff primeTwo (by decide) _ v]
  have l := (jets_iff primeTwo hd).mpr h
  constructor
  · intro k
    apply Classical.byContradiction
    intro z
    have e := (evenSilent hd ((differential_iff primeTwo hd).mp l) T ht).2.2 z
    have r := e.1 0 d (by omega)
    rw [Jnil] at r
    exact diag k 0 (C.zero.mp r)
  · intro u
    rw [regularResidue T (.inr (.inr u))]
    exact l T ht

theorem all_steps_iff (hp : IsPrimeInt p) (hd : 3 ≤ d) (hs : 1 ≤ n) :
    JetTest p d S ↔ ∀ T, LeavesIn S T → Valid p T →
      (Exact p d n T ↔ 2 < p ∨ 2 ≤ n ∨ Units T) := by
  constructor
  · intro h T ht v
    by_cases ok : 2 < p ∨ 2 ≤ n
    · exact iff_of_true ((tree_iff hp hd hs ok).mpr h T ht v) (ok.imp_right Or.inl)
    have hp' := hp.1
    have : p = 2 := by omega
    subst p
    have : n = 1 := by omega
    subst n
    simpa using step_two_iff hd h T ht v
  · intro k
    exact (jets_iff hp hd).mp (unitTest hp hs (fun T t v u => (k T t v).mpr (.inr (.inr u))))

/-! A finite test at each leaf, and an explicit witness at every permitted order. -/

def ResidueTest (p : Int) (d : Nat) (S : Poly → Prop) :=
  ∀ f, S f → p ∣ (d : Int) ∧ (¬ p ∣ J 0 d (core d f)) ∧
    ∃ c, ¬p ∣ c ∧ ∀ i : Fin p.toNat,
      let a : Int := i.val
      Match p a d f (core d f) ∧ (¬ p ∣ J a d f) ∧ Flat p a d f c ∧
        (Active p S a → Gap p a d (p.toNat-1) f)

theorem changePoint (k : C p a b) (h : Match p b n f g) : Match p a n f g :=
  fun i hi => (Jcong k f i).trans ((h i hi).trans (Jcong k.symm g i))

theorem residue_iff (hp : IsPrimeInt p) :
    JetTest p d S ↔ ResidueTest p d S := by
  constructor
  · intro h f hf
    obtain ⟨pd,⟨u,t,v⟩,⟨c,hc,l⟩,k⟩ := h f hf
    exact ⟨pd,u,c,hc,fun i => ⟨t _,v _,l _,k _⟩⟩
  · intro h f hf
    obtain ⟨pd,u,c,hc,t⟩ := h f hf
    have b (a : Int) := t (rep hp a)
    refine ⟨pd,⟨u,fun a => changePoint (repC hp a).symm (b a).1,
      fun a => (Jcong (repC hp a).symm _ _).nz (b a).2.1⟩,
      ⟨c,hc,fun a => changePoint (repC hp a).symm (b a).2.2.1⟩,?_⟩
    intro a ha i hi il
    obtain ⟨g,hg,hga⟩ := ha
    have k := repC hp a
    have r : Active p S ((rep hp a).val : Int) :=
      ⟨g,hg,(Jcong k g 0).nz hga⟩
    exact C.zero.mp ((Jcong k.symm f _).trans (C.zero.mpr ((b a).2.2.2 r i hi il)))

theorem classification (hp : IsPrimeInt p) (hd : 3 ≤ d) (hs : 1 ≤ n) :
    ResidueTest p d S ↔ ∀ T, LeavesIn S T → Valid p T →
      (Exact p d n T ↔ 2 < p ∨ 2 ≤ n ∨ Units T) :=
  (residue_iff hp).symm.trans (all_steps_iff hp hd hs)

def monomial : Nat → Poly
  | 0 => [1]
  | n+1 => 0 :: monomial n

def witness (d : Nat) := pAdd [0,1] (monomial d)

theorem monomialLength (n : Nat) : (monomial n).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [monomial,ih]

theorem monomialTop (n : Nat) : J 0 n (monomial n) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [monomial,Jlinear,ih]; simp

theorem monomialDer (n : Nat) :
    PolyEq (pDeriv (monomial (n+1))) (pScale (↑n+1) (monomial n)) := by
  induction n with
  | zero => intro x; simp [monomial,pDeriv]
  | succ n ih =>
    intro x
    rw [monomial,pDeriv,eval_pAdd,eval_cons,ih x,eval_pScale,eval_pScale,
      monomial,eval_cons,Int.natCast_succ]
    grind only

theorem witnessHigh (hd : 3 ≤ d) (a : Int) (i : Nat) (hi : d < i) :
    J a i (witness d) = 0 := by
  rw [witness,Jadd,finiteJ [0,1] _ i (by simp; omega),
    finiteJ (monomial d) _ i (by rw [monomialLength]; omega),Int.add_zero]

theorem witnessTest (hp : IsPrimeInt p) (hd : 3 ≤ d) (pd : p ∣ (d : Int)) :
    JetTest p d (fun f => f = witness d) := by
  intro f hf
  change f = witness d at hf
  subst f
  refine ⟨pd,(leaf_iff hp (by omega)).mp ?_,⟨1,oneUnit hp,?_⟩,?_⟩
  · apply lowGood
    · intro i hi; rw [witnessHigh hd 0 i (by omega)]; simp
    · rw [witness,Jadd,finiteJ [0,1] _ d (by simp; omega),monomialTop,Int.zero_add]
      exact oneUnit hp
  · intro a i _
    cases d with
    | zero => omega
    | succ d =>
      have e : PolyEq (pDeriv (witness (d+1)))
          (pAdd [1] (pScale (↑d+1) (monomial d))) := by
        intro x
        rw [witness,eval_pDeriv_pAdd,monomialDer d x,eval_pAdd]
        simp [pDeriv]
      rw [JEq e,Jadd,Jscale,← Int.natCast_succ]
      exact C.trans (C.rfl.add (C.zero.mpr (Int.dvd_mul_of_dvd_left pd)))
        (C.eq (Int.add_zero _))
  · intro a _ i hi _
    rw [witnessHigh hd a (d+i) (by omega)]
    simp

theorem existence_iff (hp : IsPrimeInt p) (hd : 3 ≤ d) (hs : 1 ≤ n) (ok : 2 < p ∨ 2 ≤ n) :
    (∃ f, TreeLaw p d n (fun g => g = f)) ↔ p ∣ (d : Int) := by
  constructor
  · rintro ⟨f,h⟩
    exact ((tree_iff hp hd hs ok).mp h f rfl).1
  · intro pd
    exact ⟨witness d,(tree_iff hp hd hs ok).mpr (witnessTest hp hd pd)⟩

theorem two_tree_obstruction (hp : IsPrimeInt p) (hd : 3 ≤ d) (hs : 1 ≤ n)
    (pd : ¬p ∣ (d : Int)) (f : Poly) :
    let L := Tree.leaf f 1 0
    ¬ (Exact p d n L ∧ Exact p d n (.fork L L)) := by
  intro L k
  have v : Valid p L := oneUnit hp
  have t := (exact_iff hp hs L v).mp k.1
  have u := (exact_iff hp hs (.fork L L) ⟨v,v⟩).mp k.2
  exact pd (flatBase hp hd t t u).1

/- With unrestricted counts and a nonempty alphabet, these are precisely the possible orders and steps. -/
theorem universal_existence (hp : IsPrimeInt p) (hd : 3 ≤ d) (hs : 1 ≤ n) :
    (∃ f, TreeLaw p d n (fun g => g = f)) ↔
      p ∣ (d : Int) ∧ (2 < p ∨ 2 ≤ n) := by
  by_cases ok : 2 < p ∨ 2 ≤ n
  · exact (existence_iff hp hd hs ok).trans ⟨fun t => ⟨t,ok⟩,And.left⟩
  have h := hp.1
  have : p = 2 := by omega
  subst p
  have : n = 1 := by omega
  subst n
  constructor
  · rintro ⟨f,k⟩
    have t := (jets_iff hp hd).mp (unitTest hp hs (fun T ht v _ => k T ht v))
    have u := (step_two_iff hd t (.leaf f 1 1) rfl (oneUnit hp)).mp (k _ rfl (oneUnit hp))
    exact False.elim (Nat.noConfusion (show 1 = (0 : Nat) from u))
  · exact fun t => False.elim (ok t.2)

end Rigidity
