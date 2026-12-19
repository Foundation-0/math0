import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Peel
abbrev Poly := List ℤ

def ev (q : ℝ) : Poly → ℝ
  | [] => 0
  | a :: p => a + q * ev q p

def plus : Poly → Poly → Poly
  | [], v => v
  | a::p, [] => a::p
  | a::p,b::r => (a+b)::plus p r

theorem ev_plus (q : ℝ) (p r : Poly) : ev q (plus p r) = ev q p + ev q r := by
  induction p generalizing r with
  | nil => simp [ev, plus]
  | cons a p ih =>
    cases r with
    | nil => simp [ev, plus]
    | cons b r => simp only [plus,ev,ih,Int.cast_add]; ring

theorem ev_neg (q : ℝ) (p : Poly) : ev q (p.map Neg.neg) = -ev q p := by
  induction p with
  | nil => simp [ev]
  | cons a p ih => simp only [List.map_cons,ev,ih,Int.cast_neg]; ring

def low : Poly → ℤ
  | [] => 0
  | a::p => let b := low p
            a * 1000^(p.length + 1) + (if b < 0 then 1077 else 1075) * b

theorem low_le (q : ℝ) (l : 1075 ≤ 1000*q) (u : 1000*q ≤ 1077) (p : Poly) :
    (low p : ℝ) ≤ 1000^p.length * ev q p := by
  have hq : 0 ≤ q := by linarith
  induction p with
  | nil => simp [ev,low]
  | cons a p ih =>
    have h := mul_le_mul_of_nonneg_left ih (show 0 ≤ 1000*q by positivity)
    have k : (↑(if low p < 0 then (1077 : ℤ) else 1075) : ℝ) * low p ≤ 1000*q * low p := by
      split
      · rename_i hn
        norm_num
        exact mul_le_mul_of_nonpos_right u (by exact_mod_cast hn.le)
      · rename_i hn
        norm_num
        exact mul_le_mul_of_nonneg_right l (by exact_mod_cast le_of_not_gt hn)
    simp only [low,ev,List.length_cons,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
    rw [pow_succ]
    linarith only [k.trans h]

def below (p r : Poly) := decide (0 ≤ low (plus r (p.map Neg.neg)))

theorem below_sound {q : ℝ} (l : 1075 ≤ 1000*q) (u : 1000*q ≤ 1077) {p r : Poly}
    (h : below p r = true) : ev q p ≤ ev q r := by
  have k := low_le q l u (plus r (p.map Neg.neg))
  have hv : 0 ≤ (low (plus r (p.map Neg.neg)) : ℝ) := by
    exact_mod_cast (of_decide_eq_true h : 0 ≤ low (plus r (p.map Neg.neg)))
  rw [ev_plus, ev_neg] at k
  have := nonneg_of_mul_nonneg_right (hv.trans k) (by positivity)
  linarith

def A : Poly := [4,3,6,6,6,3]
def B : Poly := [0,4,3,3,7,3]
def C : Poly := [0,0,4,-2,4,2]
def D : Poly := [0,0,2,0,2,2]
def E : Poly := [0,0,2,-2,2]

def score (x y z : ℕ) : Poly :=
  plus (if x == 0 then A else []) <|
  plus (if x == y then B else []) <|
  plus (if x == z then C else []) <|
  plus (if x == y+z then D else []) <|
  plus (if x+z == y then E else []) (if x+y == z then D else [])

abbrev Row := ℕ × ℕ × Poly
abbrev Table := List Row

def step (t : Table) (xs : List ℕ) (v : Table) : Bool :=
  t.all fun (y,z,p) => xs.all fun x => v.any fun (a,b,s) =>
    (a == x && b == y) && below s (plus (0::p) (score x y z))

def nextCost (q : ℝ) (x y z : ℕ) (v : ℝ) := q*v + ev q (score x y z)

theorem transition {q : ℝ} (l : 1075 ≤ 1000*q) (u : 1000*q ≤ 1077)
    {t v : Table} {xs : List ℕ} (h : step t xs v = true)
    {x y z : ℕ} {p : Poly} (hp : (y,z,p) ∈ t) (hx : x ∈ xs) :
    ∃ s, (x,y,s) ∈ v ∧ ev q s ≤ nextCost q x y z (ev q p) := by
  obtain ⟨⟨a,b,s⟩,hs,hk⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp h _ hp) x hx)
  simp only [Bool.and_eq_true, beq_iff_eq] at hk
  obtain ⟨⟨rfl,rfl⟩,hk⟩ := hk
  exact ⟨s,hs,by simpa [ev_plus,ev,nextCost] using below_sound l u hk⟩

/-- Fold from the prime's first occurrence, recording the last two labels. -/
inductive Trace (q : ℝ) : List (List ℕ) → ℕ → ℕ → ℝ → ℝ → Prop
  | done {y z w} : Trace q [] y z w w
  | more {x y z w s xs rest} (hx : x ∈ xs)
      (tail : Trace q rest x y (nextCost q x y z w) s) :
      Trace q (xs::rest) y z w s

def valid (goal : Poly) : List (List ℕ) → Table → List Table → Bool
  | [],t,[] => t.all fun r => below goal r.2.2
  | xs::rest,t,v::vs => step t xs v && valid goal rest v vs
  | _,_,_ => false

theorem valid_sound {q : ℝ} (l : 1075 ≤ 1000*q) (u : 1000*q ≤ 1077)
    {r : Poly} {seq : List (List ℕ)} {y z : ℕ} {w s : ℝ}
    (tr : Trace q seq y z w s) {t : Table} {ts : List Table} {p : Poly}
    (hv : valid r seq t ts = true) (hp : (y,z,p) ∈ t) (hw : ev q p ≤ w) : ev q r ≤ s := by
  induction tr generalizing t ts p with
  | done =>
    cases ts with
    | cons => simp [valid] at hv
    | nil => exact (below_sound l u (List.all_eq_true.mp hv _ hp)).trans hw
  | @more x y z w s xs rest hx _ ih =>
    cases ts with
    | nil => simp [valid] at hv
    | cons v vs =>
      simp only [valid, Bool.and_eq_true] at hv
      obtain ⟨a,b⟩ := hv
      obtain ⟨m,hm,le⟩ := transition l u a hp hx
      exact ih b hm (le.trans (add_le_add_left_or_right hw))
where
  add_le_add_left_or_right {a b : ℝ} (hab : a ≤ b) {x y z : ℕ} :
      nextCost q x y z a ≤ nextCost q x y z b := by
    exact add_le_add_left (mul_le_mul_of_nonneg_left hab (by linarith : 0 ≤ q)) _

def phases (b d : ℕ) := List.replicate b [0,2] ++ List.replicate d [0,1,2,3]
def init : Table := [(0,0,[])]

theorem start {q s : ℝ} {b d : ℕ} {r : Poly} (ts : List Table)
    (ok : valid r (phases b d) init ts = true)
    (l : 1075 ≤ 1000*q) (u : 1000*q ≤ 1077)
    (tr : Trace q (phases b d) 0 0 0 s) : ev q r ≤ s :=
  valid_sound l u tr ok (show (0,0,[]) ∈ init by decide) (by simp [ev])

end Peel
