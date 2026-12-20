prelude
import Circle

namespace Census
open Lean.Grind Std Circle
variable {K : Type} [CommRing K]

abbrev C (K : Type) := K × K

def times (z w : C K) : C K := (z.1*w.1-z.2*w.2,z.1*w.2+z.2*w.1)
def sub (z w : C K) : C K := (z.1-w.1,z.2-w.2)
def block (t : K) (z : C K) : C K :=
  (z.1^2-z.2^2-2*t*z.1+4,2*(z.1-t)*z.2)

def product (z : C K) : List K → C K
  | [] => (1,0)
  | t::ts => times (block t z) (product z ts)

def linear (z : C K) : List (C K) → C K
  | [] => (1,0)
  | w::ws => times (sub z w) (linear z ws)

/-- One entry for each linear factor, retaining coincident entries. -/
inductive Registers : List K → List (C K) → Prop
  | nil : Registers [] []
  | pair {t x y u v ts ws} : Split t x y u v → Registers ts ws →
      Registers (t::ts) ((x,y)::(u,v)::ws)

theorem degree {ts : List K} {ws} (h : Registers ts ws) : ws.length = 2*ts.length := by
  induction h with
  | nil => rfl
  | pair _ _ ih => simp only [List.length_cons]; omega

theorem factorization {ts : List K} {ws} (h : Registers ts ws) (z : C K) :
    product z ts = linear z ws := by
  induction h with
  | nil => rfl
  | @pair t x y u v ts ws hs _ ih =>
    obtain ⟨ha,hb,hc,hd,_⟩ := hs
    rw [product, ih, linear, linear]
    have he : block t z = times (sub z (x,y)) (sub z (u,v)) := by
      simp only [block,times,sub,Prod.mk.injEq]
      grind
    rw [he]
    simp only [times,Prod.mk.injEq]
    grind

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem complete (rad : HasRadicals K) (ts : List K) : ∃ ws, Registers ts ws := by
  induction ts with
  | nil => exact ⟨[],.nil⟩
  | cons t ts ih =>
    obtain ⟨ws,h⟩ := ih
    obtain ⟨x,y,u,v,hp⟩ := splitting rad t
    exact ⟨_,.pair hp h⟩

theorem no_zero_divisors (z w : C K) :
    times z w = (0,0) ↔ z = (0,0) ∨ w = (0,0) := by
  obtain ⟨x,y⟩ := z
  obtain ⟨u,v⟩ := w
  simp only [times,Prod.mk.injEq]
  constructor
  · rintro ⟨hr,hi⟩
    have hz : (x^2+y^2)*(u^2+v^2) = 0 := by grind
    have aux : ∀ a b : K, a^2+b^2 = 0 → a = 0 ∧ b = 0 := by
      intro a b he
      have := OrderedRing.sq_nonneg (a:=a)
      have := OrderedRing.sq_nonneg (a:=b)
      have := square_fibre (show a^2 = (0:K)^2 by grind)
      have := square_fibre (show b^2 = (0:K)^2 by grind)
      grind
    exact (zero_product hz).imp (aux x y) (aux u v)
  · grind

theorem roots {ts : List K} {ws} (h : Registers ts ws) (z : C K) :
    product z ts = (0,0) ↔ z ∈ ws := by
  rw [factorization h]
  clear h
  induction ws with
  | nil => simp only [linear,Prod.mk.injEq,List.not_mem_nil]; grind
  | cons w ws ih =>
    rw [linear,no_zero_divisors,ih,List.mem_cons]
    have : sub z w = (0,0) ↔ z = w := by
      cases z
      cases w
      simp only [sub,Prod.mk.injEq]
      grind
    rw [this]

def bad [DecidableLE K] : List K → Nat
  | [] => 0
  | t::ts => (if t^2 ≤ 4 then 0 else 1) + bad ts

def off [DecidableEq K] : List (C K) → Nat
  | [] => 0
  | z::zs => (if z.1^2+z.2^2 = 4 then 0 else 1) + off zs

variable [DecidableEq K] [DecidableLE K]

theorem pair_law {ts : List K} {ws} (h : Registers ts ws) : off ws = 2*bad ts := by
  induction h with
  | nil => rfl
  | @pair t x y u v ts ws hs _ ih =>
    obtain ⟨_,_,_,_,he⟩ := hs
    have hx := (root_iff_psd ((he x y).mpr (.inl ⟨rfl,rfl⟩))).trans (discriminant t)
    have hu := (root_iff_psd ((he u v).mpr (.inr ⟨rfl,rfl⟩))).trans (discriminant t)
    unfold UnitRoot at hx hu
    simp only [off,bad,hx,hu,ih]
    split <;> omega

omit [DecidableLE K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem exhaustion (ws : List (C K)) :
    off ws = 0 ↔ ∀ z ∈ ws, UnitRoot z.1 z.2 := by
  induction ws with
  | nil => simp [off]
  | cons z zs ih =>
    rw [off,List.forall_mem_cons, ← ih]
    unfold UnitRoot
    by_cases he : z.1^2+z.2^2 = 4 <;> simp [he]

theorem conservation {ts : List K} {ws} (h : Registers ts ws) :
    off ws ≤ 1 ↔ ∀ z, product z ts = (0,0) → UnitRoot z.1 z.2 := by
  simp only [roots h, ← exhaustion]
  have := pair_law h
  omega

theorem transfer {ts ts' : List K} {ws ws'} (h : Registers ts ws)
    (h' : Registers ts' ws') (same : ts.length = ts'.length) (input : off ws = 0) :
    ws'.length = ws.length ∧ (off ws' = off ws ↔ bad ts' = 0) := by
  rw [degree h,degree h',same,pair_law h',input]
  omega

theorem one_missed {ts : List K} {ws} (h : Registers ts ws)
    (certified : Nat) (sound : certified + off ws ≤ ws.length)
    (enough : 2*ts.length ≤ certified + 1) :
    ∀ z, product z ts = (0,0) → UnitRoot z.1 z.2 := by
  apply (conservation h).mp
  rw [degree h] at sound
  omega

end Census

#print axioms Census.degree
#print axioms Census.factorization
#print axioms Census.complete
#print axioms Census.no_zero_divisors
#print axioms Census.roots
#print axioms Census.pair_law
#print axioms Census.exhaustion
#print axioms Census.conservation
#print axioms Census.transfer
#print axioms Census.one_missed
