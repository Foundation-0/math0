import Records.Hamming
namespace Bounds

/- Four counts refer respectively to 11, 00, 10, 01. Only the location
of the symbol 1 matters to these kernels. -/
abbrev Tag := Bool × Bool
def tag (i j : Nat) (c : Col) : Tag := (c i == 1, c j == 1)
def num (cs : List Col) (i j : Nat) (t : Tag) :=
  cs.countP (fun c => tag i j c == t)

def J : Nat → Nat → Nat → Nat → Nat → Int
  | 0, _, _, _, _ => 1
  | k+1, a, z, b, c => (a:Int)*z * J k (a-1) (z-1) b c -
    (b:Int)*c * J k a z (b-1) (c-1)

def evalJ (k : Nat) (f : Tag → Nat) :=
  J k (f (true,true)) (f (false,false)) (f (true,false)) (f (false,true))
def JJ (k : Nat) (cs : List Col) : Mat := fun i j => evalJ k (num cs i j)

def omitTag (f : Tag → Nat) (t : Tag) := fun u => f u - if t == u then 1 else 0

theorem pickTag (cs : List Col) (i j : Nat) (t : Tag) (F : (Tag → Nat) → Int) :
    S (pick cs) (fun p => ind (tag i j p.1 == t) * F (num p.2 i j)) =
    (num cs i j t : Int) * F (omitTag (num cs i j) t) := by
  unfold num
  rw [← sInd,← psum cs]
  apply sc
  intro p hp
  by_cases e : tag i j p.1 = t
  · congr 2
    funext u
    rw [counts hp, e]
    rfl
  · simp [ind,e]

theorem pairTag (cs : List Col) (i j k : Nat) (t u : Tag) (h : t ≠ u) :
    S (pick cs) (fun p => S (pick p.2) fun r =>
      ind (tag i j p.1 == t) * ind (tag i j r.1 == u) * JJ k r.2 i j) =
    (num cs i j t : Int) * num cs i j u *
      evalJ k (omitTag (omitTag (num cs i j) t) u) := by
  simp only [Int.mul_assoc, JJ, sscale, pickTag]
  rw [pickTag cs i j t (fun f => (f u : Int) * evalJ k (omitTag f u))]
  simp [omitTag,h]

def diff (x y : Col) : Vec := fun i => ind (x i == 1) - ind (y i == 1)

theorem expandDiff (x y : Col) (i j : Nat) :
    diff x y i * diff x y j =
    ind (tag i j x == (true,true)) * ind (tag i j y == (false,false)) +
    ind (tag i j x == (false,false)) * ind (tag i j y == (true,true)) -
    ind (tag i j x == (true,false)) * ind (tag i j y == (false,true)) -
    ind (tag i j x == (false,true)) * ind (tag i j y == (true,false)) := by
  unfold diff tag
  cases x i == 1 <;> cases x j == 1 <;> cases y i == 1 <;> cases y j == 1 <;> decide

theorem stepJ (cs : List Col) (i j k : Nat) :
    2 * JJ (k+1) cs i j =
    S (pick cs) (fun p => S (pick p.2) fun r =>
      (diff p.1 r.1 i * diff p.1 r.1 j) * JJ k r.2 i j) := by
  simp only [expandDiff,Int.sub_mul,Int.add_mul,sminus,splus]
  rw [pairTag _ _ _ _ _ _ (by decide), pairTag _ _ _ _ _ _ (by decide),
      pairTag _ _ _ _ _ _ (by decide), pairTag _ _ _ _ _ _ (by decide)]
  simp [JJ,evalJ,J,omitTag]
  <;> grind

theorem unpos {xs : List α} {f : α → Int} (h : ∀ i ∈ xs, 0 ≤ f i) :
    0 ≤ S xs f := by
  have hz : S xs (fun _ => 0) = 0 := by simp [sconst]
  exact hz ▸ sm (f := fun _ => 0) h

theorem jpos (k : Nat) (L : List Nat) (a : Vec) (cs : List Col) :
    0 ≤ E L a (JJ k cs) := by
  induction k generalizing a cs with
  | zero =>
    change 0 ≤ E L a (fun _ _ => 1)
    rw [eone]
    have ht := tangent (S L a) 0
    have hu := tangent (S L a) (-1)
    omega
  | succ k ih =>
    suffices 0 ≤ 2 * E L a (JJ (k+1) cs) by omega
    rw [← escale,ec (fun i _ j _ => stepJ cs i j k), esum]
    apply unpos
    intro p _
    rw [esum]
    apply unpos
    intro r _
    rw [eprod]
    exact ih _ _

def contain (k : Nat) (cs : List Col) : Mat :=
  fun i j => fall (num cs i j (true,true)) k

theorem containStep (cs : List Col) (i j k : Nat) :
    contain (k+1) cs i j = S (pick cs) (fun p =>
      (hit p.1 1 i * hit p.1 1 j) * contain k p.2 i j) := by
  unfold contain num
  rw [fallStep]
  apply sc
  intro p _
  unfold hit tag
  cases p.1 i == 1 <;> cases p.1 j == 1 <;> simp [ind]

theorem containMass (k : Nat) (L : List Nat) (a : Vec) (cs : List Col) :
    S (pick cs) (fun p => S L fun i => (a i * hit p.1 1 i) * fall (wt p.2 i) k) =
    S L (fun i => a i * fall (wt cs i) (k+1)) := by
  rw [swap]
  apply sc
  intro i _
  unfold wt hit
  simp only [Int.mul_assoc,sscale,fallStep]

theorem incidence (k : Nat) (L : List Nat) (a : Vec) (t : Int) (cs : List Col) :
    (2*t+1)*S L (fun i => a i * fall (wt cs i) k) - fall cs.length k*t*(t+1)
      ≤ E L a (contain k cs) := by
  induction k generalizing cs a with
  | zero =>
    change _ ≤ E L a (fun _ _ => 1)
    rw [eone]
    simpa [fall] using tangent (S L a) t
  | succ k ih =>
    rw [ec (fun i _ j _ => containStep cs i j k),esum,← containMass]
    have h : fall cs.length (k+1)*t*(t+1) =
        S (pick cs) (fun p => fall p.2.length k*t*(t+1)) := by
      rw [fall, Int.mul_assoc, Int.mul_assoc (cs.length : Int),← plen,← sconst]
      exact sc fun p hp => by rw [restLen hp,plen,Int.mul_assoc]
    rw [h,← sscale,← sminus]
    apply sm
    intro p _
    rw [eprod]
    exact ih _ _

theorem four (cs : List Col) (i j : Nat) (hi : ∀ c ∈ cs, c i < 2)
    (hj : ∀ c ∈ cs, c j < 2) :
    let f := num cs i j
    f (true,true) + f (true,false) = wt cs i ∧
    f (true,true) + f (false,true) = wt cs j ∧
    f (true,false) + f (false,true) = dist cs i j ∧
    f (true,true) + f (false,false) + f (true,false) + f (false,true) = cs.length := by
  simp only [num,tag,wt,dist]
  induction cs with
  | nil => simp
  | cons c cs ih =>
    specialize ih (fun r hr => hi r (by simp [hr])) (fun r hr => hj r (by simp [hr]))
    have h1 := hi c (by simp)
    have h2 := hj c (by simp)
    rcases (show c i = 0 ∨ c i = 1 by omega) with h|h <;>
      rcases (show c j = 0 ∨ c j = 1 by omega) with g|g <;>
      simp only [List.countP_cons,List.length_cons,h,g] <;> simp <;> omega
end Bounds
