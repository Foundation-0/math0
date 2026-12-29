import Init

/-! Rows are indexed by a finite list of distinct natural numbers.
A column assigns one symbol to each row. Columns can repeat. -/
namespace Bounds
abbrev Col := Nat → Nat
abbrev Mat := Nat → Nat → Int
abbrev Vec := Nat → Int

def S {α : Type} (xs : List α) (f : α → Int) := (xs.map f).sum
variable {α β : Type}

@[simp] theorem snil (f : α → Int) : S [] f = 0 := rfl
@[simp] theorem scons (x : α) (xs : List α) (f : α → Int) :
    S (x::xs) f = f x + S xs f := rfl

theorem sc {xs : List α} {f g : α → Int} (h : ∀ i ∈ xs, f i = g i) :
    S xs f = S xs g := by
  unfold S
  rw [List.map_congr_left h]

theorem sm {xs : List α} {f g : α → Int} (h : ∀ i ∈ xs, f i ≤ g i) :
    S xs f ≤ S xs g := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons x xs ih =>
    exact Int.add_le_add (h x (by simp)) (ih fun i hi => h i (by simp [hi]))

theorem sconst (xs : List α) (b : Int) : S xs (fun _ => b) = xs.length * b := by
  induction xs <;> simp_all [Int.add_mul,Int.add_comm]

theorem splus (xs : List α) (f g : α → Int) :
    S xs (fun i => f i + g i) = S xs f + S xs g := by
  induction xs <;> simp_all <;> omega
theorem sminus (xs : List α) (f g : α → Int) :
    S xs (fun i => f i - g i) = S xs f - S xs g := by
  induction xs <;> simp_all <;> omega
theorem sscale (xs : List α) (b : Int) (f : α → Int) :
    S xs (fun i => b * f i) = b * S xs f := by
  induction xs <;> simp_all [Int.mul_add]
theorem swap (xs : List α) (ys : List β) (f : α → β → Int) :
    S xs (fun i => S ys (f i)) = S ys (fun j => S xs (fun i => f i j)) := by
  induction xs <;> simp_all [splus, sconst]

def E (L : List Nat) (a : Vec) (F : Mat) :=
  S L fun i => S L fun j => (a i * a j) * F i j

theorem ec {L : List Nat} {a : Vec} {F G : Mat} (h : ∀ i ∈ L, ∀ j ∈ L, F i j = G i j) :
    E L a F = E L a G := by
  exact sc fun i hi => sc fun j hj => congrArg (_ * ·) (h i hi j hj)

theorem eone (L : List Nat) (a : Vec) :
    E L a (fun _ _ => 1) = S L a * S L a := by
  simp only [E, Int.mul_one, sscale]
  conv => lhs; arg 2; ext i; rw [Int.mul_comm]
  rw [sscale]

theorem esum (L : List Nat) (a : Vec) (xs : List α) (F : α → Mat) :
    E L a (fun i j => S xs fun x => F x i j) = S xs (fun x => E L a (F x)) := by
  unfold E
  rw [swap xs L]
  apply sc
  intro i _
  rw [swap xs L]
  simp only [sscale]

theorem eprod (L : List Nat) (a b : Vec) (F : Mat) :
    E L a (fun i j => (b i * b j) * F i j) = E L (fun i => a i * b i) F := by
  apply sc
  intro i _
  apply sc
  intro j _
  dsimp
  grind

theorem escale (L : List Nat) (a : Vec) (b : Int) (F : Mat) :
    E L a (fun i j => b * F i j) = b * E L a F := by
  unfold E
  rw [← sscale]
  apply sc
  intro i _
  rw [← sscale]
  apply sc
  intro j _
  dsimp
  grind

theorem eplus (L : List Nat) (a : Vec) (F G : Mat) :
    E L a (fun i j => F i j + G i j) = E L a F + E L a G := by
  simp only [E, Int.mul_add, splus]

def one : Vec := fun _ => 1

def pick : List α → List (α × List α)
  | [] => []
  | x::xs => (x,xs) :: (pick xs).map (fun p => (p.1,x::p.2))

theorem plen (xs : List α) : (pick xs).length = xs.length := by
  induction xs <;> simp_all [pick]

theorem permPick {xs : List α} {p : α × List α} (h : p ∈ pick xs) :
    xs.Perm (p.1 :: p.2) := by
  induction xs generalizing p with
  | nil => simp [pick] at h
  | cons x xs ih =>
    simp only [pick,List.mem_cons,List.mem_map] at h
    rcases h with rfl | ⟨u,hu,rfl⟩
    · exact List.Perm.refl _
    · exact (List.Perm.cons x (ih hu)).trans (List.Perm.swap _ _ _)

theorem counts {xs : List α} {p : α × List α} (h : p ∈ pick xs) (f : α → Bool) :
    p.2.countP f = xs.countP f - (if f p.1 then 1 else 0) := by
  rw [List.Perm.countP_eq f (permPick h),List.countP_cons]
  omega

theorem psum (xs : List α) (f : α → Int) :
    S (pick xs) (fun p => f p.1) = S xs f := by
  unfold S
  induction xs <;> simp_all [pick,List.map_map,Function.comp_def]

def ind (p : Bool) : Int := if p then 1 else 0

theorem sInd (xs : List α) (f : α → Bool) (t : Int) :
    S xs (fun i => ind (f i) * t) = xs.countP f * t := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [scons, ih,List.countP_cons]
    cases hx : f x <;> simp [ind,Int.add_mul,Int.add_comm]

theorem tangent (b t : Int) : (2*t+1)*b-t*(t+1) ≤ b*b := by
  have h : 0 ≤ (b-t)*(b-t-1) := by
    by_cases h : b ≤ t
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact Int.mul_nonneg (by omega) (by omega)
  grind

def fall (n : Nat) : Nat → Int
  | 0 => 1
  | k+1 => (n : Int) * fall (n-1) k

def ok (q : Nat) (L : List Nat) (cs : List Col) :=
  ∀ c ∈ cs, ∀ i ∈ L, c i < q

theorem picked {q L cs p} (h : ok q L cs) (hp : p ∈ pick cs) :
    (∀ i ∈ L, p.1 i < q) ∧ ok q L p.2 := by
  have g := fun c hc => h c ((permPick hp).mem_iff.mpr hc)
  exact ⟨g _ (by simp),fun c hc => g c (by simp [hc])⟩

def agree (cs : List Col) (i j : Nat) := cs.countP fun c => c i == c j
def dist (cs : List Col) (i j : Nat) := cs.countP fun c => c i != c j
def wt (cs : List Col) (i : Nat) := cs.countP fun c => c i == 1

theorem total (cs : List Col) (i j : Nat) :
    agree cs i j + dist cs i j = cs.length := by
  unfold agree dist
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [bne] at ih
    simp only [List.countP_cons,List.length_cons,bne]
    cases h : c i == c j <;> simp <;> omega

theorem selfDist (cs : List Col) (i : Nat) : dist cs i i = 0 := by
  unfold dist
  induction cs <;> simp_all

def Code (q n d w : Nat) (L : List Nat) (cs : List Col) : Prop :=
  cs.length = n ∧ ok q L cs ∧ L.Nodup ∧
  (∀ i ∈ L, ∀ j ∈ L, i ≠ j → d ≤ dist cs i j) ∧
  (w ≠ 0 → ∀ i ∈ L, wt cs i = w)

def Bound (q n d w b : Nat) : Prop :=
  ∀ L cs, Code q n d w L cs → L.length ≤ b
end Bounds
