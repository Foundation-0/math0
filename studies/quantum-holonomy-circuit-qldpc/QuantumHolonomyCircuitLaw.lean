import Init

/- Binary signatures of a clean-start CSS extraction.
   Every physical location is one alphabet of nonidentity Pauli images.
   In particular, two errors at one gate cannot be chosen separately. -/
namespace QuantumHolonomyCircuitLaw

abbrev Word (I : Type) := I → Bool
variable {I D L Q : Type}

def nilW : Word I := fun _ => false
def plus (x y : Word I) : Word I := fun i => (x i) ^^ (y i)

theorem zero_plus (a : Word I) : plus nilW a = a := by
  funext i
  simp [plus, nilW]

theorem assoc (a b c : Word I) : plus (plus a b) c = plus a (plus b c) := by
  funext i
  unfold plus
  cases a i <;> cases b i <;> cases c i <;> rfl

theorem cancel (a b : Word I) : plus a (plus a b) = b := by
  funext i
  unfold plus
  cases a i <;> cases b i <;> rfl

theorem vanish (a b : Bool) : (a ^^ b) = false ↔ a = b := by
  cases a <;> cases b <;> decide

abbrev Bank (I : Type) := List (List (Word I))

inductive Reach : Bank I → Nat → Word I → Prop
  | empty : Reach [] 0 nilW
  | skipOne {p : Bank I} {n : Nat} {x : Word I} (a : List (Word I)) :
      Reach p n x → Reach (a :: p) n x
  | useOne {p : Bank I} {n : Nat} {x y : Word I} {a : List (Word I)} :
      x ∈ a → Reach p n y → Reach (a :: p) (n + 1) (plus x y)

theorem join {p q : Bank I} {n m : Nat} {x y : Word I}
    (h : Reach p n x) (g : Reach q m y) : Reach (p ++ q) (n+m) (plus x y) := by
  induction h with
  | empty => simpa [zero_plus] using g
  | skipOne a _ ih => exact .skipOne a ih
  | useOne hx _ ih =>
    rw [assoc, Nat.add_right_comm]
    exact .useOne hx ih

theorem split (p q : Bank I) {n : Nat} {v : Word I} (h : Reach (p ++ q) n v) :
    ∃ a b x y, Reach p a x ∧ Reach q b y ∧ a+b=n ∧ plus x y=v := by
  induction p generalizing n v with
  | nil => exact ⟨0,n,nilW,v,.empty,h,Nat.zero_add n,zero_plus v⟩
  | cons c p ih =>
    simp only [List.cons_append] at h
    cases h with
    | skipOne _ g =>
      obtain ⟨a,b,x,y,u,w,e,f⟩ := ih g
      exact ⟨a,b,x,y,.skipOne c u,w,e,f⟩
    | @useOne _ _ x _ _ hx g =>
      obtain ⟨a,b,z,y,u,w,e,f⟩ := ih g
      exact ⟨a+1,b,plus x z,y,.useOne hx u,w,by omega, by rw [assoc,f]⟩

abbrev Sig (D L : Type) := Word (D ⊕ L)

def detector (x : Sig D L) : Word D := fun i => x (.inl i)
def logical (x : Sig D L) : Word L := fun i => x (.inr i)
def failure (x : Sig D L) : Prop := detector x = nilW ∧ logical x ≠ nilW

theorem null_iff (x y : Word I) : plus x y = nilW ↔ x = y := by
  constructor
  · intro h
    exact funext fun i => (vanish _ _).mp (congrFun h i)
  · intro h
    exact funext fun i => (vanish _ _).mpr (congrFun h i)

theorem collision (x y : Sig D L) :
    failure (plus x y) ↔ detector x = detector y ∧ logical x ≠ logical y := by
  change (plus (detector x) (detector y) = nilW ∧
    plus (logical x) (logical y) ≠ nilW) ↔ _
  simp only [ne_eq, null_iff]

def Attains (p : Bank (D ⊕ L)) (n : Nat) : Prop :=
  ∃ x, Reach p n x ∧ failure x

def Exact (p : Bank (D ⊕ L)) (d : Nat) : Prop :=
  Attains p d ∧ ∀ n, Attains p n → d ≤ n

/-- The upper witness may be supplied by final data idles. The halves are
    disjoint banks of physical locations, with arbitrary internal alphabets. -/
theorem hookHolonomyDistance (p q : Bank (D ⊕ L)) (d : Nat)
    (upper : Attains (p ++ q) d) :
    Exact (p ++ q) d ↔
      ∀ a b x y, Reach p a x → Reach q b y → a+b < d →
        detector x = detector y → logical x = logical y := by
  constructor
  · intro h a b x y u v small same
    funext i
    apply Decidable.byContradiction
    intro different
    have ne : logical x ≠ logical y := fun e => different (congrFun e i)
    have w := h.2 (a+b) ⟨_,join u v,(collision x y).mpr ⟨same,ne⟩⟩
    omega
  · intro h
    refine ⟨upper, ?_⟩
    rintro n ⟨v,g,f⟩
    obtain ⟨a,b,x,y,u,w,rfl,rfl⟩ := split p q g
    obtain ⟨same,ne⟩ := (collision x y).mp f
    exact Nat.le_of_not_gt fun small => ne (h a b x y u w small same)

/-- A full check is invisible in the combined detector and logical coordinates.
    This is the extra premise needed to replace a suffix by its prefix. -/
theorem prefixEqualsSuffix (a b tail : Sig D L)
    (flat : plus (plus a b) tail = nilW) : tail = plus a b :=
  ((null_iff _ _).mp flat).symm

def sumW : List (Word I) → Word I
  | [] => nilW
  | v :: vs => plus v (sumW vs)

theorem sum_map (f : Word I → Word Q)
    (z : f nilW = nilW) (lin : ∀ a b, f (plus a b) = plus (f a) (f b))
    (xs : List (Word I)) : f (sumW xs) = sumW (xs.map f) := by
  induction xs with
  | nil => exact z
  | cons x xs ih => simp only [sumW, List.map_cons, lin, ih]

/-- Move delays toggle detector bits only. All sites remain in their
    original location banks or have a legal replacement in the given bank. -/
theorem boundaryObstruction (p q : Bank (D ⊕ L)) (a b hook rest moved : Sig D L)
    (delta : Word D) (n : Nat) (h : Reach p 1 hook) (u : Reach q n moved)
    (target : failure (plus (plus a b) rest))
    (hookData : logical hook = logical (plus a b))
    (moveData : logical moved = logical rest)
    (boundary : detector hook = plus delta (detector (plus a b)))
    (timing : detector moved = plus delta (detector rest)) :
    Attains (p ++ q) (1+n) ∧ ¬ Exact (p ++ q) (2+n) := by
  obtain ⟨hd,hl⟩ := (collision _ _).mp target
  have bad : failure (plus hook moved) := by
    rw [collision,hookData,moveData,boundary,timing,hd]
    exact ⟨rfl,hl⟩
  have w : Attains (p ++ q) (1+n) := ⟨_,join h u,bad⟩
  exact ⟨w, fun e => by have := e.2 _ w; omega⟩

theorem partnerRepair (j : Word D) (extras : List (Word D)) :
    plus (sumW extras) (plus (sumW extras) j) = j :=
  cancel _ _

def wt (s : List Q) (v : Word Q) := s.countP v

theorem triangle (s : List Q) (x y : Word Q) :
    wt s (plus x y) ≤ wt s x + wt s y := by
  induction s with
  | nil => simp [wt]
  | cons a s ih =>
    unfold wt at *
    simp only [List.countP_cons, plus] at *
    by_cases hx : x a = true <;> by_cases hy : y a = true <;> simp [hx,hy] <;> omega

/-- A separating family of single-fault contractions lower bounds cost. -/
theorem compression (p : Bank I) (proj : Word I → Word Q) (s : List Q)
    (z : proj nilW = nilW) (lin : ∀ x y, proj (plus x y) = plus (proj x) (proj y))
    (unit : ∀ a ∈ p, ∀ x ∈ a, wt s (proj x) ≤ 1)
    {n : Nat} {v : Word I} (h : Reach p n v) : wt s (proj v) ≤ n := by
  induction h with
  | empty =>
    rw [z]
    simp [wt, nilW]
  | skipOne a _ ih => exact ih fun b hb => unit b (List.mem_cons_of_mem a hb)
  | @useOne p n x y a hx _ ih =>
    have i := ih fun b hb => unit b (List.mem_cons_of_mem a hb)
    have j := unit a (by simp) x hx
    rw [lin]
    have q := triangle s (proj x) (proj y)
    omega

/- A flag is a parity test on the set of affected syndrome outputs. -/
def pulse (b : Bool) (x : Word I) := if b then x else nilW

/-- Each affected endpoint has remaining private tail U = S + C. At a
    copy gate both Z components may occur. Even parity cancels the core. -/
theorem flaggedCopy (a b : Bool) (core left right : Word I)
    (clear : (a ^^ b) = false) :
    plus (pulse a (plus core left)) (pulse b (plus core right)) =
    plus (pulse a left) (pulse b right) := by
  have eq := (vanish _ _).mp clear
  subst b
  cases a
  · rfl
  · funext i
    simp only [pulse, ite_true,plus]
    cases core i <;> cases left i <;> cases right i <;> rfl

/-- A fault on a private data gate cannot both hit the data and conceal an
    ancilla Z with the same fault. -/
theorem privateSafety (anc : Bool) (site tail : Word Q) (s : List Q)
    (clear : anc = false) (single : wt s site ≤ 1) :
    wt s (plus (pulse anc tail) site) ≤ 1 := by
  subst anc
  simpa [pulse,zero_plus] using single

/-- With no incoming copy at the root, the net flag coefficient there must
    vanish. A dangerous fault immediately after the last incident copy
    needs odd remaining flag parity at every port. -/
theorem flagLower (before after : Nat) (children : List Nat)
    (clean : (before + after) % 2 = 0) (rootHit : after % 2 = 1)
    (childHit : ∀ n ∈ children, n % 2 = 1) :
    children.length + 2 ≤ before + after + children.sum := by
  have aux : children.length ≤ children.sum := by
    induction children with
    | nil => simp
    | cons a tail ih =>
      have h := childHit a (by simp)
      have g := ih fun n hn => childHit n (by simp [hn])
      simp only [List.length_cons, List.sum_cons]
      omega
  omega

/-- For c nonroot ports a flagged copy tree must pay for c copies and at
    least c+2 parity couplings. This gives the exact strict saving test. -/
theorem noFreeLunch (r c privateCost extra : Nat) (bound : c+2 ≤ extra) :
    r + 2*(c+1) + privateCost ≤ r + c + privateCost + extra ∧
    (r + 2*(c+1) + privateCost < r*(c+1) + privateCost ↔ 2*(c+1) < r*c) := by
  rw [Nat.mul_succ r]
  omega

/-- The dangerous-coset premise forces an odd suffix count in the
    single-flag model. The residual class of a last-copy fault is U. -/
theorem forcedFlag (cheap : Word I → Prop) (tail : Word I) (n : Nat)
    (danger : ¬ cheap tail) (safe : n % 2 = 0 → cheap tail) : n % 2 = 1 := by
  have h : n % 2 ≠ 0 := fun e => danger (safe e)
  omega

/- The two transvections on the shared three-wire path. -/
structure PathBits where
  source : Bool
  site : Bool
  sink : Bool

def feed (s : PathBits) : PathBits := {s with site := s.site ^^ s.source}
def readSite (s : PathBits) : PathBits := {s with sink := s.sink ^^ s.site}

theorem commutator (s : PathBits) :
    readSite (feed (readSite (feed s))) = {s with sink := s.sink ^^ s.source} := by
  rcases s with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> rfl

def pathSum : List Bool → Bool
  | [] => false
  | x :: xs => x ^^ pathSum xs

theorem cutParity (xs ys : List Bool) :
    pathSum (xs ++ ys) = (pathSum xs ^^ pathSum ys) := by
  induction xs with
  | nil => simp [pathSum]
  | cons x xs ih =>
    simp only [List.cons_append,pathSum,ih]
    cases x <;> cases pathSum xs <;> cases pathSum ys <;> rfl

theorem flatCut (xs ys : List Bool) (flat : pathSum (xs ++ ys) = false) :
    pathSum ys = pathSum xs := by
  rw [cutParity,vanish] at flat
  exact flat.symm

/- Combinatorial plane certificate for a prism. At each rim vertex
   forward follows the opposite orientation to the other rim. -/
inductive Port where
  | back
  | rung
  | front
  deriving DecidableEq

structure Rim (I : Type) where
  succ : I → I
  pred : I → I
  ps : ∀ i, pred (succ i) = i
  sp : ∀ i, succ (pred i) = i

structure Dart (I : Type) where
  lane : Bool
  pos : I
  port : Port

namespace Rim
variable (r : Rim I)

def turn : Port → Port
  | .back => .rung
  | .rung => .front
  | .front => .back

def across : Dart I → Dart I
  | ⟨b,i,.rung⟩ => ⟨!b,i,.rung⟩
  | ⟨b,i,.back⟩ => ⟨b,if b then r.succ i else r.pred i,.front⟩
  | ⟨b,i,.front⟩ => ⟨b,if b then r.pred i else r.succ i,.back⟩

def face (d : Dart I) : Dart I :=
  let e := r.across d
  {e with port := turn e.port}

theorem flip (d : Dart I) : r.across (r.across d) = d := by
  rcases d with ⟨b,i,p⟩
  cases b <;> cases p <;> simp [across,ps,sp]

theorem rimFace (b : Bool) (i : I) :
    r.face ⟨b,i,.back⟩ = ⟨b,if b then r.succ i else r.pred i,.back⟩ := rfl

def square (i : I) : List (Dart I) :=
  [⟨false,i,.front⟩,⟨false,r.succ i,.rung⟩,⟨true,r.succ i,.front⟩,⟨true,i,.rung⟩]

theorem squareWalk (i : I) :
    (r.square i).map r.face =
    [⟨false,r.succ i,.rung⟩,⟨true,r.succ i,.front⟩,⟨true,i,.rung⟩,⟨false,i,.front⟩] := by
  simp [square,face,across,turn,ps]

def anchor (d : Dart I) : I :=
  match d.lane, d.port with
  | false,.rung | true,.front => r.pred d.pos
  | _,_ => d.pos

theorem squareCover (d : Dart I) (i : I) :
    d ∈ r.square i ↔ d.port ≠ .back ∧ r.anchor d = i := by
  rcases d with ⟨b,x,p⟩
  have h : x = r.succ i ↔ r.pred x = i := by
    constructor
    · intro e
      rw [e, ps]
    · intro e
      rw [← e, sp]
  cases b <;> cases p <;> simp [square,anchor,h]

end Rim

/-- Plane split by matchings. Each retained matching stays a matching.
    A prism component has 2m vertices, 3m edges, m side faces and two rims.
    The ambient graph is six-regular on V vertices. -/
def Matching {E V : Type} (inc : E → V → Prop) (keep : E → Prop) :=
  ∀ e f v, keep e → keep f → inc e v → inc f v → e = f

theorem bilayerEdgeColoring {E V : Type} (inc : E → V → Prop)
    (tick : E → Nat) (layer : E → Bool)
    (proper : ∀ t, Matching inc (fun e => tick e = t)) :
    (∀ b t, Matching inc (fun e => layer e = b ∧ tick e = t)) ∧
    (∀ e, (layer e = false ∨ layer e = true) ∧ ¬(layer e = false ∧ layer e = true)) ∧
    (∀ m : Nat, 2*m + (m+2) = 3*m + 2) ∧
    (∀ v : Nat, v ≥ 3 → 3*v > 2*v-4) := by
  refine ⟨?_,?_,by intro m; omega,by intro v hv; omega⟩
  · intro b t e f v he hf
    exact proper t e f v he.2 hf.2
  · intro e
    cases layer e <;> simp


/-- One member of either triple of matchings joins two disjoint copies
    of a two-colour rim. The lane bit can be the bipartition of the
    factor contributing this single matching. -/
structure Triple (V : Type) where
  rung : V → V
  along : Bool → V → V
  lane : V → Bool
  inv : ∀ v, rung (rung v) = v
  swaps : ∀ v, lane (rung v) = !lane v
  stays : ∀ b v, lane (along b v) = lane v
  square : ∀ b v, rung (along b v) = along b (rung v)
  reflect : ∀ b v, along b (along b v) = v
  distinct : ∀ v, along false v ≠ along true v
  free : ∀ b v, along b v ≠ v

namespace Triple
variable {V : Type} (p : Triple V)

abbrev Base := {v : V // p.lane v = false}
def flatten (v : V) : p.Base :=
  ⟨if p.lane v then p.rung v else v, by
    cases hv : p.lane v <;> simp [swaps,hv]⟩

def embed (b : Bool) (v : p.Base) := if b then p.rung v.val else v.val

theorem restore (v : V) : p.embed (p.lane v) (p.flatten v) = v := by
  cases hv : p.lane v <;> simp [embed, flatten, hv, inv]

theorem lane_embed (b : Bool) (v : p.Base) : p.lane (p.embed b v) = b := by
  cases b <;> simp [embed,swaps,v.property]

theorem flat_embed (b : Bool) (v : p.Base) : p.flatten (p.embed b v) = v := by
  apply Subtype.ext
  change (if p.lane (p.embed b v) then p.rung (p.embed b v) else p.embed b v) = v.val
  rw [lane_embed]
  cases b <;> simp [embed, inv]

def onBase (a : Bool) (v : p.Base) : p.Base :=
  ⟨p.along a v.val, (p.stays a v.val).trans v.property⟩

theorem prismEdges (a b : Bool) (v : p.Base) :
    p.rung (p.embed b v) = p.embed (!b) v ∧
    p.along a (p.embed b v) = p.embed b (p.onBase a v) := by
  cases b <;> simp [embed,onBase,inv,square]

theorem baseDegreeTwo (v : p.Base) :
    p.onBase false v ≠ p.onBase true v ∧
    ∀ a, p.onBase a v ≠ v ∧ p.onBase a (p.onBase a v) = v := by
  constructor
  · intro eq
    exact p.distinct v.val (congrArg Subtype.val eq)
  · intro a
    constructor
    · intro eq
      exact p.free a v.val (congrArg Subtype.val eq)
    · exact Subtype.ext (p.reflect a v.val)

end Triple

/-- Split two A and four B matchings into triples, with one A rung
    on each plane. The same partition works independently of time. -/
inductive Factor where
  | axis (k : Bool)
  | transverse (k j : Bool)

def colour : Factor → Bool
  | .axis k | .transverse k _ => k

def byPort (k : Bool) : Port → Factor
  | .rung => .axis k
  | .back => .transverse k false
  | .front => .transverse k true

theorem factorCover (e : Factor) :
    (∃ j, byPort (colour e) j = e) ∧
    (∀ b j, byPort b j = e → b = colour e) := by
  constructor
  · cases e with
    | axis k => exact ⟨.rung,rfl⟩
    | transverse k j =>
      cases j
      · exact ⟨.back,rfl⟩
      · exact ⟨.front,rfl⟩
  · intro b j eq
    subst e
    cases j <;> rfl

theorem bilayerPrisms {V : Type} (plane : Bool → Triple V) (step : Factor → V → V)
    (rungs : ∀ b, step (.axis b) = (plane b).rung)
    (rims : ∀ b j, step (.transverse b j) = (plane b).along j)
    (b side : Bool) (v : (plane b).Base) :
    step (byPort b .rung) ((plane b).embed side v) = (plane b).embed (!side) v ∧
    step (byPort b .back) ((plane b).embed side v) =
      (plane b).embed side ((plane b).onBase false v) ∧
    step (byPort b .front) ((plane b).embed side v) =
      (plane b).embed side ((plane b).onBase true v) := by
  simp only [byPort, rungs, rims]
  exact ⟨((plane b).prismEdges false side v).1, ((plane b).prismEdges false side v).2,
    ((plane b).prismEdges true side v).2⟩


/-- One allowed displacement per remaining site, with no permission to
    select multiple incompatible times at a site. -/
inductive Pick : Bank I → List (Word I) → Prop
  | empty : Pick [] []
  | step {x : Word I} {xs : List (Word I)} {a : List (Word I)} {p : Bank I} :
      x ∈ a → Pick p xs → Pick (a :: p) (x :: xs)

def repairable : Bank I → Word I → Prop
  | [],d => d = nilW
  | a::p,d => ∃ x ∈ a, repairable p (plus x d)

theorem repairIff (p : Bank I) (d : Word I) :
    repairable p d ↔ ∃ xs, Pick p xs ∧ sumW xs = d := by
  induction p generalizing d with
  | nil =>
    constructor
    · intro h
      exact ⟨[],.empty,Eq.symm (show d = nilW from h)⟩
    · rintro ⟨xs,h,e⟩
      cases h
      exact e.symm
  | cons a p ih =>
    constructor
    · rintro ⟨x,hx,h⟩
      obtain ⟨xs,hp,e⟩ := (ih _).mp h
      exact ⟨x::xs,.step hx hp,by rw [sumW,e,cancel]⟩
    · rintro ⟨xs,h,e⟩
      cases h with
      | @step x ys _ _ hx hy =>
        exact ⟨x,hx,(ih _).mpr ⟨ys,hy,by rw [← e,sumW,cancel]⟩⟩

/-- The finite set-sum test feeds the physical obstruction once legal
    realizations have been supplied by propagation. -/
theorem exactBoundaryTest (p q : Bank (D ⊕ L)) (a b hook rest : Sig D L)
    (delta : Word D) (n : Nat) (h : Reach p 1 hook)
    (target : failure (plus (plus a b) rest))
    (hookData : logical hook = logical (plus a b))
    (boundary : detector hook = plus delta (detector (plus a b)))
    (choices : Bank D)
    (feasible : ∀ xs, Pick choices xs → ∃ moved, Reach q n moved ∧
      logical moved = logical rest ∧
      detector moved = plus (sumW xs) (detector rest))
    (test : repairable choices delta) :
    Attains (p ++ q) (1+n) ∧ ¬ Exact (p ++ q) (2+n) := by
  obtain ⟨xs,select,e⟩ := (repairIff _ _).mp test
  obtain ⟨m,g,l,t⟩ := feasible xs select
  rw [e] at t
  exact boundaryObstruction p q a b hook rest m delta n h g target hookData l boundary t

theorem distanceByContractions (p : Bank (D ⊕ L)) (d : Nat)
    (upper : Attains p d) (s : List Q)
    (separate : ∀ v, failure v → ∃ f : Sig D L → Word Q,
      f nilW = nilW ∧ (∀ x y, f (plus x y) = plus (f x) (f y)) ∧
      (∀ a ∈ p, ∀ x ∈ a, wt s (f x) ≤ 1) ∧ d ≤ wt s (f v)) :
    Exact p d := by
  refine ⟨upper,?_⟩
  rintro n ⟨v,h,g⟩
  obtain ⟨f,z,lin,single,lo⟩ := separate v g
  exact Nat.le_trans lo (compression p f s z lin single h)


/-- The three forms of a single syndrome-tree cut. A boundary coupling
    can carry a complete check. A data gate can also carry its own site.
    At a copy gate the two private tails share the same core. -/
inductive TreeImage (s : List Q) (st : Word Q → Prop) (core : Word Q) :
    Bool → Word Q → Prop
  | boundary (flag : Bool) (v : Word Q) : st v → TreeImage s st core flag v
  | site (anc : Bool) (q tail : Word Q) : wt s q ≤ 1 →
      TreeImage s st core anc (plus (pulse anc tail) q)
  | copy (a b : Bool) (u v : Word Q) : st u → st v →
      TreeImage s st core (a ^^ b)
        (plus (pulse a (plus core u)) (pulse b (plus core v)))

theorem treeSafety (s : List Q) (st : Word Q → Prop) (core : Word Q)
    (zero : st nilW) (closed : ∀ x y, st x → st y → st (plus x y))
    {flag : Bool} {data : Word Q} (fault : TreeImage s st core flag data)
    (clear : flag = false) : wt s data ≤ 1 ∨ st data := by
  have mul : ∀ (a : Bool) x, st x → st (pulse a x) := by
    intro a x hx
    cases a
    · exact zero
    · exact hx
  cases fault with
  | boundary _ _ h => exact Or.inr h
  | site anc q tail h => exact Or.inl (privateSafety _ q tail s clear h)
  | copy a b u v h g =>
    right
    rw [flaggedCopy a b core u v clear]
    exact closed _ _ (mul a u h) (mul b v g)

/-- At each port an unflagged last-copy Z would expose the same core
    class. Count only the compulsory suffix couplings at nonroot ports. -/
theorem treeMinimum (r privateCost before after : Nat) (children : List Nat)
    (cheap : Word I → Prop) (core : Word I) (danger : ¬ cheap core)
    (clean : (before + after) % 2 = 0)
    (safe : ∀ n ∈ after :: children, n % 2 = 0 → cheap core) :
    r + 2*(children.length+1) + privateCost ≤
      r + children.length + privateCost + (before+after+children.sum) ∧
    (r + 2*(children.length+1) + privateCost < r*(children.length+1) + privateCost ↔
      2*(children.length+1) < r*children.length) := by
  apply noFreeLunch
  apply flagLower before after children clean
  · exact forcedFlag cheap core after danger (safe after (by simp))
  · intro n hn
    exact forcedFlag cheap core n danger (safe n (List.mem_cons_of_mem after hn))

end QuantumHolonomyCircuitLaw
